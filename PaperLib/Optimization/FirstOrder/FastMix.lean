/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Lp.PiLp

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Chebyshev-Accelerated Gossip Mixing (`FastMix`) on Hilbert-Valued Agent Networks

Theory of symmetric row-stochastic gossip mixing matrices, the second-largest eigenvalue
`PaperLib.Optimization.secondEigenvalue`, Liu–Morse (2011) Chebyshev-accelerated multi-consensus
(`PaperLib.Optimization.fastMix`), the scalar spectral polynomial
`PaperLib.Optimization.fastMixPoly`, sharp exponential-polynomial contraction bounds
`PaperLib.Optimization.fastMixRate` for positive semidefinite gossip matrices, and concrete two-
and three-agent sharpness witnesses.

## Main declarations

- **Gossip matrices & Hilbert-space action (`PaperLib.Optimization`)**: `IsGossipMatrix`,
  `isGossipMatrix_def`, `isGossipMatrix_iff`, `IsGossipMatrix.isSymm`,
  `IsGossipMatrix.isHermitian`, `IsGossipMatrix.row_sum`, `IsGossipMatrix.col_sum`,
  `gossipAction`, `gossipAction_def`, `gossipAction_apply`, `gossipAction_add`,
  `gossipAction_sub`, `gossipAction_smul`, `gossipAction_zero`, `gossipAction_one`,
  `gossipAction_mul`, `IsGossipMatrix.gossipAction_const`, `IsGossipMatrix.sum_gossipAction`,
  `IsGossipMatrix.mean_gossipAction`.
- **Second-largest eigenvalue & spectral gap (`PaperLib.Optimization`)**: `secondEigenvalue`,
  `secondEigenvalue_def`, `secondEigenvalue_eq_of_isHermitian`,
  `secondEigenvalue_eq_zero_of_le_one`, `IsGossipMatrix.secondEigenvalue_nonneg`,
  `IsGossipMatrix.eigenvalues₀_zero_eq_one`, `IsGossipMatrix.sum_eigenvectorBasis_eq_zero`.
- **Chebyshev-accelerated multi-consensus (`PaperLib.Optimization`)**: `fastMixMomentum`,
  `fastMixMomentum_def`, `fastMixPair`, `fastMixPair_def`, `fastMix`, `fastMix_def`,
  `fastMix_zero`, `fastMix_one`, `fastMix_add_two`, `fastMix_add`, `fastMix_sub`,
  `fastMix_smul`, `IsGossipMatrix.fastMix_const`, `IsGossipMatrix.sum_fastMix`,
  `IsGossipMatrix.mean_fastMix`.
- **Spectral polynomial & contraction rate (`PaperLib.Optimization`)**: `fastMixPoly`,
  `fastMixPoly_def`, `fastMixPoly_zero`, `fastMixPoly_one`, `fastMixPoly_add_two`, `fastMixRate`,
  `fastMixRate_def`, `fastMixRate_nonneg`, `fastMixRate_mono_steps`,
  `abs_fastMixPoly_le_fastMixRate`, `fastMixRate_lt_inv_sqrt_296`,
  `fastMixRate_sq_mul_le_of_log_le`, `four_mul_exp_sqrt_two_sub_two_lt_three`.
- **Hilbert-space consensus contraction (`PaperLib.Optimization`)**:
  `IsGossipMatrix.norm_fastMix_sub_consensus_le`.
- **Concrete two-node network & sharpness witnesses (`PaperLib.Optimization`)**: `twoNodeGossip`,
  `twoNodeGossip_def`, `twoNodeGossip_apply`, `isGossipMatrix_twoNodeGossip`,
  `posSemidef_twoNodeGossip`, `secondEigenvalue_twoNodeGossip`, `twoNodeGossip_pos`,
  `fastMix_twoNodeGossip_antisymm`, `exists_fastMix_gt_naive_rate`,
  `exists_nonposSemidef_gossip_fastMix_expands`.
-/

public section

open Filter Matrix Set Topology
open scoped BigOperators InnerProductSpace

namespace PaperLib.Optimization

/-! ### 1. Symmetric Gossip Mixing Matrices and Hilbert-Space Action -/

section GossipMatrix

/-- A real `m × m` matrix `W` is a symmetric gossip (doubly stochastic) mixing matrix if it is
symmetric (`Wᵀ = W`) and every row sums to `1`. -/
def IsGossipMatrix {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  W.IsSymm ∧ ∀ i : Fin m, ∑ j : Fin m, W i j = 1

/-- Definitional equality for `PaperLib.Optimization.IsGossipMatrix`. -/
theorem isGossipMatrix_def {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) :
    IsGossipMatrix W = (W.IsSymm ∧ ∀ i : Fin m, ∑ j : Fin m, W i j = 1) := by
  rfl

/-- Characterization of `PaperLib.Optimization.IsGossipMatrix`. -/
@[grind =]
theorem isGossipMatrix_iff {m : ℕ} {W : Matrix (Fin m) (Fin m) ℝ} :
    IsGossipMatrix W ↔ W.IsSymm ∧ ∀ i : Fin m, ∑ j : Fin m, W i j = 1 :=
  Iff.rfl

theorem IsGossipMatrix.isSymm {m : ℕ} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : IsGossipMatrix W) : W.IsSymm :=
  hW.1

theorem IsGossipMatrix.isHermitian {m : ℕ} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : IsGossipMatrix W) : W.IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr hW.1

theorem IsGossipMatrix.row_sum {m : ℕ} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : IsGossipMatrix W) (i : Fin m) : ∑ j : Fin m, W i j = 1 :=
  hW.2 i

theorem IsGossipMatrix.col_sum {m : ℕ} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : IsGossipMatrix W) (j : Fin m) : ∑ i : Fin m, W i j = 1 := by
  simpa [hW.1.apply] using hW.2 j

end GossipMatrix

section GossipAction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Coordinatewise mixing action `(M · u)_i = ∑ j, M i j • u j` of a scalar `m × m` matrix `M`
on a vector `u ∈ PiLp 2 (fun _ : Fin m ↦ E)` of agent states. -/
def gossipAction {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (u : PiLp 2 (fun _ : Fin m ↦ E)) : PiLp 2 (fun _ : Fin m ↦ E) :=
  WithLp.toLp 2 (fun i ↦ ∑ j : Fin m, M i j • u j)

/-- Definitional equality for `PaperLib.Optimization.gossipAction`. -/
theorem gossipAction_def {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (u : PiLp 2 (fun _ : Fin m ↦ E)) :
    gossipAction M u = WithLp.toLp 2 (fun i ↦ ∑ j : Fin m, M i j • u j) := by
  rfl

@[simp, grind =]
theorem gossipAction_apply {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (u : PiLp 2 (fun _ : Fin m ↦ E)) (i : Fin m) :
    gossipAction M u i = ∑ j : Fin m, M i j • u j := by
  rfl

theorem gossipAction_add {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (u v : PiLp 2 (fun _ : Fin m ↦ E)) :
    gossipAction M (u + v) = gossipAction M u + gossipAction M v := by
  ext i
  simp [smul_add, Finset.sum_add_distrib]

theorem gossipAction_sub {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (u v : PiLp 2 (fun _ : Fin m ↦ E)) :
    gossipAction M (u - v) = gossipAction M u - gossipAction M v := by
  ext i
  simp [smul_sub, Finset.sum_sub_distrib]

theorem gossipAction_smul {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (c : ℝ) (u : PiLp 2 (fun _ : Fin m ↦ E)) :
    gossipAction M (c • u) = c • gossipAction M u := by
  ext i
  simp only [gossipAction_apply, PiLp.smul_apply, smul_comm c, Finset.smul_sum]

theorem gossipAction_zero {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    gossipAction M (0 : PiLp 2 (fun _ : Fin m ↦ E)) = 0 := by
  ext i
  simp

theorem gossipAction_one {m : ℕ} (u : PiLp 2 (fun _ : Fin m ↦ E)) :
    gossipAction (1 : Matrix (Fin m) (Fin m) ℝ) u = u := by
  ext i
  simp [Matrix.one_apply]

theorem gossipAction_mul {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ)
    (u : PiLp 2 (fun _ : Fin m ↦ E)) :
    gossipAction (A * B) u = gossipAction A (gossipAction B u) := by
  ext i
  simp only [gossipAction_apply, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

/-- Consensus vectors (equal across all `m` agents) are fixed by any gossip matrix `W`. -/
theorem IsGossipMatrix.gossipAction_const {m : ℕ} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : IsGossipMatrix W) (z : E) :
    gossipAction W (WithLp.toLp 2 (fun _ : Fin m ↦ z)) =
      WithLp.toLp 2 (fun _ : Fin m ↦ z) := by
  ext i
  simp only [gossipAction_apply, ← Finset.sum_smul, hW.row_sum i, one_smul]

/-- Gossip mixing preserves the total sum of agent states. -/
theorem IsGossipMatrix.sum_gossipAction {m : ℕ} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : IsGossipMatrix W) (u : PiLp 2 (fun _ : Fin m ↦ E)) :
    ∑ i : Fin m, gossipAction W u i = ∑ j : Fin m, u j := by
  simp only [gossipAction_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_smul, hW.col_sum j, one_smul]

/-- Gossip mixing preserves the empirical average across all `m` agents. -/
theorem IsGossipMatrix.mean_gossipAction {m : ℕ} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : IsGossipMatrix W) (u : PiLp 2 (fun _ : Fin m ↦ E)) :
    (m : ℝ)⁻¹ • ∑ i : Fin m, gossipAction W u i = (m : ℝ)⁻¹ • ∑ i : Fin m, u i := by
  rw [hW.sum_gossipAction]

end GossipAction

/-! ### 2. Second-Largest Eigenvalue and Spectral Properties -/

section SecondEigenvalue

/-- Second-largest real eigenvalue of a symmetric `m × m` matrix `W` (taken from
`Matrix.IsHermitian.eigenvalues₀` in antitone order, and totalized to `0` when `m ≤ 1` or `W` is
not Hermitian). -/
noncomputable def secondEigenvalue {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) : ℝ := by
  classical
  exact if hW : W.IsHermitian then
    (if hm : 1 < Fintype.card (Fin m) then hW.eigenvalues₀ ⟨1, hm⟩ else 0)
  else 0

/-- Definitional equality for `PaperLib.Optimization.secondEigenvalue`. -/
theorem secondEigenvalue_def {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) :
    secondEigenvalue W =
      by classical
        exact if hW : W.IsHermitian then
          (if hm : 1 < Fintype.card (Fin m) then hW.eigenvalues₀ ⟨1, hm⟩ else 0)
        else 0 := by
  rfl

theorem secondEigenvalue_eq_of_isHermitian {m : ℕ} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : W.IsHermitian) (hm : 1 < m) :
    secondEigenvalue W = hW.eigenvalues₀ ⟨1, by simpa using hm⟩ := by
  classical
  have hcard : 1 < Fintype.card (Fin m) := by simpa using hm
  rw [secondEigenvalue_def, dite_eq_left hW, dite_eq_left hcard]

theorem secondEigenvalue_eq_zero_of_le_one {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ)
    (hm : m ≤ 1) : secondEigenvalue W = 0 := by
  classical
  have hnot : ¬ (1 < Fintype.card (Fin m)) := by
    rw [Fintype.card_fin]
    omega
  rw [secondEigenvalue_def]
  split_ifs <;> rfl

/-- A positive semidefinite gossip matrix has nonnegative `secondEigenvalue`. -/
theorem IsGossipMatrix.secondEigenvalue_nonneg {m : ℕ} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : IsGossipMatrix W) (hpsd : W.PosSemidef) : 0 ≤ secondEigenvalue W := by
  classical
  by_cases hm : 1 < m
  · rw [secondEigenvalue_eq_of_isHermitian hW.isHermitian hm]
    let e := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m)))).symm
    have hspec : Set.range hW.isHermitian.eigenvalues = Set.range hW.isHermitian.eigenvalues₀ := by
      rw [show hW.isHermitian.eigenvalues = hW.isHermitian.eigenvalues₀ ∘ e from rfl,
        Set.range_comp, e.range_eq_univ, Set.image_univ]
    have hmem : hW.isHermitian.eigenvalues₀ ⟨1, by simpa using hm⟩ ∈
        Set.range hW.isHermitian.eigenvalues := by
      rw [hspec]
      exact Set.mem_range_self _
    obtain ⟨a, ha⟩ := hmem
    rw [← ha]
    exact hpsd.eigenvalues_nonneg a
  · rw [secondEigenvalue_eq_zero_of_le_one W (Nat.le_of_not_lt hm)]

private lemma one_mem_spectrum_of_isGossipMatrix {m : ℕ} [NeZero m]
    {W : Matrix (Fin m) (Fin m) ℝ} (hW : IsGossipMatrix W) : (1 : ℝ) ∈ spectrum ℝ W := by
  classical
  rw [← Matrix.spectrum_mulVecLin, ← Module.End.hasEigenvalue_iff_mem_spectrum]
  let v1 : Fin m → ℝ := fun _ ↦ 1
  have hv1_ne : v1 ≠ 0 := by
    intro h0
    have := congrFun h0 ⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩
    norm_num [v1] at this
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := v1) ⟨?_, hv1_ne⟩
  rw [Module.End.mem_eigenspace_iff]
  ext i
  simp [Matrix.mulVec, dotProduct, v1, hW.row_sum i]

/-- If `W` is a gossip matrix on `m ≥ 1` agents with spectral gap `secondEigenvalue W < 1`, then
its largest eigenvalue `eigenvalues₀ 0` equals `1`. -/
theorem IsGossipMatrix.eigenvalues₀_zero_eq_one {m : ℕ} [NeZero m]
    {W : Matrix (Fin m) (Fin m) ℝ} (hW : IsGossipMatrix W) (hgap : secondEigenvalue W < 1) :
    hW.isHermitian.eigenvalues₀ ⟨0, by simpa using Nat.pos_of_ne_zero (NeZero.ne m)⟩ = 1 := by
  classical
  have hm_pos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have h1_mem : (1 : ℝ) ∈ spectrum ℝ W := one_mem_spectrum_of_isGossipMatrix hW
  rw [hW.isHermitian.spectrum_real_eq_range_eigenvalues] at h1_mem
  obtain ⟨k, hk⟩ := h1_mem
  let k0 : Fin (Fintype.card (Fin m)) :=
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m)))).symm k
  have hk0 : hW.isHermitian.eigenvalues₀ k0 = 1 := hk
  by_cases hk0_zero : k0.val = 0
  · have : k0 = ⟨0, by simpa using hm_pos⟩ := Fin.ext hk0_zero
    rwa [← this]
  · have hk0_pos : 1 ≤ k0.val := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hk0_zero)
    have hm1 : 1 < m := by
      have hk0_lt : k0.val < Fintype.card (Fin m) := k0.isLt
      have hcard_eq : Fintype.card (Fin m) = m := Fintype.card_fin m
      omega
    have hcard : 1 < Fintype.card (Fin m) := by simpa using hm1
    have hle : hW.isHermitian.eigenvalues₀ k0 ≤
        hW.isHermitian.eigenvalues₀ ⟨1, hcard⟩ :=
      hW.isHermitian.eigenvalues₀_antitone (Fin.mk_le_mk.mpr hk0_pos)
    rw [← secondEigenvalue_eq_of_isHermitian hW.isHermitian hm1, hk0] at hle
    exact absurd (hle.trans_lt hgap) (lt_irrefl 1)

/-- For a gossip matrix `W` with `secondEigenvalue W < 1`, every eigenvector in
`hW.isHermitian.eigenvectorBasis` with eigenvalue strictly below `1` has zero coordinate sum. -/
theorem IsGossipMatrix.sum_eigenvectorBasis_eq_zero {m : ℕ}
    {W : Matrix (Fin m) (Fin m) ℝ} (hW : IsGossipMatrix W)
    {a : Fin m} (ha : hW.isHermitian.eigenvalues a < 1) :
    ∑ i : Fin m, hW.isHermitian.eigenvectorBasis a i = 0 := by
  classical
  set b := hW.isHermitian.eigenvectorBasis
  set lam := hW.isHermitian.eigenvalues a
  have heig : ∀ i : Fin m, ∑ j : Fin m, W i j * b a j = lam * b a i := fun i ↦ by
    have hmul := congrFun (hW.isHermitian.mulVec_eigenvectorBasis a) i
    simpa [Matrix.mulVec, dotProduct, smul_eq_mul, lam] using hmul
  have hsum : lam * ∑ i : Fin m, b a i = ∑ j : Fin m, b a j := by
    calc lam * ∑ i : Fin m, b a i
        = ∑ i : Fin m, lam * b a i := Finset.mul_sum _ _ _
      _ = ∑ i : Fin m, ∑ j : Fin m, W i j * b a j :=
          Finset.sum_congr rfl fun i _ ↦ (heig i).symm
      _ = ∑ j : Fin m, ∑ i : Fin m, W i j * b a j := Finset.sum_comm
      _ = ∑ j : Fin m, (∑ i : Fin m, W i j) * b a j :=
          Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
      _ = ∑ j : Fin m, b a j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hW.col_sum j, one_mul]
  have hzero : (1 - lam) * ∑ i : Fin m, b a i = 0 := by linarith
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr ha.ne')

end SecondEigenvalue

/-! ### 3. Algorithm `FastMix` (Chebyshev-Accelerated Multi-Consensus) -/

section FastMixDef

/-- Optimal Chebyshev momentum coefficient
`η_u = (1 - √(1 - λ₂²)) / (1 + √(1 - λ₂²))` for `FastMix` (Liu–Morse 2011). -/
noncomputable def fastMixMomentum {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  (1 - Real.sqrt (1 - secondEigenvalue W ^ 2)) / (1 + Real.sqrt (1 - secondEigenvalue W ^ 2))

theorem fastMixMomentum_def {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) :
    fastMixMomentum W =
      (1 - Real.sqrt (1 - secondEigenvalue W ^ 2)) /
        (1 + Real.sqrt (1 - secondEigenvalue W ^ 2)) := by
  rfl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Consecutive iterate pair `(u^{(k-1)}, u^{(k)})` of the `FastMix` recurrence starting from
`(u₀, u₀)`. -/
noncomputable def fastMixPair {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ)
    (u₀ : PiLp 2 (fun _ : Fin m ↦ E)) :
    ℕ → PiLp 2 (fun _ : Fin m ↦ E) × PiLp 2 (fun _ : Fin m ↦ E)
  | 0 => (u₀, u₀)
  | k + 1 =>
    let p := fastMixPair W u₀ k
    (p.2, (1 + fastMixMomentum W) • gossipAction W p.2 - fastMixMomentum W • p.1)

theorem fastMixPair_def {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ)
    (u₀ : PiLp 2 (fun _ : Fin m ↦ E)) :
    fastMixPair W u₀ 0 = (u₀, u₀) ∧
      ∀ k : ℕ, fastMixPair W u₀ (k + 1) =
        ((fastMixPair W u₀ k).2,
          (1 + fastMixMomentum W) • gossipAction W (fastMixPair W u₀ k).2 -
            fastMixMomentum W • (fastMixPair W u₀ k).1) :=
  ⟨rfl, fun _ ↦ rfl⟩

/-- `K`-round Chebyshev-accelerated multi-consensus mixing `fastMix W u₀ K := u^{(K)}`. -/
noncomputable def fastMix {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ)
    (u₀ : PiLp 2 (fun _ : Fin m ↦ E)) (K : ℕ) : PiLp 2 (fun _ : Fin m ↦ E) :=
  (fastMixPair W u₀ K).2

theorem fastMix_def {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ)
    (u₀ : PiLp 2 (fun _ : Fin m ↦ E)) (K : ℕ) :
    fastMix W u₀ K = (fastMixPair W u₀ K).2 := by
  rfl

@[simp, grind =]
theorem fastMix_zero {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ)
    (u₀ : PiLp 2 (fun _ : Fin m ↦ E)) : fastMix W u₀ 0 = u₀ := by
  rfl

theorem fastMix_one {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ)
    (u₀ : PiLp 2 (fun _ : Fin m ↦ E)) :
    fastMix W u₀ 1 = (1 + fastMixMomentum W) • gossipAction W u₀ - fastMixMomentum W • u₀ := by
  rfl

private theorem fastMixPair_fst_succ {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ)
    (u₀ : PiLp 2 (fun _ : Fin m ↦ E)) (k : ℕ) :
    (fastMixPair W u₀ (k + 1)).1 = fastMix W u₀ k :=
  rfl

theorem fastMix_add_two {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ)
    (u₀ : PiLp 2 (fun _ : Fin m ↦ E)) (k : ℕ) :
    fastMix W u₀ (k + 2) =
      (1 + fastMixMomentum W) • gossipAction W (fastMix W u₀ (k + 1)) -
        fastMixMomentum W • fastMix W u₀ k := by
  rfl

private theorem fastMixPair_add {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ)
    (u v : PiLp 2 (fun _ : Fin m ↦ E)) (k : ℕ) :
    fastMixPair W (u + v) k =
      ((fastMixPair W u k).1 + (fastMixPair W v k).1,
        (fastMixPair W u k).2 + (fastMixPair W v k).2) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [fastMixPair, ih, gossipAction_add, smul_add]
    ext
    · rfl
    · simp only [PiLp.add_apply, PiLp.sub_apply]
      rw [add_sub_add_comm]

theorem fastMix_add {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ)
    (u v : PiLp 2 (fun _ : Fin m ↦ E)) (K : ℕ) :
    fastMix W (u + v) K = fastMix W u K + fastMix W v K := by
  rw [fastMix_def, fastMixPair_add]
  rfl

private theorem fastMixPair_smul {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ)
    (c : ℝ) (u : PiLp 2 (fun _ : Fin m ↦ E)) (k : ℕ) :
    fastMixPair W (c • u) k = (c • (fastMixPair W u k).1, c • (fastMixPair W u k).2) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [fastMixPair, ih, gossipAction_smul, smul_sub, smul_comm c]

theorem fastMix_smul {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ)
    (c : ℝ) (u : PiLp 2 (fun _ : Fin m ↦ E)) (K : ℕ) :
    fastMix W (c • u) K = c • fastMix W u K := by
  rw [fastMix_def, fastMixPair_smul]
  rfl

theorem fastMix_sub {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ)
    (u v : PiLp 2 (fun _ : Fin m ↦ E)) (K : ℕ) :
    fastMix W (u - v) K = fastMix W u K - fastMix W v K := by
  rw [sub_eq_add_neg, fastMix_add, ← neg_one_smul ℝ v, fastMix_smul, neg_one_smul,
    ← sub_eq_add_neg]

private theorem IsGossipMatrix.fastMixPair_const {m : ℕ} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : IsGossipMatrix W) (z : E) (k : ℕ) :
    fastMixPair W (WithLp.toLp 2 (fun _ : Fin m ↦ z)) k =
      (WithLp.toLp 2 (fun _ : Fin m ↦ z), WithLp.toLp 2 (fun _ : Fin m ↦ z)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [fastMixPair, ih, hW.gossipAction_const]
    ext
    · rfl
    · simp only [PiLp.smul_apply, ← sub_smul]
      norm_num

/-- Consensus vectors are fixed points of `fastMix`. -/
theorem IsGossipMatrix.fastMix_const {m : ℕ} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : IsGossipMatrix W) (z : E) (K : ℕ) :
    fastMix W (WithLp.toLp 2 (fun _ : Fin m ↦ z)) K = WithLp.toLp 2 (fun _ : Fin m ↦ z) := by
  rw [fastMix_def, hW.fastMixPair_const z K]

private theorem IsGossipMatrix.sum_fastMixPair {m : ℕ} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : IsGossipMatrix W) (u₀ : PiLp 2 (fun _ : Fin m ↦ E)) (k : ℕ) :
    ∑ i : Fin m, (fastMixPair W u₀ k).1 i = ∑ i : Fin m, u₀ i ∧
      ∑ i : Fin m, (fastMixPair W u₀ k).2 i = ∑ i : Fin m, u₀ i := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    simp only [fastMixPair, PiLp.sub_apply, PiLp.smul_apply, Finset.sum_sub_distrib,
      ← Finset.smul_sum, hW.sum_gossipAction, ih.1, ih.2, ← sub_smul]
    norm_num

/-- `fastMix` unconditionally preserves the total sum of agent vectors for any symmetric
gossip matrix `W`. -/
theorem IsGossipMatrix.sum_fastMix {m : ℕ} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : IsGossipMatrix W) (u₀ : PiLp 2 (fun _ : Fin m ↦ E)) (K : ℕ) :
    ∑ i : Fin m, fastMix W u₀ K i = ∑ i : Fin m, u₀ i :=
  (hW.sum_fastMixPair u₀ K).2

/-- `fastMix` unconditionally preserves the empirical mean of agent vectors for any symmetric
gossip matrix `W`. -/
theorem IsGossipMatrix.mean_fastMix {m : ℕ} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : IsGossipMatrix W) (u₀ : PiLp 2 (fun _ : Fin m ↦ E)) (K : ℕ) :
    (m : ℝ)⁻¹ • ∑ i : Fin m, fastMix W u₀ K i = (m : ℝ)⁻¹ • ∑ i : Fin m, u₀ i := by
  rw [hW.sum_fastMix]

end FastMixDef

/-! ### 4. Scalar Spectral Polynomial `fastMixPoly` and Sharp Contraction Rate `fastMixRate` -/

section ScalarRate

/-- Scalar spectral transfer polynomial `p_K(η, λ)` governing the action of `fastMix` on an
eigenvector with eigenvalue `λ` at momentum `η`: `p₀ = 1`, `p₁ = (1 + η) λ - η`, and
`p_{k+2} = (1 + η) λ p_{k+1} - η p_k`. -/
def fastMixPoly (η lam : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => (1 + η) * lam - η
  | k + 2 => (1 + η) * lam * fastMixPoly η lam (k + 1) - η * fastMixPoly η lam k

theorem fastMixPoly_def (η lam : ℝ) :
    fastMixPoly η lam 0 = 1 ∧
      fastMixPoly η lam 1 = (1 + η) * lam - η ∧
      ∀ k : ℕ, fastMixPoly η lam (k + 2) =
        (1 + η) * lam * fastMixPoly η lam (k + 1) - η * fastMixPoly η lam k :=
  ⟨rfl, rfl, fun _ ↦ rfl⟩

@[simp, grind =]
theorem fastMixPoly_zero (η lam : ℝ) : fastMixPoly η lam 0 = 1 := by
  rfl

@[simp, grind =]
theorem fastMixPoly_one (η lam : ℝ) : fastMixPoly η lam 1 = (1 + η) * lam - η := by
  rfl

theorem fastMixPoly_add_two (η lam : ℝ) (k : ℕ) :
    fastMixPoly η lam (k + 2) =
      (1 + η) * lam * fastMixPoly η lam (k + 1) - η * fastMixPoly η lam k := by
  rfl

/-- Sharp Chebyshev multi-consensus contraction envelope
`exp(-K √(1 - λ₂)) * (K √(1 - λ₂) + √2)`. -/
noncomputable def fastMixRate (lam2 : ℝ) (K : ℕ) : ℝ :=
  Real.exp (-(K : ℝ) * Real.sqrt (1 - lam2)) * ((K : ℝ) * Real.sqrt (1 - lam2) + Real.sqrt 2)

theorem fastMixRate_def (lam2 : ℝ) (K : ℕ) :
    fastMixRate lam2 K =
      Real.exp (-(K : ℝ) * Real.sqrt (1 - lam2)) *
        ((K : ℝ) * Real.sqrt (1 - lam2) + Real.sqrt 2) := by
  rfl

theorem fastMixRate_nonneg (lam2 : ℝ) (K : ℕ) : 0 ≤ fastMixRate lam2 K := by
  rw [fastMixRate_def]
  positivity

private lemma exp_neg_mul_add_sqrt_two_antitoneOn :
    AntitoneOn (fun u : ℝ ↦ Real.exp (-u) * (u + Real.sqrt 2)) (Set.Ici 0) := by
  let f : ℝ → ℝ := fun u ↦ Real.exp (-u) * (u + Real.sqrt 2)
  let f' : ℝ → ℝ := fun u ↦ Real.exp (-u) * (1 - Real.sqrt 2 - u)
  have hderiv : ∀ u ∈ interior (Set.Ici (0 : ℝ)),
      HasDerivWithinAt f (f' u) (interior (Set.Ici (0 : ℝ))) u := by
    intro u _
    have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (Real.exp (-u) * (-1)) u :=
      (hasDerivAt_neg u).exp
    have h2 : HasDerivAt (fun x : ℝ ↦ x + Real.sqrt 2) 1 u :=
      (hasDerivAt_id u).add_const (Real.sqrt 2)
    have hm := h1.mul h2
    have hEq : Real.exp (-u) * (-1) * (u + Real.sqrt 2) + Real.exp (-u) * 1 = f' u := by
      dsimp only [f']; ring
    rw [hEq] at hm
    exact hm.hasDerivWithinAt
  have hnonpos : ∀ u ∈ interior (Set.Ici (0 : ℝ)), f' u ≤ 0 := by
    intro u hu
    rw [interior_Ici] at hu
    have hu0 : 0 ≤ u := hu.le
    have hsqrt1 : 1 ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt zero_le_one (by norm_num)]
      norm_num
    have hfac : 1 - Real.sqrt 2 - u ≤ 0 := by linarith
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (-u)).le hfac
  have hcont : ContinuousOn f (Set.Ici 0) :=
    ((Real.continuous_exp.comp continuous_neg).mul
      (continuous_id.add continuous_const)).continuousOn
  exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hcont hderiv hnonpos

theorem fastMixRate_mono_steps {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) (lam2 : ℝ) :
    fastMixRate lam2 K₂ ≤ fastMixRate lam2 K₁ := by
  rw [fastMixRate_def, fastMixRate_def]
  have hs : 0 ≤ Real.sqrt (1 - lam2) := Real.sqrt_nonneg _
  have hu₁ : (0 : ℝ) ≤ (K₁ : ℝ) * Real.sqrt (1 - lam2) := mul_nonneg (Nat.cast_nonneg _) hs
  have hu₂ : (0 : ℝ) ≤ (K₂ : ℝ) * Real.sqrt (1 - lam2) := mul_nonneg (Nat.cast_nonneg _) hs
  have hle : (K₁ : ℝ) * Real.sqrt (1 - lam2) ≤ (K₂ : ℝ) * Real.sqrt (1 - lam2) :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hK) hs
  simpa [neg_mul] using exp_neg_mul_add_sqrt_two_antitoneOn hu₁ hu₂ hle

private lemma abs_sin_nat_mul_le (θ : ℝ) (hθ : 0 ≤ θ) (hθpi : θ ≤ Real.pi) (K : ℕ) :
    |Real.sin ((K : ℝ) * θ)| ≤ (K : ℝ) * Real.sin θ := by
  have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ hθpi
  induction K with
  | zero => simp
  | succ k ih =>
    have hadd : ((k + 1 : ℕ) : ℝ) * θ = (k : ℝ) * θ + θ := by push_cast; ring
    rw [hadd, Real.sin_add]
    have hcos : |Real.cos ((k : ℝ) * θ)| ≤ 1 := Real.abs_cos_le_one _
    have hcos2 : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one _
    have h1 : |Real.sin ((k : ℝ) * θ) * Real.cos θ| ≤ |Real.sin ((k : ℝ) * θ)| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) hcos2
    have h2 : |Real.cos ((k : ℝ) * θ) * Real.sin θ| ≤ Real.sin θ := by
      rw [abs_mul, abs_of_nonneg hsin_nn]
      exact mul_le_of_le_one_left hsin_nn hcos
    have htri := abs_add_le (Real.sin ((k : ℝ) * θ) * Real.cos θ)
      (Real.cos ((k : ℝ) * θ) * Real.sin θ)
    have hcast : ((k + 1 : ℕ) : ℝ) * Real.sin θ = (k : ℝ) * Real.sin θ + Real.sin θ := by
      push_cast; ring
    linarith

private lemma fastMixPoly_eq_one_sub {r : ℝ} (K : ℕ) :
    fastMixPoly (r ^ 2) (2 * r / (1 + r ^ 2)) K = r ^ K * (1 + (K : ℝ) * (1 - r)) := by
  have hden : 1 + r ^ 2 ≠ 0 := by positivity
  have hcoef : (1 + r ^ 2) * (2 * r / (1 + r ^ 2)) = 2 * r := by field_simp
  have hrec : ∀ k : ℕ,
      fastMixPoly (r ^ 2) (2 * r / (1 + r ^ 2)) k = r ^ k * (1 + (k : ℝ) * (1 - r)) ∧
      fastMixPoly (r ^ 2) (2 * r / (1 + r ^ 2)) (k + 1) =
        r ^ (k + 1) * (1 + ((k + 1 : ℕ) : ℝ) * (1 - r)) := by
    intro k
    induction k with
    | zero =>
      refine ⟨by simp, ?_⟩
      rw [fastMixPoly_one, hcoef]
      push_cast
      ring
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [show k + 1 + 1 = k + 2 by rfl, fastMixPoly_add_two, hcoef, ih.2, ih.1]
      push_cast
      ring
  exact (hrec K).1

private lemma fastMixPoly_eq_cos {r θ : ℝ} (K : ℕ) :
    fastMixPoly (r ^ 2) (2 * r / (1 + r ^ 2) * Real.cos θ) K * Real.sin θ =
      r ^ K * (Real.sin (((K : ℝ) + 1) * θ) - r * Real.sin ((K : ℝ) * θ)) := by
  have hden : 1 + r ^ 2 ≠ 0 := by positivity
  have hcoef : (1 + r ^ 2) * (2 * r / (1 + r ^ 2) * Real.cos θ) = 2 * r * Real.cos θ := by
    field_simp
  have hstep : ∀ k : ℕ,
      fastMixPoly (r ^ 2) (2 * r / (1 + r ^ 2) * Real.cos θ) k * Real.sin θ =
        r ^ k * (Real.sin (((k : ℝ) + 1) * θ) - r * Real.sin ((k : ℝ) * θ)) ∧
      fastMixPoly (r ^ 2) (2 * r / (1 + r ^ 2) * Real.cos θ) (k + 1) * Real.sin θ =
        r ^ (k + 1) * (Real.sin ((((k + 1 : ℕ) : ℝ) + 1) * θ) -
          r * Real.sin (((k + 1 : ℕ) : ℝ) * θ)) := by
    intro k
    induction k with
    | zero =>
      refine ⟨by simp, ?_⟩
      rw [fastMixPoly_one, hcoef]
      have h2θ : Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ := Real.sin_two_mul θ
      have harg : (↑(0 + 1 : ℕ) + 1) * θ = 2 * θ := by norm_num
      have harg0 : (↑(0 + 1 : ℕ) : ℝ) * θ = θ := by norm_num
      rw [harg, harg0, h2θ]
      ring
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [show k + 1 + 1 = k + 2 by rfl, fastMixPoly_add_two]
      have hmul :
          ((1 + r ^ 2) * (2 * r / (1 + r ^ 2) * Real.cos θ) *
              fastMixPoly (r ^ 2) (2 * r / (1 + r ^ 2) * Real.cos θ) (k + 1) -
            r ^ 2 * fastMixPoly (r ^ 2) (2 * r / (1 + r ^ 2) * Real.cos θ) k) * Real.sin θ =
          2 * r * Real.cos θ *
            (fastMixPoly (r ^ 2) (2 * r / (1 + r ^ 2) * Real.cos θ) (k + 1) * Real.sin θ) -
          r ^ 2 * (fastMixPoly (r ^ 2) (2 * r / (1 + r ^ 2) * Real.cos θ) k * Real.sin θ) := by
        rw [hcoef]; ring
      rw [hmul, ih.2, ih.1]
      have ha1 : (((k + 1 : ℕ) : ℝ) + 1) * θ + θ = (((k + 1 + 1 : ℕ) : ℝ) + 1) * θ := by
        push_cast; ring
      have ha2 : (((k + 1 : ℕ) : ℝ) + 1) * θ - θ = (k + 1 : ℝ) * θ := by
        push_cast; ring
      have hb1 : ((k + 1 : ℕ) : ℝ) * θ + θ = (((k + 1 + 1 : ℕ) : ℝ)) * θ := by
        push_cast; ring
      have hb2 : ((k + 1 : ℕ) : ℝ) * θ - θ = (k : ℝ) * θ := by
        push_cast; ring
      have htri1 :
          2 * Real.cos θ * Real.sin ((((k + 1 : ℕ) : ℝ) + 1) * θ) =
            Real.sin ((((k + 1 + 1 : ℕ) : ℝ) + 1) * θ) + Real.sin ((k + 1 : ℝ) * θ) := by
        rw [← ha1, ← ha2, Real.sin_add, Real.sin_sub]
        ring
      have htri2 :
          2 * Real.cos θ * Real.sin (((k + 1 : ℕ) : ℝ) * θ) =
            Real.sin (((k + 1 + 1 : ℕ) : ℝ) * θ) + Real.sin ((k : ℝ) * θ) := by
        rw [← hb1, ← hb2, Real.sin_add, Real.sin_sub]
        ring
      have hk1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      calc 2 * r * Real.cos θ *
            (r ^ (k + 1) * (Real.sin ((((k + 1 : ℕ) : ℝ) + 1) * θ) -
              r * Real.sin (((k + 1 : ℕ) : ℝ) * θ))) -
          r ^ 2 * (r ^ k * (Real.sin (((k : ℝ) + 1) * θ) - r * Real.sin ((k : ℝ) * θ)))
          = r ^ (k + 2) * (2 * Real.cos θ * Real.sin ((((k + 1 : ℕ) : ℝ) + 1) * θ) -
              Real.sin ((k + 1 : ℝ) * θ) -
              r * (2 * Real.cos θ * Real.sin (((k + 1 : ℕ) : ℝ) * θ) -
                Real.sin ((k : ℝ) * θ))) := by
              rw [hk1]; ring
        _ = r ^ (k + 2) * (Real.sin ((((k + 1 + 1 : ℕ) : ℝ) + 1) * θ) -
              r * Real.sin (((k + 1 + 1 : ℕ) : ℝ) * θ)) := by
              rw [htri1, htri2]; ring
  exact (hstep K).1

private lemma abs_fastMixPoly_le_of_pos {lam2 lam : ℝ} (h0 : 0 < lam2) (h1 : lam2 < 1)
    (hlam0 : 0 ≤ lam) (hlam : lam ≤ lam2) (K : ℕ) :
    |fastMixPoly ((1 - Real.sqrt (1 - lam2 ^ 2)) / (1 + Real.sqrt (1 - lam2 ^ 2))) lam K| ≤
      fastMixRate lam2 K := by
  let s : ℝ := Real.sqrt (1 - lam2 ^ 2)
  have hs2 : 0 < 1 - lam2 ^ 2 := by nlinarith
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hs2
  have hs_lt : s < 1 := by
    rw [show s = Real.sqrt (1 - lam2 ^ 2) from rfl, Real.sqrt_lt' one_pos]
    nlinarith
  have hs_sq : s ^ 2 = 1 - lam2 ^ 2 := Real.sq_sqrt hs2.le
  let r : ℝ := (1 - s) / lam2
  have hr_pos : 0 < r := div_pos (sub_pos.mpr hs_lt) h0
  have hr_lt : r < 1 := by
    rw [div_lt_one h0]
    have hlam_sq : lam2 ^ 2 = (1 - s) * (1 + s) := by linarith [hs_sq]
    have h2 : (1 - s) * (1 - s) < (1 - s) * (1 + s) :=
      mul_lt_mul_of_pos_left (by linarith) (sub_pos.mpr hs_lt)
    nlinarith
  have hr_sq : r ^ 2 = (1 - s) / (1 + s) := by
    dsimp only [r]
    rw [div_pow]
    have hden : lam2 ^ 2 = (1 - s) * (1 + s) := by linarith [hs_sq]
    have hne1 : 1 - s ≠ 0 := (sub_pos.mpr hs_lt).ne'
    have hne2 : 1 + s ≠ 0 := by linarith
    rw [hden]
    field_simp
  have hlam2_eq : lam2 = 2 * r / (1 + r ^ 2) := by
    rw [hr_sq]
    have h1s : 1 + s ≠ 0 := by linarith
    have hsum : 1 + (1 - s) / (1 + s) = 2 / (1 + s) := by field_simp; ring
    rw [hsum]
    dsimp only [r]
    have hlam_sq : lam2 ^ 2 = (1 - s) * (1 + s) := by linarith [hs_sq]
    have h2 : 2 * ((1 - s) / lam2) / (2 / (1 + s)) = (1 - s) * (1 + s) / lam2 := by
      field_simp [h0.ne', h1s]
    rw [h2, ← hlam_sq]
    field_simp [h0.ne']
  have hη_eq : (1 - s) / (1 + s) = r ^ 2 := hr_sq.symm
  have hpoly_bound :
      |fastMixPoly (r ^ 2) lam K| ≤ r ^ K * ((K : ℝ) * (1 - r) + Real.sqrt 2) := by
    rcases eq_or_lt_of_le hlam with rfl | hlam_lt
    · rw [hlam2_eq, fastMixPoly_eq_one_sub K]
      have hterm_nn : 0 ≤ 1 + (K : ℝ) * (1 - r) :=
        add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg K) (by linarith))
      rw [abs_mul, abs_of_pos (pow_pos hr_pos K), abs_of_nonneg hterm_nn]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hr_pos.le K)
      have h1sqrt : (1 : ℝ) ≤ Real.sqrt 2 := by
        rw [Real.le_sqrt zero_le_one (by norm_num)]
        norm_num
      linarith
    · let t : ℝ := lam / lam2
      have ht0 : 0 ≤ t := div_nonneg hlam0 h0.le
      have ht1 : t < 1 := (div_lt_one h0).mpr hlam_lt
      let θ : ℝ := Real.arccos t
      have hθ0 : 0 < θ := Real.arccos_pos.mpr ht1
      have hθ_le : θ ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr ht0
      have hθpi : θ < Real.pi := hθ_le.trans_lt (by linarith [Real.pi_pos])
      have hcosθ : Real.cos θ = t := Real.cos_arccos (by linarith) ht1.le
      have hlam_eq : lam = 2 * r / (1 + r ^ 2) * Real.cos θ := by
        rw [← hlam2_eq, hcosθ]
        dsimp only [t]
        field_simp [h0.ne']
      have hsinθ_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi
      have hid := fastMixPoly_eq_cos (r := r) (θ := θ) K
      rw [← hlam_eq] at hid
      have hid_diff :
          Real.sin (((K : ℝ) + 1) * θ) - r * Real.sin ((K : ℝ) * θ) =
            (1 - r) * Real.sin ((K : ℝ) * θ) +
              2 * Real.sin (θ / 2) * Real.cos (((K : ℝ) + 1 / 2) * θ) := by
        have hsinc := Real.sin_sub_sin (((K : ℝ) + 1) * θ) ((K : ℝ) * θ)
        have ha : (((K : ℝ) + 1) * θ - (K : ℝ) * θ) / 2 = θ / 2 := by ring
        have hb : (((K : ℝ) + 1) * θ + (K : ℝ) * θ) / 2 = ((K : ℝ) + 1 / 2) * θ := by ring
        rw [ha, hb] at hsinc
        linarith
      have hsin_K : |Real.sin ((K : ℝ) * θ)| ≤ (K : ℝ) * Real.sin θ :=
        abs_sin_nat_mul_le θ hθ0.le hθpi.le K
      have hsin_half : 2 * Real.sin (θ / 2) ≤ Real.sqrt 2 * Real.sin θ := by
        have h2mul : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
          simpa [two_mul] using Real.sin_two_mul (θ / 2)
        have hcos_half_ge : 1 / Real.sqrt 2 ≤ Real.cos (θ / 2) := by
          have hmem1 : θ / 2 ∈ Set.Icc 0 Real.pi :=
            ⟨by linarith, by linarith [Real.pi_pos]⟩
          have hmem2 : Real.pi / 4 ∈ Set.Icc 0 Real.pi :=
            ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          have hle_cos : Real.cos (Real.pi / 4) ≤ Real.cos (θ / 2) :=
            Real.antitoneOn_cos hmem1 hmem2 (by linarith)
          rw [Real.cos_pi_div_four] at hle_cos
          have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
          have hdiv_eq : Real.sqrt 2 / 2 = 1 / Real.sqrt 2 := by
            field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
            linarith
          linarith
        have hsin_half_nn : 0 ≤ Real.sin (θ / 2) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
        have hmul_le : 2 * Real.sin (θ / 2) * (1 / Real.sqrt 2) ≤
            2 * Real.sin (θ / 2) * Real.cos (θ / 2) :=
          mul_le_mul_of_nonneg_left hcos_half_ge (mul_nonneg zero_le_two hsin_half_nn)
        rw [← h2mul] at hmul_le
        have hmul_sqrt := mul_le_mul_of_nonneg_right hmul_le (Real.sqrt_nonneg 2)
        have hsqrt_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        have hlhs : 2 * Real.sin (θ / 2) * (1 / Real.sqrt 2) * Real.sqrt 2 =
            2 * Real.sin (θ / 2) := by field_simp
        rw [hlhs, mul_comm (Real.sin θ) (Real.sqrt 2)] at hmul_sqrt
        exact hmul_sqrt
      have hsin_half_nn : 0 ≤ 2 * Real.sin (θ / 2) :=
        mul_nonneg zero_le_two
          (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos]))
      have hterm2 : |2 * Real.sin (θ / 2) * Real.cos (((K : ℝ) + 1 / 2) * θ)| ≤
          Real.sqrt 2 * Real.sin θ := by
        rw [abs_mul, abs_of_nonneg hsin_half_nn]
        exact (mul_le_of_le_one_right hsin_half_nn (Real.abs_cos_le_one _)).trans hsin_half
      have h1mr : 0 ≤ 1 - r := by linarith
      have hterm1 : |(1 - r) * Real.sin ((K : ℝ) * θ)| ≤ (1 - r) * ((K : ℝ) * Real.sin θ) := by
        rw [abs_mul, abs_of_nonneg h1mr]
        exact mul_le_mul_of_nonneg_left hsin_K h1mr
      have hdiff_abs :
          |Real.sin (((K : ℝ) + 1) * θ) - r * Real.sin ((K : ℝ) * θ)| ≤
            ((K : ℝ) * (1 - r) + Real.sqrt 2) * Real.sin θ := by
        rw [hid_diff]
        have htri := abs_add_le ((1 - r) * Real.sin ((K : ℝ) * θ))
          (2 * Real.sin (θ / 2) * Real.cos (((K : ℝ) + 1 / 2) * θ))
        linarith
      have hprod_abs :
          |fastMixPoly (r ^ 2) lam K| * Real.sin θ ≤
            r ^ K * ((K : ℝ) * (1 - r) + Real.sqrt 2) * Real.sin θ := by
        rw [← abs_of_pos hsinθ_pos, ← abs_mul, hid, abs_mul, abs_of_pos (pow_pos hr_pos K),
          mul_assoc, abs_of_pos hsinθ_pos]
        exact mul_le_mul_of_nonneg_left hdiff_abs (pow_nonneg hr_pos.le K)
      exact le_of_mul_le_mul_right hprod_abs hsinθ_pos
  have h1mr_ge : Real.sqrt (1 - lam2) ≤ 1 - r := by
    let x : ℝ := Real.sqrt (1 - lam2)
    have hx_pos : 0 < x := Real.sqrt_pos.mpr (sub_pos.mpr h1)
    have hx_lt : x < 1 := by
      rw [show x = Real.sqrt (1 - lam2) from rfl, Real.sqrt_lt' one_pos]
      linarith
    have hx_sq : x ^ 2 = 1 - lam2 := Real.sq_sqrt (sub_pos.mpr h1).le
    have hlam2_x : lam2 = 1 - x ^ 2 := by linarith
    have hy_pos : 0 < 2 - x ^ 2 := by nlinarith
    let y : ℝ := Real.sqrt (2 - x ^ 2)
    have hy_sq : y ^ 2 = 2 - x ^ 2 := Real.sq_sqrt hy_pos.le
    have hs_eq : s = x * y := by
      have hmul_eq : (1 - lam2 ^ 2) = (1 - lam2) * (1 + lam2) := by ring
      have h1pl : 1 + lam2 = 2 - x ^ 2 := by linarith
      dsimp only [s, x, y]
      rw [hmul_eq, h1pl, Real.sqrt_mul (sub_pos.mpr h1).le]
    have h1mr_eq : 1 - r = (lam2 - (1 - s)) / lam2 := by
      dsimp only [r]
      field_simp [h0.ne']
    have hy_ge : 1 + x - x ^ 2 ≤ y := by
      have hx1 : 0 ≤ 1 + x - x ^ 2 := by nlinarith
      rw [show y = Real.sqrt (2 - x ^ 2) from rfl, Real.le_sqrt hx1 hy_pos.le]
      have hid_alg : 2 - x ^ 2 - (1 + x - x ^ 2) ^ 2 = (1 - x) ^ 3 * (1 + x) := by ring
      have hpos_rhs : 0 ≤ (1 - x) ^ 3 * (1 + x) :=
        mul_nonneg (pow_nonneg (by linarith) 3) (by linarith)
      linarith
    have hs_ge : 1 - lam2 + x * lam2 ≤ s := by
      rw [hs_eq, hlam2_x]
      have hmul := mul_le_mul_of_nonneg_left hy_ge hx_pos.le
      linarith
    have hnum_ge : x * lam2 ≤ lam2 - (1 - s) := by linarith
    rw [h1mr_eq, le_div_iff₀ h0]
    exact hnum_ge
  have hrK_le : r ^ K ≤ Real.exp (-(K : ℝ) * (1 - r)) := by
    have hr_le_exp : r ≤ Real.exp (-(1 - r)) := by
      have h1 := Real.add_one_le_exp (-(1 - r))
      linarith
    have hpow_le : r ^ K ≤ (Real.exp (-(1 - r))) ^ K :=
      pow_le_pow_left₀ hr_pos.le hr_le_exp K
    rwa [← Real.exp_natCast_mul, show (K : ℝ) * -(1 - r) = -(K : ℝ) * (1 - r) by ring] at hpow_le
  have hexp_inv : r ^ K ≤ Real.exp (-(K : ℝ) * (1 - r)) := hrK_le
  have h1mr_nn : 0 ≤ 1 - r := by linarith
  have h1mr_le : (K : ℝ) * Real.sqrt (1 - lam2) ≤ (K : ℝ) * (1 - r) :=
    mul_le_mul_of_nonneg_left h1mr_ge (Nat.cast_nonneg K)
  have hu₁ : (0 : ℝ) ≤ (K : ℝ) * Real.sqrt (1 - lam2) :=
    mul_nonneg (Nat.cast_nonneg K) (Real.sqrt_nonneg _)
  have hu₂ : (0 : ℝ) ≤ (K : ℝ) * (1 - r) := mul_nonneg (Nat.cast_nonneg K) h1mr_nn
  have hanti :
      Real.exp (-(K : ℝ) * (1 - r)) * ((K : ℝ) * (1 - r) + Real.sqrt 2) ≤
        fastMixRate lam2 K := by
    rw [fastMixRate_def]
    simpa [neg_mul] using exp_neg_mul_add_sqrt_two_antitoneOn hu₁ hu₂ h1mr_le
  have hstep1 :
      r ^ K * ((K : ℝ) * (1 - r) + Real.sqrt 2) ≤
        Real.exp (-(K : ℝ) * (1 - r)) * ((K : ℝ) * (1 - r) + Real.sqrt 2) :=
    mul_le_mul_of_nonneg_right hexp_inv (by positivity)
  rw [hη_eq]
  exact hpoly_bound.trans (hstep1.trans hanti)

/-- Exact bound on the Chebyshev spectral transfer polynomial `fastMixPoly`:
for `0 ≤ lam ≤ lam2 < 1` and `η = (1 - √(1 - lam2²)) / (1 + √(1 - lam2²))`,
`|fastMixPoly η lam K| ≤ fastMixRate lam2 K`. -/
theorem abs_fastMixPoly_le_fastMixRate {lam2 lam : ℝ} (h0 : 0 ≤ lam2) (h1 : lam2 < 1)
    (hlam0 : 0 ≤ lam) (hlam : lam ≤ lam2) (K : ℕ) :
    |fastMixPoly ((1 - Real.sqrt (1 - lam2 ^ 2)) / (1 + Real.sqrt (1 - lam2 ^ 2))) lam K| ≤
      fastMixRate lam2 K := by
  rcases eq_or_lt_of_le h0 with rfl | hpos
  · have hlam_eq : lam = 0 := le_antisymm hlam hlam0
    subst hlam_eq
    have hη0 : (1 - Real.sqrt (1 - (0 : ℝ) ^ 2)) / (1 + Real.sqrt (1 - (0 : ℝ) ^ 2)) = 0 := by
      norm_num
    rw [hη0]
    cases K with
    | zero =>
      simp only [fastMixPoly_zero, abs_one, fastMixRate_def, Nat.cast_zero, neg_zero, zero_mul,
        Real.exp_zero, one_mul, zero_add]
      rw [Real.le_sqrt zero_le_one (by norm_num)]
      norm_num
    | succ k =>
      have hk_zero : fastMixPoly 0 0 (k + 1) = 0 := by
        cases k with
        | zero => simp
        | succ k' => simp [fastMixPoly_add_two]
      rw [hk_zero, abs_zero]
      exact fastMixRate_nonneg 0 (k + 1)
  · exact abs_fastMixPoly_le_of_pos hpos h1 hlam0 hlam K

theorem fastMixRate_lt_inv_sqrt_296 {lam2 : ℝ} {K : ℕ} (hgap : lam2 < 1)
    (hK : 6 / Real.sqrt (1 - lam2) ≤ (K : ℝ)) :
    fastMixRate lam2 K < 1 / Real.sqrt 296 := by
  have hs_pos : 0 < Real.sqrt (1 - lam2) := Real.sqrt_pos.mpr (sub_pos.mpr hgap)
  have hK6 : 6 ≤ (K : ℝ) * Real.sqrt (1 - lam2) := (div_le_iff₀ hs_pos).mp hK
  have hu1 : (0 : ℝ) ≤ 6 := by norm_num
  have hu2 : (0 : ℝ) ≤ (K : ℝ) * Real.sqrt (1 - lam2) := by linarith
  have hrate_le : fastMixRate lam2 K ≤ Real.exp (-6) * (6 + Real.sqrt 2) := by
    rw [fastMixRate_def]
    simpa [neg_mul] using exp_neg_mul_add_sqrt_two_antitoneOn hu1 hu2 hK6
  have hexp1 : (8 / 3 : ℝ) ≤ Real.exp 1 := by
    have hsum := Real.sum_le_exp_of_nonneg zero_le_one 4
    have hval : (∑ i ∈ Finset.range 4, (1 : ℝ) ^ i / (Nat.factorial i : ℝ)) = 8 / 3 := by
      simp [Finset.sum_range_succ, Nat.factorial]
      norm_num
    linarith
  have hexp6 : (8 / 3 : ℝ) ^ 6 ≤ Real.exp 6 := by
    have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 8 / 3) hexp1 6
    rwa [← Real.exp_natCast_mul, Nat.cast_ofNat, mul_one] at hpow
  have hexp_neg6 : Real.exp (-6) ≤ (3 / 8 : ℝ) ^ 6 := by
    rw [Real.exp_neg]
    have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < (8 / 3) ^ 6) hexp6
    rw [← inv_pow] at hinv
    norm_num at hinv
    norm_num
    exact hinv
  have hsqrt2_lt : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hbound_lt : Real.exp (-6) * (6 + Real.sqrt 2) < (3 / 8 : ℝ) ^ 6 * 8 := by
    have h1 : Real.exp (-6) * (6 + Real.sqrt 2) < Real.exp (-6) * 8 :=
      mul_lt_mul_of_pos_left (by linarith) (Real.exp_pos (-6))
    have h2 : Real.exp (-6) * 8 ≤ (3 / 8 : ℝ) ^ 6 * 8 :=
      mul_le_mul_of_nonneg_right hexp_neg6 (by norm_num)
    exact lt_of_lt_of_le h1 h2
  have hnum : (3 / 8 : ℝ) ^ 6 * 8 < 1 / Real.sqrt 296 := by
    have h296 : Real.sqrt 296 < 18 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have hinv296 : 1 / 18 < 1 / Real.sqrt 296 :=
      one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr (by norm_num)) h296
    have hpow_num : (3 / 8 : ℝ) ^ 6 * 8 < 1 / 18 := by norm_num
    exact hpow_num.trans hinv296
  exact hrate_le.trans_lt (hbound_lt.trans hnum)

theorem fastMixRate_sq_mul_le_of_log_le {lam2 R : ℝ} {K : ℕ} (hgap : lam2 < 1)
    (hR : 1 ≤ R) (hK : Real.log R / Real.sqrt (1 - lam2) ≤ (K : ℝ)) :
    fastMixRate lam2 K ^ 2 * R ≤ 4 * Real.exp (Real.sqrt 2 - 2) := by
  have hs_pos : 0 < Real.sqrt (1 - lam2) := Real.sqrt_pos.mpr (sub_pos.mpr hgap)
  have hlog_nn : 0 ≤ Real.log R := Real.log_nonneg hR
  have hKu : Real.log R ≤ (K : ℝ) * Real.sqrt (1 - lam2) := (div_le_iff₀ hs_pos).mp hK
  have hrate_le : fastMixRate lam2 K ≤ Real.exp (-Real.log R) * (Real.log R + Real.sqrt 2) := by
    rw [fastMixRate_def]
    simpa [neg_mul] using exp_neg_mul_add_sqrt_two_antitoneOn hlog_nn (hlog_nn.trans hKu) hKu
  have hR_pos : 0 < R := zero_lt_one.trans_le hR
  have hexp_neg_log : Real.exp (-Real.log R) = R⁻¹ := by
    rw [Real.exp_neg, Real.exp_log hR_pos]
  rw [hexp_neg_log] at hrate_le
  have hrate_sq : fastMixRate lam2 K ^ 2 ≤ (R⁻¹ * (Real.log R + Real.sqrt 2)) ^ 2 :=
    pow_le_pow_left₀ (fastMixRate_nonneg lam2 K) hrate_le 2
  have hmul_sq : fastMixRate lam2 K ^ 2 * R ≤ (Real.log R + Real.sqrt 2) ^ 2 * R⁻¹ := by
    calc fastMixRate lam2 K ^ 2 * R
        ≤ (R⁻¹ * (Real.log R + Real.sqrt 2)) ^ 2 * R :=
          mul_le_mul_of_nonneg_right hrate_sq hR_pos.le
      _ = (Real.log R + Real.sqrt 2) ^ 2 * R⁻¹ := by
          field_simp [hR_pos.ne']
  have hadd1 : (Real.log R + Real.sqrt 2) / 2 ≤ Real.exp ((Real.log R + Real.sqrt 2 - 2) / 2) := by
    have h := Real.add_one_le_exp ((Real.log R + Real.sqrt 2 - 2) / 2)
    linarith
  have hsq_exp :
      ((Real.log R + Real.sqrt 2) / 2) ^ 2 ≤ (Real.exp ((Real.log R + Real.sqrt 2 - 2) / 2)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hadd1 2
  have hlin_exp : (Real.log R + Real.sqrt 2) ^ 2 ≤ 4 * Real.exp (Real.log R + Real.sqrt 2 - 2) := by
    rw [← Real.exp_natCast_mul] at hsq_exp
    have heq2 : (2 : ℕ) * ((Real.log R + Real.sqrt 2 - 2) / 2) = Real.log R + Real.sqrt 2 - 2 := by
      norm_num; ring
    rw [heq2, div_pow] at hsq_exp
    linarith
  have hexp_split :
      Real.exp (Real.log R + Real.sqrt 2 - 2) * R⁻¹ = Real.exp (Real.sqrt 2 - 2) := by
    rw [show Real.log R + Real.sqrt 2 - 2 = Real.log R + (Real.sqrt 2 - 2) by ring, Real.exp_add,
      Real.exp_log hR_pos]
    field_simp [hR_pos.ne']
  calc fastMixRate lam2 K ^ 2 * R
      ≤ (Real.log R + Real.sqrt 2) ^ 2 * R⁻¹ := hmul_sq
    _ ≤ 4 * Real.exp (Real.log R + Real.sqrt 2 - 2) * R⁻¹ :=
        mul_le_mul_of_nonneg_right hlin_exp (inv_nonneg.mpr hR_pos.le)
    _ = 4 * Real.exp (Real.sqrt 2 - 2) := by
        rw [mul_assoc, hexp_split]

theorem four_mul_exp_sqrt_two_sub_two_lt_three : 4 * Real.exp (Real.sqrt 2 - 2) < 3 := by
  have hsqrt2 : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have h1 : 3 - Real.sqrt 2 ≤ Real.exp (2 - Real.sqrt 2) := by
    have h := Real.add_one_le_exp (2 - Real.sqrt 2)
    linarith
  have h32_pos : (0 : ℝ) < 3 / 2 := by norm_num
  have hexp_gt : 3 / 2 < Real.exp (2 - Real.sqrt 2) := by linarith
  have hexp_inv : Real.exp (Real.sqrt 2 - 2) < 2 / 3 := by
    rw [show Real.sqrt 2 - 2 = -(2 - Real.sqrt 2) by ring, Real.exp_neg]
    have h := inv_strictAnti₀ h32_pos hexp_gt
    norm_num at h
    exact h
  linarith

end ScalarRate

/-! ### 5. Main Hilbert-Space Consensus Contraction Theorem -/

section Contraction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma fastMixPair_eigenvectorBasis_inner {m : ℕ} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : IsGossipMatrix W) (v : PiLp 2 (fun _ : Fin m ↦ E)) (a : Fin m) (k : ℕ) :
    (∑ i : Fin m, hW.isHermitian.eigenvectorBasis a i • (fastMixPair W v k).1 i =
        (if k = 0 then (1 : ℝ) else
          fastMixPoly (fastMixMomentum W) (hW.isHermitian.eigenvalues a) (k - 1)) •
          ∑ j : Fin m, hW.isHermitian.eigenvectorBasis a j • v j) ∧
      (∑ i : Fin m, hW.isHermitian.eigenvectorBasis a i • (fastMixPair W v k).2 i =
        fastMixPoly (fastMixMomentum W) (hW.isHermitian.eigenvalues a) k •
          ∑ j : Fin m, hW.isHermitian.eigenvectorBasis a j • v j) := by
  classical
  set b := hW.isHermitian.eigenvectorBasis
  set lam := hW.isHermitian.eigenvalues a
  set η := fastMixMomentum W
  set c : E := ∑ j : Fin m, b a j • v j
  have haction : ∀ w : PiLp 2 (fun _ : Fin m ↦ E),
      ∑ i : Fin m, b a i • gossipAction W w i =
        lam • ∑ j : Fin m, b a j • w j := fun w ↦ by
    simp only [gossipAction_apply, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hmul : ∑ i : Fin m, W i j * b a i = lam * b a j := by
      have h1 := congrFun (hW.isHermitian.mulVec_eigenvectorBasis a) j
      simp only [Matrix.mulVec, dotProduct] at h1
      simpa [hW.isSymm.apply, lam] using h1
    calc ∑ i : Fin m, b a i • W i j • w j
        = ∑ i : Fin m, (W i j * b a i) • w j :=
          Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, mul_comm (b a i)]
      _ = (∑ i : Fin m, W i j * b a i) • w j := by rw [Finset.sum_smul]
      _ = (lam * b a j) • w j := by rw [hmul]
      _ = lam • b a j • w j := by rw [smul_smul]
  induction k with
  | zero =>
    simp [c, fastMixPair]
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    simp only [fastMixPair, PiLp.sub_apply, PiLp.smul_apply, smul_sub, Finset.sum_sub_distrib]
    have h1 :
        ∑ x : Fin m, b a x • (1 + η) • gossipAction W (fastMixPair W v k).2 x =
          (1 + η) • (lam • (fastMixPoly η lam k • c)) := by
      calc ∑ x : Fin m, b a x • (1 + η) • gossipAction W (fastMixPair W v k).2 x
          = ∑ x : Fin m, (1 + η) • b a x • gossipAction W (fastMixPair W v k).2 x :=
            Finset.sum_congr rfl fun x _ ↦ by rw [smul_comm]
        _ = (1 + η) • ∑ x : Fin m, b a x • gossipAction W (fastMixPair W v k).2 x := by
            rw [Finset.smul_sum]
        _ = (1 + η) • (lam • (fastMixPoly η lam k • c)) := by rw [haction, ih.2]
    have h2 :
        ∑ x : Fin m, b a x • η • (fastMixPair W v k).1 x =
          η • ((if k = 0 then (1 : ℝ) else fastMixPoly η lam (k - 1)) • c) := by
      calc ∑ x : Fin m, b a x • η • (fastMixPair W v k).1 x
          = ∑ x : Fin m, η • b a x • (fastMixPair W v k).1 x :=
            Finset.sum_congr rfl fun x _ ↦ by rw [smul_comm]
        _ = η • ∑ x : Fin m, b a x • (fastMixPair W v k).1 x := by rw [Finset.smul_sum]
        _ = η • ((if k = 0 then (1 : ℝ) else fastMixPoly η lam (k - 1)) • c) := by rw [ih.1]
    change ∑ x : Fin m, b a x • (1 + η) • gossipAction W (fastMixPair W v k).2 x -
        ∑ x : Fin m, b a x • η • (fastMixPair W v k).1 x =
      fastMixPoly η lam (k + 1) • c
    rw [h1, h2]
    cases k with
    | zero =>
      simp only [↓reduceIte, fastMixPoly_zero, one_smul, smul_smul]
      rw [← sub_smul]
      rfl
    | succ k' =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, fastMixPoly_add_two, smul_smul]
      rw [← sub_smul]
      congr 1
      ring

private lemma sum_eigenvectorBasis_smul_norm_sq {m : ℕ} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : IsGossipMatrix W) (w : PiLp 2 (fun _ : Fin m ↦ E)) :
    ∑ a : Fin m, ‖∑ j : Fin m, hW.isHermitian.eigenvectorBasis a j • w j‖ ^ 2 = ‖w‖ ^ 2 := by
  classical
  set b := hW.isHermitian.eigenvectorBasis
  have horth : ∀ i j : Fin m, ∑ a : Fin m, b a i * b a j = if i = j then 1 else 0 := by
    intro i j
    let U : Matrix (Fin m) (Fin m) ℝ :=
      (hW.isHermitian.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)
    have hU : U * Uᵀ = 1 := by
      simpa [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.mem_unitaryGroup_iff.mp hW.isHermitian.eigenvectorUnitary.property)
    have hij := congrFun (congrFun hU i) j
    simpa [U, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, b] using hij
  have hcoeff : ∀ a : Fin m,
      ‖∑ j : Fin m, b a j • w j‖ ^ 2 =
        ∑ i : Fin m, ∑ j : Fin m, (b a i * b a j) * ⟪w i, w j⟫_ℝ := fun a ↦ by
    rw [real_inner_self_eq_norm_sq _ |>.symm, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    ring
  calc ∑ a : Fin m, ‖∑ j : Fin m, b a j • w j‖ ^ 2
      = ∑ a : Fin m, ∑ i : Fin m, ∑ j : Fin m, (b a i * b a j) * ⟪w i, w j⟫_ℝ :=
        Finset.sum_congr rfl fun a _ ↦ hcoeff a
    _ = ∑ i : Fin m, ∑ a : Fin m, ∑ j : Fin m, (b a i * b a j) * ⟪w i, w j⟫_ℝ :=
        Finset.sum_comm
    _ = ∑ i : Fin m, ∑ j : Fin m, ∑ a : Fin m, (b a i * b a j) * ⟪w i, w j⟫_ℝ :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ = ∑ i : Fin m, ∑ j : Fin m, (∑ a : Fin m, b a i * b a j) * ⟪w i, w j⟫_ℝ := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_mul]
    _ = ∑ i : Fin m, ∑ j : Fin m, (if i = j then (1 : ℝ) else 0) * ⟪w i, w j⟫_ℝ := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [horth i j]
    _ = ∑ i : Fin m, ‖w i‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp
    _ = ‖w‖ ^ 2 := (PiLp.norm_sq_eq_of_L2 _ w).symm

/-- **Hilbert-space `FastMix` consensus contraction theorem**: for any `m ≥ 1`, any positive
semidefinite symmetric gossip matrix `W` with `secondEigenvalue W < 1`, and any Hilbert-valued
initial state `u₀ ∈ PiLp 2 (fun _ : Fin m ↦ E)`, `K` rounds of `fastMix` satisfy
`‖fastMix W u₀ K - meanVec‖ ≤ fastMixRate (secondEigenvalue W) K * ‖u₀ - meanVec‖`. -/
theorem IsGossipMatrix.norm_fastMix_sub_consensus_le {m : ℕ} [NeZero m]
    {W : Matrix (Fin m) (Fin m) ℝ} (hW : IsGossipMatrix W) (hpsd : W.PosSemidef)
    (hgap : secondEigenvalue W < 1) (u₀ : PiLp 2 (fun _ : Fin m ↦ E)) (K : ℕ) :
    ‖fastMix W u₀ K - WithLp.toLp 2 (fun _ : Fin m ↦ (m : ℝ)⁻¹ • ∑ i : Fin m, u₀ i)‖ ≤
      fastMixRate (secondEigenvalue W) K *
        ‖u₀ - WithLp.toLp 2 (fun _ : Fin m ↦ (m : ℝ)⁻¹ • ∑ i : Fin m, u₀ i)‖ := by
  classical
  let mean : E := (m : ℝ)⁻¹ • ∑ i : Fin m, u₀ i
  let meanVec : PiLp 2 (fun _ : Fin m ↦ E) := WithLp.toLp 2 (fun _ : Fin m ↦ mean)
  let w : PiLp 2 (fun _ : Fin m ↦ E) := u₀ - meanVec
  have hw_mix : fastMix W u₀ K - meanVec = fastMix W w K := by
    rw [fastMix_sub, hW.fastMix_const mean K]
  have hw_sum : ∑ j : Fin m, w j = 0 := by
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
    simp only [w, meanVec, mean, PiLp.sub_apply, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℝ m, smul_smul, mul_inv_cancel₀ hm_ne, one_smul, sub_self]
  set b := hW.isHermitian.eigenvectorBasis
  let e : Fin (Fintype.card (Fin m)) ≃ Fin m :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m)))
  let a0 : Fin m := e ⟨0, by simpa using Nat.pos_of_ne_zero (NeZero.ne m)⟩
  have hge1_of_ne : ∀ a : Fin m, a ≠ a0 →
      1 ≤ (e.symm a).val ∧ 1 < m := fun a ha ↦ by
    let k : Fin (Fintype.card (Fin m)) := e.symm a
    have hk_ne : k ≠ ⟨0, by simpa using Nat.pos_of_ne_zero (NeZero.ne m)⟩ := fun h ↦ by
      apply ha
      have := congrArg e h
      simpa [k, a0] using this
    have hk_ge1 : 1 ≤ k.val := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (fun h ↦ hk_ne (Fin.ext h)))
    have hm1 : 1 < m := by
      have hk_lt : k.val < m := by simpa [Fintype.card_fin] using k.isLt
      omega
    exact ⟨hk_ge1, hm1⟩
  have hba0_const : ∀ i : Fin m, b a0 i = b a0 ⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩ := by
    let v0 : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun _ : Fin m ↦ (1 : ℝ))
    have heig_not_one : ∀ a : Fin m, a ≠ a0 → hW.isHermitian.eigenvalues a < 1 := fun a ha ↦ by
      obtain ⟨hk_ge1, hm1⟩ := hge1_of_ne a ha
      have hcard : 1 < Fintype.card (Fin m) := by simpa using hm1
      have hle : hW.isHermitian.eigenvalues₀ (e.symm a) ≤ hW.isHermitian.eigenvalues₀ ⟨1, hcard⟩ :=
        hW.isHermitian.eigenvalues₀_antitone (Fin.mk_le_mk.mpr hk_ge1)
      have hev : hW.isHermitian.eigenvalues a = hW.isHermitian.eigenvalues₀ (e.symm a) := rfl
      rw [hev]
      exact hle.trans_lt (by rwa [← secondEigenvalue_eq_of_isHermitian hW.isHermitian hm1])
    have hv0_coeff_zero : ∀ a : Fin m, a ≠ a0 → ⟪b a, v0⟫_ℝ = 0 := fun a ha ↦ by
      rw [PiLp.inner_apply]
      have hsum0 := hW.sum_eigenvectorBasis_eq_zero (heig_not_one a ha)
      simpa [v0, b, inner_smul_left] using hsum0
    have hv0_eq : v0 = ⟪b a0, v0⟫_ℝ • b a0 := by
      have hrepr := (b.sum_repr' v0).symm
      rw [Finset.sum_eq_single a0] at hrepr
      · exact hrepr
      · intro a _ ha
        rw [hv0_coeff_zero a ha, zero_smul]
      · intro ha0
        exact absurd (Finset.mem_univ a0) ha0
    have hcoeff_ne : ⟪b a0, v0⟫_ℝ ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at hv0_eq
      have h00 := congrFun (congrArg WithLp.ofLp hv0_eq) ⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩
      simp [v0] at h00
    intro i
    have hi := congrFun (congrArg WithLp.ofLp hv0_eq) i
    have h0 := congrFun (congrArg WithLp.ofLp hv0_eq) ⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩
    simp only [v0, PiLp.smul_apply, smul_eq_mul] at hi h0
    have hmul_eq :
        ⟪b a0, v0⟫_ℝ * b a0 i = ⟪b a0, v0⟫_ℝ * b a0 ⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩ := by
      linarith
    exact mul_left_cancel₀ hcoeff_ne hmul_eq
  have hterm_bound : ∀ a : Fin m,
      ‖∑ i : Fin m, b a i • fastMix W w K i‖ ^ 2 ≤
        fastMixRate (secondEigenvalue W) K ^ 2 * ‖∑ j : Fin m, b a j • w j‖ ^ 2 := by
    intro a
    rw [fastMix_def, (fastMixPair_eigenvectorBasis_inner hW w a K).2]
    by_cases ha0 : a = a0
    · subst ha0
      have hc0 : (∑ j : Fin m, b a0 j • w j) = 0 := by
        have hconst : ∀ j : Fin m, b a0 j = b a0 ⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩ := hba0_const
        calc ∑ j : Fin m, b a0 j • w j
            = ∑ j : Fin m, b a0 ⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩ • w j :=
              Finset.sum_congr rfl fun j _ ↦ by rw [hconst j]
          _ = b a0 ⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩ • ∑ j : Fin m, w j := by
              rw [Finset.smul_sum]
          _ = 0 := by rw [hw_sum, smul_zero]
      rw [hc0, smul_zero, norm_zero, sq, zero_mul, mul_zero]
    · obtain ⟨hk_ge1, hm1⟩ := hge1_of_ne a ha0
      have hcard : 1 < Fintype.card (Fin m) := by simpa using hm1
      have hlam_le : hW.isHermitian.eigenvalues a ≤ secondEigenvalue W := by
        rw [secondEigenvalue_eq_of_isHermitian hW.isHermitian hm1]
        have hev : hW.isHermitian.eigenvalues a = hW.isHermitian.eigenvalues₀ (e.symm a) := rfl
        rw [hev]
        exact hW.isHermitian.eigenvalues₀_antitone (Fin.mk_le_mk.mpr hk_ge1)
      have hlam_nn : 0 ≤ hW.isHermitian.eigenvalues a := hpsd.eigenvalues_nonneg a
      have hlam2_nn : 0 ≤ secondEigenvalue W := hW.secondEigenvalue_nonneg hpsd
      have hpoly := abs_fastMixPoly_le_fastMixRate hlam2_nn hgap hlam_nn hlam_le K
      rw [← fastMixMomentum_def] at hpoly
      rw [norm_smul, Real.norm_eq_abs, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (abs_nonneg _) hpoly 2) (sq_nonneg _)
  have hnorm_sq : ‖fastMix W w K‖ ^ 2 ≤ fastMixRate (secondEigenvalue W) K ^ 2 * ‖w‖ ^ 2 := by
    rw [← sum_eigenvectorBasis_smul_norm_sq hW (fastMix W w K),
      ← sum_eigenvectorBasis_smul_norm_sq hW w, Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ ↦ hterm_bound a
  rw [hw_mix]
  have hprod_sq : ‖fastMix W w K‖ ^ 2 ≤ (fastMixRate (secondEigenvalue W) K * ‖w‖) ^ 2 := by
    rwa [mul_pow]
  have hrhs_nn : 0 ≤ fastMixRate (secondEigenvalue W) K * ‖w‖ :=
    mul_nonneg (fastMixRate_nonneg _ _) (norm_nonneg _)
  nlinarith [norm_nonneg (fastMix W w K)]

end Contraction

/-! ### 6. Two-Node Gossip Network and Sharpness Witnesses -/

section Witnesses

/-- Symmetric two-agent gossip matrix with diagonal `(1 + lam2) / 2` and off-diagonal
`(1 - lam2) / 2`, having eigenvalues `1` and `lam2`. -/
noncomputable def twoNodeGossip (lam2 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then (1 + lam2) / 2 else (1 - lam2) / 2

theorem twoNodeGossip_def (lam2 : ℝ) :
    twoNodeGossip lam2 =
      Matrix.of fun i j ↦ if i = j then (1 + lam2) / 2 else (1 - lam2) / 2 := by
  rfl

@[simp, grind =]
theorem twoNodeGossip_apply (lam2 : ℝ) (i j : Fin 2) :
    twoNodeGossip lam2 i j = if i = j then (1 + lam2) / 2 else (1 - lam2) / 2 := by
  rfl

theorem isGossipMatrix_twoNodeGossip (lam2 : ℝ) : IsGossipMatrix (twoNodeGossip lam2) := by
  refine ⟨Matrix.IsSymm.ext fun i j ↦ ?_, fun i ↦ ?_⟩
  · by_cases hij : i = j <;> simp [hij, eq_comm]
  · fin_cases i <;> simp [Fin.sum_univ_two] <;> ring

theorem posSemidef_twoNodeGossip {lam2 : ℝ} (h0 : 0 ≤ lam2) :
    (twoNodeGossip lam2).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isGossipMatrix_twoNodeGossip lam2).isHermitian fun x ↦ ?_
  have hexp :
      star x ⬝ᵥ twoNodeGossip lam2 *ᵥ x =
        ((1 + lam2) / 2) * (x 0 ^ 2 + x 1 ^ 2) + (1 - lam2) * (x 0 * x 1) := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, twoNodeGossip_apply]
    ring
  rw [hexp]
  have hrewrite :
      ((1 + lam2) / 2) * (x 0 ^ 2 + x 1 ^ 2) + (1 - lam2) * (x 0 * x 1) =
        ((x 0 + x 1) ^ 2 + lam2 * (x 0 - x 1) ^ 2) / 2 := by
    ring
  rw [hrewrite]
  have h1m0 : 0 ≤ (x 0 + x 1) ^ 2 := sq_nonneg _
  have h2m0 : 0 ≤ lam2 * (x 0 - x 1) ^ 2 := mul_nonneg h0 (sq_nonneg _)
  have hnum : 0 ≤ (x 0 + x 1) ^ 2 + lam2 * (x 0 - x 1) ^ 2 := add_nonneg h1m0 h2m0
  linarith

theorem twoNodeGossip_pos {lam2 : ℝ} (hgt : -1 < lam2) (hlt : lam2 < 1) (i j : Fin 2) :
    0 < twoNodeGossip lam2 i j := by
  by_cases hij : i = j <;> simp [hij] <;> linarith

theorem secondEigenvalue_twoNodeGossip {lam2 : ℝ} (h1 : lam2 ≤ 1) :
    secondEigenvalue (twoNodeGossip lam2) = lam2 := by
  classical
  have hW := isGossipMatrix_twoNodeGossip lam2
  have hm : (1 : ℕ) < 2 := by omega
  rw [secondEigenvalue_eq_of_isHermitian hW.isHermitian hm]
  have hchar : (twoNodeGossip lam2).charpoly =
      (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C lam2) := by
    apply Polynomial.funext
    intro z
    rw [Matrix.eval_charpoly, Matrix.det_fin_two]
    simp [Matrix.scalar_apply, twoNodeGossip_apply]
    ring
  have hroots : (twoNodeGossip lam2).charpoly.roots = 1 ::ₘ {lam2} := by
    rw [hchar, Polynomial.roots_mul
      (mul_ne_zero (Polynomial.X_sub_C_ne_zero 1) (Polynomial.X_sub_C_ne_zero lam2)),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    rfl
  have hsort : ((twoNodeGossip lam2).charpoly.roots.map RCLike.re).sort (· ≥ ·) = [1, lam2] := by
    have hre1 : (RCLike.re (1 : ℝ)) = 1 := rfl
    have hrelam : (RCLike.re lam2) = lam2 := rfl
    rw [hroots, Multiset.map_cons, Multiset.map_singleton, hre1, hrelam]
    have hcons : Multiset.sort ((1 : ℝ) ::ₘ {lam2}) (· ≥ ·) =
        1 :: Multiset.sort {lam2} (· ≥ ·) := by
      apply Multiset.sort_cons
      intro b hb; rw [Multiset.mem_singleton] at hb; subst hb; exact h1
    rw [hcons, Multiset.sort_singleton]
  have hlist := hW.isHermitian.sort_roots_charpoly_eq_eigenvalues₀
  rw [hsort] at hlist
  have hget : (List.ofFn hW.isHermitian.eigenvalues₀)[1]? = some lam2 := by rw [← hlist]; rfl
  have hlen : 1 < Fintype.card (Fin 2) := by simp
  rw [List.getElem?_ofFn, dite_eq_left hlen] at hget
  exact Option.some.inj hget

theorem fastMix_twoNodeGossip_antisymm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (lam2 : ℝ) (v : E) (K : ℕ) :
    fastMix (twoNodeGossip lam2)
        (WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then v else -v)) K =
      fastMixPoly (fastMixMomentum (twoNodeGossip lam2)) lam2 K •
        WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then v else -v) := by
  let u₀ : PiLp 2 (fun _ : Fin 2 ↦ E) :=
    WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then v else -v)
  have hact : ∀ (c : ℝ), gossipAction (twoNodeGossip lam2) (c • u₀) = (c * lam2) • u₀ := by
    intro c
    ext i
    fin_cases i
    · have h01 : (0 : Fin 2) ≠ 1 := by decide
      simp only [gossipAction_apply, Fin.sum_univ_two, PiLp.smul_apply,
        twoNodeGossip_apply, ↓reduceIte, Fin.zero_eta, Fin.isValue, h01]
      change ((1 + lam2) / 2) • (c • v) + ((1 - lam2) / 2) • (c • (-v)) = (c * lam2) • v
      rw [smul_smul, smul_neg, smul_neg, smul_smul, ← sub_eq_add_neg, ← sub_smul]
      congr 1; ring
    · simp only [gossipAction_apply, Fin.sum_univ_two, PiLp.smul_apply,
        twoNodeGossip_apply, Fin.isValue]
      change ((1 - lam2) / 2) • (c • v) + ((1 + lam2) / 2) • (c • (-v)) = (c * lam2) • (-v)
      rw [smul_smul, smul_neg, smul_neg, smul_smul, ← sub_eq_add_neg, ← sub_smul,
        smul_neg, ← neg_smul]
      congr 1; ring
  have hpair : ∀ k : ℕ,
      fastMixPair (twoNodeGossip lam2) u₀ k =
        ((if k = 0 then (1 : ℝ) else
            fastMixPoly (fastMixMomentum (twoNodeGossip lam2)) lam2 (k - 1)) • u₀,
          fastMixPoly (fastMixMomentum (twoNodeGossip lam2)) lam2 k • u₀) := by
    intro k
    induction k with
    | zero => simp [u₀, fastMixPair]
    | succ k ih =>
      simp only [fastMixPair, ih, hact]
      refine Prod.ext (by simp) ?_
      cases k with
      | zero =>
        simp only [↓reduceIte, fastMixPoly_zero, one_mul, one_smul, smul_smul]
        rw [← sub_smul]; rfl
      | succ k' =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel, fastMixPoly_add_two, smul_smul]
        rw [← sub_smul]; congr 1; ring
  have hp := congrArg Prod.snd (hpair K)
  simpa [fastMix_def] using hp

/-- **Sharpness witness 1**: the prefactor-`1` heuristic `(1 - √(1 - λ₂))^K` is strictly violated
already at `K = 1` on the strictly positive two-node PSD gossip matrix `twoNodeGossip (4 / 5)`. -/
theorem exists_fastMix_gt_naive_rate :
    ∃ (W : Matrix (Fin 2) (Fin 2) ℝ) (u₀ : PiLp 2 (fun _ : Fin 2 ↦ ℝ)),
      IsGossipMatrix W ∧ W.PosSemidef ∧ secondEigenvalue W < 1 ∧ (∀ i j, 0 < W i j) ∧
      (1 - Real.sqrt (1 - secondEigenvalue W)) ^ 1 *
          ‖u₀ - WithLp.toLp 2 (fun _ : Fin 2 ↦ (2 : ℝ)⁻¹ • ∑ i : Fin 2, u₀ i)‖ <
        ‖fastMix W u₀ 1 -
          WithLp.toLp 2 (fun _ : Fin 2 ↦ (2 : ℝ)⁻¹ • ∑ i : Fin 2, u₀ i)‖ := by
  let W := twoNodeGossip (4 / 5)
  let u₀ : PiLp 2 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then 1 else -1)
  have hW : IsGossipMatrix W := isGossipMatrix_twoNodeGossip (4 / 5)
  have hpsd : W.PosSemidef := posSemidef_twoNodeGossip (by norm_num)
  have hlam2 : secondEigenvalue W = 4 / 5 := secondEigenvalue_twoNodeGossip (by norm_num)
  have hpos : ∀ i j, 0 < W i j := twoNodeGossip_pos (by norm_num) (by norm_num)
  have hmean : (2 : ℝ)⁻¹ • ∑ i : Fin 2, u₀ i = 0 := by simp [u₀, Fin.sum_univ_two]
  have hnorm_u : ‖u₀‖ = Real.sqrt 2 := by rw [PiLp.norm_eq_of_L2]; simp [u₀]
  have hη : fastMixMomentum W = 1 / 4 := by
    rw [fastMixMomentum_def, hlam2]
    have hsqrt : Real.sqrt (1 - (4 / 5 : ℝ) ^ 2) = 3 / 5 := by
      rw [show (1 - (4 / 5 : ℝ) ^ 2) = (3 / 5 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt]; norm_num
  have hfast1 : fastMix W u₀ 1 = (3 / 4 : ℝ) • u₀ := by
    change fastMix (twoNodeGossip (4 / 5))
        (WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else -1)) 1 = (3 / 4 : ℝ) • u₀
    rw [fastMix_twoNodeGossip_antisymm (4 / 5) (1 : ℝ) 1, fastMixPoly_one, hη]
    congr 1; norm_num
  have hsqrt5 : Real.sqrt (1 - 4 / 5) = 1 / Real.sqrt 5 := by
    rw [show (1 - 4 / 5 : ℝ) = 5⁻¹ by norm_num, Real.sqrt_inv]; ring
  have hlt : 1 - 1 / Real.sqrt 5 < 3 / 4 := by
    have hsqrt5_lt : Real.sqrt 5 < 4 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have h14 : (1 / 4 : ℝ) < 1 / Real.sqrt 5 :=
      one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr (by norm_num)) hsqrt5_lt
    linarith
  refine ⟨W, u₀, hW, hpsd, by linarith, hpos, ?_⟩
  rw [hmean, show (WithLp.toLp 2 fun _ : Fin 2 ↦ (0 : ℝ)) = 0 by ext; simp, sub_zero, sub_zero,
    hfast1, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num), hlam2, hsqrt5, pow_one,
    hnorm_u]
  exact mul_lt_mul_of_pos_right hlt (Real.sqrt_pos.mpr (by norm_num))

/-- **Sharpness witness 2**: omitting `W.PosSemidef` allows a fully connected symmetric gossip
matrix with `secondEigenvalue W = 4 / 5 < 1` (and negative third eigenvalue `-4 / 5`) on which
`fastMix` strictly expands the consensus distance at `K = 1`. -/
theorem exists_nonposSemidef_gossip_fastMix_expands :
    ∃ (W : Matrix (Fin 3) (Fin 3) ℝ) (u₀ : PiLp 2 (fun _ : Fin 3 ↦ ℝ)),
      IsGossipMatrix W ∧ ¬ W.PosSemidef ∧ secondEigenvalue W < 1 ∧ (∀ i j, W i j ≠ 0) ∧
      ‖u₀ - WithLp.toLp 2 (fun _ : Fin 3 ↦ (3 : ℝ)⁻¹ • ∑ i : Fin 3, u₀ i)‖ <
        ‖fastMix W u₀ 1 -
          WithLp.toLp 2 (fun _ : Fin 3 ↦ (3 : ℝ)⁻¹ • ∑ i : Fin 3, u₀ i)‖ := by
  classical
  let W : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
    if i = 2 ∨ j = 2 then (if i = j then -1 / 5 else 3 / 5)
    else (if i = j then 3 / 5 else -1 / 5)
  have hW : IsGossipMatrix W := by
    refine ⟨Matrix.IsSymm.ext fun i j ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [W]
    · fin_cases i <;> simp [W, Fin.sum_univ_three] <;> norm_num
  have hW_nz : ∀ i j, W i j ≠ 0 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [W]
  have hnot_psd : ¬ W.PosSemidef := fun hpsd ↦ by
    have hdiag := hpsd.diag_nonneg (i := 2); simp [W] at hdiag; norm_num at hdiag
  have hlam2 : secondEigenvalue W = 4 / 5 := by
    rw [secondEigenvalue_eq_of_isHermitian hW.isHermitian (by omega)]
    have hchar : W.charpoly = (Polynomial.X - Polynomial.C 1) *
        (Polynomial.X - Polynomial.C (4 / 5)) * (Polynomial.X - Polynomial.C (-4 / 5)) := by
      apply Polynomial.funext; intro z
      rw [Matrix.eval_charpoly, Matrix.det_fin_three]; simp [Matrix.scalar_apply, W]; ring
    have hroots : W.charpoly.roots = 1 ::ₘ (4 / 5 : ℝ) ::ₘ {(-4 / 5 : ℝ)} := by
      rw [hchar, Polynomial.roots_mul (mul_ne_zero (mul_ne_zero
          (Polynomial.X_sub_C_ne_zero 1) (Polynomial.X_sub_C_ne_zero (4 / 5)))
          (Polynomial.X_sub_C_ne_zero (-4 / 5))),
        Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero 1)
          (Polynomial.X_sub_C_ne_zero (4 / 5))),
        Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]; rfl
    have hsort : (W.charpoly.roots.map RCLike.re).sort (· ≥ ·) = [1, 4 / 5, -4 / 5] := by
      rw [hroots, Multiset.map_cons, Multiset.map_cons, Multiset.map_singleton]
      change Multiset.sort ((1 : ℝ) ::ₘ (4 / 5 : ℝ) ::ₘ {(-4 / 5 : ℝ)}) (· ≥ ·) = _
      have hc1 : Multiset.sort ((1 : ℝ) ::ₘ (4 / 5 : ℝ) ::ₘ {(-4 / 5 : ℝ)}) (· ≥ ·) =
          1 :: Multiset.sort ((4 / 5 : ℝ) ::ₘ {(-4 / 5 : ℝ)}) (· ≥ ·) := by
        apply Multiset.sort_cons; intro b hb
        simp only [Multiset.mem_cons, Multiset.mem_singleton] at hb
        rcases hb with rfl | rfl <;> norm_num
      have hc2 : Multiset.sort ((4 / 5 : ℝ) ::ₘ {(-4 / 5 : ℝ)}) (· ≥ ·) =
          (4 / 5) :: Multiset.sort {(-4 / 5 : ℝ)} (· ≥ ·) := by
        apply Multiset.sort_cons; intro b hb
        rw [Multiset.mem_singleton] at hb; subst hb; norm_num
      rw [hc1, hc2, Multiset.sort_singleton]
    have hlist := hW.isHermitian.sort_roots_charpoly_eq_eigenvalues₀
    rw [hsort] at hlist
    have hget : (List.ofFn hW.isHermitian.eigenvalues₀)[1]? = some (4 / 5) := by rw [← hlist]; rfl
    rw [List.getElem?_ofFn, dite_eq_left (by simp)] at hget
    exact Option.some.inj hget
  let u₀ : PiLp 2 (fun _ : Fin 3 ↦ ℝ) := WithLp.toLp 2 ![1, 1, -2]
  have hmean : (3 : ℝ)⁻¹ • ∑ i : Fin 3, u₀ i = 0 := by simp [u₀, Fin.sum_univ_three]; norm_num
  have hact : gossipAction W u₀ = (-4 / 5 : ℝ) • u₀ := by
    ext i; fin_cases i <;> simp [gossipAction_apply, Fin.sum_univ_three, u₀, W] <;> norm_num
  have hη : fastMixMomentum W = 1 / 4 := by
    rw [fastMixMomentum_def, hlam2]
    have hsqrt : Real.sqrt (1 - (4 / 5 : ℝ) ^ 2) = 3 / 5 := by
      rw [show (1 - (4 / 5 : ℝ) ^ 2) = (3 / 5 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt]; norm_num
  have hfast1 : fastMix W u₀ 1 = (-5 / 4 : ℝ) • u₀ := by
    rw [fastMix_one, hact, hη, smul_smul, ← sub_smul]; congr 1; norm_num
  have hu_pos : 0 < ‖u₀‖ := by
    rw [norm_pos_iff]; intro h0
    have := congrFun (congrArg WithLp.ofLp h0) 0; simp [u₀] at this
  refine ⟨W, u₀, hW, hnot_psd, by linarith, hW_nz, ?_⟩
  rw [hmean, show (WithLp.toLp 2 fun _ : Fin 3 ↦ (0 : ℝ)) = 0 by ext; simp, sub_zero, sub_zero,
    hfast1, norm_smul, Real.norm_eq_abs, show |(-5 / 4 : ℝ)| = 5 / 4 by norm_num]
  linarith
end Witnesses
end PaperLib.Optimization
