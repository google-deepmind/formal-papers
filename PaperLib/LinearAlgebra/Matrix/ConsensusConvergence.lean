/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Matrix.Substochastic
public import PaperLib.Probability.Queueing.HypoexponentialRate

import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import PaperLib.LinearAlgebra.Matrix.PowerRootLimit

/-!
# Averaging Consensus Matrices and Asymptotic Spectral Convergence Rates

Necessary and sufficient spectral conditions for linear distributed averaging iterations
$v(t + 1) = W v(t)$ to converge to the uniform consensus projector `Matrix.completeConsensus V`,
together with the exact worst-case asymptotic root convergence rate over non-consensus initial
states, following Xiao and Boyd (2004). All definitions and results are proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Matrix.consensusVec`: the constant consensus vector with every coordinate equal to
  $(\sum_i u_i) / |V|$ (or `0` when `V` is empty).
* `Matrix.IsConsensusMatrix`: predicate characterizing finite real square matrices satisfying
  $W \mathbf{1} = \mathbf{1}$, $W^\top \mathbf{1} = \mathbf{1}$, and
  `(W - completeConsensus V).realSpectralRadius < 1`.
* `Matrix.consensusAsymptoticRate`: pointwise asymptotic Euclidean root convergence rate of
  `(W ^ t) *ᵥ v₀` toward `consensusVec v₀`.

## Main results

* `Matrix.completeConsensus_mulVec_eq_consensusVec`: `completeConsensus V *ᵥ u = consensusVec u`.
* `Matrix.pow_sub_completeConsensus`, `Matrix.mulVec_pow_sub_consensusVec`: exact algebraic
  deflation identities `(W - completeConsensus V) ^ t = W ^ t - completeConsensus V` (`t ≥ 1`)
  and `(W ^ t) *ᵥ v₀ - consensusVec v₀ = ((W - completeConsensus V) ^ t) *ᵥ (v₀ - consensusVec v₀)`.
* `Matrix.tendsto_pow_completeConsensus_iff_isConsensusMatrix`: Xiao–Boyd equivalence
  `Tendsto (fun t : ℕ ↦ W ^ t) atTop (nhds (completeConsensus V)) ↔ W.IsConsensusMatrix`.
* `Matrix.tendsto_consensusAsymptoticRate`, `Matrix.consensusAsymptoticRate_image_nonempty`,
  `Matrix.consensusAsymptoticRate_image_bddAbove`,
  `Matrix.sSup_consensusAsymptoticRate_eq_realSpectralRadius`: pointwise convergence of
  normalized root errors and exact worst-case rate identity
  `sSup ((consensusAsymptoticRate W) '' {v₀ | v₀ ≠ consensusVec v₀}) =
  (W - completeConsensus V).realSpectralRadius` when `2 ≤ Fintype.card V`.
* `Matrix.isConsensusMatrix_completeConsensus_finThree`, `Matrix.not_isConsensusMatrix_one_finTwo`:
  finite-dimensional consensus and non-consensus benchmarks on `Fin 3` and `Fin 2`.

## References

* L. Xiao and S. Boyd, *Fast linear iterations for distributed averaging*, Systems & Control
  Letters **53** (2004), no. 1, 65–78, `doi:10.1016/j.sysconle.2004.02.022`.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  `doi:10.1017/cbo9781139020411`, `ISBN 978-0-521-83940-2`.
* Mohammad Fereydounian, Aryan Mokhtari, Ramtin Pedarsani, Hamed Hassani, *Provably Private
  Distributed Averaging Consensus: An Information-Theoretic Approach*, arXiv:2202.09398 (2022)
  (source licensed under CC BY 4.0).

## Tags

consensus matrix, distributed averaging, spectral radius, convergence rate, deflation
-/

public section

namespace Matrix

/-! ### 1. Consensus Vector and Consensus Matrix Predicate -/

section ConsensusDefs

variable {V : Type*} [Fintype V]

/-- The constant consensus vector with every coordinate equal to $(\sum_i u_i) / |V|$
(evaluating to `0` when `V` is empty). -/
@[expose] noncomputable def consensusVec (u : V → ℝ) : V → ℝ :=
  fun _ ↦ (∑ i : V, u i) / (Fintype.card V : ℝ)

/-- Unfolding lemma for `Matrix.consensusVec`. -/
theorem consensusVec_def (u : V → ℝ) :
    consensusVec u = fun _ ↦ (∑ i : V, u i) / (Fintype.card V : ℝ) := rfl

/-- Coordinate evaluation of `Matrix.consensusVec`. -/
@[simp, grind =] theorem consensusVec_apply (u : V → ℝ) (j : V) :
    consensusVec u j = (∑ i : V, u i) / (Fintype.card V : ℝ) := rfl

/-- Multiplying a vector `u` on the left by `completeConsensus V` produces `consensusVec u`. -/
theorem completeConsensus_mulVec_eq_consensusVec (u : V → ℝ) :
    completeConsensus V *ᵥ u = consensusVec u := by
  ext i
  rw [completeConsensus_mulVec_apply, consensusVec_apply, div_eq_inv_mul]

/-- A finite real square matrix `W` is a **consensus matrix** if $W \mathbf{1} = \mathbf{1}$,
$W^\top \mathbf{1} = \mathbf{1}$, and `(W - completeConsensus V).realSpectralRadius < 1`. -/
@[expose] def IsConsensusMatrix (W : Matrix V V ℝ) : Prop :=
  (W *ᵥ fun _ ↦ (1 : ℝ)) = (fun _ ↦ (1 : ℝ)) ∧
    (Wᵀ *ᵥ fun _ ↦ (1 : ℝ)) = (fun _ ↦ (1 : ℝ)) ∧
    (W - completeConsensus V).realSpectralRadius < 1

/-- Unfolding lemma for `Matrix.IsConsensusMatrix`. -/
theorem isConsensusMatrix_def (W : Matrix V V ℝ) :
    W.IsConsensusMatrix ↔
      (W *ᵥ fun _ ↦ (1 : ℝ)) = (fun _ ↦ (1 : ℝ)) ∧
        (Wᵀ *ᵥ fun _ ↦ (1 : ℝ)) = (fun _ ↦ (1 : ℝ)) ∧
        (W - completeConsensus V).realSpectralRadius < 1 := Iff.rfl

/-- Equivalence unfolding `Matrix.IsConsensusMatrix`. -/
@[simp, grind =] theorem isConsensusMatrix_iff {W : Matrix V V ℝ} :
    W.IsConsensusMatrix ↔
      (W *ᵥ fun _ ↦ (1 : ℝ)) = (fun _ ↦ (1 : ℝ)) ∧
        (Wᵀ *ᵥ fun _ ↦ (1 : ℝ)) = (fun _ ↦ (1 : ℝ)) ∧
        (W - completeConsensus V).realSpectralRadius < 1 := Iff.rfl

/-- Right all-ones eigenvector condition $W \mathbf{1} = \mathbf{1}$ of `IsConsensusMatrix`. -/
theorem IsConsensusMatrix.mulVec_one {W : Matrix V V ℝ} (hW : W.IsConsensusMatrix) :
    (W *ᵥ fun _ ↦ (1 : ℝ)) = (fun _ ↦ (1 : ℝ)) := hW.1

/-- Left all-ones eigenvector condition $W^\top \mathbf{1} = \mathbf{1}$ of
`IsConsensusMatrix`. -/
theorem IsConsensusMatrix.transpose_mulVec_one {W : Matrix V V ℝ} (hW : W.IsConsensusMatrix) :
    (Wᵀ *ᵥ fun _ ↦ (1 : ℝ)) = (fun _ ↦ (1 : ℝ)) := hW.2.1

/-- Deflated spectral contraction `(W - completeConsensus V).realSpectralRadius < 1` of
`IsConsensusMatrix`. -/
theorem IsConsensusMatrix.realSpectralRadius_lt_one {W : Matrix V V ℝ}
    (hW : W.IsConsensusMatrix) : (W - completeConsensus V).realSpectralRadius < 1 := hW.2.2

end ConsensusDefs

/-! ### 2. Algebraic Deflation Identities -/

section ConsensusAlgebra

variable {V : Type*} [Fintype V]

private lemma mul_completeConsensus_of_mulVec_one {W : Matrix V V ℝ}
    (hW1 : (W *ᵥ fun _ ↦ (1 : ℝ)) = fun _ ↦ (1 : ℝ)) :
    W * completeConsensus V = completeConsensus V := by
  ext i j
  have hi : ∑ k : V, W i k = 1 := by simpa [mulVec, dotProduct] using congr_fun hW1 i
  simp [Matrix.mul_apply, completeConsensus_apply, ← Finset.sum_mul, hi]

private lemma completeConsensus_mul_of_transpose_mulVec_one {W : Matrix V V ℝ}
    (hW2 : (Wᵀ *ᵥ fun _ ↦ (1 : ℝ)) = fun _ ↦ (1 : ℝ)) :
    completeConsensus V * W = completeConsensus V := by
  ext i j
  have hj : ∑ k : V, W k j = 1 := by simpa [mulVec, dotProduct] using congr_fun hW2 j
  simp [Matrix.mul_apply, completeConsensus_apply, ← Finset.mul_sum, hj]

private lemma pow_mul_completeConsensus_of_mulVec_one [DecidableEq V] {W : Matrix V V ℝ}
    (hW1 : (W *ᵥ fun _ ↦ (1 : ℝ)) = fun _ ↦ (1 : ℝ)) :
    ∀ t : ℕ, W ^ t * completeConsensus V = completeConsensus V
  | 0 => by simp
  | t + 1 => by
    rw [pow_succ, Matrix.mul_assoc, mul_completeConsensus_of_mulVec_one hW1,
      pow_mul_completeConsensus_of_mulVec_one hW1 t]

/-- **Algebraic deflation identity**: when `W *ᵥ 1 = 1` and `Wᵀ *ᵥ 1 = 1` on a finite index
type `V`, `(W - completeConsensus V) ^ t = W ^ t - completeConsensus V` for every `t ≥ 1`. -/
theorem pow_sub_completeConsensus [DecidableEq V] {W : Matrix V V ℝ}
    (hW1 : (W *ᵥ fun _ ↦ (1 : ℝ)) = fun _ ↦ (1 : ℝ))
    (hW2 : (Wᵀ *ᵥ fun _ ↦ (1 : ℝ)) = fun _ ↦ (1 : ℝ)) {t : ℕ} (ht : 1 ≤ t) :
    (W - completeConsensus V) ^ t = W ^ t - completeConsensus V := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih (Nat.succ_pos k), sub_mul, mul_sub, mul_sub, ← pow_succ,
      pow_mul_completeConsensus_of_mulVec_one hW1,
      completeConsensus_mul_of_transpose_mulVec_one hW2, completeConsensus_mul_self]
    abel

/-- **Deflated error recurrence**: when `W *ᵥ 1 = 1` and `Wᵀ *ᵥ 1 = 1` on a finite index
type `V`, `(W ^ t) *ᵥ v₀ - consensusVec v₀` equals
`((W - completeConsensus V) ^ t) *ᵥ (v₀ - consensusVec v₀)` for all `t : ℕ`. -/
theorem mulVec_pow_sub_consensusVec [DecidableEq V] {W : Matrix V V ℝ}
    (hW1 : (W *ᵥ fun _ ↦ (1 : ℝ)) = fun _ ↦ (1 : ℝ))
    (hW2 : (Wᵀ *ᵥ fun _ ↦ (1 : ℝ)) = fun _ ↦ (1 : ℝ)) (v₀ : V → ℝ) :
    ∀ t : ℕ,
      (W ^ t) *ᵥ v₀ - consensusVec v₀ =
        ((W - completeConsensus V) ^ t) *ᵥ (v₀ - consensusVec v₀)
  | 0 => by simp
  | t + 1 => by
    rw [pow_sub_completeConsensus hW1 hW2 (Nat.succ_pos t), sub_mulVec, mulVec_sub, mulVec_sub,
      ← completeConsensus_mulVec_eq_consensusVec v₀, mulVec_mulVec, mulVec_mulVec,
      pow_mul_completeConsensus_of_mulVec_one hW1, completeConsensus_mul_self, sub_self,
      sub_zero]

end ConsensusAlgebra

/-! ### 3. Xiao–Boyd Consensus Convergence Equivalence -/

section ConsensusEquivalence

open Filter Topology
open scoped NNReal ENNReal Matrix.Norms.Operator

private lemma mulVec_pow_of_eig {V : Type*} [Fintype V] [DecidableEq V] {T : Matrix V V ℂ}
    {μ : ℂ} {z : V → ℂ} (hz : T *ᵥ z = μ • z) (t : ℕ) : (T ^ t) *ᵥ z = (μ ^ t) • z := by
  induction t with
  | zero => simp
  | succ t ih => rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, hz, smul_smul, ← pow_succ]

private lemma map_ofRealHom_pow {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (t : ℕ) :
    (M.map Complex.ofRealHom) ^ t = (M ^ t).map Complex.ofRealHom :=
  ((RingHom.mapMatrix (m := V) Complex.ofRealHom).map_pow M t).symm

private lemma map_ofRealHom_pow_mulVec {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (x : V → ℝ) (t : ℕ) :
    ((M.map Complex.ofRealHom) ^ t) *ᵥ (fun i ↦ (x i : ℂ)) =
      fun i ↦ (((M ^ t) *ᵥ x) i : ℂ) := by
  ext i
  rw [map_ofRealHom_pow]
  simp [mulVec, dotProduct]

private lemma exists_complex_eigenvector_norm_eq_realSpectralRadius
    {V : Type*} [Fintype V] [Nonempty V] (M : Matrix V V ℝ) :
    ∃ (μ : ℂ) (z : V → ℂ), ‖μ‖ = M.realSpectralRadius ∧ z ≠ 0 ∧
      (M.map Complex.ofRealHom) *ᵥ z = μ • z := by
  classical
  let Mℂ : Matrix V V ℂ := M.map Complex.ofRealHom
  obtain ⟨μ, hμ_mem, hμ_eq⟩ := spectrum.exists_eNorm_eq_spectralRadius Mℂ
  have hμ_norm : ‖μ‖ = M.realSpectralRadius := by
    rw [realSpectralRadius_def]
    change ‖μ‖ = (spectralRadius ℂ Mℂ).toReal
    rw [← hμ_eq, toReal_eNorm]
  rw [← Mℂ.spectrum_mulVecLin, ← Module.End.hasEigenvalue_iff_mem_spectrum] at hμ_mem
  obtain ⟨z, hz⟩ := hμ_mem.exists_hasEigenvector
  exact ⟨μ, z, hμ_norm, hz.2, hz.apply_eq_smul⟩

private lemma tendsto_pow_zero_iff_realSpectralRadius_lt_one {V : Type*} [Fintype V] [Nonempty V]
    [DecidableEq V] (M : Matrix V V ℝ) :
    Tendsto (fun t : ℕ ↦ M ^ t) atTop (nhds 0) ↔ M.realSpectralRadius < 1 := by
  constructor
  · intro htend
    obtain ⟨μ, z, hμ_norm, hz_ne, hz_eig⟩ :=
      exists_complex_eigenvector_norm_eq_realSpectralRadius M
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hz_ne
    have hcoord0 : Tendsto (fun t : ℕ ↦ (((M.map Complex.ofRealHom) ^ t) *ᵥ z) i₀)
        atTop (nhds 0) := by
      have hsum : Tendsto (fun t : ℕ ↦ ∑ j : V, ((M ^ t) i₀ j : ℂ) * z j) atTop (nhds 0) := by
        simpa using tendsto_finsetSum Finset.univ fun j _ ↦
          ((Complex.continuous_ofReal.tendsto 0).comp
            (((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp htend) i₀)) j))).mul_const (z j)
      refine hsum.congr fun t ↦ ?_
      simp [map_ofRealHom_pow, mulVec, dotProduct]
    have hμ_pow0 : Tendsto (fun t : ℕ ↦ μ ^ t) atTop (nhds 0) := by
      have hm := hcoord0.mul_const (z i₀)⁻¹
      rw [zero_mul] at hm
      refine hm.congr fun t ↦ ?_
      rw [mulVec_pow_of_eig hz_eig t, Pi.smul_apply, smul_eq_mul, mul_inv_cancel_right₀ hi₀]
    exact hμ_norm ▸ tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mp hμ_pow0
  · intro hr
    let p : ℝ := (1 + M.realSpectralRadius) / 2
    have hp0 : 0 ≤ p := by dsimp only [p]; linarith [M.realSpectralRadius_nonneg]
    have hp1 : p < 1 := by dsimp only [p]; linarith
    have hp_gt : M.realSpectralRadius < p := by dsimp only [p]; linarith
    obtain ⟨N₀, _, hN₀⟩ := M.exists_l1OpNorm_pow_le_of_realSpectralRadius_lt hp_gt
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    refine squeeze_zero_norm' ?_ (tendsto_pow_atTop_nhds_zero_of_lt_one hp0 hp1)
    filter_upwards [eventually_ge_atTop N₀] with t ht
    have h1 : ‖(M ^ t) i j‖₊ ≤ ∑ r : V, ‖(M ^ t) r j‖₊ :=
      Finset.single_le_sum (f := fun r : V ↦ ‖(M ^ t) r j‖₊) (fun _ _ ↦ bot_le) (Finset.mem_univ i)
    have h2 : (∑ r : V, ‖(M ^ t) r j‖₊) ≤
        Finset.univ.sup (fun c : V ↦ ∑ r : V, ‖(M ^ t) r c‖₊) :=
      Finset.le_sup (f := fun c : V ↦ ∑ r : V, ‖(M ^ t) r c‖₊) (Finset.mem_univ j)
    have habs : ‖(M ^ t) i j‖ ≤ (M ^ t).l1OpNorm := by
      rw [l1OpNorm_eq_sup_sum, ← coe_nnNorm]
      exact NNReal.coe_le_coe.mpr (h1.trans h2)
    exact habs.trans (hN₀ t ht)

private lemma mulVec_one_of_mul_completeConsensus {V : Type*} [Fintype V] [Nonempty V]
    {W : Matrix V V ℝ} (hmul : W * completeConsensus V = completeConsensus V) :
    (W *ᵥ fun _ ↦ (1 : ℝ)) = fun _ ↦ (1 : ℝ) := by
  have hne : (Fintype.card V : ℝ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  obtain ⟨v₀⟩ := ‹Nonempty V›
  ext i
  have hi := congr_fun (congr_fun hmul i) v₀
  simp only [Matrix.mul_apply, completeConsensus_apply, ← Finset.sum_mul] at hi
  simpa [mulVec, dotProduct] using mul_right_cancel₀ hne (by simpa using hi)

private lemma transpose_mulVec_one_of_completeConsensus_mul {V : Type*} [Fintype V] [Nonempty V]
    {W : Matrix V V ℝ} (hmul : completeConsensus V * W = completeConsensus V) :
    (Wᵀ *ᵥ fun _ ↦ (1 : ℝ)) = fun _ ↦ (1 : ℝ) := by
  have hne : (Fintype.card V : ℝ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  obtain ⟨v₀⟩ := ‹Nonempty V›
  ext j
  have hj := congr_fun (congr_fun hmul v₀) j
  simp only [Matrix.mul_apply, completeConsensus_apply, ← Finset.mul_sum] at hj
  simpa [mulVec, dotProduct] using mul_left_cancel₀ hne (by simpa using hj)

/-- **Xiao–Boyd consensus convergence equivalence**: on a nonempty finite index type `V`,
`W ^ t → completeConsensus V` as `t → ∞` if and only if `W.IsConsensusMatrix`. -/
theorem tendsto_pow_completeConsensus_iff_isConsensusMatrix {V : Type*} [Fintype V] [Nonempty V]
    [DecidableEq V] (W : Matrix V V ℝ) :
    Tendsto (fun t : ℕ ↦ W ^ t) atTop (nhds (completeConsensus V)) ↔ W.IsConsensusMatrix := by
  constructor
  · intro htend
    -- Step 1: Pass to the limit in `W ^ (t + 1)` to extract `W * J = J` and `J * W = J`.
    have h1 : Tendsto (fun t : ℕ ↦ W ^ (t + 1)) atTop (nhds (completeConsensus V)) :=
      (tendsto_add_atTop_iff_nat 1).mpr htend
    have hmul_left : W * completeConsensus V = completeConsensus V := by
      have hcont : Continuous (fun A : Matrix V V ℝ ↦ W * A) :=
        continuous_pi fun i ↦ continuous_pi fun j ↦ by simp only [Matrix.mul_apply]; fun_prop
      have h2 : Tendsto (fun t : ℕ ↦ W ^ (t + 1)) atTop (nhds (W * completeConsensus V)) := by
        simpa only [Function.comp_def, pow_succ'] using
          (hcont.tendsto (completeConsensus V)).comp htend
      exact tendsto_nhds_unique h2 h1
    have hmul_right : completeConsensus V * W = completeConsensus V := by
      have hcont : Continuous (fun A : Matrix V V ℝ ↦ A * W) :=
        continuous_pi fun i ↦ continuous_pi fun j ↦ by simp only [Matrix.mul_apply]; fun_prop
      have h2 : Tendsto (fun t : ℕ ↦ W ^ (t + 1)) atTop (nhds (completeConsensus V * W)) := by
        simpa only [Function.comp_def, pow_succ] using
          (hcont.tendsto (completeConsensus V)).comp htend
      exact tendsto_nhds_unique h2 h1
    -- Step 2: Deduce `W *ᵥ 1 = 1`, `Wᵀ *ᵥ 1 = 1`, and `(W - J) ^ t → 0`.
    have hW1 := mulVec_one_of_mul_completeConsensus hmul_left
    have hW2 := transpose_mulVec_one_of_completeConsensus_mul hmul_right
    have hsub0 : Tendsto (fun t : ℕ ↦ (W - completeConsensus V) ^ t) atTop (nhds 0) := by
      have h0 : Tendsto (fun t : ℕ ↦ W ^ t - completeConsensus V) atTop
          (nhds (completeConsensus V - completeConsensus V)) := htend.sub tendsto_const_nhds
      rw [sub_self] at h0
      refine h0.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with t ht using
        (pow_sub_completeConsensus hW1 hW2 ht).symm
    exact ⟨hW1, hW2, (tendsto_pow_zero_iff_realSpectralRadius_lt_one _).mp hsub0⟩
  · intro hW
    -- Step 3: Deflate `(W - J) ^ t → 0` back to `W ^ t → J`.
    have hsub0 : Tendsto (fun t : ℕ ↦ (W - completeConsensus V) ^ t) atTop (nhds 0) :=
      (tendsto_pow_zero_iff_realSpectralRadius_lt_one _).mpr hW.realSpectralRadius_lt_one
    have hsub' : Tendsto (fun t : ℕ ↦ W ^ t - completeConsensus V) atTop (nhds 0) := by
      refine hsub0.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with t ht
      exact pow_sub_completeConsensus hW.mulVec_one hW.transpose_mulVec_one ht
    have hadd : Tendsto (fun t : ℕ ↦ (W ^ t - completeConsensus V) + completeConsensus V) atTop
        (nhds (0 + completeConsensus V)) := hsub'.add tendsto_const_nhds
    simpa only [sub_add_cancel, zero_add] using hadd

end ConsensusEquivalence

/-! ### 4. Exact Asymptotic Consensus Convergence Rate -/

section AsymptoticRate

open Filter Topology
open scoped NNReal ENNReal Matrix.Norms.Operator

/-- The asymptotic Euclidean convergence rate of consensus iteration `(W ^ t) *ᵥ v₀` toward
`consensusVec v₀`, defined as the limit of
`(‖(W ^ t) *ᵥ v₀ - consensusVec v₀‖₂ / ‖v₀ - consensusVec v₀‖₂) ^ (1 / t)` as `t → ∞`. -/
@[expose] noncomputable def consensusAsymptoticRate {V : Type*} [Fintype V] [DecidableEq V]
    (W : Matrix V V ℝ) (v₀ : V → ℝ) : ℝ :=
  limUnder atTop fun t : ℕ ↦
    (‖WithLp.toLp 2 ((W ^ t) *ᵥ v₀ - consensusVec v₀)‖ /
      ‖WithLp.toLp 2 (v₀ - consensusVec v₀)‖) ^ (1 / (t : ℝ))

/-- Unfolding lemma for `Matrix.consensusAsymptoticRate`. -/
theorem consensusAsymptoticRate_def {V : Type*} [Fintype V] [DecidableEq V]
    (W : Matrix V V ℝ) (v₀ : V → ℝ) :
    consensusAsymptoticRate W v₀ =
      limUnder atTop fun t : ℕ ↦
        (‖WithLp.toLp 2 ((W ^ t) *ᵥ v₀ - consensusVec v₀)‖ /
          ‖WithLp.toLp 2 (v₀ - consensusVec v₀)‖) ^ (1 / (t : ℝ)) := rfl

private lemma norm_toLp_pos_of_ne_zero {V : Type*} [Fintype V] {x : V → ℝ} (hx : x ≠ 0) :
    0 < ‖WithLp.toLp 2 x‖ :=
  norm_pos_iff.mpr fun h ↦ hx (by simpa using congrArg WithLp.ofLp h)

private lemma norm_toLp_ofReal {V : Type*} [Fintype V] (y : V → ℝ) :
    ‖WithLp.toLp 2 (fun i : V ↦ (y i : ℂ))‖ = ‖WithLp.toLp 2 y‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Complex.norm_real]

private lemma tendsto_const_rpow_one_div {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℕ ↦ c ^ (1 / (t : ℝ))) atTop (nhds 1) := by
  have hcomp := (Real.continuousAt_const_rpow hc.ne').tendsto.comp
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop (a := (1 : ℝ)))
  rw [Real.rpow_zero] at hcomp
  exact hcomp.congr fun _ ↦ rfl

private lemma exists_consensusAsymptoticRate_limit {V : Type*} [Fintype V] [DecidableEq V]
    {W : Matrix V V ℝ} (hW1 : (W *ᵥ fun _ ↦ (1 : ℝ)) = fun _ ↦ (1 : ℝ))
    (hW2 : (Wᵀ *ᵥ fun _ ↦ (1 : ℝ)) = fun _ ↦ (1 : ℝ)) {v₀ : V → ℝ}
    (hv₀ : v₀ ≠ consensusVec v₀) :
    ∃ L : ℝ, 0 ≤ L ∧ L ≤ (W - completeConsensus V).realSpectralRadius ∧
      Tendsto (fun t : ℕ ↦ (‖WithLp.toLp 2 ((W ^ t) *ᵥ v₀ - consensusVec v₀)‖ /
        ‖WithLp.toLp 2 (v₀ - consensusVec v₀)‖) ^ (1 / (t : ℝ))) atTop (nhds L) := by
  let c : ℝ := ‖WithLp.toLp 2 (v₀ - consensusVec v₀)‖
  have hc_pos : 0 < c := norm_toLp_pos_of_ne_zero (sub_ne_zero.mpr hv₀)
  obtain ⟨L, hL0, hL_le, htend⟩ :=
    exists_tendsto_norm_pow_mulVec_rpow (W - completeConsensus V) (v₀ - consensusVec v₀)
  refine ⟨L, hL0, hL_le, ?_⟩
  have hmul := htend.mul (tendsto_const_rpow_one_div (inv_pos.mpr hc_pos))
  rw [mul_one] at hmul
  refine hmul.congr fun t ↦ ?_
  dsimp only [c]
  rw [← Real.mul_rpow (norm_nonneg _) (inv_nonneg.mpr hc_pos.le), ← div_eq_mul_inv,
    mulVec_pow_sub_consensusVec hW1 hW2 v₀ t]

/-- When `W *ᵥ 1 = 1`, `Wᵀ *ᵥ 1 = 1`, and `v₀ ≠ consensusVec v₀`, the $t$-th root normalized
error sequence converges to `consensusAsymptoticRate W v₀`. -/
theorem tendsto_consensusAsymptoticRate {V : Type*} [Fintype V] [DecidableEq V]
    {W : Matrix V V ℝ} (hW1 : (W *ᵥ fun _ ↦ (1 : ℝ)) = fun _ ↦ (1 : ℝ))
    (hW2 : (Wᵀ *ᵥ fun _ ↦ (1 : ℝ)) = fun _ ↦ (1 : ℝ)) {v₀ : V → ℝ}
    (hv₀ : v₀ ≠ consensusVec v₀) :
    Tendsto (fun t : ℕ ↦ (‖WithLp.toLp 2 ((W ^ t) *ᵥ v₀ - consensusVec v₀)‖ /
      ‖WithLp.toLp 2 (v₀ - consensusVec v₀)‖) ^ (1 / (t : ℝ)))
      atTop (nhds (consensusAsymptoticRate W v₀)) := by
  obtain ⟨L, _, _, htend⟩ := exists_consensusAsymptoticRate_limit hW1 hW2 hv₀
  rwa [consensusAsymptoticRate_def, htend.limUnder_eq]

private lemma consensusAsymptoticRate_nonneg_of_ne {V : Type*} [Fintype V] [DecidableEq V]
    {W : Matrix V V ℝ} (hW1 : (W *ᵥ fun _ ↦ (1 : ℝ)) = fun _ ↦ (1 : ℝ))
    (hW2 : (Wᵀ *ᵥ fun _ ↦ (1 : ℝ)) = fun _ ↦ (1 : ℝ))
    {v₀ : V → ℝ} (hv₀ : v₀ ≠ consensusVec v₀) : 0 ≤ consensusAsymptoticRate W v₀ := by
  obtain ⟨L, hL0, _, htend⟩ := exists_consensusAsymptoticRate_limit hW1 hW2 hv₀
  rwa [consensusAsymptoticRate_def, htend.limUnder_eq]

private lemma consensusAsymptoticRate_le_realSpectralRadius {V : Type*} [Fintype V]
    [DecidableEq V] {W : Matrix V V ℝ} (hW1 : (W *ᵥ fun _ ↦ (1 : ℝ)) = fun _ ↦ (1 : ℝ))
    (hW2 : (Wᵀ *ᵥ fun _ ↦ (1 : ℝ)) = fun _ ↦ (1 : ℝ)) {v₀ : V → ℝ}
    (hv₀ : v₀ ≠ consensusVec v₀) :
    consensusAsymptoticRate W v₀ ≤ (W - completeConsensus V).realSpectralRadius := by
  obtain ⟨L, _, hL_le, htend⟩ := exists_consensusAsymptoticRate_limit hW1 hW2 hv₀
  rwa [consensusAsymptoticRate_def, htend.limUnder_eq]

/-- When `2 ≤ Fintype.card V`, the set
`(consensusAsymptoticRate W) '' {v₀ | v₀ ≠ consensusVec v₀}` is nonempty. -/
theorem consensusAsymptoticRate_image_nonempty {V : Type*} [Fintype V] [DecidableEq V]
    (hcard : 2 ≤ Fintype.card V) (W : Matrix V V ℝ) :
    ((consensusAsymptoticRate W) '' { v₀ : V → ℝ | v₀ ≠ consensusVec v₀ }).Nonempty := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨i₀, i₁, hne⟩ := exists_pair_ne V
  let v₀ : V → ℝ := Pi.single i₀ 1
  refine ⟨consensusAsymptoticRate W v₀, v₀, fun heq ↦ ?_, rfl⟩
  have h0 := congr_fun heq i₀
  have h1 := congr_fun heq i₁
  simp only [v₀, consensusVec_apply, Pi.single_eq_same, Pi.single_eq_of_ne hne.symm] at h0 h1
  linarith

/-- When `W *ᵥ 1 = 1` and `Wᵀ *ᵥ 1 = 1`, the set
`(consensusAsymptoticRate W) '' {v₀ | v₀ ≠ consensusVec v₀}` is bounded above. -/
theorem consensusAsymptoticRate_image_bddAbove {V : Type*} [Fintype V] [DecidableEq V]
    {W : Matrix V V ℝ} (hW1 : (W *ᵥ fun _ ↦ (1 : ℝ)) = fun _ ↦ (1 : ℝ))
    (hW2 : (Wᵀ *ᵥ fun _ ↦ (1 : ℝ)) = fun _ ↦ (1 : ℝ)) :
    BddAbove ((consensusAsymptoticRate W) '' { v₀ : V → ℝ | v₀ ≠ consensusVec v₀ }) :=
  ⟨(W - completeConsensus V).realSpectralRadius, fun _ ⟨_, hv₀, h⟩ ↦
    h ▸ consensusAsymptoticRate_le_realSpectralRadius hW1 hW2 hv₀⟩

private lemma exists_pos_norm_lower_bound_pair {V : Type*} [Fintype V]
    (Mℂ : Matrix V V ℂ) {μ : ℂ} (hconj : μ ≠ star μ) {z : V → ℂ} (hz_ne : z ≠ 0)
    (hz_eig : Mℂ *ᵥ z = μ • z) (hconj_eig : Mℂ *ᵥ star z = star μ • star z)
    {α₀ β₀ : ℂ} (hα₀_ne : α₀ ≠ 0) :
    ∃ c_low : ℝ, 0 < c_low ∧ ∀ t : ℕ,
      c_low * ‖μ‖ ^ t ≤
        ‖WithLp.toLp 2 ((α₀ * μ ^ t) • z + (β₀ * (star μ) ^ t) • star z)‖ := by
  classical
  let fℂ : Module.End ℂ (V → ℂ) := Matrix.toLin' Mℂ
  let ev : Fin 2 → ℂ := ![μ, star μ]
  let ew : Fin 2 → (V → ℂ) := ![z, star z]
  have hinj : Function.Injective ev := fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hconj hij).elim
    · exact (hconj hij.symm).elim
    · rfl
  have heig : ∀ k : Fin 2, fℂ.HasEigenvector (ev k) (ew k) := fun k ↦ by
    fin_cases k
    · exact ⟨Module.End.mem_eigenspace_iff.mpr hz_eig, hz_ne⟩
    · exact ⟨Module.End.mem_eigenspace_iff.mpr hconj_eig, star_ne_zero.mpr hz_ne⟩
  have hli : LinearIndependent ℂ ew := fℂ.eigenvectors_linearIndependent' ev hinj ew heig
  let L₂ : (Fin 2 → ℂ) →ₗ[ℂ] EuclideanSpace ℂ V :=
    { toFun := fun γ ↦ WithLp.toLp 2 (∑ k : Fin 2, γ k • ew k)
      map_add' := fun γ₁ γ₂ ↦ by ext i; simp [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r γ ↦ by ext i; simp [Pi.smul_apply, smul_smul] }
  have hker : LinearMap.ker L₂ = ⊥ := LinearMap.ker_eq_bot'.mpr fun γ hγ ↦
    funext (Fintype.linearIndependent_iff.mp hli γ
      (by simpa [L₂] using congrArg WithLp.ofLp hγ))
  obtain ⟨K, hK_pos, hK_anti⟩ := L₂.exists_antilipschitzWith hker
  have hK_nn : (0 : ℝ) < (K : ℝ) := NNReal.coe_pos.mpr hK_pos
  have hc_pos : 0 < (K : ℝ)⁻¹ * ‖α₀‖ :=
    mul_pos (inv_pos.mpr hK_nn) (norm_pos_iff.mpr hα₀_ne)
  refine ⟨(K : ℝ)⁻¹ * ‖α₀‖, hc_pos, fun t ↦ ?_⟩
  let γ : Fin 2 → ℂ := ![α₀ * μ ^ t, β₀ * (star μ) ^ t]
  have hγ_norm : ‖α₀‖ * ‖μ‖ ^ t ≤ ‖γ‖ := by
    simpa [γ, Complex.norm_mul, Complex.norm_pow] using norm_le_pi_norm γ 0
  have hbound := ZeroHomClass.bound_of_antilipschitz L₂ hK_anti γ
  have hL₂_eq : L₂ γ =
      WithLp.toLp 2 ((α₀ * μ ^ t) • z + (β₀ * (star μ) ^ t) • star z) := by
    simp [L₂, γ, ew, Fin.sum_univ_two]
  calc (K : ℝ)⁻¹ * ‖α₀‖ * ‖μ‖ ^ t
      = (K : ℝ)⁻¹ * (‖α₀‖ * ‖μ‖ ^ t) := by ring
    _ ≤ (K : ℝ)⁻¹ * ‖γ‖ := by gcongr
    _ ≤ (K : ℝ)⁻¹ * ((K : ℝ) * ‖L₂ γ‖) := by gcongr
    _ = ‖WithLp.toLp 2 ((α₀ * μ ^ t) • z + (β₀ * (star μ) ^ t) • star z)‖ := by
        rw [inv_mul_cancel_left₀ hK_nn.ne', hL₂_eq]

private lemma sum_eq_zero_of_eigenvector_sub_completeConsensus {V : Type*} [Fintype V] [Nonempty V]
    {W : Matrix V V ℝ} (hW2 : (Wᵀ *ᵥ fun _ ↦ (1 : ℝ)) = fun _ ↦ (1 : ℝ))
    {μ : ℂ} (hμ_ne : μ ≠ 0) {z : V → ℂ}
    (hz_eig : ((W - completeConsensus V).map Complex.ofRealHom) *ᵥ z = μ • z) :
    ∑ i : V, z i = 0 := by
  classical
  let M := W - completeConsensus V
  have hJ_mul_M : completeConsensus V * M = 0 := by
    simp [M, mul_sub, completeConsensus_mul_of_transpose_mulVec_one hW2,
      completeConsensus_mul_self]
  have hJℂ_mul :
      (completeConsensus V).map Complex.ofRealHom * M.map Complex.ofRealHom = 0 := by
    change (RingHom.mapMatrix (m := V) Complex.ofRealHom) (completeConsensus V) *
      (RingHom.mapMatrix (m := V) Complex.ofRealHom) M = 0
    rw [← map_mul, hJ_mul_M, map_zero]
  have hJz : (completeConsensus V).map Complex.ofRealHom *ᵥ z = 0 := by
    have h1 :
        (completeConsensus V).map Complex.ofRealHom *ᵥ (M.map Complex.ofRealHom *ᵥ z) = 0 := by
      rw [mulVec_mulVec, hJℂ_mul, zero_mulVec]
    rw [hz_eig, mulVec_smul] at h1
    exact (smul_eq_zero.mp h1).resolve_left hμ_ne
  have hne_card : ((Fintype.card V : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  obtain ⟨i₀⟩ := ‹Nonempty V›
  have hi0 := congr_fun hJz i₀
  simp only [mulVec, dotProduct, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    completeConsensus_apply, Complex.ofReal_inv, ← Finset.mul_sum, Pi.zero_apply] at hi0
  exact (mul_eq_zero.mp hi0).resolve_left (inv_ne_zero hne_card)

private lemma exists_real_comb_of_complex_sum_eq_zero {V : Type*} [Fintype V]
    {z : V → ℂ} (hz_ne : z ≠ 0) (hsum_z : ∑ i : V, z i = 0) :
    ∃ (v₀ : V → ℝ) (α₀ β₀ : ℂ), v₀ ≠ 0 ∧ consensusVec v₀ = 0 ∧ α₀ ≠ 0 ∧
      α₀ • z + β₀ • star z = fun i ↦ (v₀ i : ℂ) := by
  let u : V → ℝ := fun i ↦ (z i).re
  let v : V → ℝ := fun i ↦ (z i).im
  have hsum_u : ∑ i : V, u i = 0 := by simpa [u, Complex.re_sum] using congrArg Complex.re hsum_z
  have hsum_v : ∑ i : V, v i = 0 := by simpa [v, Complex.im_sum] using congrArg Complex.im hsum_z
  have huv_ne : u ≠ 0 ∨ v ≠ 0 := by
    by_contra hboth
    push Not at hboth
    exact hz_ne (funext fun i ↦ Complex.ext (congr_fun hboth.1 i) (congr_fun hboth.2 i))
  let v₀ : V → ℝ := if u = 0 then v else u
  have hv₀_ne0 : v₀ ≠ 0 := by
    dsimp only [v₀]
    split_ifs with hu
    · exact huv_ne.resolve_left (not_not.mpr hu)
    · exact hu
  have hcons_v₀ : consensusVec v₀ = 0 := by
    ext i
    dsimp only [v₀]
    split_ifs <;> simp [consensusVec_apply, hsum_u, hsum_v]
  let α₀ : ℂ := if u = 0 then -Complex.I * (2 : ℂ)⁻¹ else (2 : ℂ)⁻¹
  let β₀ : ℂ := if u = 0 then Complex.I * (2 : ℂ)⁻¹ else (2 : ℂ)⁻¹
  have hα₀_ne : α₀ ≠ 0 := by dsimp only [α₀]; split_ifs <;> simp [Complex.I_ne_zero]
  have ha_re : ((-Complex.I * (2 : ℂ)⁻¹) : ℂ).re = 0 := by simp
  have ha_im : ((-Complex.I * (2 : ℂ)⁻¹) : ℂ).im = -(2 : ℝ)⁻¹ := by simp
  have hb_re : ((Complex.I * (2 : ℂ)⁻¹) : ℂ).re = 0 := by simp
  have hb_im : ((Complex.I * (2 : ℂ)⁻¹) : ℂ).im = (2 : ℝ)⁻¹ := by simp
  have hh_re : ((2 : ℂ)⁻¹ : ℂ).re = (2 : ℝ)⁻¹ := by simp
  have hh_im : ((2 : ℂ)⁻¹ : ℂ).im = 0 := by simp
  have hv₀ℂ_eq : α₀ • z + β₀ • star z = fun i ↦ (v₀ i : ℂ) := by
    ext i
    dsimp only [v₀, α₀, β₀]
    split_ifs
    · apply Complex.ext
      · simp only [Pi.add_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul, Complex.add_re,
          Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
          ha_re, ha_im, hb_re, hb_im]
        dsimp only [v]
        ring
      · simp only [Pi.add_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul, Complex.add_im,
          Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.ofReal_im,
          ha_re, ha_im, hb_re, hb_im]
        ring
    · apply Complex.ext
      · simp only [Pi.add_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul, Complex.add_re,
          Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
          hh_re, hh_im]
        dsimp only [u]
        ring
      · simp only [Pi.add_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul, Complex.add_im,
          Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.ofReal_im,
          hh_re, hh_im]
        ring
  exact ⟨v₀, α₀, β₀, hv₀_ne0, hcons_v₀, hα₀_ne, hv₀ℂ_eq⟩

private lemma exists_pos_mul_norm_pow_le_norm_pow_mulVec {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) {μ : ℂ} {z : V → ℂ} (hz_ne : z ≠ 0)
    (hz_eig : M.map Complex.ofRealHom *ᵥ z = μ • z)
    {v₀ : V → ℝ} (hv₀_ne0 : v₀ ≠ 0) {α₀ β₀ : ℂ} (hα₀_ne : α₀ ≠ 0)
    (hv₀ℂ_eq : α₀ • z + β₀ • star z = fun i ↦ (v₀ i : ℂ)) :
    ∃ c_low : ℝ, 0 < c_low ∧ ∀ t : ℕ, c_low * ‖μ‖ ^ t ≤ ‖WithLp.toLp 2 ((M ^ t) *ᵥ v₀)‖ := by
  let Mℂ : Matrix V V ℂ := M.map Complex.ofRealHom
  let v₀ℂ : V → ℂ := fun i ↦ (v₀ i : ℂ)
  have hv₀ℂ' : α₀ • z + β₀ • star z = v₀ℂ := hv₀ℂ_eq
  have hconj_eig : Mℂ *ᵥ star z = star μ • star z := by
    ext i
    simpa [Mℂ, mulVec, dotProduct, map_sum] using congrArg star (congr_fun hz_eig i)
  have hpow_v₀ℂ : ∀ t : ℕ,
      (Mℂ ^ t) *ᵥ v₀ℂ = (α₀ * μ ^ t) • z + (β₀ * (star μ) ^ t) • star z := fun t ↦ by
    rw [← hv₀ℂ', mulVec_add, mulVec_smul, mulVec_smul, mulVec_pow_of_eig hz_eig t,
      mulVec_pow_of_eig hconj_eig t, smul_smul, smul_smul]
  by_cases hconj : μ = star μ
  · refine ⟨‖WithLp.toLp 2 v₀‖, norm_toLp_pos_of_ne_zero hv₀_ne0, fun t ↦ ?_⟩
    have heq_t : (Mℂ ^ t) *ᵥ v₀ℂ = (μ ^ t) • v₀ℂ := by
      rw [hpow_v₀ℂ t, ← hconj, ← hv₀ℂ']
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hs : WithLp.toLp 2 ((μ ^ t) • v₀ℂ) = (μ ^ t) • WithLp.toLp 2 v₀ℂ := rfl
    have hnorm_eq : ‖WithLp.toLp 2 ((M ^ t) *ᵥ v₀)‖ = ‖μ‖ ^ t * ‖WithLp.toLp 2 v₀‖ := by
      rw [← norm_toLp_ofReal, ← map_ofRealHom_pow_mulVec M v₀ t, heq_t, hs, norm_smul,
        Complex.norm_pow, norm_toLp_ofReal]
    rw [hnorm_eq, mul_comm]
  · obtain ⟨c_low, hc_pos, hc_le⟩ :=
      exists_pos_norm_lower_bound_pair Mℂ hconj hz_ne hz_eig hconj_eig hα₀_ne
    refine ⟨c_low, hc_pos, fun t ↦ ?_⟩
    rw [← norm_toLp_ofReal, ← map_ofRealHom_pow_mulVec M v₀ t, hpow_v₀ℂ t]
    exact hc_le t

private lemma exists_vec_consensusAsymptoticRate_eq_of_pos {V : Type*} [Fintype V]
    [DecidableEq V] (hcard : 2 ≤ Fintype.card V) {W : Matrix V V ℝ}
    (hW1 : (W *ᵥ fun _ ↦ (1 : ℝ)) = fun _ ↦ (1 : ℝ))
    (hW2 : (Wᵀ *ᵥ fun _ ↦ (1 : ℝ)) = fun _ ↦ (1 : ℝ))
    (hpos : 0 < (W - completeConsensus V).realSpectralRadius) :
    ∃ v₀ : V → ℝ, v₀ ≠ consensusVec v₀ ∧
      consensusAsymptoticRate W v₀ = (W - completeConsensus V).realSpectralRadius := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let M := W - completeConsensus V
  -- Step 1: Pick a complex eigenpair `(μ, z)` of `M` achieving `‖μ‖ = M.realSpectralRadius > 0`.
  obtain ⟨μ, z, hμ_norm, hz_ne, hz_eig⟩ := exists_complex_eigenvector_norm_eq_realSpectralRadius M
  have hμ_ne : μ ≠ 0 := norm_pos_iff.mp (hμ_norm.symm ▸ hpos)
  -- Step 2: Show `∑ i, z i = 0` and build a nonzero mean-zero real combination `v₀` of `z, star z`.
  have hsum_z := sum_eq_zero_of_eigenvector_sub_completeConsensus hW2 hμ_ne hz_eig
  obtain ⟨v₀, α₀, β₀, hv₀_ne0, hcons_v₀, hα₀_ne, hv₀ℂ_eq⟩ :=
    exists_real_comb_of_complex_sum_eq_zero hz_ne hsum_z
  have hv₀_ne : v₀ ≠ consensusVec v₀ := by rwa [hcons_v₀]
  -- Step 3: Establish the geometric lower bound `c_low * ‖μ‖ ^ t ≤ ‖(M ^ t) *ᵥ v₀‖₂`.
  obtain ⟨c_low, hc_low_pos, hc_low_le⟩ :=
    exists_pos_mul_norm_pow_le_norm_pow_mulVec M hz_ne hz_eig hv₀_ne0 hα₀_ne hv₀ℂ_eq
  -- Step 4: Squeeze the $t$-th root limit to `M.realSpectralRadius` and match the consensus rate.
  obtain ⟨L', _, hL'_le, htend_L'⟩ := exists_tendsto_norm_pow_mulVec_rpow M v₀
  have hspec_le_L' : M.realSpectralRadius ≤ L' := by
    have hlow_tend :
        Tendsto (fun t : ℕ ↦ c_low ^ (1 / (t : ℝ)) * ‖μ‖) atTop
          (nhds M.realSpectralRadius) := by
      simpa [one_mul, hμ_norm] using (tendsto_const_rpow_one_div hc_low_pos).mul_const ‖μ‖
    refine le_of_tendsto_of_tendsto hlow_tend htend_L' ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
    have hμ_rpow : (‖μ‖ ^ t) ^ (1 / (t : ℝ)) = ‖μ‖ := by
      rw [← Real.rpow_natCast ‖μ‖ t, ← Real.rpow_mul (norm_nonneg μ),
        mul_one_div_cancel ht_pos.ne', Real.rpow_one]
    calc c_low ^ (1 / (t : ℝ)) * ‖μ‖
        = (c_low * ‖μ‖ ^ t) ^ (1 / (t : ℝ)) := by
            rw [Real.mul_rpow hc_low_pos.le (pow_nonneg (norm_nonneg μ) t), hμ_rpow]
      _ ≤ ‖WithLp.toLp 2 ((M ^ t) *ᵥ v₀)‖ ^ (1 / (t : ℝ)) :=
            Real.rpow_le_rpow (by positivity) (hc_low_le t) (by positivity)
  have hL'_eq : L' = M.realSpectralRadius := le_antisymm hL'_le hspec_le_L'
  rw [hL'_eq] at htend_L'
  refine ⟨v₀, hv₀_ne, ?_⟩
  let c₀ : ℝ := ‖WithLp.toLp 2 (v₀ - consensusVec v₀)‖
  have hc₀_pos : 0 < c₀ := norm_toLp_pos_of_ne_zero (sub_ne_zero.mpr hv₀_ne)
  have hmul := htend_L'.mul (tendsto_const_rpow_one_div (inv_pos.mpr hc₀_pos))
  rw [mul_one] at hmul
  have htend_rate : Tendsto (fun t : ℕ ↦ (‖WithLp.toLp 2 ((W ^ t) *ᵥ v₀ - consensusVec v₀)‖ /
      ‖WithLp.toLp 2 (v₀ - consensusVec v₀)‖) ^ (1 / (t : ℝ)))
      atTop (nhds M.realSpectralRadius) := by
    refine hmul.congr fun t ↦ ?_
    rw [← Real.mul_rpow (norm_nonneg _) (inv_nonneg.mpr hc₀_pos.le), ← div_eq_mul_inv,
      mulVec_pow_sub_consensusVec hW1 hW2 v₀ t]
    simp only [c₀, M, hcons_v₀, sub_zero]
  exact tendsto_nhds_unique (tendsto_consensusAsymptoticRate hW1 hW2 hv₀_ne) htend_rate

/-- **Exact asymptotic consensus convergence rate**: when `2 ≤ Fintype.card V`, `W *ᵥ 1 = 1`, and
`Wᵀ *ᵥ 1 = 1`, the supremum of `consensusAsymptoticRate W v₀` over all non-consensus initial
vectors `v₀ ≠ consensusVec v₀` equals `(W - completeConsensus V).realSpectralRadius`. -/
theorem sSup_consensusAsymptoticRate_eq_realSpectralRadius {V : Type*} [Fintype V]
    [DecidableEq V] (hcard : 2 ≤ Fintype.card V) {W : Matrix V V ℝ}
    (hW1 : (W *ᵥ fun _ ↦ (1 : ℝ)) = fun _ ↦ (1 : ℝ))
    (hW2 : (Wᵀ *ᵥ fun _ ↦ (1 : ℝ)) = fun _ ↦ (1 : ℝ)) :
    sSup ((consensusAsymptoticRate W) '' { v₀ : V → ℝ | v₀ ≠ consensusVec v₀ }) =
      (W - completeConsensus V).realSpectralRadius := by
  have hne_set := consensusAsymptoticRate_image_nonempty hcard W
  have hbdd := consensusAsymptoticRate_image_bddAbove hW1 hW2
  refine le_antisymm (csSup_le hne_set fun _ ⟨_, hv₀, h⟩ ↦
    h ▸ consensusAsymptoticRate_le_realSpectralRadius hW1 hW2 hv₀) ?_
  rcases ((W - completeConsensus V).realSpectralRadius_nonneg).eq_or_lt with h0 | hpos
  · obtain ⟨_, v₀, hv₀, rfl⟩ := hne_set
    exact h0 ▸ (consensusAsymptoticRate_nonneg_of_ne hW1 hW2 hv₀).trans
      (le_csSup hbdd ⟨v₀, hv₀, rfl⟩)
  · obtain ⟨v₀, hv₀, heq⟩ := exists_vec_consensusAsymptoticRate_eq_of_pos hcard hW1 hW2 hpos
    exact heq ▸ le_csSup hbdd ⟨v₀, hv₀, rfl⟩

/-! ### 5. Finite-Dimensional Consensus Benchmarks -/

/-- The uniform averaging projector `completeConsensus (Fin 3)` is a consensus matrix with
worst-case asymptotic convergence rate `0`. -/
theorem isConsensusMatrix_completeConsensus_finThree :
    (completeConsensus (Fin 3)).IsConsensusMatrix ∧
      sSup ((consensusAsymptoticRate (completeConsensus (Fin 3))) ''
        { v₀ : Fin 3 → ℝ | v₀ ≠ consensusVec v₀ }) = 0 := by
  have hW1 : (completeConsensus (Fin 3) *ᵥ fun _ ↦ (1 : ℝ)) = fun _ ↦ (1 : ℝ) :=
    completeConsensus_mulVec_one
  have hW2 : ((completeConsensus (Fin 3))ᵀ *ᵥ fun _ ↦ (1 : ℝ)) = fun _ ↦ (1 : ℝ) := by
    rw [transpose_completeConsensus]
    exact completeConsensus_mulVec_one
  have hrad0 : (completeConsensus (Fin 3) - completeConsensus (Fin 3)).realSpectralRadius = 0 := by
    rw [sub_self, realSpectralRadius_def]
    have hmap0 :
        ((0 : Matrix (Fin 3) (Fin 3) ℝ).map Complex.ofRealHom : Matrix (Fin 3) (Fin 3) ℂ) = 0 :=
      (RingHom.mapMatrix (m := Fin 3) Complex.ofRealHom).map_zero
    rw [hmap0, spectralRadius_zero, ENNReal.toReal_zero]
  refine ⟨⟨hW1, hW2, hrad0 ▸ zero_lt_one⟩, ?_⟩
  rw [sSup_consensusAsymptoticRate_eq_realSpectralRadius (by decide) hW1 hW2, hrad0]

/-- The $2 \times 2$ identity matrix preserves row and column all-ones vectors yet fails
`IsConsensusMatrix` and has worst-case asymptotic rate `1`. -/
theorem not_isConsensusMatrix_one_finTwo :
    ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ fun _ ↦ (1 : ℝ)) = (fun _ ↦ (1 : ℝ)) ∧
      ((1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *ᵥ fun _ ↦ (1 : ℝ)) = (fun _ ↦ (1 : ℝ)) ∧
      ¬ (1 : Matrix (Fin 2) (Fin 2) ℝ).IsConsensusMatrix ∧
      sSup ((consensusAsymptoticRate (1 : Matrix (Fin 2) (Fin 2) ℝ)) ''
        { v₀ : Fin 2 → ℝ | v₀ ≠ consensusVec v₀ }) = 1 := by
  have hW1 : ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ fun _ ↦ (1 : ℝ)) = fun _ ↦ (1 : ℝ) :=
    one_mulVec _
  have hW2 : ((1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *ᵥ fun _ ↦ (1 : ℝ)) = (fun _ ↦ (1 : ℝ)) := by
    rw [transpose_one, one_mulVec]
  -- Step 1: Compute `‖I₂ - J₂‖₁ = 1` and deduce `ρ(I₂ - J₂) = 1` via idempotence + Gelfand.
  have hl1 : ((1 : Matrix (Fin 2) (Fin 2) ℝ) - completeConsensus (Fin 2)).l1OpNorm = 1 := by
    rw [l1OpNorm_eq_sup_sum]
    have hcol : ∀ j : Fin 2,
        (∑ i : Fin 2,
          ‖((1 : Matrix (Fin 2) (Fin 2) ℝ) - completeConsensus (Fin 2)) i j‖₊) = 1 := by
      intro j
      rw [← NNReal.coe_inj]
      push_cast
      fin_cases j <;>
        simp only [Fin.sum_univ_two, Matrix.sub_apply, Matrix.one_apply, completeConsensus_apply,
          Fin.isValue, Real.norm_eq_abs] <;>
        norm_num
    simp_rw [hcol]
    rw [Finset.sup_const Finset.univ_nonempty (1 : ℝ≥0), NNReal.coe_one]
  have hrad1 :
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) - completeConsensus (Fin 2)).realSpectralRadius = 1 := by
    have htend := tendsto_l1OpNorm_pow_one_div_realSpectralRadius
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) - completeConsensus (Fin 2))
    have hev : ∀ᶠ k : ℕ in atTop,
        ((((1 : Matrix (Fin 2) (Fin 2) ℝ) - completeConsensus (Fin 2)) ^ k).l1OpNorm) ^
          (1 / (k : ℝ)) = 1 := by
      filter_upwards [eventually_ge_atTop 1] with k hk
      rw [pow_sub_completeConsensus hW1 hW2 hk, one_pow, hl1, Real.one_rpow]
    exact tendsto_nhds_unique htend (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
  -- Step 2: Conclude `¬ IsConsensusMatrix I₂` and supremum rate `1`.
  refine ⟨hW1, hW2, fun hcons ↦ ?_, ?_⟩
  · have hlt := hcons.realSpectralRadius_lt_one
    linarith
  · rw [sSup_consensusAsymptoticRate_eq_realSpectralRadius (by decide) hW1 hW2, hrad1]

end AsymptoticRate

end Matrix
