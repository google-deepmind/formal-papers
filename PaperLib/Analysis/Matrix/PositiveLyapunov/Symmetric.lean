/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.PositiveLyapunov.Basic
public import TauCeti.Analysis.Matrix.L2OpNorm

import PaperLib.Analysis.ODE.RouthHurwitz
import PaperLib.Optimization.Control.Controllability.Gramian
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Tactic.TFAE
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Damm–Benner Generalized Lyapunov Stability on Hermitian and Symmetric Cones

This module establishes the cone-positivity and order-unit machinery for Hermitian matrices over
any `RCLike` field `𝕜` (`ℝ` or `ℂ`) and deduces **Damm's five-way equivalence on real symmetric
matrices (`Matrix.tfae_positiveLyapunov_sym`)** together with the reusable Hermitian stability
theorems (`Matrix.isHurwitzOp_add_of_posDef_dissipation_herm`,
`Matrix.spectralRadius_lt_one_of_posDef_dissipation_herm`) that drive both the symmetric theorem
and the complex-Hermitian Kraus transfer.

## Main declarations

- `Matrix.hermSubmodule`, `Matrix.isClosed_hermSubmodule`, `Matrix.hermLyapunovCLM`.
- `Matrix.isHurwitzOp_hermLyapunovCLM_of_isHurwitzStable`,
  `Matrix.isHurwitzOp_add_of_posDef_dissipation_herm`,
  `Matrix.spectralRadius_lt_one_of_posDef_dissipation_herm`.
- `Matrix.posDef_neg_integral_of_isControllable`,
  `Matrix.neumann_series_generalizedLyapunov_sym`,
  `Matrix.tfae_positiveLyapunov_sym`.

## References

* Heike Faßbender, Serkan Gugercin, Till Peters, *Bilinear Quadratic Output Systems and Balanced
  Truncation*, arXiv:2507.03684 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Topology
open scoped ComplexOrder ENNReal InnerProductSpace Matrix

namespace Matrix

open scoped Matrix.Norms.L2Operator in
/-- Real normed algebra structure on `Matrix n n 𝕜` (via `Matrix.l2OpNormedAlgebraReal`)
for the Euclidean `ℓ²` operator norm over any `RCLike` scalar field `𝕜`. -/
local instance hermL2OpNormedAlgebraReal {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜] :
    NormedAlgebra ℝ (Matrix n n 𝕜) :=
  Matrix.l2OpNormedAlgebraReal

/-! ### 1. Lie–Trotter Cone Invariance and Order-Unit Operator Bounds -/

section ConeAndOrderUnit

open scoped Matrix.Norms.L2Operator

private lemma norm_exp_sub_one_sub_le {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] (x : A) : ‖NormedSpace.exp x - (1 + x)‖ ≤ ‖x‖ ^ 2 * Real.exp ‖x‖ := by
  let : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ _
  have hs := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) x).summable
  have hsum := hs.sum_add_tsum_nat_add 2
  rw [(NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) x).tsum_eq,
    show ∑ k ∈ Finset.range 2, (k.factorial⁻¹ : ℝ) • x ^ k = 1 + x by
      simp [Finset.sum_range_succ]] at hsum
  have hmaj : Summable (fun k : ℕ ↦ ‖x‖ ^ 2 * (‖x‖ ^ k / (k.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial ‖x‖).mul_left (‖x‖ ^ 2)
  have hterm : ∀ k : ℕ, ‖((k + 2).factorial⁻¹ : ℝ) • x ^ (k + 2)‖ ≤
      ‖x‖ ^ 2 * (‖x‖ ^ k / (k.factorial : ℝ)) := fun k ↦ by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hfac : (k.factorial : ℝ) ≤ ((k + 2).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega)
    exact (mul_le_mul (inv_anti₀ (by positivity) hfac) (norm_pow_le' x (Nat.succ_pos _))
      (norm_nonneg _) (by positivity)).trans_eq (by rw [pow_succ, pow_succ]; ring)
  have htail_norm : Summable (fun k : ℕ ↦ ‖((k + 2).factorial⁻¹ : ℝ) • x ^ (k + 2)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hmaj
  rw [sub_eq_of_eq_add' hsum.symm]
  refine (norm_tsum_le_tsum_norm htail_norm).trans
    ((Summable.tsum_le_tsum hterm htail_norm hmaj).trans_eq ?_)
  rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

private lemma exp_add_mem_cone_of_nonneg {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {K : Set F} (hK_closed : IsClosed K) (hK_zero : 0 ∈ K)
    (hK_add : ∀ x ∈ K, ∀ y ∈ K, x + y ∈ K) (hK_smul : ∀ c : ℝ, 0 ≤ c → ∀ x ∈ K, c • x ∈ K)
    {U V : F →L[ℝ] F} (hU : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ K, NormedSpace.exp (t • U) x ∈ K)
    (hV : ∀ x ∈ K, V x ∈ K) {t : ℝ} (ht : 0 ≤ t) {x₀ : F} (hx₀ : x₀ ∈ K) :
    NormedSpace.exp (t • (U + V)) x₀ ∈ K := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simpa using hx₀
  let : NormedAlgebra ℚ (F →L[ℝ] F) := .restrictScalars ℚ ℝ _
  have hV_exp : ∀ s : ℝ, 0 ≤ s → ∀ x ∈ K, NormedSpace.exp (s • V) x ∈ K := fun s hs x hx ↦ by
    have hpow : ∀ k : ℕ, ((k.factorial⁻¹ : ℝ) • (s • V) ^ k) x ∈ K := fun k ↦ by
      have hVk : (V ^ k) x ∈ K := by
        induction k with
        | zero => simpa using hx
        | succ k ih =>
          rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]; exact hV _ ih
      rw [smul_pow, smul_smul, smul_apply]; exact hK_smul _ (by positivity) _ hVk
    exact hK_closed.mem_of_tendsto ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (s • V)).mapL
      (ContinuousLinearMap.apply ℝ F x)).tendsto_sum_nat
      (Eventually.of_forall fun N ↦ by
        induction N with
        | zero => simpa using hK_zero
        | succ N ih => rw [Finset.sum_range_succ]; exact hK_add _ ih _ (hpow N))
  let A_k : ℕ → (F →L[ℝ] F) := fun k ↦
    NormedSpace.exp ((t / (k + 1 : ℝ)) • U) * NormedSpace.exp ((t / (k + 1 : ℝ)) • V)
  let B_k : ℕ → (F →L[ℝ] F) := fun k ↦ NormedSpace.exp ((t / (k + 1 : ℝ)) • (U + V))
  have hAk_mem : ∀ k : ℕ, (A_k k ^ (k + 1)) x₀ ∈ K := fun k ↦ by
    have hk_step : ∀ y ∈ K, A_k k y ∈ K := fun y hy ↦ by
      dsimp only [A_k]; rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
      exact hU _ (by positivity) _ (hV_exp _ (by positivity) y hy)
    suffices ∀ m : ℕ, (A_k k ^ m) x₀ ∈ K from this (k + 1)
    intro m; induction m with
    | zero => simpa using hx₀
    | succ m ih =>
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
      exact hk_step _ ih
  have hBk_pow : ∀ k : ℕ, B_k k ^ (k + 1) = NormedSpace.exp (t • (U + V)) := fun k ↦ by
    dsimp only [B_k]
    rw [← NormedSpace.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 1; congr 1; push_cast; field_simp
  have hpow_diff : ∀ {P Q : F →L[ℝ] F} {r : ℝ} (_hr : 1 ≤ r) (_hP : ‖P‖ ≤ r) (_hQ : ‖Q‖ ≤ r)
      (m : ℕ), ‖P ^ m - Q ^ m‖ ≤ (m : ℝ) * r ^ m * ‖P - Q‖ := fun {P Q r} hr hP hQ m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have heq : P ^ (m + 1) - Q ^ (m + 1) = (P - Q) * P ^ m + Q * (P ^ m - Q ^ m) := by
        rw [pow_succ', pow_succ']; noncomm_ring
      have hPm : ‖P ^ m‖ ≤ r ^ m := by
        cases m with
        | zero =>
          simpa only [pow_zero, ContinuousLinearMap.one_def] using ContinuousLinearMap.norm_id_le
        | succ m =>
          exact (norm_pow_le' P (Nat.succ_pos m)).trans (pow_le_pow_left₀ (norm_nonneg P) hP _)
      have h1 : ‖(P - Q) * P ^ m‖ ≤ r ^ (m + 1) * ‖P - Q‖ :=
        (norm_mul_le _ _).trans <| by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right
            (hPm.trans (le_mul_of_one_le_right (by positivity) hr)) (norm_nonneg _)
      have h2 : ‖Q * (P ^ m - Q ^ m)‖ ≤ (m : ℝ) * r ^ (m + 1) * ‖P - Q‖ :=
        (norm_mul_le _ _).trans <| (mul_le_mul hQ ih (norm_nonneg _) (by positivity)).trans_eq
          (by rw [pow_succ']; ring)
      rw [heq]; refine (norm_add_le _ _).trans ?_; push_cast; linarith
  let M : ℝ := Real.exp (t * (‖U‖ + ‖V‖))
  let C_tot : ℝ := Real.exp (t * ‖U‖) * ‖U‖ ^ 2 * Real.exp (t * ‖V‖) +
    (1 + t * ‖U‖) * Real.exp (t * ‖V‖) * ‖V‖ ^ 2 +
    ‖U‖ * ‖V‖ + Real.exp (t * (‖U‖ + ‖V‖)) * ‖U + V‖ ^ 2
  have hstep_diff : ∀ k : ℕ, ‖A_k k - B_k k‖ ≤ C_tot * (t / (k + 1 : ℝ)) ^ 2 := fun k ↦ by
    let h : ℝ := t / (k + 1 : ℝ)
    have hh0 : 0 ≤ h := by positivity
    have hht : h ≤ t := div_le_self ht (by linarith)
    have hbd (W : F →L[ℝ] F) (R : ℝ) (hR : ‖W‖ ≤ R) :
        ‖NormedSpace.exp (h • W) - (1 + h • W)‖ ≤ (‖W‖ ^ 2 * Real.exp (t * R)) * h ^ 2 := by
      refine (norm_exp_sub_one_sub_le (h • W)).trans ?_
      rw [norm_smul, Real.norm_of_nonneg hh0]
      exact (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul hht hR (norm_nonneg W) ht)) (sq_nonneg _)).trans_eq
        (by ring)
    have hnV : ‖NormedSpace.exp (h • V)‖ ≤ Real.exp (t * ‖V‖) :=
      (TauCeti.norm_exp_le_exp_norm ContinuousLinearMap.norm_id_le _).trans <| Real.exp_le_exp.mpr
        (by rw [norm_smul, Real.norm_of_nonneg hh0]
            exact mul_le_mul_of_nonneg_right hht (norm_nonneg V))
    have hn1U : ‖(1 : F →L[ℝ] F) + h • U‖ ≤ 1 + t * ‖U‖ :=
      (norm_add_le _ _).trans <| add_le_add ContinuousLinearMap.norm_id_le
        (by rw [norm_smul, Real.norm_of_nonneg hh0]
            exact mul_le_mul_of_nonneg_right hht (norm_nonneg U))
    have hsplit : A_k k - B_k k =
        (NormedSpace.exp (h • U) - (1 + h • U)) * NormedSpace.exp (h • V) +
        (1 + h • U) * (NormedSpace.exp (h • V) - (1 + h • V)) + (h ^ 2) • (U * V) -
        (NormedSpace.exp (h • (U + V)) - (1 + h • (U + V))) := by
      dsimp only [A_k, B_k, h]
      have hlin : (1 + h • U) * (1 + h • V) = (1 + h • (U + V)) + (h ^ 2) • (U * V) := by
        rw [mul_add, add_mul, add_mul, one_mul, mul_one, one_mul, smul_add, smul_mul_smul_comm, sq]
        abel
      calc NormedSpace.exp (h • U) * NormedSpace.exp (h • V) - NormedSpace.exp (h • (U + V))
          = (NormedSpace.exp (h • U) - (1 + h • U)) * NormedSpace.exp (h • V) +
            (1 + h • U) * (NormedSpace.exp (h • V) - (1 + h • V)) +
            (1 + h • U) * (1 + h • V) - NormedSpace.exp (h • (U + V)) := by noncomm_ring
        _ = _ := by rw [hlin]; abel
    have h_quad : ‖(h ^ 2) • (U * V)‖ ≤ ‖U‖ * ‖V‖ * h ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (sq_nonneg h)]
      exact (mul_le_mul_of_nonneg_left (norm_mul_le U V) (sq_nonneg h)).trans_eq (by ring)
    rw [hsplit]
    refine (norm_sub_le _ _).trans <| (add_le_add ((norm_add_le _ _).trans <|
      add_le_add ((norm_add_le _ _).trans <| add_le_add
        ((norm_mul_le _ _).trans
          (mul_le_mul (hbd U ‖U‖ le_rfl) hnV (norm_nonneg _) (by positivity)))
        ((norm_mul_le _ _).trans
          (mul_le_mul hn1U (hbd V ‖V‖ le_rfl) (norm_nonneg _) (by positivity))))
        h_quad) (hbd (U + V) (‖U‖ + ‖V‖) (norm_add_le U V))).trans_eq ?_
    change _ = C_tot * h ^ 2; dsimp only [C_tot]; ring
  have hlim : Tendsto (fun k : ℕ ↦ (A_k k ^ (k + 1)) x₀) atTop
      (𝓝 (NormedSpace.exp (t • (U + V)) x₀)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      ((tendsto_const_div_atTop_nhds_zero_nat (M * C_tot * t ^ 2 * ‖x₀‖)).comp
        (tendsto_add_atTop_nat 1))
    let r : ℝ := Real.exp ((t / (k + 1 : ℝ)) * (‖U‖ + ‖V‖))
    have hA_le : ‖A_k k‖ ≤ r := (norm_mul_le _ _).trans <| by
      have hn (W : F →L[ℝ] F) : ‖NormedSpace.exp ((t / (k + 1 : ℝ)) • W)‖ ≤
          Real.exp ((t / (k + 1 : ℝ)) * ‖W‖) :=
        (TauCeti.norm_exp_le_exp_norm ContinuousLinearMap.norm_id_le _).trans <|
          Real.exp_le_exp.mpr (by rw [norm_smul, Real.norm_of_nonneg (by positivity)])
      exact (mul_le_mul (hn U) (hn V) (norm_nonneg _) (Real.exp_nonneg _)).trans_eq
        (by rw [← Real.exp_add]; congr 1; ring)
    have hB_le : ‖B_k k‖ ≤ r :=
      (TauCeti.norm_exp_le_exp_norm ContinuousLinearMap.norm_id_le _).trans <|
        Real.exp_le_exp.mpr (by
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (norm_add_le U V) (by positivity))
    have hr_pow : r ^ (k + 1) = M := by
      dsimp [r, M]; rw [← Real.exp_natCast_mul]; congr 1; push_cast; field_simp
    calc ‖(A_k k ^ (k + 1)) x₀ - NormedSpace.exp (t • (U + V)) x₀‖
        = ‖(A_k k ^ (k + 1) - B_k k ^ (k + 1)) x₀‖ := by rw [← hBk_pow k]; rfl
      _ ≤ ‖A_k k ^ (k + 1) - B_k k ^ (k + 1)‖ * ‖x₀‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ((k + 1 : ℝ) * r ^ (k + 1) * ‖A_k k - B_k k‖) * ‖x₀‖ :=
          mul_le_mul_of_nonneg_right
            (by simpa using hpow_diff (Real.one_le_exp (by positivity)) hA_le hB_le (k + 1))
            (norm_nonneg _)
      _ ≤ ((k + 1 : ℝ) * M * (C_tot * (t / (k + 1 : ℝ)) ^ 2)) * ‖x₀‖ := by
          rw [hr_pow]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hstep_diff k) (by positivity)) (norm_nonneg _)
      _ = M * C_tot * t ^ 2 * ‖x₀‖ / ((k + 1 : ℕ) : ℝ) := by push_cast; field_simp
  exact hK_closed.mem_of_tendsto hlim (Eventually.of_forall hAk_mem)

private lemma posDef_exists_pos_smul_one_le {n 𝕜 : Type*} [Finite n] [DecidableEq n] [Nonempty n]
    [RCLike 𝕜] {X : Matrix n n 𝕜} (hX : X.PosDef) :
    ∃ a : ℝ, 0 < a ∧ (X - (a : 𝕜) • (1 : Matrix n n 𝕜)).PosSemidef := by
  have := Fintype.ofFinite n
  let U : Matrix n n 𝕜 := (hX.isHermitian.eigenvectorUnitary : Matrix n n 𝕜)
  let d : n → ℝ := hX.isHermitian.eigenvalues
  let a : ℝ := Finset.univ.inf' Finset.univ_nonempty d
  have hU_mul : U * Uᴴ = 1 := Unitary.coe_mul_star_self hX.isHermitian.eigenvectorUnitary
  have hspec : X = U * diagonal (RCLike.ofReal ∘ d) * Uᴴ := by
    simpa [U, d, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hX.isHermitian.spectral_theorem
  refine ⟨a, (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hX.eigenvalues_pos i, ?_⟩
  have h1 : (a : 𝕜) • (1 : Matrix n n 𝕜) = U * diagonal (fun _ : n ↦ (a : 𝕜)) * Uᴴ := by
    rw [← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU_mul]
  rw [show X - (a : 𝕜) • (1 : Matrix n n 𝕜) = U * diagonal (fun i : n ↦ ((d i - a : ℝ) : 𝕜)) * Uᴴ by
    rw [hspec, h1, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2; ext i j; by_cases hij : i = j <;> simp [hij]]
  exact (PosSemidef.diagonal fun i ↦ RCLike.ofReal_nonneg.mpr
    (sub_nonneg.mpr (Finset.inf'_le d (Finset.mem_univ i)))).mul_mul_conjTranspose_same U

private lemma isHermitian_norm_smul_one_sandwich {n 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [RCLike 𝕜] {H : Matrix n n 𝕜} (hH : H.IsHermitian) :
    ((‖H‖ : 𝕜) • (1 : Matrix n n 𝕜) - H).PosSemidef ∧
      ((‖H‖ : 𝕜) • (1 : Matrix n n 𝕜) + H).PosSemidef := by
  have hquad : ∀ v : n → 𝕜, |RCLike.re (star v ⬝ᵥ H *ᵥ v)| ≤ ‖H‖ * RCLike.re (star v ⬝ᵥ v) :=
    fun v ↦ by
      let x : EuclideanSpace 𝕜 n := WithLp.toLp 2 v
      have hinner : star v ⬝ᵥ H *ᵥ v = ⟪x, Matrix.toEuclideanCLM (𝕜 := 𝕜) H x⟫_𝕜 := by
        simp [x, PiLp.inner_apply, dotProduct, RCLike.inner_apply, mul_comm]
      have hnorm_sq : RCLike.re (star v ⬝ᵥ v) = ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [x, dotProduct, Pi.star_apply, RCLike.star_def, map_sum, RCLike.conj_mul,
          ← RCLike.ofReal_pow, RCLike.ofReal_re]
      rw [hinner, hnorm_sq]
      exact (RCLike.abs_re_le_norm _).trans <| (norm_inner_le_norm _ _).trans <|
        (mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mulVec H x) (norm_nonneg _)).trans_eq (by ring)
  have h1 : ((‖H‖ : 𝕜) • (1 : Matrix n n 𝕜) - H).IsHermitian :=
    (isHermitian_one.smul
      (IsSelfAdjoint.of_nonneg (RCLike.ofReal_nonneg.mpr (norm_nonneg H)))).sub hH
  have h2 : ((‖H‖ : 𝕜) • (1 : Matrix n n 𝕜) + H).IsHermitian :=
    (isHermitian_one.smul
      (IsSelfAdjoint.of_nonneg (RCLike.ofReal_nonneg.mpr (norm_nonneg H)))).add hH
  refine ⟨PosSemidef.of_dotProduct_mulVec_nonneg h1 fun v ↦ RCLike.nonneg_iff.mpr ⟨?_,
      RCLike.conj_eq_iff_im.mp (h1.star_dotProduct_mulVec_comm v v)⟩,
    PosSemidef.of_dotProduct_mulVec_nonneg h2 fun v ↦ RCLike.nonneg_iff.mpr ⟨?_,
      RCLike.conj_eq_iff_im.mp (h2.star_dotProduct_mulVec_comm v v)⟩⟩
  · simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, map_sub, smul_eq_mul, RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im,
      zero_mul, sub_zero, sub_nonneg]
    exact (le_abs_self _).trans (hquad v)
  · simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
      dotProduct_smul, map_add, smul_eq_mul, RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im,
      zero_mul, sub_zero]
    linarith [(abs_le.mp (hquad v)).1]

private lemma posDef_exists_pos_smul_le {n 𝕜 : Type*} [Finite n] [Nonempty n]
    [RCLike 𝕜] {X Y : Matrix n n 𝕜} (hX : X.PosDef) (hY : Y.PosDef) :
    ∃ ε : ℝ, 0 < ε ∧ (Y - (ε : 𝕜) • X).PosSemidef := by
  classical
  have := Fintype.ofFinite n
  obtain ⟨aY, haY, hYa⟩ := posDef_exists_pos_smul_one_le hY
  let bX : ℝ := ‖X‖ + 1
  have hbX : bX ≠ 0 := by positivity
  have hXb : ((bX : 𝕜) • (1 : Matrix n n 𝕜) - X).PosSemidef := by
    rw [show (bX : 𝕜) • (1 : Matrix n n 𝕜) - X = ((‖X‖ : 𝕜) • (1 : Matrix n n 𝕜) - X) + 1 by
      dsimp [bX]; rw [RCLike.ofReal_add, RCLike.ofReal_one, add_smul, one_smul]; abel]
    exact (isHermitian_norm_smul_one_sandwich hX.isHermitian).1.add PosSemidef.one
  let ε : ℝ := aY / bX
  have hε : 0 < ε := div_pos haY (by positivity)
  refine ⟨ε, hε, ?_⟩
  have hsplit : Y - (ε : 𝕜) • X = (Y - (aY : 𝕜) • 1) + ε • ((bX : 𝕜) • 1 - X) := by
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜) ε, smul_sub, smul_smul, ← RCLike.ofReal_mul,
      show ε * bX = aY by dsimp [ε]; field_simp]; abel
  rw [hsplit]; exact hYa.add (hXb.smul hε.le)

private lemma isHermitian_l2_opNorm_le_of_posSemidef_sandwich {n 𝕜 : Type*} [Fintype n]
    [DecidableEq n] [RCLike 𝕜] {H M : Matrix n n 𝕜} (hH : H.IsHermitian)
    (h1 : (M - H).PosSemidef) (h2 : (M + H).PosSemidef) : ‖H‖ ≤ ‖M‖ := by
  rcases isEmpty_or_nonempty n with hne | hne
  · simp [Subsingleton.elim H 0]
  let U : Matrix n n 𝕜 := (hH.eigenvectorUnitary : Matrix n n 𝕜)
  let d : n → ℝ := hH.eigenvalues
  have hU_mul' : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hU_norm : ‖U‖ ≤ 1 := by
    have hsq : ‖U‖ * ‖U‖ ≤ 1 := by
      rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hU_mul']; exact Matrix.l2_opNorm_one_le
    nlinarith [norm_nonneg U]
  have hUh_norm : ‖Uᴴ‖ ≤ 1 := by rwa [Matrix.l2_opNorm_conjTranspose]
  have hspec : H = U * diagonal (RCLike.ofReal ∘ d) * Uᴴ := by
    simpa [U, d, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hH.spectral_theorem
  have hH_le : ‖H‖ ≤ ‖(RCLike.ofReal ∘ d : n → 𝕜)‖ := by
    have hdiag : ‖(diagonal (RCLike.ofReal ∘ d) : Matrix n n 𝕜)‖ = ‖(RCLike.ofReal ∘ d : n → 𝕜)‖ :=
      Matrix.l2_opNorm_diagonal (RCLike.ofReal ∘ d : n → 𝕜)
    rw [hspec, ← hdiag]
    calc ‖U * diagonal (RCLike.ofReal ∘ d) * Uᴴ‖
        ≤ ‖U‖ * ‖(diagonal (RCLike.ofReal ∘ d) : Matrix n n 𝕜)‖ * ‖Uᴴ‖ :=
          (Matrix.l2_opNorm_mul _ _).trans
            (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
      _ ≤ 1 * ‖(diagonal (RCLike.ofReal ∘ d) : Matrix n n 𝕜)‖ * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hU_norm (norm_nonneg _)) hUh_norm
            (norm_nonneg _) (by positivity)
      _ = ‖(diagonal (RCLike.ofReal ∘ d) : Matrix n n 𝕜)‖ := by ring
  refine hH_le.trans ((pi_norm_le_iff_of_nonneg (norm_nonneg M)).mpr fun i ↦ ?_)
  let ei : n → 𝕜 := Pi.single i 1; let v : n → 𝕜 := U *ᵥ ei
  have hv_norm : ‖WithLp.toLp 2 v‖ = 1 := by
    have hdot : star v ⬝ᵥ v = 1 := by
      calc star v ⬝ᵥ v = star ei ⬝ᵥ (Uᴴ * U) *ᵥ ei := by
            simp [v, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
        _ = 1 := by rw [hU_mul', Matrix.one_mulVec]; simp [ei]
    have hsq : ‖WithLp.toLp 2 v‖ ^ 2 = RCLike.re (star v ⬝ᵥ v) := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [dotProduct, Pi.star_apply, RCLike.star_def, map_sum, RCLike.conj_mul,
        ← RCLike.ofReal_pow, RCLike.ofReal_re]
    rw [hdot, RCLike.one_re] at hsq; nlinarith [norm_nonneg (WithLp.toLp 2 v)]
  have hvH : star v ⬝ᵥ H *ᵥ v = (d i : 𝕜) := by
    have hUhv : Uᴴ *ᵥ v = ei := by rw [Matrix.mulVec_mulVec, hU_mul', Matrix.one_mulVec]
    have h1 : H *ᵥ v = U *ᵥ (diagonal (RCLike.ofReal ∘ d) *ᵥ ei) := by
      rw [hspec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hUhv]
    calc star v ⬝ᵥ H *ᵥ v
        = star (U *ᵥ ei) ⬝ᵥ (U *ᵥ (diagonal (RCLike.ofReal ∘ d) *ᵥ ei)) := by rw [h1]
      _ = star ei ⬝ᵥ (diagonal (RCLike.ofReal ∘ d) *ᵥ ei) := by
            rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hU_mul',
              Matrix.vecMul_one]
      _ = (d i : 𝕜) := by simp [ei]
  have hM_le : RCLike.re (star v ⬝ᵥ M *ᵥ v) ≤ ‖M‖ := by
    have hid : star v ⬝ᵥ M *ᵥ v =
        ⟪WithLp.toLp 2 v, Matrix.toEuclideanCLM (𝕜 := 𝕜) M (WithLp.toLp 2 v)⟫_𝕜 := by
      simp [PiLp.inner_apply, dotProduct, RCLike.inner_apply, mul_comm]
    rw [hid]
    refine (RCLike.re_le_norm _).trans <| (norm_inner_le_norm _ _).trans ?_
    rw [hv_norm, one_mul, ← Matrix.l2_opNorm_toEuclideanCLM]
    simpa [hv_norm] using ContinuousLinearMap.le_opNorm
      (Matrix.toEuclideanCLM (𝕜 := 𝕜) M) (WithLp.toLp 2 v)
  have h1v := h1.re_dotProduct_nonneg v; have h2v := h2.re_dotProduct_nonneg v
  rw [Matrix.sub_mulVec, dotProduct_sub, map_sub, hvH, RCLike.ofReal_re] at h1v
  rw [Matrix.add_mulVec, dotProduct_add, map_add, hvH, RCLike.ofReal_re] at h2v
  simpa [Function.comp_apply, RCLike.norm_ofReal] using abs_le.mpr ⟨by linarith, by linarith⟩

/-- The real closed submodule `{H : Matrix n n 𝕜 | H.IsHermitian}` for `[RCLike 𝕜]`. -/
def hermSubmodule (n 𝕜 : Type*) [RCLike 𝕜] : Submodule ℝ (Matrix n n 𝕜) where
  carrier := {H | H.IsHermitian}
  add_mem' ha hb := ha.add hb
  zero_mem' := isHermitian_zero
  smul_mem' c _ ha := by
    rw [Set.mem_ofPred_eq, RCLike.real_smul_eq_coe_smul (K := 𝕜) c]
    exact ha.smul (by simp [IsSelfAdjoint])

theorem isClosed_hermSubmodule (n 𝕜 : Type*) [RCLike 𝕜] :
    IsClosed (hermSubmodule n 𝕜 : Set (Matrix n n 𝕜)) :=
  isClosed_eq continuous_id.matrix_conjTranspose continuous_id

private def hermProjCLM {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜] :
    Matrix n n 𝕜 →L[ℝ] hermSubmodule n 𝕜 where
  toFun M := ⟨(1 / 2 : ℝ) • (M + Mᴴ), by
    change ((1 / 2 : ℝ) • (M + Mᴴ)).IsHermitian
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    exact (by rw [IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose,
      add_comm] : (M + Mᴴ).IsHermitian).smul (by simp [IsSelfAdjoint])⟩
  map_add' M N := Subtype.ext <| by
    change (1 / 2 : ℝ) • (M + N + (M + N)ᴴ) = (1 / 2 : ℝ) • (M + Mᴴ) + (1 / 2 : ℝ) • (N + Nᴴ)
    rw [Matrix.conjTranspose_add, ← smul_add]; congr 1; abel
  map_smul' c M := Subtype.ext <| by
    change (1 / 2 : ℝ) • (c • M + (c • M)ᴴ) = c • (1 / 2 : ℝ) • (M + Mᴴ)
    rw [Matrix.conjTranspose_smul, star_trivial, ← smul_add, smul_comm]
  cont := Continuous.subtype_mk
    (Continuous.const_smul (continuous_id.add continuous_id.matrix_conjTranspose) (1 / 2 : ℝ)) _

private lemma hermProjCLM_coe {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
    (H : hermSubmodule n 𝕜) : hermProjCLM H.val = H := Subtype.ext <| by
  change (1 / 2 : ℝ) • (H.val + H.valᴴ) =
      H.val; rw [H.property.eq, ← two_smul ℝ, smul_smul]; norm_num

private lemma herm_opNorm_le_of_posDef_orderUnit {n 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [RCLike 𝕜] {T : hermSubmodule n 𝕜 →L[ℝ] hermSubmodule n 𝕜}
    (hT_pos : ∀ M : hermSubmodule n 𝕜, M.val.PosSemidef → (T M).val.PosSemidef)
    {X : hermSubmodule n 𝕜} {aX : ℝ} (haX_pos : 0 < aX)
    (haX_le : (X.val - (aX : 𝕜) • (1 : Matrix n n 𝕜)).PosSemidef) {r : ℝ} (hr : 0 ≤ r)
    (hTX : (r • X - T X).val.PosSemidef) :
    ‖T‖ ≤ aX⁻¹ * ‖X.val‖ * r := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun Z ↦ ?_
  have hZ_sand := isHermitian_norm_smul_one_sandwich Z.property
  let cZ : ℝ := aX⁻¹ * ‖Z.val‖; have hcZ_nn : 0 ≤ cZ := by positivity
  have hZ_up : (cZ • X - Z).val.PosSemidef := by
    have hde : cZ • X.val - Z.val = cZ • (X.val - (aX : 𝕜) • 1) + ((‖Z.val‖ : 𝕜) • 1 - Z.val) := by
      rw [RCLike.real_smul_eq_coe_smul (K := 𝕜) cZ, RCLike.real_smul_eq_coe_smul (K := 𝕜) cZ,
        smul_sub, smul_smul, ← RCLike.ofReal_mul, show cZ * aX = ‖Z.val‖ by dsimp [cZ]; field_simp]
      abel
    change (cZ • X.val - Z.val).PosSemidef; rw [hde]; exact (haX_le.smul hcZ_nn).add hZ_sand.1
  have hZ_lo : (cZ • X + Z).val.PosSemidef := by
    have hde : cZ • X.val + Z.val = cZ • (X.val - (aX : 𝕜) • 1) + ((‖Z.val‖ : 𝕜) • 1 + Z.val) := by
      rw [RCLike.real_smul_eq_coe_smul (K := 𝕜) cZ, RCLike.real_smul_eq_coe_smul (K := 𝕜) cZ,
        smul_sub, smul_smul, ← RCLike.ofReal_mul, show cZ * aX = ‖Z.val‖ by dsimp [cZ]; field_simp]
      abel
    change (cZ • X.val + Z.val).PosSemidef; rw [hde]; exact (haX_le.smul hcZ_nn).add hZ_sand.2
  have hTZ_up : (cZ • r • X.val - (T Z).val).PosSemidef := by
    rw [show cZ • r • X.val - (T Z).val = (T (cZ • X - Z)).val + cZ • (r • X - T X).val by
      simp only [map_sub, map_smul, Submodule.coe_sub, Submodule.coe_smul, smul_sub]; abel]
    exact (hT_pos _ hZ_up).add (hTX.smul hcZ_nn)
  have hTZ_lo : (cZ • r • X.val + (T Z).val).PosSemidef := by
    rw [show cZ • r • X.val + (T Z).val = (T (cZ • X + Z)).val + cZ • (r • X - T X).val by
      simp only [map_add, map_smul, Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul,
        smul_sub]; abel]
    exact (hT_pos _ hZ_lo).add (hTX.smul hcZ_nn)
  refine (isHermitian_l2_opNorm_le_of_posSemidef_sandwich (T Z).property hTZ_up hTZ_lo).trans_eq ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hcZ_nn, Real.norm_of_nonneg hr]; dsimp [cZ]; ring

end ConeAndOrderUnit

/-! ### 2. Unified Hermitian Stability Theorems over `[RCLike 𝕜]` -/

section HermitianStability

open scoped Matrix.Norms.L2Operator MatrixOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The real-linear Lyapunov operator `H ↦ A_𝕜 * H + H * A_𝕜ᴴ` on `hermSubmodule n 𝕜`. -/
def hermLyapunovCLM (𝕜 : Type*) [RCLike 𝕜] (A : Matrix n n ℝ) :
    hermSubmodule n 𝕜 →L[ℝ] hermSubmodule n 𝕜 where
  toFun H := ⟨A.map (algebraMap ℝ 𝕜) * H.val + H.val * (A.map (algebraMap ℝ 𝕜))ᴴ, by
    change (A.map (algebraMap ℝ 𝕜) * H.val + H.val * (A.map (algebraMap ℝ 𝕜))ᴴ).IsHermitian
    rw [IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, H.property.eq, add_comm]⟩
  map_add' X Y := Subtype.ext <| by
    change A.map (algebraMap ℝ 𝕜) * (X.val + Y.val) + (X.val +
        Y.val) * (A.map (algebraMap ℝ 𝕜))ᴴ = _
    rw [Matrix.mul_add, Matrix.add_mul]; exact add_add_add_comm _ _ _ _
  map_smul' c X := Subtype.ext <| by
    change A.map (algebraMap ℝ 𝕜) * (c • X.val) + (c • X.val) * (A.map (algebraMap ℝ 𝕜))ᴴ =
      c • (A.map (algebraMap ℝ 𝕜) * X.val + X.val * (A.map (algebraMap ℝ 𝕜))ᴴ)
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜) c, Matrix.mul_smul, Matrix.smul_mul, ← smul_add,
      ← RCLike.real_smul_eq_coe_smul (K := 𝕜) c]
  cont := by
    let A𝕜 : Matrix n n 𝕜 := A.map (algebraMap ℝ 𝕜)
    exact Continuous.subtype_mk ((continuous_const.mul continuous_subtypeVal).add
      (continuous_subtypeVal.mul continuous_const)) _

private lemma exp_smul_hermLyapunovCLM_apply {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix n n ℝ) (H : hermSubmodule n 𝕜) {t : ℝ} (ht : 0 ≤ t) :
    (NormedSpace.exp (t • hermLyapunovCLM 𝕜 A) H).val =
      ((NormedSpace.exp (t • A)).map (algebraMap ℝ 𝕜)) * H.val *
        ((NormedSpace.exp (t • A)).map (algebraMap ℝ 𝕜))ᴴ := by
  have : CompleteSpace (hermSubmodule n 𝕜) := (isClosed_hermSubmodule n 𝕜).completeSpace_coe
  let A𝕜 : Matrix n n 𝕜 := A.map (algebraMap ℝ 𝕜)
  have hexp_map (B : Matrix n n ℝ) (s : ℝ) : (NormedSpace.exp (s • B)).map (algebraMap ℝ 𝕜) =
      NormedSpace.exp (s • B.map (algebraMap ℝ 𝕜)) := by
    let : NormedAlgebra ℚ (Matrix n n ℝ) := .restrictScalars ℚ ℝ _
    let : NormedAlgebra ℚ (Matrix n n 𝕜) := .restrictScalars ℚ ℝ _
    let φ : Matrix n n ℝ →ₐ[ℝ] Matrix n n 𝕜 :=
      { toFun := fun M ↦ M.map (algebraMap ℝ 𝕜)
        map_one' := by ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
        map_mul' := fun M N ↦ by ext i j; simp [Matrix.mul_apply]
        map_zero' := by ext i j; simp
        map_add' := fun M N ↦ by ext i j; simp
        commutes' := fun r ↦ by
          ext i j; by_cases h : i = j <;> simp [Algebra.algebraMap_eq_smul_one, h] }
    have hcont : Continuous φ := continuous_id.matrix_map RCLike.continuous_ofReal
    have hmap := NormedSpace.map_exp φ hcont (s • B)
    simpa [φ] using hmap
  have hconj_exp (s : ℝ) : (NormedSpace.exp (s • A𝕜))ᴴ = NormedSpace.exp (s • A𝕜ᴴ) := by
    rw [← hexp_map A s,
      show A𝕜ᴴ = Aᵀ.map (algebraMap ℝ 𝕜) by ext i j; simp [A𝕜, Matrix.conjTranspose_apply],
      ← hexp_map Aᵀ s, ← Matrix.transpose_smul, Matrix.exp_transpose]
    ext i j; simp [Matrix.conjTranspose_apply]
  let z : ℝ → hermSubmodule n 𝕜 := fun s ↦
    ⟨NormedSpace.exp (s • A𝕜) * H.val * (NormedSpace.exp (s • A𝕜))ᴴ, by
      change (NormedSpace.exp (s • A𝕜) * H.val * (NormedSpace.exp (s • A𝕜))ᴴ).IsHermitian
      rw [IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, H.property.eq, Matrix.mul_assoc]⟩
  have hz_cont : Continuous z := by
    let : NormedAlgebra ℚ (Matrix n n 𝕜) := .restrictScalars ℚ ℝ _
    exact Continuous.subtype_mk (((NormedSpace.exp_continuous.comp
      (continuous_id.smul continuous_const)).mul continuous_const).mul
      ((NormedSpace.exp_continuous.comp
        (continuous_id.smul continuous_const)).matrix_conjTranspose)) _
  have hz_deriv : ∀ s ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt z (hermLyapunovCLM 𝕜 A (z s)) (Set.Ici s) s := fun s _ ↦ by
    let : NormedAlgebra ℚ (Matrix n n 𝕜) := .restrictScalars ℚ ℝ _
    have hL : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (r • A𝕜))
        (A𝕜 * NormedSpace.exp (s • A𝕜)) s := hasDerivAt_exp_smul_const' A𝕜 s
    have hR : HasDerivAt (fun r : ℝ ↦ (NormedSpace.exp (r • A𝕜))ᴴ)
        ((NormedSpace.exp (s • A𝕜))ᴴ * A𝕜ᴴ) s := by
      simpa only [← hconj_exp] using hasDerivAt_exp_smul_const A𝕜ᴴ s
    have hval : HasDerivAt (fun r : ℝ ↦ (z r).val) (hermLyapunovCLM 𝕜 A (z s)).val s := by
      refine ((hL.mul_const H.val).mul hR).congr_deriv ?_
      change A𝕜 * NormedSpace.exp (s • A𝕜) * H.val * (NormedSpace.exp (s • A𝕜))ᴴ +
        NormedSpace.exp (s • A𝕜) * H.val * ((NormedSpace.exp (s • A𝕜))ᴴ * A𝕜ᴴ) =
        A𝕜 * (NormedSpace.exp (s • A𝕜) * H.val * (NormedSpace.exp (s • A𝕜))ᴴ) +
        NormedSpace.exp (s • A𝕜) * H.val * (NormedSpace.exp (s • A𝕜))ᴴ * A𝕜ᴴ
      simp only [Matrix.mul_assoc]
    have hsub : HasDerivAt z (hermLyapunovCLM 𝕜 A (z s)) s := by
      rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_subtype_rng]
      simpa only [Function.comp_def, Submodule.coe_smul, Submodule.coe_sub] using
        hasDerivAt_iff_tendsto_slope_zero.mp hval
    exact hsub.hasDerivWithinAt
  have heq := congrArg Subtype.val
    (ContinuousLinearMap.eq_exp_smul_apply_of_hasDerivWithinAt hz_cont.continuousOn hz_deriv ht)
  simpa [z, A𝕜, hexp_map A t] using heq.symm

private lemma exp_add_herm_posSemidef {𝕜 : Type*} [RCLike 𝕜] {A : Matrix n n ℝ}
    {Φ : hermSubmodule n 𝕜 →L[ℝ] hermSubmodule n 𝕜}
    (hΦ : ∀ M : hermSubmodule n 𝕜, M.val.PosSemidef → (Φ M).val.PosSemidef)
    {t : ℝ} (ht : 0 ≤ t) {X : hermSubmodule n 𝕜} (hX : X.val.PosSemidef) :
    (NormedSpace.exp (t • (hermLyapunovCLM 𝕜 A + Φ)) X).val.PosSemidef ∧
        (1 : Matrix n n ℝ) = 1 := by
  refine ⟨?_, rfl⟩
  have : CompleteSpace (hermSubmodule n 𝕜) := (isClosed_hermSubmodule n 𝕜).completeSpace_coe
  let K : Set (hermSubmodule n 𝕜) := {M | M.val.PosSemidef}
  exact exp_add_mem_cone_of_nonneg (K := K)
    (_root_.isClosed_setOfPred_posSemidef.preimage continuous_subtypeVal)
    PosSemidef.zero (fun _ hx _ hy ↦ hx.add hy)
    (fun c hc M hM ↦ show (c • M.val).PosSemidef from hM.smul hc)
    (fun s hs M hM ↦ by
      change (NormedSpace.exp (s • hermLyapunovCLM 𝕜 A) M).val.PosSemidef
      rw [exp_smul_hermLyapunovCLM_apply A M hs]; exact hM.mul_mul_conjTranspose_same _)
    (fun M hM ↦ hΦ M hM) ht hX

private lemma posSemidef_setIntegral_herm {𝕜 : Type*} [RCLike 𝕜]
    {g : ℝ → hermSubmodule n 𝕜} {s : Set ℝ} (hs : MeasurableSet s) (hg_int : IntegrableOn g s)
    (hg_psd : ∀ t ∈ s, (g t).val.PosSemidef) : (∫ t in s, g t).val.PosSemidef := by
  have : CompleteSpace (hermSubmodule n 𝕜) := (isClosed_hermSubmodule n 𝕜).completeSpace_coe
  let Q (v : n → 𝕜) : hermSubmodule n 𝕜 →L[ℝ] ℝ :=
    { toFun := fun M ↦ RCLike.re (star v ⬝ᵥ M.val *ᵥ v)
      map_add' := fun M N ↦ by
        change RCLike.re (star v ⬝ᵥ (M.val + N.val) *ᵥ v) = _
        rw [Matrix.add_mulVec, dotProduct_add, map_add]
      map_smul' := fun c M ↦ by
        change RCLike.re (star v ⬝ᵥ (c • M.val) *ᵥ v) = _
        rw [RCLike.real_smul_eq_coe_smul (K := 𝕜) c, Matrix.smul_mulVec, dotProduct_smul,
          smul_eq_mul, RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im, zero_mul, sub_zero,
          RingHom.id_apply, smul_eq_mul]
      cont := RCLike.continuous_re.comp (Continuous.dotProduct continuous_const
        (continuous_subtypeVal.matrix_mulVec continuous_const)) }
  refine PosSemidef.of_dotProduct_mulVec_nonneg
      (∫ t in s, g t).property fun v ↦ RCLike.nonneg_iff.mpr
    ⟨?_, RCLike.conj_eq_iff_im.mp ((∫ t in s, g t).property.star_dotProduct_mulVec_comm v v)⟩
  change 0 ≤ Q v (∫ t in s, g t)
  rw [← (Q v).integral_comp_comm hg_int]
  exact setIntegral_nonneg hs fun t ht ↦ (hg_psd t ht).re_dotProduct_nonneg v

/-- For Hurwitz-stable `A`, `hermLyapunovCLM 𝕜 A` is a Hurwitz operator on `hermSubmodule n 𝕜`. -/
theorem isHurwitzOp_hermLyapunovCLM_of_isHurwitzStable {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) :
    IsHurwitzOp (hermLyapunovCLM 𝕜 A) := by
  obtain ⟨K, α, hK, hα, hdecay⟩ := hA.exists_l2_opNorm_exp_smul_le
  let cmatL : Matrix n n ℝ →L[ℝ] Matrix n n 𝕜 :=
    { toFun := fun M ↦ M.map (algebraMap ℝ 𝕜)
      map_add' := fun M N ↦ by ext i j; simp
      map_smul' := fun c M ↦ by ext i j; simp
      cont := continuous_id.matrix_map RCLike.continuous_ofReal }
  refine isHurwitzOp_of_exp_decay (K := ‖cmatL‖ ^ 2 * K ^ 2) (α := 2 * α) (by positivity)
    fun t ht ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun H ↦ ?_
  change ‖(NormedSpace.exp (t • hermLyapunovCLM 𝕜 A) H).val‖ ≤ _
  rw [exp_smul_hermLyapunovCLM_apply A H ht]
  have hn1 : ‖cmatL (NormedSpace.exp (t • A))‖ ≤ ‖cmatL‖ * (K * Real.exp (-α * t)) :=
    (cmatL.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hdecay t ht) (norm_nonneg _))
  have hexp2 : Real.exp (-α * t) * Real.exp (-α * t) = Real.exp (-(2 * α) * t) := by
    rw [← Real.exp_add]; congr 1; ring
  calc ‖cmatL (NormedSpace.exp (t • A)) * H.val * (cmatL (NormedSpace.exp (t • A)))ᴴ‖
      ≤ ‖cmatL (NormedSpace.exp (t • A))‖ * ‖H.val‖ * ‖(cmatL (NormedSpace.exp (t • A)))ᴴ‖ :=
        (Matrix.l2_opNorm_mul _ _).trans
          (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
    _ = ‖cmatL (NormedSpace.exp (t • A))‖ * ‖H.val‖ * ‖cmatL (NormedSpace.exp (t • A))‖ := by
        rw [Matrix.l2_opNorm_conjTranspose]
    _ ≤ (‖cmatL‖ * (K * Real.exp (-α * t))) * ‖H.val‖ * (‖cmatL‖ * (K * Real.exp (-α * t))) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hn1 (norm_nonneg _)) hn1 (norm_nonneg _)
          (by positivity)
    _ = ‖cmatL‖ ^ 2 * K ^ 2 * Real.exp (-(2 * α) * t) * ‖H.val‖ := by rw [← hexp2]; ring

private lemma neg_ringInverse_hermLyapunovCLM_eq_integral {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) (H : hermSubmodule n 𝕜) :
    -(Ring.inverse (hermLyapunovCLM 𝕜 A) H) =
      ∫ t in Set.Ici (0 : ℝ), NormedSpace.exp (t • hermLyapunovCLM 𝕜 A) H := by
  have : CompleteSpace (hermSubmodule n 𝕜) := (isClosed_hermSubmodule n 𝕜).completeSpace_coe
  let L := hermLyapunovCLM 𝕜 A
  have hL_hur : IsHurwitzOp L := isHurwitzOp_hermLyapunovCLM_of_isHurwitzStable hA
  obtain ⟨K, α, hK, hα, hdecay⟩ := hL_hur.exists_exp_decay
  let f : ℝ → hermSubmodule n 𝕜 := fun t ↦ NormedSpace.exp (t • L) H
  have hf_cont : Continuous f :=
    (differentiable_exp_smul_const ℝ L).continuous.clm_apply continuous_const
  have hf_int : IntegrableOn f (Set.Ici (0 : ℝ)) :=
    ((integrableOn_Ici_iff_integrableOn_Ioi).mpr
      ((integrableOn_exp_mul_Ioi (a := -α) (neg_lt_zero.mpr hα) 0).const_mul (K * ‖H‖))).mono'
      hf_cont.aestronglyMeasurable (by
        filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
        calc ‖f t‖ ≤ ‖NormedSpace.exp (t • L)‖ * ‖H‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (K * ‖H‖) * Real.exp (-α * t) := by
              have := mul_le_mul_of_nonneg_right (hdecay t ht) (norm_nonneg H); linarith)
  have hlim_int : Tendsto (fun b : ℝ ↦ ∫ t in (0 : ℝ)..b, f t) atTop
      (𝓝 (∫ t in Set.Ici (0 : ℝ), f t)) := by
    rw [integral_Ici_eq_integral_Ioi]
    exact intervalIntegral_tendsto_integral_Ioi 0
      ((integrableOn_Ici_iff_integrableOn_Ioi).mp hf_int) tendsto_id
  have hftc : ∀ b : ℝ, L (∫ t in (0 : ℝ)..b, f t) = f b - H := fun b ↦ by
    have hcomm := L.intervalIntegral_comp_comm (hf_cont.intervalIntegrable (μ := volume) 0 b)
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) b, HasDerivAt f (L (f s)) s := fun s _ ↦ by
      let : NormedAlgebra ℚ (hermSubmodule n 𝕜 →L[ℝ] hermSubmodule n 𝕜) := .restrictScalars ℚ ℝ _
      simpa [f, mul_apply_eq_comp] using
        (hasDerivAt_exp_smul_const' L s).clm_apply (hasDerivAt_const s H)
    rw [← hcomm, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((L.continuous.comp hf_cont).intervalIntegrable 0 b)]; simp [f]
  have hf_lim : Tendsto f atTop (𝓝 0) :=
    squeeze_zero_norm' (a := fun t : ℝ ↦ K * Real.exp (-α * t) * ‖H‖)
      (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
          exact (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (hdecay t ht) (norm_nonneg _)))
      (by simpa [mul_zero, zero_mul] using ((Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα))).const_mul K).mul_const ‖H‖)
  have hLA := tendsto_nhds_unique ((L.continuous.continuousAt.tendsto.comp hlim_int).congr hftc)
    (by simpa [zero_sub] using hf_lim.sub tendsto_const_nhds)
  have hinv := congrArg (fun g : hermSubmodule n 𝕜 →L[ℝ] hermSubmodule n 𝕜 ↦
      g (-(∫ t in Set.Ici (0 : ℝ), f t))) (Ring.inverse_mul_cancel L hL_hur.isUnit)
  simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, one_apply_eq_self,
    map_neg, hLA, neg_neg] at hinv
  rw [hinv, neg_neg]

/-- **Hermitian Hurwitz criterion**: if `Φ` preserves `PosSemidef` on `hermSubmodule n 𝕜` and
`hermLyapunovCLM 𝕜 A X + Φ X = -Y` with `X, Y > 0`, then `hermLyapunovCLM 𝕜 A + Φ` is Hurwitz. -/
theorem isHurwitzOp_add_of_posDef_dissipation_herm {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix n n ℝ} {Φ : hermSubmodule n 𝕜 →L[ℝ] hermSubmodule n 𝕜}
    (hΦ : ∀ M : hermSubmodule n 𝕜, M.val.PosSemidef → (Φ M).val.PosSemidef)
    {Y X : hermSubmodule n 𝕜} (hY : Y.val.PosDef) (hX : X.val.PosDef)
    (hEq : hermLyapunovCLM 𝕜 A X + Φ X = -Y) :
    IsHurwitzOp (hermLyapunovCLM 𝕜 A + Φ) := by
  have : CompleteSpace (hermSubmodule n 𝕜) := (isClosed_hermSubmodule n 𝕜).completeSpace_coe
  let T : hermSubmodule n 𝕜 →L[ℝ] hermSubmodule n 𝕜 := hermLyapunovCLM 𝕜 A + Φ
  rcases isEmpty_or_nonempty n with hne | hne
  · have : Subsingleton (hermSubmodule n 𝕜) :=
      ⟨fun a b ↦ Subtype.ext (Subsingleton.elim a.val b.val)⟩
    exact isHurwitzOp_of_exp_decay (K := 1) (α := 1) zero_lt_one fun t _ ↦ by
      rw [Subsingleton.elim (NormedSpace.exp (t • T)) 0, norm_zero]; positivity
  obtain ⟨ε, hε, hYε⟩ := posDef_exists_pos_smul_le hX hY
  let A' : Matrix n n ℝ := A + (ε / 2 : ℝ) • 1
  let T' : hermSubmodule n 𝕜 →L[ℝ] hermSubmodule n 𝕜 := T + ε • ContinuousLinearMap.id ℝ _
  have hT'_eq : T' = hermLyapunovCLM 𝕜 A' + Φ := by
    ext M i j
    change (A.map (algebraMap ℝ 𝕜) * M.val + M.val * (A.map (algebraMap ℝ 𝕜))ᴴ) i j +
        (Φ M).val i j +
        ε • M.val i j =
      ((A + (ε / 2 : ℝ) • 1).map (algebraMap ℝ 𝕜) * M.val +
        M.val * ((A + (ε / 2 : ℝ) • 1).map (algebraMap ℝ 𝕜))ᴴ) i j + (Φ M).val i j
    have hmap : (A + (ε / 2 : ℝ) • 1).map (algebraMap ℝ 𝕜) =
        A.map (algebraMap ℝ 𝕜) + ((ε / 2 : ℝ) : 𝕜) • (1 : Matrix n n 𝕜) := by
      ext a b; by_cases h : a = b <;> simp [h]
    rw [hmap, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      RCLike.star_def, RCLike.conj_ofReal, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, RCLike.real_smul_eq_coe_smul (K := 𝕜) ε]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, RCLike.ofReal_div,
      RCLike.ofReal_ofNat]; ring
  have hT_exp_X : ∀ t : ℝ, 0 ≤ t →
      (Real.exp (-ε * t) • X - NormedSpace.exp (t • T) X).val.PosSemidef := fun t ht ↦ by
    let : NormedAlgebra ℚ (hermSubmodule n 𝕜 →L[ℝ] hermSubmodule n 𝕜) := .restrictScalars ℚ ℝ _
    have hexp_mul : NormedSpace.exp (t • T') = Real.exp (ε * t) • NormedSpace.exp (t • T) := by
      have hcomm : Commute (t • T) ((t * ε) • (1 : hermSubmodule n 𝕜 →L[ℝ] _)) :=
        ((Commute.one_right _).smul_left t).smul_right (t * ε)
      have hsplit : t • T' = t • T + (t * ε) • (1 : hermSubmodule n 𝕜 →L[ℝ] _) := by
        dsimp [T']; rw [smul_add, smul_smul, ContinuousLinearMap.one_def]
      rw [hsplit, NormedSpace.exp_add_of_commute hcomm, NormedSpace.exp_real_smul_one,
        mul_comm t ε, mul_smul_comm, mul_one]
    have hsub : (X - NormedSpace.exp (t • T') X).val.PosSemidef := by
      have hduhamel : X - NormedSpace.exp (t • T') X =
          ∫ s in (0 : ℝ)..t, NormedSpace.exp (s • T') (-T' X) := by
        have hftc := ContinuousLinearMap.exp_smul_apply_sub_eq_intervalIntegral T' t X
        rw [show X - NormedSpace.exp (t • T') X = -(NormedSpace.exp (t • T') X - X) by abel,
          hftc, ← intervalIntegral.integral_neg]
        exact intervalIntegral.integral_congr fun s _ ↦ by simp [map_neg]
      rw [hduhamel, intervalIntegral.integral_of_le ht]
      refine posSemidef_setIntegral_herm measurableSet_Ioc
        (((differentiable_exp_smul_const ℝ T').continuous.clm_apply
          continuous_const).integrableOn_Ioc)
        fun s hs ↦ ?_
      have heq1 : (-T' X).val = Y.val - (ε : 𝕜) • X.val := by
        have hTX : T X = -Y := hEq
        change (-(T X + ε • X)).val = Y.val - (ε : 𝕜) • X.val
        rw [hTX, Submodule.coe_neg, Submodule.coe_add, Submodule.coe_neg, Submodule.coe_smul,
          RCLike.real_smul_eq_coe_smul (K := 𝕜) ε]; abel
      rw [hT'_eq]
      refine (exp_add_herm_posSemidef hΦ hs.1.le ?_).1
      rw [← hT'_eq, heq1]; exact hYε
    have hscale : Real.exp (-ε * t) • X - NormedSpace.exp (t • T) X =
        Real.exp (-ε * t) • (X - NormedSpace.exp (t • T') X) := by
      rw [hexp_mul, smul_apply, smul_sub, smul_smul, ← Real.exp_add]; simp [mul_comm ε t]
    rw [hscale, Submodule.coe_smul]; exact hsub.smul (Real.exp_nonneg _)
  obtain ⟨aX, haX_pos, haX_le⟩ := posDef_exists_pos_smul_one_le hX
  exact isHurwitzOp_of_exp_decay (K := aX⁻¹ * ‖X.val‖) (α := ε) hε fun t ht ↦
    herm_opNorm_le_of_posDef_orderUnit (fun _ hM ↦ (exp_add_herm_posSemidef hΦ ht hM).1)
      haX_pos haX_le (Real.exp_nonneg _) (hT_exp_X t ht)

/-- **Hermitian small-gain spectral-radius criterion**: for Hurwitz-stable `A`, if `Φ` preserves
`PosSemidef` on `hermSubmodule n 𝕜`, `hermLyapunovCLM 𝕜 A X + Φ X = -Y`, `X > 0`, and
`-(Ring.inverse (hermLyapunovCLM 𝕜 A) Y) > 0`, then
`spectralRadius ℂ ((Ring.inverse (hermLyapunovCLM 𝕜 A)).comp Φ).complexify < 1`. -/
theorem spectralRadius_lt_one_of_posDef_dissipation_herm {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    {Φ : hermSubmodule n 𝕜 →L[ℝ] hermSubmodule n 𝕜}
    (hΦ : ∀ M : hermSubmodule n 𝕜, M.val.PosSemidef → (Φ M).val.PosSemidef)
    {Y X : hermSubmodule n 𝕜} (hX : X.val.PosDef)
    (hW : (-(Ring.inverse (hermLyapunovCLM 𝕜 A) Y)).val.PosDef)
    (hEq : hermLyapunovCLM 𝕜 A X + Φ X = -Y) :
    spectralRadius ℂ ((Ring.inverse (hermLyapunovCLM 𝕜 A)).comp Φ).complexify < 1 := by
  have : CompleteSpace (hermSubmodule n 𝕜) := (isClosed_hermSubmodule n 𝕜).completeSpace_coe
  rcases isEmpty_or_nonempty n with hne | hne
  · have h0 : ((Ring.inverse (hermLyapunovCLM 𝕜 A)).comp Φ).complexify = 0 := by
      ext z i j <;> exact isEmptyElim i
    rw [h0, spectralRadius_zero]; exact zero_lt_one
  let L := hermLyapunovCLM 𝕜 A
  let S : hermSubmodule n 𝕜 →L[ℝ] hermSubmodule n 𝕜 := -((Ring.inverse L).comp Φ)
  have hLinv_pos : ∀ M : hermSubmodule n 𝕜, M.val.PosSemidef →
      (-(Ring.inverse L M)).val.PosSemidef :=
    fun M hM ↦ by
      rw [neg_ringInverse_hermLyapunovCLM_eq_integral hA M]
      obtain ⟨K, α, hK, hα, hdecay⟩ :=
        (isHurwitzOp_hermLyapunovCLM_of_isHurwitzStable (𝕜 := 𝕜) hA).exists_exp_decay
      have hf_cont : Continuous fun t : ℝ ↦ NormedSpace.exp (t • L) M :=
        (differentiable_exp_smul_const ℝ L).continuous.clm_apply continuous_const
      have hf_int : IntegrableOn (fun t : ℝ ↦ NormedSpace.exp (t • L) M) (Set.Ici (0 : ℝ)) :=
        ((integrableOn_Ici_iff_integrableOn_Ioi).mpr
          ((integrableOn_exp_mul_Ioi (a := -α) (neg_lt_zero.mpr hα) 0).const_mul (K * ‖M‖))).mono'
          hf_cont.aestronglyMeasurable (by
            filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
            calc ‖NormedSpace.exp (t • L) M‖ ≤ ‖NormedSpace.exp (t • L)‖ * ‖M‖ :=
                  ContinuousLinearMap.le_opNorm _ _
              _ ≤ (K * ‖M‖) * Real.exp (-α * t) := by
                  have := mul_le_mul_of_nonneg_right (hdecay t ht) (norm_nonneg M); linarith)
      exact posSemidef_setIntegral_herm measurableSet_Ici hf_int fun t ht ↦ by
        rw [exp_smul_hermLyapunovCLM_apply A M ht]; exact hM.mul_mul_conjTranspose_same _
  have hS_pos : ∀ M : hermSubmodule n 𝕜, M.val.PosSemidef → (S M).val.PosSemidef :=
    fun M hM ↦ hLinv_pos (Φ M) (hΦ M hM)
  let W : hermSubmodule n 𝕜 := -(Ring.inverse L Y)
  have hSX : X - S X = W := by
    have hinv_eq : Ring.inverse L (L X + Φ X) = Ring.inverse L (-Y) :=
      congrArg (fun Z ↦ Ring.inverse L Z) hEq
    have hLX : Ring.inverse L (L X) = X := by
      simpa [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, one_apply_eq_self] using
        congrArg (fun g : hermSubmodule n 𝕜 →L[ℝ] hermSubmodule n 𝕜 ↦ g X)
          (Ring.inverse_mul_cancel L
            (isHurwitzOp_hermLyapunovCLM_of_isHurwitzStable (𝕜 := 𝕜) hA).isUnit)
    rw [map_add, hLX, map_neg] at hinv_eq
    change X - -(Ring.inverse L (Φ X)) = -(Ring.inverse L Y); rw [sub_neg_eq_add]; exact hinv_eq
  obtain ⟨ε₀, hε₀_pos, hε₀_le⟩ := posDef_exists_pos_smul_le hX hW
  let ε : ℝ := min (1 / 2) ε₀
  have hε_pos : 0 < ε := lt_min (by norm_num) hε₀_pos
  have hε_lt : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hSX_le : ((1 - ε) • X - S X).val.PosSemidef := by
    have h1 : ((1 - ε) • X - S X).val = (W.val - (ε₀ : 𝕜) • X.val) + (ε₀ - ε) • X.val := by
      have hcoe := congrArg Subtype.val hSX; simp only [Submodule.coe_sub] at hcoe
      rw [← hcoe, ← RCLike.real_smul_eq_coe_smul (K := 𝕜) ε₀]; simp [sub_smul]; abel
    rw [h1]; exact hε₀_le.add (hX.posSemidef.smul (sub_nonneg.mpr (min_le_right _ _)))
  have hpow_X : ∀ k : ℕ, ((1 - ε) ^ k • X - (S ^ k) X).val.PosSemidef := fun k ↦ by
    induction k with
    | zero => simp [PosSemidef.zero]
    | succ k ih =>
      have h1 : (1 - ε) ^ (k + 1) • X - (S ^ (k + 1)) X =
          S ((1 - ε) ^ k • X - (S ^ k) X) + (1 - ε) ^ k • ((1 - ε) • X - S X) := by
        rw [pow_succ' S, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, map_sub,
          map_smul, smul_sub, pow_succ (1 - ε), mul_smul]; abel
      rw [h1, Submodule.coe_add, Submodule.coe_smul]
      exact (hS_pos _ ih).add (hSX_le.smul (pow_nonneg (by linarith) k))
  have hSk_pos : ∀ k : ℕ, ∀ M : hermSubmodule n 𝕜, M.val.PosSemidef → ((S ^ k) M).val.PosSemidef :=
    fun k ↦ by
      induction k with
      | zero => intro M hM; simpa using hM
      | succ k ih =>
        intro M hM; rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
        exact hS_pos _ (ih M hM)
  obtain ⟨aX, haX_pos, haX_le⟩ := posDef_exists_pos_smul_one_le hX
  have hgr_S : gelfandRadius S ≤ 1 - ε := gelfandRadius_le_of_bound (by linarith) fun k ↦
    herm_opNorm_le_of_posDef_orderUnit (hSk_pos k) haX_pos haX_le
      (pow_nonneg (by linarith) k) (hpow_X k)
  have hgr_lt : gelfandRadius ((Ring.inverse L).comp Φ) < 1 := by
    have : gelfandRadius S = gelfandRadius ((Ring.inverse L).comp Φ) := gelfandRadius_neg _
    linarith
  rwa [ContinuousLinearMap.spectralRadius_complexify_eq_gelfandRadius, ENNReal.ofReal_lt_one]

end HermitianStability

/-! ### 3. Damm–Benner Five-Way Equivalence on Symmetric Matrices -/

section SymmetricTFAE

open scoped Matrix.Norms.L2Operator MatrixOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

private def quadFormSymCLM (v : n → ℝ) : symMatrixSubmodule n ℝ →L[ℝ] ℝ where
  toFun M := v ⬝ᵥ M.val *ᵥ v
  map_add' M N := by
    change v ⬝ᵥ (M.val + N.val) *ᵥ v = _; rw [Matrix.add_mulVec, dotProduct_add]
  map_smul' c M := by
    change v ⬝ᵥ (c • M.val) *ᵥ v = _; simp [Matrix.smul_mulVec, dotProduct_smul]
  cont := Continuous.dotProduct continuous_const
    (continuous_subtypeVal.matrix_mulVec continuous_const)

private def symToHermRealEquiv :
    symMatrixSubmodule n ℝ ≃L[ℝ] hermSubmodule n ℝ where
  toFun X := ⟨X.val, isHermitian_iff_isSymm.mpr X.property⟩
  invFun H := ⟨H.val, H.property.isSymm⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := Continuous.subtype_mk continuous_subtypeVal _
  continuous_invFun := Continuous.subtype_mk continuous_subtypeVal _

/-- For Hurwitz-stable `A`, `Y ≥ 0`, and `(A, Y)` controllable, the improper Gramian integral
`∫₀^∞ exp(t A) Y exp(t Aᵀ) dt` is positive definite. -/
theorem posDef_neg_integral_of_isControllable {A Y : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    (hY : Y.PosSemidef) (hctrl : A.IsControllable Y) :
    (∫ t in Set.Ici (0 : ℝ), NormedSpace.exp (t • A) * Y * NormedSpace.exp (t • Aᵀ)).PosDef := by
  let B : Matrix n n ℝ := CFC.sqrt Y
  have hB_psd : B.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Y)
  have hBB : B * Bᵀ = Y := by
    rw [show Bᵀ = B from by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
        using hB_psd.isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self Y hY.nonneg
  have hB_ctrl : A.IsControllable B := by
    rw [Matrix.isControllable_iff_isObservable_transpose, Matrix.isObservable_iff_forall_eq_zero]
    have hobs : Aᵀ.IsObservable Y := by
      have h0 := Matrix.isControllable_iff_isObservable_transpose.mp hctrl
      rwa [hY.isHermitian.isSymm.eq] at h0
    refine fun v hv ↦ (Matrix.isObservable_iff_forall_eq_zero.mp hobs) v fun k ↦ ?_
    rw [← hBB, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hv k, Matrix.mulVec_zero]
  simpa [infiniteControllabilityGramian_def, hBB] using
    hA.posDef_infiniteControllabilityGramian hB_ctrl

private lemma isHurwitzStable_of_lyapunov_dissipation {A : Matrix n n ℝ}
    {Φ : symMatrixSubmodule n ℝ →ₗ[ℝ] symMatrixSubmodule n ℝ} (hΦ : IsPositiveSymOp Φ)
    {Y X : symMatrixSubmodule n ℝ} (hY : Y.val.PosSemidef) (hctrl : A.IsControllable Y.val)
    (hX : X.val.PosDef) (heq : lyapunovSymMap A X + Φ X = -Y) : A.IsHurwitzStable := by
  rw [← isHurwitzStable_transpose_iff, isHurwitzStable_iff_forall_eigenvector]
  intro z w hw hMw
  let u : n → ℝ := fun i ↦ (w i).re; let v : n → ℝ := fun i ↦ (w i).im
  have huv : u ≠ 0 ∨ v ≠ 0 := by
    by_contra h; push Not at h; apply hw; ext i
    exact Complex.ext (by simpa [u] using congrFun h.1 i) (by simpa [v] using congrFun h.2 i)
  have hsplit : Aᵀ *ᵥ u = z.re • u - z.im • v ∧ Aᵀ *ᵥ v = z.im • u + z.re • v := by
    constructor <;> ext i
    · simpa [u, v, Matrix.mulVec, dotProduct, Complex.re_sum, Complex.mul_re] using
        congrArg Complex.re (congrFun hMw i)
    · have him := congrArg Complex.im (congrFun hMw i)
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap,
        Pi.smul_apply, smul_eq_mul, Complex.im_sum, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, Pi.add_apply] at him ⊢; linarith [him]
  have hcross : u ⬝ᵥ X.val *ᵥ v = v ⬝ᵥ X.val *ᵥ u := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, X.property.eq, dotProduct_comm]
  have hrate : u ⬝ᵥ X.val *ᵥ (Aᵀ *ᵥ u) + v ⬝ᵥ X.val *ᵥ (Aᵀ *ᵥ v) =
      z.re * (u ⬝ᵥ X.val *ᵥ u + v ⬝ᵥ X.val *ᵥ v) := by
    rw [hsplit.1, hsplit.2, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_sub, dotProduct_add,
      dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, hcross]; ring
  have hdiss : ∀ x : n → ℝ, 2 * (x ⬝ᵥ X.val *ᵥ (Aᵀ *ᵥ x)) =
      -(x ⬝ᵥ Y.val *ᵥ x + x ⬝ᵥ (Φ X).val *ᵥ x) := fun x ↦ by
    have heq_mat : A * X.val + X.val * Aᵀ = -(Y.val + (Φ X).val) := by
      have hcoe := congrArg Subtype.val heq
      simp only [Submodule.coe_add, coe_lyapunovSymMap_apply, Submodule.coe_neg] at hcoe
      exact eq_neg_of_add_eq_zero_left
        (by rw [add_comm Y.val, ← add_assoc, hcoe, neg_add_cancel])
    have hcomm_ax : x ⬝ᵥ (A * X.val) *ᵥ x = x ⬝ᵥ X.val *ᵥ (Aᵀ *ᵥ x) := by
      calc x ⬝ᵥ (A * X.val) *ᵥ x = (Aᵀ *ᵥ x) ⬝ᵥ (X.val *ᵥ x) := by
            rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        _ = x ⬝ᵥ X.val *ᵥ (Aᵀ *ᵥ x) := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, X.property.eq, dotProduct_comm]
    calc 2 * (x ⬝ᵥ X.val *ᵥ (Aᵀ *ᵥ x))
        = x ⬝ᵥ (A * X.val + X.val * Aᵀ) *ᵥ x := by
            rw [Matrix.add_mulVec, dotProduct_add, hcomm_ax, ← Matrix.mulVec_mulVec]; ring
      _ = -(x ⬝ᵥ Y.val *ᵥ x + x ⬝ᵥ (Φ X).val *ᵥ x) := by
            rw [heq_mat, Matrix.neg_mulVec, dotProduct_neg, Matrix.add_mulVec, dotProduct_add]
  have hunnX : 0 ≤ u ⬝ᵥ X.val *ᵥ u := by
    simpa [star_trivial] using hX.posSemidef.dotProduct_mulVec_nonneg u
  have hvnnX : 0 ≤ v ⬝ᵥ X.val *ᵥ v := by
    simpa [star_trivial] using hX.posSemidef.dotProduct_mulVec_nonneg v
  have hE_pos : 0 < u ⬝ᵥ X.val *ᵥ u + v ⬝ᵥ X.val *ᵥ v := by
    rcases huv with hu | hv
    · exact add_pos_of_pos_of_nonneg (by simpa [star_trivial] using hX.dotProduct_mulVec_pos hu)
        hvnnX
    · exact add_pos_of_nonneg_of_pos hunnX
        (by simpa [star_trivial] using hX.dotProduct_mulVec_pos hv)
  have hle_sum : 2 * z.re * (u ⬝ᵥ X.val *ᵥ u + v ⬝ᵥ X.val *ᵥ v) ≤
      -(u ⬝ᵥ Y.val *ᵥ u + v ⬝ᵥ Y.val *ᵥ v) := by
    have hp := hΦ X hX.posSemidef
    linarith [hdiss u, hdiss v, (by simpa [star_trivial] using hp.dotProduct_mulVec_nonneg u :
      0 ≤ u ⬝ᵥ (Φ X).val *ᵥ u), (by simpa [star_trivial] using hp.dotProduct_mulVec_nonneg v :
      0 ≤ v ⬝ᵥ (Φ X).val *ᵥ v)]
  have hunnY : 0 ≤ u ⬝ᵥ Y.val *ᵥ u := by simpa [star_trivial] using hY.dotProduct_mulVec_nonneg u
  have hvnnY : 0 ≤ v ⬝ᵥ Y.val *ᵥ v := by simpa [star_trivial] using hY.dotProduct_mulVec_nonneg v
  refine lt_of_le_of_ne (by nlinarith) fun hz0 ↦ ?_
  rw [hz0, mul_zero, zero_mul] at hle_sum
  have hYu : Y.val *ᵥ u = 0 := hY.dotProduct_mulVec_zero_iff.mp
    (by simpa [star_trivial] using show u ⬝ᵥ Y.val *ᵥ u = 0 by linarith)
  have hYv : Y.val *ᵥ v = 0 := hY.dotProduct_mulVec_zero_iff.mp
    (by simpa [star_trivial] using show v ⬝ᵥ Y.val *ᵥ v = 0 by linarith)
  have hYw : (Y.val.map (algebraMap ℝ ℂ)) *ᵥ w = 0 := by
    ext i; exact Complex.ext
      (by simpa [u, Matrix.mulVec, dotProduct, Complex.re_sum, Complex.mul_re] using congrFun hYu i)
      (by simpa [v, Matrix.mulVec, dotProduct, Complex.im_sum, Complex.mul_im] using congrFun hYv i)
  have hpow_w : ∀ k : ℕ, ((Y.val * Aᵀ ^ k).map (algebraMap ℝ ℂ)) *ᵥ w = 0 := fun k ↦ by
    induction k with
    | zero => simpa [Matrix.mul_one] using hYw
    | succ k ih =>
      have hmap_k : (Y.val * Aᵀ ^ (k + 1)).map (algebraMap ℝ ℂ) =
          (Y.val * Aᵀ ^ k).map (algebraMap ℝ ℂ) * Aᵀ.map (algebraMap ℝ ℂ) := by
        ext i j; simp [pow_succ, ← Matrix.mul_assoc, Matrix.mul_apply]
      rw [hmap_k, ← Matrix.mulVec_mulVec, hMw, Matrix.mulVec_smul, ih, smul_zero]
  have hobs : Aᵀ.IsObservable Y.val := by
    have h0 := Matrix.isControllable_iff_isObservable_transpose.mp hctrl; rwa [Y.property.eq] at h0
  exact huv.elim
    (fun h ↦ h ((Matrix.isObservable_iff_forall_eq_zero.mp hobs) u fun k ↦ by
      ext i; simpa [u, Matrix.mulVec, dotProduct, Complex.re_sum, Complex.mul_re] using
        congrArg Complex.re (congrFun (hpow_w k) i)))
    (fun h ↦ h ((Matrix.isObservable_iff_forall_eq_zero.mp hobs) v fun k ↦ by
      ext i; simpa [v, Matrix.mulVec, dotProduct, Complex.im_sum, Complex.mul_im] using
        congrArg Complex.im (congrFun (hpow_w k) i)))

/-- **Neumann series solver on symmetric matrices**: if `A` is Hurwitz stable and
`spectralRadius ℂ ((Ring.inverse (lyapunovSymCLM A)).comp Φ).complexify < 1`, then for every
`Y ≥ 0` there exists `X ≥ 0` solving `lyapunovSymMap A X + Φ X = -Y`, with `X > 0` whenever
`(A, Y)` is controllable. -/
theorem neumann_series_generalizedLyapunov_sym {A : Matrix n n ℝ}
    {Φ : symMatrixSubmodule n ℝ →ₗ[ℝ] symMatrixSubmodule n ℝ} (hΦ : IsPositiveSymOp Φ)
    (hA : A.IsHurwitzStable)
    (hsr : spectralRadius ℂ
      ((Ring.inverse (lyapunovSymCLM A)).comp Φ.toContinuousLinearMap).complexify < 1)
    (Y : symMatrixSubmodule n ℝ) (hY : Y.val.PosSemidef) :
    ∃ X : symMatrixSubmodule n ℝ,
      X.val.PosSemidef ∧ lyapunovSymMap A X + Φ X = -Y ∧ (A.IsControllable Y.val →
          X.val.PosDef) := by
  have : CompleteSpace (Matrix n n ℝ) := FiniteDimensional.completeSpace ℝ _
  have : CompleteSpace (symMatrixSubmodule n ℝ) :=
    (isClosed_symMatrixSubmodule n ℝ).completeSpace_coe
  let L := lyapunovSymCLM A
  let S : symMatrixSubmodule n ℝ →L[ℝ] symMatrixSubmodule n ℝ :=
    -((Ring.inverse L).comp Φ.toContinuousLinearMap)
  have hgr_S : gelfandRadius S < 1 := by
    have hsr' := hsr
    rw [ContinuousLinearMap.spectralRadius_complexify_eq_gelfandRadius,
      ENNReal.ofReal_lt_one] at hsr'
    simpa [S] using hsr'
  obtain ⟨Cγ, _, hpow_γ⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt S
    (by linarith : gelfandRadius S < (gelfandRadius S + 1) / 2)
  have hsum_op : Summable (fun k : ℕ ↦ S ^ k) := Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (by have := gelfandRadius_nonneg S; linarith)
      (by linarith)).mul_left Cγ) hpow_γ
  let W : symMatrixSubmodule n ℝ := (-(Ring.inverse L)) Y
  have hS_neg_pos := isPositiveSymOp_neg_ringInverse_lyapunovSymCLM hA
  have hW_psd : W.val.PosSemidef := hS_neg_pos Y hY
  have hsum_W : Summable (fun k : ℕ ↦ (S ^ k) W) :=
    hsum_op.mapL (ContinuousLinearMap.apply ℝ _ W)
  let X : symMatrixSubmodule n ℝ := ∑' k : ℕ, (S ^ k) W
  have hX_split : X = W + ∑' k : ℕ, (S ^ (k + 1)) W := by simpa [X] using hsum_W.tsum_eq_zero_add
  have hS_pos : IsPositiveSymOp S.toLinearMap := by
    have hEq : S = (-(Ring.inverse L)).comp Φ.toContinuousLinearMap := by ext; rfl
    rw [hEq]; exact hS_neg_pos.comp hΦ
  have hSk_psd : ∀ k : ℕ, ((S ^ k) W).val.PosSemidef := fun k ↦ by
    induction k with
    | zero => simpa using hW_psd
    | succ k ih =>
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]; exact hS_pos _ ih
  have htail_psd : (∑' k : ℕ, (S ^ (k + 1)) W).val.PosSemidef := by
    let ι : symMatrixSubmodule n ℝ →L[ℝ] Matrix n n ℝ := (symMatrixSubmodule n ℝ).subtypeL
    have h_tsum : (∑' k : ℕ, (S ^ (k + 1)) W).val = ∑' k : ℕ, ((S ^ (k + 1)) W).val :=
      ι.map_tsum (hsum_W.comp_injective Nat.succ_injective)
    rw [h_tsum]; exact PosSemidef.tsum fun k ↦ hSk_psd (k + 1)
  have hSX : X - S X = W := by
    have hSX' : S X = ∑' k : ℕ, (S ^ (k + 1)) W := by
      rw [S.map_tsum hsum_W]; exact tsum_congr fun k ↦ by
        rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    rw [hSX', hX_split]; abel
  have hEq : lyapunovSymMap A X + Φ X = -Y := by
    have h1 := congrArg L hSX
    have hL_inv (Z : symMatrixSubmodule n ℝ) : L (Ring.inverse L Z) = Z := by
      simpa [mul_apply_eq_comp, one_apply_eq_self] using
        congrArg (fun g : symMatrixSubmodule n ℝ →L[ℝ] symMatrixSubmodule n ℝ ↦ g Z)
          (Ring.mul_inverse_cancel L (isUnit_lyapunovSymCLM_of_isHurwitzStable hA))
    have hLW : L W = -Y := by change L (-(Ring.inverse L Y)) = -Y; rw [map_neg, hL_inv]
    have hLS : L (S X) = -(Φ X) := by
      change L (-(Ring.inverse L (Φ X))) = -(Φ X); rw [map_neg, hL_inv]
    rwa [map_sub, hLW, hLS, sub_neg_eq_add] at h1
  refine ⟨X, by rw [hX_split, Submodule.coe_add]; exact hW_psd.add htail_psd, hEq, fun hctrl ↦ ?_⟩
  have hW_pos : W.val.PosDef := by
    have hW_coe : W.val =
        ∫ t in Set.Ici (0 : ℝ), NormedSpace.exp (t • A) * Y.val * NormedSpace.exp (t • Aᵀ) := by
      change (-(Ring.inverse L Y)).val = _
      rw [Submodule.coe_neg, coe_ringInverse_lyapunovSymCLM_eq hA Y,
        ringInverse_lyapunovLeftRightCLM_eq_neg_integral hA Y.val, neg_neg]
    rw [hW_coe]; exact posDef_neg_integral_of_isControllable hA hY hctrl
  rw [hX_split, Submodule.coe_add]; exact hW_pos.add_posSemidef htail_psd

private lemma positiveLyapunov_sym_four_to_one {A : Matrix n n ℝ}
    {Φ : symMatrixSubmodule n ℝ →ₗ[ℝ] symMatrixSubmodule n ℝ} (hΦ : IsPositiveSymOp Φ)
    (hT : IsHurwitzOp (lyapunovSymCLM A + Φ.toContinuousLinearMap))
    (Y : symMatrixSubmodule n ℝ) (hY : Y.val.PosDef) :
    ∃ X : symMatrixSubmodule n ℝ, X.val.PosDef ∧ lyapunovSymMap A X + Φ X = -Y := by
  have : CompleteSpace (Matrix n n ℝ) := FiniteDimensional.completeSpace ℝ _
  have : CompleteSpace (symMatrixSubmodule n ℝ) :=
    (isClosed_symMatrixSubmodule n ℝ).completeSpace_coe
  let e := symToHermRealEquiv (n := n)
  let ΦH : hermSubmodule n ℝ →L[ℝ] hermSubmodule n ℝ :=
    e.toContinuousLinearMap.comp (Φ.toContinuousLinearMap.comp e.symm.toContinuousLinearMap)
  have hΦH : ∀ M : hermSubmodule n ℝ, M.val.PosSemidef → (ΦH M).val.PosSemidef := fun M hM ↦
    hΦ (e.symm M) hM
  let T : symMatrixSubmodule n ℝ →L[ℝ] symMatrixSubmodule n ℝ :=
    lyapunovSymCLM A + Φ.toContinuousLinearMap
  obtain ⟨K, α, hK, hα, hdecay⟩ := hT.exists_exp_decay
  let f : ℝ → symMatrixSubmodule n ℝ := fun t ↦ NormedSpace.exp (t • T) Y
  have hf_cont : Continuous f :=
    (differentiable_exp_smul_const ℝ T).continuous.clm_apply continuous_const
  have hf_int : IntegrableOn f (Set.Ici (0 : ℝ)) :=
    ((integrableOn_Ici_iff_integrableOn_Ioi).mpr
      ((integrableOn_exp_mul_Ioi (a := -α) (neg_lt_zero.mpr hα) 0).const_mul (K * ‖Y‖))).mono'
      hf_cont.aestronglyMeasurable (by
        filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
        calc ‖f t‖ ≤ ‖NormedSpace.exp (t • T)‖ * ‖Y‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (K * ‖Y‖) * Real.exp (-α * t) := by
              have := mul_le_mul_of_nonneg_right (hdecay t ht) (norm_nonneg Y); linarith)
  let X : symMatrixSubmodule n ℝ := ∫ t in Set.Ici (0 : ℝ), f t
  have hTX : T X = -Y := by
    have hlim_int : Tendsto (fun b : ℝ ↦ ∫ t in (0 : ℝ)..b, f t) atTop (𝓝 X) := by
      rw [show X = ∫ t in Set.Ioi (0 : ℝ), f t from integral_Ici_eq_integral_Ioi]
      exact intervalIntegral_tendsto_integral_Ioi 0
        ((integrableOn_Ici_iff_integrableOn_Ioi).mp hf_int) tendsto_id
    have hftc : ∀ b : ℝ, T (∫ t in (0 : ℝ)..b, f t) = f b - Y := fun b ↦ by
      have hcomm := T.intervalIntegral_comp_comm (hf_cont.intervalIntegrable (μ := volume) 0 b)
      have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) b, HasDerivAt f (T (f s)) s := fun s _ ↦ by
        let : NormedAlgebra ℚ (symMatrixSubmodule n ℝ →L[ℝ] symMatrixSubmodule n ℝ) :=
          .restrictScalars ℚ ℝ _
        simpa [f, mul_apply_eq_comp] using
          (hasDerivAt_exp_smul_const' T s).clm_apply (hasDerivAt_const s Y)
      rw [← hcomm, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((T.continuous.comp hf_cont).intervalIntegrable 0 b)]; simp [f]
    have hf_lim : Tendsto f atTop (𝓝 0) :=
      squeeze_zero_norm' (a := fun t : ℝ ↦ K * Real.exp (-α * t) * ‖Y‖)
        (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
            exact (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right (hdecay t ht) (norm_nonneg _)))
        (by simpa [mul_zero, zero_mul] using ((Real.tendsto_exp_atBot.comp
          (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα))).const_mul K).mul_const ‖Y‖)
    exact tendsto_nhds_unique ((T.continuous.continuousAt.tendsto.comp hlim_int).congr hftc)
      (by simpa [zero_sub] using hf_lim.sub tendsto_const_nhds)
  have hf_psd : ∀ t : ℝ, 0 ≤ t → (f t).val.PosSemidef := fun t ht ↦ by
    let : NormedAlgebra ℝ (Matrix n n ℝ) := Matrix.l2OpNormedAlgebraReal
    have : CompleteSpace (hermSubmodule n ℝ) := (isClosed_hermSubmodule n ℝ).completeSpace_coe
    have hcomm : ∀ M : symMatrixSubmodule n ℝ, (hermLyapunovCLM ℝ A + ΦH) (e M) = e (T M) :=
      fun M ↦ Subtype.ext <| by
        change A.map (algebraMap ℝ ℝ) * M.val + M.val * (A.map (algebraMap ℝ ℝ))ᴴ + (Φ M).val =
          A * M.val + M.val * Aᵀ + (Φ M).val
        simp [Matrix.conjTranspose_eq_transpose_of_trivial]
    have hinter : NormedSpace.exp (t • (hermLyapunovCLM ℝ A + ΦH)) (e Y) = e (f t) :=
      exp_smul_intertwine e.toContinuousLinearMap hcomm t Y
    have hpos := (exp_add_herm_posSemidef (A := A) hΦH ht (X := e Y) hY.posSemidef).1
    rw [hinter] at hpos; exact hpos
  have hX_pos : X.val.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (by simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
          X.property.eq)
      fun v hv ↦ ?_
    rw [star_trivial]
    let Q := quadFormSymCLM v
    let g : ℝ → ℝ := fun t ↦ v ⬝ᵥ (f t).val *ᵥ v
    have hg_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ g t := fun t ht ↦ by
      simpa [g, star_trivial] using (hf_psd t ht).dotProduct_mulVec_nonneg v
    have h01_le : ∫ t in (0 : ℝ)..1, g t ≤ v ⬝ᵥ X.val *ᵥ v := by
      rw [show v ⬝ᵥ X.val *ᵥ v =
          ∫ t in Set.Ici (0 : ℝ), g t from (Q.integral_comp_comm hf_int).symm,
        intervalIntegral.integral_of_le zero_le_one]
      exact setIntegral_mono_set (Q.integrable_comp hf_int)
        (ae_restrict_of_forall_mem measurableSet_Ici hg_nn) (ae_of_all _ fun _ h ↦ h.1.le)
    have h0_pos : 0 < g 0 := by simpa [g, f, star_trivial] using hY.dotProduct_mulVec_pos hv
    have h01_pos : 0 < ∫ t in (0 : ℝ)..1, g t := by
      have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
        zero_lt_one continuousOn_const (Q.continuous.comp hf_cont).continuousOn
        (fun t ht ↦ hg_nn t ht.1.le) ⟨0, ⟨le_rfl, zero_le_one⟩, h0_pos⟩
      simpa [Q, g, quadFormSymCLM] using hlt
    exact lt_of_lt_of_le h01_pos h01_le
  exact ⟨X, hX_pos, hTX⟩

/-- **Damm–Benner generalized Lyapunov theorem on symmetric matrices (5-way `List.TFAE`)**. -/
theorem tfae_positiveLyapunov_sym
    (A : Matrix n n ℝ) (Φ : symMatrixSubmodule n ℝ →ₗ[ℝ] symMatrixSubmodule n ℝ)
    (hΦ : IsPositiveSymOp Φ) :
    List.TFAE [
      ∀ Y : symMatrixSubmodule n ℝ, Y.val.PosDef →
        ∃ X : symMatrixSubmodule n ℝ, X.val.PosDef ∧ lyapunovSymMap A X + Φ X = -Y,
      ∃ Y X : symMatrixSubmodule n ℝ, Y.val.PosDef ∧ X.val.PosDef ∧ lyapunovSymMap A X + Φ X = -Y,
      ∃ Y X : symMatrixSubmodule n ℝ,
        Y.val.PosSemidef ∧ A.IsControllable Y.val ∧ X.val.PosDef ∧ lyapunovSymMap A X + Φ X = -Y,
      IsHurwitzOp (lyapunovSymCLM A + Φ.toContinuousLinearMap),
      IsHurwitzOp (lyapunovSymCLM A) ∧
        spectralRadius ℂ
          ((Ring.inverse (lyapunovSymCLM A)).comp Φ.toContinuousLinearMap).complexify < 1
    ] := by
  let e := symToHermRealEquiv (n := n)
  let ΦH : hermSubmodule n ℝ →L[ℝ] hermSubmodule n ℝ :=
    e.toContinuousLinearMap.comp (Φ.toContinuousLinearMap.comp e.symm.toContinuousLinearMap)
  have hΦH : ∀ M : hermSubmodule n ℝ, M.val.PosSemidef → (ΦH M).val.PosSemidef := fun M hM ↦
    hΦ (e.symm M) hM
  have hcomm_L (M : symMatrixSubmodule n ℝ) : hermLyapunovCLM ℝ A (e M) = e (lyapunovSymCLM A M) :=
    Subtype.ext <| by
      change A.map (algebraMap ℝ ℝ) * M.val + M.val * (A.map (algebraMap ℝ ℝ))ᴴ =
          A * M.val + M.val * Aᵀ
      simp [Matrix.conjTranspose_eq_transpose_of_trivial]
  tfae_have 1 → 2 := fun h1 ↦ let ⟨X, hX, hEq⟩ := h1 ⟨1, isSymm_one⟩ Matrix.PosDef.one
    ⟨⟨1, isSymm_one⟩, X, Matrix.PosDef.one, hX, hEq⟩
  tfae_have 2 → 3 := fun ⟨Y, X, hY, hX, hEq⟩ ↦ ⟨Y, X, hY.posSemidef, by
    rw [Matrix.isControllable_iff, eq_top_iff]; intro v _
    obtain ⟨w, hw⟩ := (Matrix.mulVec_surjective_iff_isUnit).mpr hY.isUnit v
    simpa [← hw] using Matrix.mulVec_mem_reachableSubmodule A Y.val w, hX, hEq⟩
  tfae_have 3 → 5 := fun ⟨Y, X, hY, hctrl, hX, hEq⟩ ↦ by
    have hA := isHurwitzStable_of_lyapunov_dissipation hΦ hY hctrl hX hEq
    refine ⟨(isHurwitzOp_lyapunovSymCLM_iff_isHurwitzStable A).mpr hA, ?_⟩
    have hcomm_inv (M : symMatrixSubmodule n ℝ) :
        Ring.inverse (hermLyapunovCLM ℝ A) (e M) = e (Ring.inverse (lyapunovSymCLM A) M) := by
      have hL : hermLyapunovCLM ℝ A (e (Ring.inverse (lyapunovSymCLM A) M)) = e M := by
        rw [hcomm_L]; congr 1
        simpa [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, one_apply_eq_self] using
          congrArg (fun g : symMatrixSubmodule n ℝ →L[ℝ] symMatrixSubmodule n ℝ ↦ g M)
            (Ring.mul_inverse_cancel (lyapunovSymCLM A)
              (isUnit_lyapunovSymCLM_of_isHurwitzStable hA))
      have hinv := congrArg (fun g : hermSubmodule n ℝ →L[ℝ] hermSubmodule n ℝ ↦
          g (e (Ring.inverse (lyapunovSymCLM A) M)))
        (Ring.inverse_mul_cancel (hermLyapunovCLM ℝ A)
          (isHurwitzOp_hermLyapunovCLM_of_isHurwitzStable (𝕜 := ℝ) hA).isUnit)
      simpa [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, one_apply_eq_self, hL]
        using hinv
    have hW_pos : (-(Ring.inverse (hermLyapunovCLM ℝ A) (e Y))).val.PosDef := by
      rw [hcomm_inv Y]
      change (-(Ring.inverse (lyapunovSymCLM A) Y)).val.PosDef
      rw [Submodule.coe_neg, coe_ringInverse_lyapunovSymCLM_eq hA Y,
        ringInverse_lyapunovLeftRightCLM_eq_neg_integral hA Y.val, neg_neg]
      exact posDef_neg_integral_of_isControllable hA hY hctrl
    have hEqH : hermLyapunovCLM ℝ A (e X) + ΦH (e X) = -(e Y) := by
      rw [hcomm_L]; exact Subtype.ext (congrArg Subtype.val hEq)
    have hsrH := spectralRadius_lt_one_of_posDef_dissipation_herm hA hΦH hX hW_pos hEqH
    refine (spectralRadius_le_of_intertwine_injective e.toContinuousLinearMap e.injective
      (fun M ↦ by
        change Ring.inverse (hermLyapunovCLM ℝ A) (ΦH (e M)) = _
        have : ΦH (e M) = e (Φ M) := rfl
        rw [this, hcomm_inv]; rfl)).trans_lt hsrH
  tfae_have 5 → 1 := fun h5 Y hY ↦
    let ⟨X, _, hEq, hpd⟩ := neumann_series_generalizedLyapunov_sym hΦ
      ((isHurwitzOp_lyapunovSymCLM_iff_isHurwitzStable A).mp h5.1) h5.2 Y hY.posSemidef
    ⟨X, hpd (by
      rw [Matrix.isControllable_iff, eq_top_iff]; intro v _
      obtain ⟨w, hw⟩ := (Matrix.mulVec_surjective_iff_isUnit).mpr hY.isUnit v
      simpa [← hw] using Matrix.mulVec_mem_reachableSubmodule A Y.val w), hEq⟩
  tfae_have 2 → 4 := fun ⟨Y, X, hY, hX, hEq⟩ ↦ by
    have hEqH : hermLyapunovCLM ℝ A (e X) + ΦH (e X) = -(e Y) := by
      rw [hcomm_L]; exact Subtype.ext (congrArg Subtype.val hEq)
    have hcomm_sum (M : symMatrixSubmodule n ℝ) :
        (hermLyapunovCLM ℝ A + ΦH) (e M) = e ((lyapunovSymCLM A + Φ.toContinuousLinearMap) M) := by
      change hermLyapunovCLM ℝ A (e M) + ΦH (e M) = e (lyapunovSymCLM A M) + e (Φ M)
      rw [hcomm_L]; rfl
    exact isHurwitzOp_of_intertwine_injective e.toContinuousLinearMap e.injective hcomm_sum
      (isHurwitzOp_add_of_posDef_dissipation_herm hΦH hY hX hEqH)
  tfae_have 4 → 1 := positiveLyapunov_sym_four_to_one hΦ
  tfae_finish

end SymmetricTFAE

end Matrix
