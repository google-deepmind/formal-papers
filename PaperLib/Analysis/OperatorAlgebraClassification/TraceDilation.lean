/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.OperatorAlgebraClassification.TraceClass
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import TauCeti.Analysis.InnerProductSpace.Amplification
public import TauCeti.Analysis.InnerProductSpace.Contraction.VonNeumann

import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.SemiconjBy
import TauCeti.Analysis.InnerProductSpace.PiL2

/-!
# Halmos Dilation and Powers–Størmer Trace Norm Bounds

Given a positive trace-one operator `G : E →L[ℂ] E` and a contraction `L : E →L[ℂ] E` nearly
preserving `G` in trace norm (`‖L^* G L - G‖₁ ≤ ε_L`), this module bounds
`‖U^* (G ⊕ 0) U - (G ⊕ 0)‖₁` for the 2×2 unitary dilation
`U = ContinuousLinearMap.egervaryDilation L 0` on `PiLp 2 (fun _ : Fin 2 ↦ E)` and proves
`∑ i i', |lam i - lam i'| * ‖⟪e i, L (e i')⟫‖^2 ≤ 2 √(2 ε_L + 2 √ε_L)`.
-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace

namespace VonNeumannAlgebra

namespace TraceDilationDetail

open TraceClassDetail

section BasicHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

lemma trOp_top_eq_trace {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] [FiniteDimensional ℂ K] (S : K →L[ℂ] K) (F : FinRankSA K) :
    trOp S F = LinearMap.trace ℂ K (S * F.op).toLinearMap := by
  have h1 := trOp_eq_trOn S F (V := ⊤) le_top
  rw [h1, trOn, restrictOp, LinearMap.trace_comp_comm', LinearMap.comp_assoc]
  congr 1
  have hid : (⊤ : Submodule ℂ K).subtype.comp
      (⊤ : Submodule ℂ K).orthogonalProjectionOnto.toLinearMap = LinearMap.id := by
    ext x
    change ((⊤ : Submodule ℂ K).starProjection x) = x
    rw [Submodule.starProjection_top]
    rfl
  rw [hid, LinearMap.comp_id]

private lemma singleEntryCLM_diag_nonneg [CompleteSpace E] (k : Fin 2) {A : E →L[ℂ] E}
    (hA : 0 ≤ A) : 0 ≤ PiLp.singleEntryCLM k k A := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff']
  have hA' := (ContinuousLinearMap.isPositive_iff' A).mp
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hA)
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [IsSelfAdjoint, PiLp.star_singleEntryCLM, hA'.1.star_eq]
  · change 0 ≤ ⟪PiLp.singleEntryCLM k k A x, x⟫_ℂ
    rw [PiLp.singleEntryCLM_apply, PiLp.inner_single_left]
    exact hA'.2 (x k)

private lemma piLpEntry_egervaryDilation_zero [CompleteSpace E] (L : E →L[ℂ] E) (i j : Fin 2) :
    (ContinuousLinearMap.egervaryDilation L 0).piLpEntry i j =
      match i, j with
      | 0, 0 => L
      | 0, 1 => CFC.sqrt (1 - L * star L)
      | 1, 0 => CFC.sqrt (1 - star L * L)
      | 1, 1 => -star L := by
  ext x
  fin_cases i <;> fin_cases j <;>
    simp [ContinuousLinearMap.piLpEntry_apply, ContinuousLinearMap.egervaryDilation_apply_zero,
      ContinuousLinearMap.egervaryDilation_apply_one]

end BasicHelpers

section TraceNormDilation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [FiniteDimensional ℂ E]

omit [FiniteDimensional ℂ E] in
lemma nonneg_of_eigenbasis {n : ℕ} (e : OrthonormalBasis (Fin n) ℂ E) (lam : Fin n → ℝ)
    (hlam_nn : ∀ i, 0 ≤ lam i) {G : E →L[ℂ] E} (hG_eig : ∀ i, G (e i) = (lam i : ℂ) • e i)
    (hG_sa : IsSelfAdjoint G) : 0 ≤ G := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff']
  refine ⟨hG_sa, fun y ↦ ?_⟩
  change 0 ≤ ⟪G y, y⟫_ℂ
  have hadj : ⟪G y, y⟫_ℂ = ⟪y, G y⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      hG_sa.star_eq]
  have hval : ⟪y, G y⟫_ℂ = ((∑ a : Fin n, lam a * ‖⟪e a, y⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    conv_lhs => rw [← e.sum_repr' y]
    rw [map_sum, sum_inner]
    push_cast
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [inner_sum, Finset.sum_eq_single a]
    · rw [map_smul, hG_eig a, inner_smul_left, inner_smul_right, inner_smul_right,
        (orthonormal_iff_ite.mp e.orthonormal a a)]
      simp only [↓reduceIte, mul_one]
      rw [← mul_assoc, mul_comm (starRingEnd ℂ ⟪e a, y⟫_ℂ), Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
      push_cast; ring
    · intro b _ hba
      rw [map_smul, hG_eig b, inner_smul_left, inner_smul_right, inner_smul_right,
        (orthonormal_iff_ite.mp e.orthonormal a b)]
      simp [hba.symm]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  rw [hadj, hval, Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨Finset.sum_nonneg fun a _ ↦ mul_nonneg (hlam_nn a) (sq_nonneg _), rfl⟩

omit [FiniteDimensional ℂ E] in
lemma trNorm_singleEntryCLM_diag_le (k : Fin 2) (B : FinRankSA E)
    (Tk : FinRankSA (PiLp 2 (fun _ : Fin 2 ↦ E)))
    (hTk : Tk.op = PiLp.singleEntryCLM k k B.op) :
    trNorm Tk ≤ trNorm B := by
  let hb := restrictOp_isSymmetric B
  let r := Module.finrank ℂ (LinearMap.range B.op.toLinearMap)
  let f : Fin r → E := fun i ↦ (hb.eigenvectorBasis rfl i : E)
  let μ : Fin r → ℝ := fun i ↦ hb.eigenvalues rfl i
  let ef : Fin r → PiLp 2 (fun _ : Fin 2 ↦ E) := fun i ↦ PiLp.single 2 k (f i)
  have hTk_eq : Tk = ∑ i : Fin r, μ i • rankOneSelf (ef i) := by
    apply FinRankSA.ext
    rw [finset_sum_op]
    have hB_sum := op_eq_sum_rankOne_eigenvalues B
    ext v m
    have hsum_m : ((∑ i : Fin r, (μ i • rankOneSelf (ef i)).op) v) m =
        if m = k then ∑ x : Fin r, (μ x : ℂ) • ⟪f x, v k⟫_ℂ • f x else 0 := by
      simp only [FunLike.coe_sum, Finset.sum_apply, WithLp.ofLp_sum, smul_op, smul_apply,
        PiLp.smul_apply, rankOneSelf, InnerProductSpace.rankOne_apply, ef,
        PiLp.inner_single_left, PiLp.single_apply]
      by_cases hmk : m = k <;> simp [hmk]
    have hB_app' : B.op (v k) = ∑ x : Fin r, (μ x : ℂ) • ⟪f x, v k⟫_ℂ • f x := by
      have hB_app := DFunLike.congr_fun hB_sum (v k)
      simpa [f, μ, Complex.real_smul] using hB_app
    change (Tk.op v) m = ((∑ i : Fin r, (μ i • rankOneSelf (ef i)).op) v) m
    rw [hTk, PiLp.singleEntryCLM_apply, PiLp.single_apply, hsum_m, hB_app']
  rw [hTk_eq]
  calc trNorm (∑ i : Fin r, μ i • rankOneSelf (ef i))
      ≤ ∑ i : Fin r, trNorm (μ i • rankOneSelf (ef i)) :=
        norm_sum_le Finset.univ (fun i : Fin r ↦ μ i • rankOneSelf (ef i))
    _ = ∑ i : Fin r, |μ i| * trNorm (rankOneSelf (ef i)) :=
        Finset.sum_congr rfl fun i _ ↦ trNorm_smul _ _
    _ ≤ ∑ i : Fin r, |μ i| * 1 := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have hnorm_fi : ‖f i‖ = 1 := by
          change ‖((hb.eigenvectorBasis rfl i :
            LinearMap.range B.op.toLinearMap) : E)‖ = 1
          exact (hb.eigenvectorBasis rfl).orthonormal.1 i
        calc trNorm (rankOneSelf (ef i))
            = trNorm (symRankOne (ef i) (ef i)) := by rw [symRankOne_self]
          _ ≤ ‖ef i‖ * ‖ef i‖ := trNorm_symRankOne_le _ _
          _ = 1 := by simp [ef, PiLp.norm_single, hnorm_fi]
    _ = trNorm B := by
        simp only [mul_one, trNorm]
        rfl

lemma trNorm_singleEntryCLM_diag_eq {n : ℕ} (e : OrthonormalBasis (Fin n) ℂ E)
    (k : Fin 2) {T : E →L[ℂ] E} (hT_nn : 0 ≤ T)
    (Tk : FinRankSA (PiLp 2 (fun _ : Fin 2 ↦ E)))
    (hTk : Tk.op = PiLp.singleEntryCLM k k T) :
    trNorm Tk = (LinearMap.trace ℂ E T.toLinearMap).re := by
  have hTk_pos : 0 ≤ Tk.op := by rw [hTk]; exact singleEntryCLM_diag_nonneg k hT_nn
  have htr_Tk : trNorm Tk = (trOp 1 Tk).re := by
    rw [trNorm, trOp_eq_sum_eigenvalues 1 Tk, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    set hb := restrictOp_isSymmetric Tk
    set v : PiLp 2 (fun _ : Fin 2 ↦ E) :=
      ((hb.eigenvectorBasis rfl i : LinearMap.range Tk.op.toLinearMap) :
        PiLp 2 (fun _ : Fin 2 ↦ E))
    have hv_norm : ‖v‖ = 1 := by
      change ‖((hb.eigenvectorBasis rfl i :
        LinearMap.range Tk.op.toLinearMap) : PiLp 2 (fun _ : Fin 2 ↦ E))‖ = 1
      exact (hb.eigenvectorBasis rfl).orthonormal.1 i
    have hvv : ⟪v, v⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hv_norm]; simp
    have hlam_nn' : 0 ≤ hb.eigenvalues rfl i := by
      have h1 : ⟪Tk.op v, v⟫_ℂ = (hb.eigenvalues rfl i : ℂ) := by
        rw [apply_eigenvector_eq Tk i, inner_smul_left, hvv, mul_one, Complex.conj_ofReal]
      have hpos := (ContinuousLinearMap.nonneg_iff_isPositive.mp hTk_pos).inner_nonneg_left v
      rw [h1, Complex.nonneg_iff] at hpos
      exact hpos.1
    rw [abs_of_nonneg hlam_nn']
    change _ = ((hb.eigenvalues rfl i : ℂ) *
      ⟪v, (1 : PiLp 2 (fun _ : Fin 2 ↦ E) →L[ℂ] PiLp 2 (fun _ : Fin 2 ↦ E)) v⟫_ℂ).re
    rw [one_apply_eq_self, hvv, mul_one, Complex.ofReal_re]
  rw [htr_Tk, trOp_top_eq_trace, one_mul]
  let b2 := Pi.orthonormalBasis (fun _ : Fin 2 ↦ e)
  have heq_tr : LinearMap.trace ℂ (PiLp 2 (fun _ : Fin 2 ↦ E)) Tk.op.toLinearMap =
      LinearMap.trace ℂ E T.toLinearMap := by
    rw [LinearMap.trace_eq_sum_inner Tk.op.toLinearMap b2,
      LinearMap.trace_eq_sum_inner T.toLinearMap e, Fintype.sum_sigma]
    rw [Finset.sum_eq_single k]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      change ⟪b2 ⟨k, i⟩, Tk.op (b2 ⟨k, i⟩)⟫_ℂ = _
      simp [b2, Pi.orthonormalBasis_apply, hTk]
    · intro a _ hak
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      change ⟪b2 ⟨a, i⟩, Tk.op (b2 ⟨a, i⟩)⟫_ℂ = 0
      simp [b2, Pi.orthonormalBasis_apply, hTk, hak]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  rw [heq_tr]

omit [FiniteDimensional ℂ E] in
lemma trNorm_singleEntryCLM_offDiag_le {n : ℕ} (e : OrthonormalBasis (Fin n) ℂ E)
    (lam : Fin n → ℝ) (hlam_nn : ∀ i, 0 ≤ lam i) (hlam_sum : ∑ i : Fin n, lam i = 1)
    {G : E →L[ℂ] E} (hG_eig : ∀ i, G (e i) = (lam i : ℂ) • e i)
    (L D₁ : E →L[ℂ] E) (hL : ‖L‖ ≤ 1) (hD₁_sa : star D₁ = D₁) {ε_L : ℝ}
    (hD₁_sum : ∑ i : Fin n, lam i * ‖D₁ (e i)‖ ^ 2 ≤ ε_L)
    (T01 : FinRankSA (PiLp 2 (fun _ : Fin 2 ↦ E)))
    (hT01 : T01.op = PiLp.singleEntryCLM (0 : Fin 2) 1 (star L * G * D₁) +
      PiLp.singleEntryCLM (1 : Fin 2) 0 (D₁ * G * L)) :
    trNorm T01 ≤ 2 * Real.sqrt ε_L := by
  have hG_sum : ∀ y : E, G y = ∑ i : Fin n, (lam i : ℂ) • ⟪e i, y⟫_ℂ • e i := fun y ↦ by
    conv_lhs => rw [← e.sum_repr' y]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, hG_eig i, smul_comm]
  let u0 : Fin n → PiLp 2 (fun _ : Fin 2 ↦ E) := fun i ↦ PiLp.single 2 (0 : Fin 2) (star L (e i))
  let u1 : Fin n → PiLp 2 (fun _ : Fin 2 ↦ E) := fun i ↦ PiLp.single 2 (1 : Fin 2) (D₁ (e i))
  have hT01_eq : T01 = ∑ i : Fin n, (2 * lam i) • symRankOne (u0 i) (u1 i) := by
    apply FinRankSA.ext
    rw [finset_sum_op]
    ext v k
    have hterm : ∀ i : Fin n,
        (((2 * lam i) • symRankOne (u0 i) (u1 i)).op v) k =
          if k = 0 then (lam i : ℂ) • ⟪D₁ (e i), v 1⟫_ℂ • star L (e i)
          else (lam i : ℂ) • ⟪star L (e i), v 0⟫_ℂ • D₁ (e i) := fun i ↦ by
      have hsum : ((2 * lam i : ℝ) • symRankOne (u0 i) (u1 i)).op v =
          (lam i : ℂ) • (⟪D₁ (e i), v 1⟫_ℂ • u0 i + ⟪star L (e i), v 0⟫_ℂ • u1 i) := by
        rw [smul_op, smul_apply]
        dsimp only [symRankOne]
        rw [smul_apply, add_apply, InnerProductSpace.rankOne_apply,
          InnerProductSpace.rankOne_apply, PiLp.inner_single_left, PiLp.inner_single_left,
          smul_smul]
        congr 1
        push_cast; ring
      rw [hsum]
      fin_cases k <;> simp [u0, u1]
    simp only [FunLike.coe_sum, Finset.sum_apply, WithLp.ofLp_sum]
    simp_rw [hterm]
    fin_cases k
    · change (T01.op v) 0 = _
      have h0_eq : (T01.op v) 0 = (star L * G * D₁) (v 1) := by
        simp [hT01, PiLp.singleEntryCLM_apply]
      rw [h0_eq]
      simp only [mul_apply_eq_comp]
      rw [hG_sum (D₁ (v 1)), map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hinner : ⟪e i, D₁ (v 1)⟫_ℂ = ⟪D₁ (e i), v 1⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
          hD₁_sa]
      rw [map_smul, map_smul, hinner, smul_comm]; simp
    · change (T01.op v) 1 = _
      have h1_eq : (T01.op v) 1 = (D₁ * G * L) (v 0) := by
        simp [hT01, PiLp.singleEntryCLM_apply]
      rw [h1_eq]
      simp only [mul_apply_eq_comp]
      rw [hG_sum (L (v 0)), map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hinner : ⟪e i, L (v 0)⟫_ℂ = ⟪star L (e i), v 0⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint]
      rw [map_smul, map_smul, hinner, smul_comm]; simp
  rw [hT01_eq]
  calc trNorm (∑ i : Fin n, (2 * lam i) • symRankOne (u0 i) (u1 i))
      ≤ ∑ i : Fin n, trNorm ((2 * lam i) • symRankOne (u0 i) (u1 i)) :=
        norm_sum_le Finset.univ (fun i : Fin n ↦ (2 * lam i) • symRankOne (u0 i) (u1 i))
    _ = ∑ i : Fin n, |2 * lam i| * trNorm (symRankOne (u0 i) (u1 i)) :=
        Finset.sum_congr rfl fun i _ ↦ trNorm_smul _ _
    _ ≤ ∑ i : Fin n, (2 * lam i) * (‖u0 i‖ * ‖u1 i‖) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [abs_of_nonneg (mul_nonneg zero_le_two (hlam_nn i))]
        exact mul_le_mul_of_nonneg_left (trNorm_symRankOne_le _ _) (by linarith [hlam_nn i])
    _ ≤ ∑ i : Fin n, 2 * Real.sqrt (lam i) * Real.sqrt (lam i * ‖D₁ (e i)‖ ^ 2) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        simp only [u0, u1, PiLp.norm_single]
        have hL_norm : ‖star L (e i)‖ ≤ 1 := by
          calc ‖star L (e i)‖ ≤ ‖star L‖ * ‖e i‖ := (star L).le_opNorm _
            _ ≤ 1 * 1 := by
                rw [norm_star, e.norm_eq_one i]
                exact mul_le_mul_of_nonneg_right hL zero_le_one
            _ = 1 := one_mul 1
        have hsq : Real.sqrt (lam i) * Real.sqrt (lam i * ‖D₁ (e i)‖ ^ 2) =
            lam i * ‖D₁ (e i)‖ := by
          rw [Real.sqrt_mul (hlam_nn i), Real.sqrt_sq (norm_nonneg _), ← mul_assoc,
            Real.mul_self_sqrt (hlam_nn i)]
        calc 2 * lam i * (‖star L (e i)‖ * ‖D₁ (e i)‖)
            ≤ 2 * lam i * (1 * ‖D₁ (e i)‖) := by
              refine mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hL_norm (norm_nonneg _))
                (mul_nonneg zero_le_two (hlam_nn i))
          _ = 2 * Real.sqrt (lam i) * Real.sqrt (lam i * ‖D₁ (e i)‖ ^ 2) := by
              rw [one_mul, mul_assoc, ← hsq, mul_assoc]
    _ = 2 * ∑ i : Fin n, Real.sqrt (lam i) * Real.sqrt (lam i * ‖D₁ (e i)‖ ^ 2) := by
        simp_rw [mul_assoc, ← Finset.mul_sum]
    _ ≤ 2 * (Real.sqrt (∑ i : Fin n, lam i) *
          Real.sqrt (∑ i : Fin n, lam i * ‖D₁ (e i)‖ ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ zero_le_two
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun i : Fin n ↦ Real.sqrt (lam i))
          (fun i : Fin n ↦ Real.sqrt (lam i * ‖D₁ (e i)‖ ^ 2))
        simp_rw [Real.sq_sqrt (hlam_nn _),
          Real.sq_sqrt (mul_nonneg (hlam_nn _) (sq_nonneg _))] at hcs
        have hsqrt := Real.sqrt_le_sqrt hcs
        rwa [Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦
            mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
          Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ hlam_nn _)] at hsqrt
    _ ≤ 2 * (Real.sqrt 1 * Real.sqrt ε_L) := by
        rw [hlam_sum]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hD₁_sum) (Real.sqrt_nonneg _))
          zero_le_two
    _ = 2 * Real.sqrt ε_L := by simp

private lemma dilation_D1_sum
    {n : ℕ} (e : OrthonormalBasis (Fin n) ℂ E) (lam : Fin n → ℝ)
    (hlam_nn : ∀ i, 0 ≤ lam i)
    {G : E →L[ℂ] E} (hG_eig : ∀ i, G (e i) = (lam i : ℂ) • e i)
    (hG_sa : IsSelfAdjoint G)
    (L D₁ : E →L[ℂ] E) (hD₁_sq : D₁ * D₁ = 1 - L * star L) (hD₁_sa : star D₁ = D₁)
    {ε_L : ℝ}
    (hL_tr : ∀ S : E →L[ℂ] E, ‖S‖ ≤ 1 →
      (LinearMap.trace ℂ E (S * (star L * G * L - G)).toLinearMap).re ≤ ε_L)
    (B00 : FinRankSA E) (hB00 : B00.op = star L * G * L - G) :
    trNorm B00 ≤ ε_L ∧
      (LinearMap.trace ℂ E (D₁ * G * D₁).toLinearMap).re ≤ ε_L ∧
      0 ≤ D₁ * G * D₁ ∧
      ∑ i : Fin n, lam i * ‖D₁ (e i)‖ ^ 2 ≤ ε_L := by
  have hG_nn : 0 ≤ G := nonneg_of_eigenbasis e lam hlam_nn hG_eig hG_sa
  have hB00_norm : trNorm B00 ≤ ε_L := by
    obtain ⟨S, hS1, hStr⟩ := exists_signOp B00
    have h1 : trNorm B00 = (trOp S B00).re := by
      have h := congrArg Complex.re hStr
      simpa using h.symm
    rw [h1, trOp_top_eq_trace, hB00]
    exact hL_tr S hS1
  have hD₁GD₁_comm : LinearMap.trace ℂ E (D₁ * G * D₁).toLinearMap =
      LinearMap.trace ℂ E (G * (D₁ * D₁)).toLinearMap := by
    rw [mul_assoc]
    change LinearMap.trace ℂ E (D₁.toLinearMap * (G * D₁).toLinearMap) = _
    rw [LinearMap.trace_mul_comm]
    rfl
  have hD₁GD₁_tr : (LinearMap.trace ℂ E (D₁ * G * D₁).toLinearMap).re ≤ ε_L := by
    have h1 : LinearMap.trace ℂ E (D₁ * G * D₁).toLinearMap =
        LinearMap.trace ℂ E ((1 - L * star L) * G).toLinearMap := by
      rw [hD₁GD₁_comm, hD₁_sq]
      change LinearMap.trace ℂ E (G.toLinearMap * (1 - L * star L).toLinearMap) = _
      rw [LinearMap.trace_mul_comm]
      rfl
    have h2 : LinearMap.trace ℂ E ((1 - L * star L) * G).toLinearMap =
        LinearMap.trace ℂ E (G - star L * G * L).toLinearMap := by
      rw [sub_mul, one_mul, ContinuousLinearMap.toLinearMap_sub, map_sub,
        ContinuousLinearMap.toLinearMap_sub, map_sub]
      congr 1
      change LinearMap.trace ℂ E (L.toLinearMap * (star L * G).toLinearMap) = _
      rw [LinearMap.trace_mul_comm]
      rfl
    rw [h1, h2]
    have hneg : (LinearMap.trace ℂ E (G - star L * G * L).toLinearMap).re =
        (LinearMap.trace ℂ E ((-1 : E →L[ℂ] E) * B00.op).toLinearMap).re := by
      congr 2; ext x; simp [hB00]
    rw [hneg, hB00]
    exact hL_tr (-1) (by rw [norm_neg]; exact ContinuousLinearMap.norm_id_le)
  have hD₁GD₁_sa : IsSelfAdjoint (D₁ * G * D₁) := by
    rw [IsSelfAdjoint, star_mul, star_mul, hD₁_sa, hG_sa.star_eq, mul_assoc]
  have hD₁GD₁_nn : 0 ≤ D₁ * G * D₁ := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff']
    refine ⟨hD₁GD₁_sa, fun x ↦ ?_⟩
    change 0 ≤ ⟪D₁ (G (D₁ x)), x⟫_ℂ
    have hadj : ⟪D₁ (G (D₁ x)), x⟫_ℂ = ⟪G (D₁ x), D₁ x⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint, hD₁_sa]
    rw [hadj]
    exact (ContinuousLinearMap.nonneg_iff_isPositive.mp hG_nn).inner_nonneg_left _
  have hD₁_sum : ∑ i : Fin n, lam i * ‖D₁ (e i)‖ ^ 2 ≤ ε_L := by
    have heq : ∑ i : Fin n, lam i * ‖D₁ (e i)‖ ^ 2 =
        (LinearMap.trace ℂ E (D₁ * G * D₁).toLinearMap).re := by
      rw [hD₁GD₁_comm, LinearMap.trace_eq_sum_inner (G * (D₁ * D₁)).toLinearMap e, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hadj : ⟪e i, (G * (D₁ * D₁)) (e i)⟫_ℂ = ⟪G (e i), (D₁ * D₁) (e i)⟫_ℂ := by
        change ⟪e i, G ((D₁ * D₁) (e i))⟫_ℂ = _
        rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
          hG_sa.star_eq]
      rw [ContinuousLinearMap.coe_coe, hadj, hG_eig i, inner_smul_left, Complex.conj_ofReal]
      have hD1_in : ⟪e i, (D₁ * D₁) (e i)⟫_ℂ = ((‖D₁ (e i)‖ ^ 2 : ℝ) : ℂ) := by
        change ⟪e i, D₁ (D₁ (e i))⟫_ℂ = _
        rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
          hD₁_sa, inner_self_eq_norm_sq_to_K]
        exact (Complex.ofReal_pow _ 2).symm
      rw [hD1_in, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact heq ▸ hD₁GD₁_tr
  exact ⟨hB00_norm, hD₁GD₁_tr, hD₁GD₁_nn, hD₁_sum⟩

omit [FiniteDimensional ℂ E] in
private lemma dilation_hsplit
    {G L : E →L[ℂ] E} (hD₁_sa : star (CFC.sqrt (1 - L * star L)) = CFC.sqrt (1 - L * star L))
    (G_hat T00 T11 T01 : FinRankSA (PiLp 2 (fun _ : Fin 2 ↦ E)))
    (hG : G_hat.op = PiLp.singleEntryCLM (0 : Fin 2) 0 G)
    (hT00 : T00.op = PiLp.singleEntryCLM (0 : Fin 2) 0 (star L * G * L - G))
    (hT11 : T11.op = PiLp.singleEntryCLM (1 : Fin 2) 1
      (CFC.sqrt (1 - L * star L) * G * CFC.sqrt (1 - L * star L)))
    (hT01 : T01.op = PiLp.singleEntryCLM (0 : Fin 2) 1
      (star L * G * CFC.sqrt (1 - L * star L)) +
      PiLp.singleEntryCLM (1 : Fin 2) 0 (CFC.sqrt (1 - L * star L) * G * L)) :
    conjU (star (ContinuousLinearMap.egervaryDilation L 0)) G_hat - G_hat = T00 + T11 + T01 := by
  rw [sub_eq_iff_eq_add]
  apply FinRankSA.ext
  refine ContinuousLinearMap.ext_piLpEntry fun i j ↦ ?_
  simp only [conjU_op, star_star, add_op, hG, hT00, hT11, hT01,
    ContinuousLinearMap.piLpEntry_mul, ContinuousLinearMap.piLpEntry_star,
    ContinuousLinearMap.piLpEntry_add, ContinuousLinearMap.piLpEntry_singleEntryCLM,
    piLpEntry_egervaryDilation_zero]
  fin_cases i <;> fin_cases j <;> simp [hD₁_sa, mul_assoc]

lemma trace_norm_bound_dilation
    {n : ℕ} (e : OrthonormalBasis (Fin n) ℂ E) (lam : Fin n → ℝ)
    (hlam_nn : ∀ i, 0 ≤ lam i) (hlam_sum : ∑ i : Fin n, lam i = 1)
    {G : E →L[ℂ] E} (hG_eig : ∀ i, G (e i) = (lam i : ℂ) • e i)
    (hG_sa : IsSelfAdjoint G)
    (L : E →L[ℂ] E) (hL : ‖L‖ ≤ 1) {ε_L : ℝ}
    (hL_tr : ∀ S : E →L[ℂ] E, ‖S‖ ≤ 1 →
      (LinearMap.trace ℂ E (S * (star L * G * L - G)).toLinearMap).re ≤ ε_L) :
    let U := ContinuousLinearMap.egervaryDilation L 0
    let G_hat : FinRankSA (PiLp 2 (fun _ : Fin 2 ↦ E)) :=
      ⟨PiLp.singleEntryCLM (0 : Fin 2) 0 G, by
        rw [IsSelfAdjoint, PiLp.star_singleEntryCLM, hG_sa.star_eq], inferInstance⟩
    let UGU_hat : FinRankSA (PiLp 2 (fun _ : Fin 2 ↦ E)) := conjU (star U) G_hat
    trNorm (UGU_hat - G_hat) ≤ 2 * ε_L + 2 * Real.sqrt ε_L := by
  let D₁ : E →L[ℂ] E := CFC.sqrt (1 - L * star L)
  have hD₁_sq : D₁ * D₁ = 1 - L * star L := CStarAlgebra.sqrt_mul_sqrt_one_sub_mul_star_self hL
  have hD₁_sa : star D₁ = D₁ := (CFC.sqrt_nonneg _).isSelfAdjoint.star_eq
  let B00 : FinRankSA E := ⟨star L * G * L - G, by
    rw [IsSelfAdjoint, star_sub, star_mul, star_mul, star_star, hG_sa.star_eq, mul_assoc],
    inferInstance⟩
  let T00 : FinRankSA (PiLp 2 (fun _ : Fin 2 ↦ E)) := ⟨PiLp.singleEntryCLM (0 : Fin 2) 0 B00.op, by
    rw [IsSelfAdjoint, PiLp.star_singleEntryCLM, B00.sa.star_eq], inferInstance⟩
  let T11 : FinRankSA (PiLp 2 (fun _ : Fin 2 ↦ E)) :=
    ⟨PiLp.singleEntryCLM (1 : Fin 2) 1 (D₁ * G * D₁), by
      rw [IsSelfAdjoint, PiLp.star_singleEntryCLM, star_mul, star_mul, hD₁_sa, hG_sa.star_eq,
        mul_assoc], inferInstance⟩
  let T01 : FinRankSA (PiLp 2 (fun _ : Fin 2 ↦ E)) :=
    ⟨PiLp.singleEntryCLM (0 : Fin 2) 1 (star L * G * D₁) +
      PiLp.singleEntryCLM (1 : Fin 2) 0 (D₁ * G * L), by
      rw [IsSelfAdjoint, star_add, PiLp.star_singleEntryCLM, PiLp.star_singleEntryCLM,
        star_mul, star_mul, star_mul, star_mul, star_star, hD₁_sa, hG_sa.star_eq, mul_assoc,
        mul_assoc, add_comm], inferInstance⟩
  obtain ⟨hB00_norm, hD₁GD₁_tr, hD₁GD₁_nn, hD₁_sum⟩ :=
    dilation_D1_sum e lam hlam_nn hG_eig hG_sa L D₁ hD₁_sq hD₁_sa hL_tr B00 rfl
  have hsplit : conjU (star (ContinuousLinearMap.egervaryDilation L 0))
      ⟨PiLp.singleEntryCLM (0 : Fin 2) 0 G, by
        rw [IsSelfAdjoint, PiLp.star_singleEntryCLM, hG_sa.star_eq], inferInstance⟩ -
      ⟨PiLp.singleEntryCLM (0 : Fin 2) 0 G, by
        rw [IsSelfAdjoint, PiLp.star_singleEntryCLM, hG_sa.star_eq], inferInstance⟩ =
      T00 + T11 + T01 :=
    dilation_hsplit hD₁_sa _ T00 T11 T01 rfl rfl rfl rfl
  have h00 : trNorm T00 ≤ ε_L := (trNorm_singleEntryCLM_diag_le 0 B00 T00 rfl).trans hB00_norm
  have h11 : trNorm T11 ≤ ε_L :=
    (trNorm_singleEntryCLM_diag_eq e 1 hD₁GD₁_nn T11 rfl).le.trans hD₁GD₁_tr
  have h01 : trNorm T01 ≤ 2 * Real.sqrt ε_L :=
    trNorm_singleEntryCLM_offDiag_le e lam hlam_nn hlam_sum hG_eig L D₁ hL hD₁_sa hD₁_sum T01 rfl
  have htri1 : trNorm (T00 + T11 + T01) ≤ trNorm (T00 + T11) + trNorm T01 :=
    trNorm_add_le (T00 + T11) T01
  have htri2 : trNorm (T00 + T11) ≤ trNorm T00 + trNorm T11 := trNorm_add_le T00 T11
  dsimp only
  calc trNorm _ = trNorm (T00 + T11 + T01) := congrArg trNorm hsplit
    _ ≤ trNorm (T00 + T11) + trNorm T01 := htri1
    _ ≤ trNorm T00 + trNorm T11 + trNorm T01 := by linarith
    _ ≤ ε_L + ε_L + 2 * Real.sqrt ε_L := by linarith
    _ = 2 * ε_L + 2 * Real.sqrt ε_L := by ring

lemma abs_diff_lam_norm_inner_sq_le
    {n : ℕ} (e : OrthonormalBasis (Fin n) ℂ E) (lam : Fin n → ℝ)
    (hlam_nn : ∀ i, 0 ≤ lam i) (hlam_sum : ∑ i : Fin n, lam i = 1)
    {G : E →L[ℂ] E} (hG_eig : ∀ i, G (e i) = (lam i : ℂ) • e i)
    (hG_sa : IsSelfAdjoint G)
    (L : E →L[ℂ] E) (hL : ‖L‖ ≤ 1) {ε_L : ℝ}
    (hL_tr : ∀ S : E →L[ℂ] E, ‖S‖ ≤ 1 →
      (LinearMap.trace ℂ E (S * (star L * G * L - G)).toLinearMap).re ≤ ε_L) :
    ∑ i : Fin n, ∑ i' : Fin n, |lam i - lam i'| * ‖⟪e i, L (e i')⟫_ℂ‖ ^ 2 ≤
      2 * Real.sqrt (2 * ε_L + 2 * Real.sqrt ε_L) := by
  let U := ContinuousLinearMap.egervaryDilation L 0
  obtain ⟨hU1, hU2⟩ := Unitary.mem_iff.mp (ContinuousLinearMap.egervaryDilation_mem_unitary 0 hL)
  let G_rt : E →L[ℂ] E :=
    ∑ i : Fin n, (Real.sqrt (lam i) : ℂ) • InnerProductSpace.rankOne ℂ (e i) (e i)
  have hG_rt_eig : ∀ i : Fin n, G_rt (e i) = (Real.sqrt (lam i) : ℂ) • e i := fun i ↦ by
    simp only [G_rt, FunLike.coe_sum, Finset.sum_apply, smul_apply, InnerProductSpace.rankOne_apply]
    rw [Finset.sum_eq_single i]
    · rw [orthonormal_iff_ite.mp e.orthonormal i i]; simp
    · intro j _ hji; simp [orthonormal_iff_ite.mp e.orthonormal j i, hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hG_rt_sa : IsSelfAdjoint G_rt := by
    rw [IsSelfAdjoint, star_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [star_smul, Complex.star_def, Complex.conj_ofReal, ContinuousLinearMap.star_eq_adjoint,
      InnerProductSpace.adjoint_rankOne]
  have hG_rt_nn : 0 ≤ G_rt :=
    nonneg_of_eigenbasis e (fun i ↦ Real.sqrt (lam i)) (fun _ ↦ Real.sqrt_nonneg _)
      hG_rt_eig hG_rt_sa
  have hG_rt_sq : G_rt * G_rt = G := by
    ext y
    conv_lhs => rw [← e.sum_repr' y]
    conv_rhs => rw [← e.sum_repr' y]
    simp only [mul_apply_eq_comp, map_sum, map_smul, hG_rt_eig, hG_eig, smul_smul,
      ← Complex.ofReal_mul, Real.mul_self_sqrt (hlam_nn _)]
  let G_hat : FinRankSA (PiLp 2 (fun _ : Fin 2 ↦ E)) :=
    ⟨PiLp.singleEntryCLM (0 : Fin 2) 0 G, by
      rw [IsSelfAdjoint, PiLp.star_singleEntryCLM, hG_sa.star_eq], inferInstance⟩
  let X_hat : FinRankSA (PiLp 2 (fun _ : Fin 2 ↦ E)) :=
    ⟨PiLp.singleEntryCLM (0 : Fin 2) 0 G_rt, by
      rw [IsSelfAdjoint, PiLp.star_singleEntryCLM, hG_rt_sa.star_eq], inferInstance⟩
  let UGU_hat : FinRankSA (PiLp 2 (fun _ : Fin 2 ↦ E)) := conjU (star U) G_hat
  let Y_hat : FinRankSA (PiLp 2 (fun _ : Fin 2 ↦ E)) := conjU (star U) X_hat
  have hX_pos : 0 ≤ X_hat.op := singleEntryCLM_diag_nonneg 0 hG_rt_nn
  have hY_pos : 0 ≤ Y_hat.op := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive]
    change (star U ∘L X_hat.op ∘L (star U).adjoint).IsPositive
    exact (ContinuousLinearMap.nonneg_iff_isPositive.mp hX_pos).conj_adjoint (star U)
  have hG_sq : G_hat.op = X_hat.op * X_hat.op := by
    simp [G_hat, X_hat, hG_rt_sq]
  have hY_sq : UGU_hat.op = Y_hat.op * Y_hat.op := by
    simp only [UGU_hat, Y_hat, conjU_op, star_star]
    calc star U * G_hat.op * U = star U * (X_hat.op * X_hat.op) * U := by rw [hG_sq]
      _ = star U * X_hat.op * (U * star U) * X_hat.op * U := by rw [hU2]; simp [mul_assoc]
      _ = (star U * X_hat.op * U) * (star U * X_hat.op * U) := by simp [mul_assoc]
  have hPS := (powers_stormer hX_pos hY_pos hG_sq hY_sq).trans
    (trace_norm_bound_dilation e lam hlam_nn hlam_sum hG_eig hG_sa L hL hL_tr)
  have htr_D2 : ∑ i' : Fin n, ‖(G_rt * L - L * G_rt) (e i')‖ ^ 2 ≤
      (trOp (Y_hat - X_hat).op (Y_hat - X_hat)).re := by
    let b2 := Pi.orthonormalBasis (fun _ : Fin 2 ↦ e)
    have htr_sum : (trOp (Y_hat - X_hat).op (Y_hat - X_hat)).re =
        ∑ idx : (_ : Fin 2) × Fin n, ‖(Y_hat - X_hat).op (b2 idx)‖ ^ 2 := by
      rw [trOp_top_eq_trace, LinearMap.trace_eq_sum_inner _ b2, Complex.re_sum]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      change (⟪b2 idx, ((Y_hat - X_hat).op * (Y_hat - X_hat).op) (b2 idx)⟫_ℂ).re = _
      have hadj : ⟪b2 idx, ((Y_hat - X_hat).op * (Y_hat - X_hat).op) (b2 idx)⟫_ℂ =
          ⟪(Y_hat - X_hat).op (b2 idx), (Y_hat - X_hat).op (b2 idx)⟫_ℂ := by
        change ⟪b2 idx, (Y_hat - X_hat).op ((Y_hat - X_hat).op (b2 idx))⟫_ℂ = _
        rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
          (Y_hat - X_hat).sa.star_eq]
      rw [hadj, ← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]
    rw [htr_sum, Fintype.sum_sigma, Fin.sum_univ_two]
    have hnonneg : 0 ≤ ∑ i : Fin n, ‖(Y_hat - X_hat).op (b2 ⟨1, i⟩)‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hle_inl : ∑ i' : Fin n, ‖(G_rt * L - L * G_rt) (e i')‖ ^ 2 ≤
        ∑ i' : Fin n, ‖(Y_hat - X_hat).op (b2 ⟨0, i'⟩)‖ ^ 2 := by
      refine Finset.sum_le_sum fun i' _ ↦ ?_
      have hcomm_op : (Y_hat - X_hat).op = star U * (X_hat.op * U - U * X_hat.op) := by
        simp only [sub_op, Y_hat, conjU_op, star_star, mul_sub, ← mul_assoc]
        rw [hU1, one_mul]
      have hnorm_U : ∀ z : PiLp 2 (fun _ : Fin 2 ↦ E), ‖star U z‖ = ‖z‖ := fun z ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
        have h1 : ⟪star U z, star U z⟫_ℂ = ⟪z, z⟫_ℂ := by
          rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
            star_star]
          have := congrArg
            (fun T : PiLp 2 (fun _ : Fin 2 ↦ E) →L[ℂ] PiLp 2 (fun _ : Fin 2 ↦ E) ↦ T z) hU2
          simpa [mul_apply_eq_comp] using congrArg (fun w ↦ ⟪z, w⟫_ℂ) this
        calc ‖star U z‖ ^ 2 = (⟪star U z, star U z⟫_ℂ).re := by
              rw [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]
          _ = (⟪z, z⟫_ℂ).re := by rw [h1]
          _ = ‖z‖ ^ 2 := by rw [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]
      rw [hcomm_op, mul_apply_eq_comp, hnorm_U]
      have h0_eq : ((X_hat.op * U - U * X_hat.op) (b2 ⟨0, i'⟩)) 0 =
          (G_rt * L - L * G_rt) (e i') := by
        simp [sub_apply, mul_apply_eq_comp, b2, Pi.orthonormalBasis_apply, X_hat, U,
          PiLp.singleEntryCLM_apply, ContinuousLinearMap.egervaryDilation_apply_zero]
      rw [← h0_eq]
      have hcoord : ∀ w : PiLp 2 (fun _ : Fin 2 ↦ E), ‖w 0‖ ^ 2 ≤ ‖w‖ ^ 2 := fun w ↦ by
        have hw : (⟪w, w⟫_ℂ).re = (⟪w 0, w 0⟫_ℂ).re + (⟪w 1, w 1⟫_ℂ).re := by
          rw [PiLp.inner_apply, Fin.sum_univ_two, Complex.add_re]
        have h0' : (⟪w 0, w 0⟫_ℂ).re = ‖w 0‖ ^ 2 := by
          rw [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]
        have hw' : (⟪w, w⟫_ℂ).re = ‖w‖ ^ 2 := by
          rw [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]
        have h1nn : 0 ≤ (⟪w 1, w 1⟫_ℂ).re := by
          rw [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]; exact sq_nonneg _
        linarith
      exact hcoord _
    linarith
  have hcomm_sq : ∑ i : Fin n, ∑ i' : Fin n,
      (Real.sqrt (lam i) - Real.sqrt (lam i')) ^ 2 * ‖⟪e i, L (e i')⟫_ℂ‖ ^ 2 ≤
      2 * ε_L + 2 * Real.sqrt ε_L := by
    have heq : ∑ i : Fin n, ∑ i' : Fin n,
        (Real.sqrt (lam i) - Real.sqrt (lam i')) ^ 2 * ‖⟪e i, L (e i')⟫_ℂ‖ ^ 2 =
        ∑ i' : Fin n, ‖(G_rt * L - L * G_rt) (e i')‖ ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i' _ ↦ ?_
      rw [← e.sum_sq_norm_inner_right]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hin : ⟪e i, (G_rt * L - L * G_rt) (e i')⟫_ℂ =
          ((Real.sqrt (lam i) - Real.sqrt (lam i') : ℝ) : ℂ) * ⟪e i, L (e i')⟫_ℂ := by
        rw [sub_apply, inner_sub_right, mul_apply_eq_comp, mul_apply_eq_comp, hG_rt_eig i',
          map_smul, inner_smul_right]
        have hadj : ⟪e i, G_rt (L (e i'))⟫_ℂ = (Real.sqrt (lam i) : ℂ) * ⟪e i, L (e i')⟫_ℂ := by
          rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
            hG_rt_sa.star_eq, hG_rt_eig i, inner_smul_left, Complex.conj_ofReal]
        rw [hadj]
        push_cast; ring
      rw [hin, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [heq]
    exact htr_D2.trans hPS
  have hsum_col : ∀ i' : Fin n, ∑ i : Fin n, ‖⟪e i, L (e i')⟫_ℂ‖ ^ 2 ≤ 1 := fun i' ↦ by
    rw [e.sum_sq_norm_inner_right]
    have h1 : ‖L (e i')‖ ≤ 1 := (L.le_opNorm _).trans (by rw [e.norm_eq_one i']; linarith)
    nlinarith [norm_nonneg (L (e i'))]
  have hsum_row : ∀ i : Fin n, ∑ i' : Fin n, ‖⟪e i, L (e i')⟫_ℂ‖ ^ 2 ≤ 1 := fun i ↦ by
    have heq : ∑ i' : Fin n, ‖⟪e i, L (e i')⟫_ℂ‖ ^ 2 =
        ∑ i' : Fin n, ‖⟪e i', star L (e i)⟫_ℂ‖ ^ 2 :=
      Finset.sum_congr rfl fun i' _ ↦ by
        rw [ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.adjoint_inner_left,
          ← inner_conj_symm, Complex.norm_conj]
    rw [heq, e.sum_sq_norm_inner_right]
    have h1 : ‖star L (e i)‖ ≤ 1 :=
      ((star L).le_opNorm _).trans (by rw [norm_star, e.norm_eq_one i]; linarith)
    nlinarith [norm_nonneg (star L (e i))]
  have hsum_plus : ∑ i : Fin n, ∑ i' : Fin n,
      (Real.sqrt (lam i) + Real.sqrt (lam i')) ^ 2 * ‖⟪e i, L (e i')⟫_ℂ‖ ^ 2 ≤ 4 := by
    calc ∑ i : Fin n, ∑ i' : Fin n,
          (Real.sqrt (lam i) + Real.sqrt (lam i')) ^ 2 * ‖⟪e i, L (e i')⟫_ℂ‖ ^ 2
        ≤ ∑ i : Fin n, ∑ i' : Fin n, (2 * lam i + 2 * lam i') * ‖⟪e i, L (e i')⟫_ℂ‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun i' _ ↦ ?_
          have hsq := sq_nonneg (Real.sqrt (lam i) - Real.sqrt (lam i'))
          have hi := Real.sq_sqrt (hlam_nn i)
          have hi' := Real.sq_sqrt (hlam_nn i')
          exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
      _ = 2 * (∑ i : Fin n, lam i * ∑ i' : Fin n, ‖⟪e i, L (e i')⟫_ℂ‖ ^ 2) +
            2 * (∑ i' : Fin n, lam i' * ∑ i : Fin n, ‖⟪e i, L (e i')⟫_ℂ‖ ^ 2) := by
          simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
          rw [Finset.sum_comm (f := fun i i' ↦ lam i' * ‖⟪e i, L (e i')⟫_ℂ‖ ^ 2)]
          simp_rw [← Finset.mul_sum]
      _ ≤ 2 * (∑ i : Fin n, lam i * 1) + 2 * (∑ i' : Fin n, lam i' * 1) :=
          add_le_add
            (mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hsum_row i) (hlam_nn i))
              zero_le_two)
            (mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun i' _ ↦ mul_le_mul_of_nonneg_left (hsum_col i') (hlam_nn i'))
              zero_le_two)
      _ = 4 := by simp only [mul_one, hlam_sum]; norm_num
  have hprod_eq :
      (∑ i : Fin n, ∑ i' : Fin n, |lam i - lam i'| * ‖⟪e i, L (e i')⟫_ℂ‖ ^ 2) =
        ∑ p : Fin n × Fin n,
          (|Real.sqrt (lam p.1) - Real.sqrt (lam p.2)| * ‖⟪e p.1, L (e p.2)⟫_ℂ‖) *
          ((Real.sqrt (lam p.1) + Real.sqrt (lam p.2)) * ‖⟪e p.1, L (e p.2)⟫_ℂ‖) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun i' _ ↦ ?_
    have hpos : 0 ≤ Real.sqrt (lam i) + Real.sqrt (lam i') :=
      add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hdiff : |Real.sqrt (lam i) - Real.sqrt (lam i')| *
        (Real.sqrt (lam i) + Real.sqrt (lam i')) = |lam i - lam i'| := by
      rw [← abs_of_nonneg hpos, ← abs_mul]
      have h1 := Real.mul_self_sqrt (hlam_nn i)
      have h2 := Real.mul_self_sqrt (hlam_nn i')
      congr 1; nlinarith
    calc |lam i - lam i'| * ‖⟪e i, L (e i')⟫_ℂ‖ ^ 2
        = (|Real.sqrt (lam i) - Real.sqrt (lam i')| *
            (Real.sqrt (lam i) + Real.sqrt (lam i'))) * ‖⟪e i, L (e i')⟫_ℂ‖ ^ 2 := by rw [hdiff]
      _ = _ := by ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n × Fin n))
    (fun p ↦ |Real.sqrt (lam p.1) - Real.sqrt (lam p.2)| * ‖⟪e p.1, L (e p.2)⟫_ℂ‖)
    (fun p ↦ (Real.sqrt (lam p.1) + Real.sqrt (lam p.2)) * ‖⟪e p.1, L (e p.2)⟫_ℂ‖)
  rw [← hprod_eq] at hcs
  have h2e_nn : 0 ≤ 2 * ε_L + 2 * Real.sqrt ε_L :=
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (sq_nonneg _) (sq_nonneg _)).trans hcomm_sq
  have hsq_minus : (∑ p : Fin n × Fin n,
      (|Real.sqrt (lam p.1) - Real.sqrt (lam p.2)| * ‖⟪e p.1, L (e p.2)⟫_ℂ‖) ^ 2) ≤
      2 * ε_L + 2 * Real.sqrt ε_L := by
    rw [Fintype.sum_prod_type]; simpa [mul_pow, sq_abs] using hcomm_sq
  have hsq_plus : (∑ p : Fin n × Fin n,
      ((Real.sqrt (lam p.1) + Real.sqrt (lam p.2)) * ‖⟪e p.1, L (e p.2)⟫_ℂ‖) ^ 2) ≤ 4 := by
    rw [Fintype.sum_prod_type]; simpa [mul_pow] using hsum_plus
  have hcs_bnd : (∑ i : Fin n, ∑ i' : Fin n, |lam i - lam i'| * ‖⟪e i, L (e i')⟫_ℂ‖ ^ 2) ^ 2 ≤
      (2 * ε_L + 2 * Real.sqrt ε_L) * 4 :=
    hcs.trans (mul_le_mul hsq_minus hsq_plus (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) h2e_nn)
  have hsqrt := Real.sqrt_le_sqrt hcs_bnd
  rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (abs_nonneg _) (sq_nonneg _)), Real.sqrt_mul h2e_nn] at hsqrt
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  rw [h4, mul_comm] at hsqrt
  exact hsqrt

end TraceNormDilation

end TraceDilationDetail

end VonNeumannAlgebra
