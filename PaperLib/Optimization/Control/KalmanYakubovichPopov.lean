/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.Observability
public import PaperLib.Optimization.Control.FrequencyResponse
public import PaperLib.Optimization.Control.Passivity.LinearKYP
public import Mathlib.LinearAlgebra.Matrix.PosDef

import PaperLib.Analysis.Matrix.HurwitzLyapunov
import PaperLib.Analysis.ODE.RouthHurwitz
import PaperLib.Optimization.Control.Riccati.ContinuousExistence
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.QuadraticBounds

/-!
# The Kalman–Yakubovich–Popov LMI Theorem for SISO Systems

This module proves the strict finite-dimensional Kalman–Yakubovich–Popov (KYP) Linear Matrix
Inequality (LMI) theorem under standard Lean axioms without requiring controllability or
observability assumptions:

1. **Hahn–Banach LMI duality**: open-cone separation of the negative positive-definite cone
   `{Z | (-Z).PosDef}` from the affine KYP range in the space of symmetric `(n ⊕ Unit)` matrices.
2. **Skew-symmetric spectral factorization and frequency-domain contradiction**: spectral
   factorization of a dual positive-semidefinite witness `W = V Vᵀ`, range-kernel reduction
   producing a skew-symmetric generator `Xtilde * Ω = A * Xtilde + B * uhatᵀ`, and Hermitian
   eigendecomposition of `j Ω` contradicting `∀ ω, Re W(jω) < γ`.
3. **Strict and Lyapunov-perturbed KYP LMI theorems**:
   `Matrix.exists_posDef_kyp_strict_of_hurwitz_freq_lt`,
   `Matrix.exists_posDef_kyp_of_hurwitz_freq_lt`, quadratic dissipation
   `Matrix.dotProduct_kyp_le_neg_mul`, and concrete `Fin 2` active and Nyquist-threshold sharpness
   witnesses (`Matrix.kyp_finTwo_witnesses`).

## Main declarations

* `Matrix.exists_posDef_kyp_strict_of_hurwitz_freq_lt`,
  `Matrix.exists_posDef_kyp_of_hurwitz_freq_lt`,
  `Matrix.dotProduct_kyp_le_neg_mul`.
* `Matrix.kyp_finTwo_witnesses`.

## References

* Nikita Savin, Elena Ambrosovskaya, Dmitry Romaev, Anton Proskurnikov, *Assessing Linear
  Control Strategies for Zero-Speed Fin Roll Damping*, arXiv:2507.05867 (2025) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Matrix Metric Set

namespace Matrix

/-! ### 1. Hahn–Banach LMI Duality and Skew-Symmetric Spectral Proof of SISO KYP -/

section KYPProof

open scoped Matrix.Norms.Elementwise InnerProductSpace

private lemma sq_sum_abs_le_card_mul_sum_sq {m : Type*} [Fintype m] (v : m → ℝ) :
    (∑ i : m, |v i|) ^ 2 ≤ Fintype.card m * ∑ i : m, |v i| ^ 2 := by
  have h0 : 0 ≤ ∑ i : m, ∑ j : m, (|v i| - |v j|) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have h1 : (∑ i : m, ∑ j : m, |v i| ^ 2) = Fintype.card m * ∑ i : m, |v i| ^ 2 := by
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  have h2 : (∑ i : m, ∑ j : m, 2 * |v i| * |v j|) = 2 * (∑ i : m, |v i|) ^ 2 :=
    by simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, sq]
  have h3 : (∑ i : m, ∑ j : m, |v j| ^ 2) = Fintype.card m * ∑ i : m, |v i| ^ 2 := by
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hsplit : (∑ i : m, ∑ j : m, (|v i| - |v j|) ^ 2) =
      (∑ i : m, ∑ j : m, |v i| ^ 2) - (∑ i : m, ∑ j : m, 2 * |v i| * |v j|) +
      (∑ i : m, ∑ j : m, |v j| ^ 2) := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  linarith

private def symmSubmodule (m : Type*) : Submodule ℝ (Matrix m m ℝ) where
  carrier := {Z | Z.IsSymm}
  zero_mem' := Matrix.isSymm_zero
  add_mem' h₁ h₂ := h₁.add h₂
  smul_mem' _ _ h := h.smul _

private def negPosDefSet (m : Type*) : Set (symmSubmodule m) :=
  {Z | (-Z.val).PosDef}

private lemma convex_negPosDefSet (m : Type*) : Convex ℝ (negPosDefSet m) := by
  intro Z₁ hZ₁ Z₂ hZ₂ a b ha hb hab
  change (-Z₁.val).PosDef at hZ₁
  change (-Z₂.val).PosDef at hZ₂
  change (-(a • Z₁.val + b • Z₂.val)).PosDef
  rw [neg_add, ← smul_neg, ← smul_neg]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    rw [zero_smul, zero_add, hb1, one_smul]
    exact hZ₂
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · have ha1 : a = 1 := by linarith
      rw [zero_smul, add_zero, ha1, one_smul]
      exact hZ₁
    · exact (hZ₁.smul ha_pos).add (hZ₂.smul hb_pos)

private lemma isOpen_negPosDefSet (m : Type*) [Finite m] :
    IsOpen (negPosDefSet m) := by
  classical
  cases nonempty_fintype m
  by_cases hm : IsEmpty m
  · have huniv : negPosDefSet m = Set.univ := by
      ext Z
      refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
      change (-(Z.val)).PosDef
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨Matrix.isHermitian_iff_isSymm.mpr Z.property.neg, fun x hx ↦ ?_⟩
      exact absurd (Subsingleton.elim x 0) hx
    rw [huniv]
    exact isOpen_univ
  · rw [not_isEmpty_iff] at hm
    refine Metric.isOpen_iff.mpr fun Z hZ ↦ ?_
    have hM : (-Z.val).PosDef := hZ
    obtain ⟨a, _, ha_pos, _, ha_lb⟩ := TauCeti.exists_uniform_quadratic_bounds
      (fun _ : Unit ↦ -Z.val) continuous_const (fun _ ↦ hM)
    have hcard_pos : (0 : ℝ) < Fintype.card m := Nat.cast_pos.mpr Fintype.card_pos
    set δ : ℝ := a / (Fintype.card m : ℝ)
    refine ⟨δ, div_pos ha_pos hcard_pos, fun Z' hZ'_dist ↦ ?_⟩
    rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm] at hZ'_dist
    change (-(Z'.val)).PosDef
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr Z'.property.neg, fun v hv ↦ ?_⟩
    rw [star_trivial]
    set ξ : EuclideanSpace ℝ m := WithLp.toLp 2 v
    have hξ_norm : ‖ξ‖ ^ 2 = v ⬝ᵥ v := by
      simpa [ξ, dotProduct, sq] using EuclideanSpace.real_norm_sq_eq ξ
    have hquad_lb : a * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((-Z.val) *ᵥ v) := by
      have h1 := (ha_lb () ξ).1
      rw [hξ_norm, Matrix.toQuadraticForm'_apply] at h1
      simpa [ξ, Matrix.neg_mulVec, dotProduct_neg] using h1
    have hcs : (∑ i : m, |v i|) ^ 2 ≤ Fintype.card m * ∑ i : m, |v i| ^ 2 :=
      sq_sum_abs_le_card_mul_sum_sq v
    have hdiff_ub : |v ⬝ᵥ ((Z'.val - Z.val) *ᵥ v)| ≤
        ‖Z'.val - Z.val‖ * (Fintype.card m * (v ⬝ᵥ v)) := by
      calc |v ⬝ᵥ ((Z'.val - Z.val) *ᵥ v)|
          = |∑ i : m, v i * ∑ j : m, (Z'.val - Z.val) i j * v j| := by
            simp [dotProduct, mulVec]
        _ ≤ ∑ i : m, |v i| * ∑ j : m, ‖Z'.val - Z.val‖ * |v j| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
            rw [abs_mul]
            refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun j _ ↦ ?_)) (abs_nonneg _)
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right
              ((Matrix.norm_le_iff (norm_nonneg (Z'.val - Z.val))).mp le_rfl i j) (abs_nonneg _)
        _ = ‖Z'.val - Z.val‖ * (∑ i : m, |v i|) ^ 2 := by
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
            ring
        _ ≤ ‖Z'.val - Z.val‖ * (Fintype.card m * ∑ i : m, |v i| ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (norm_nonneg _)
        _ = ‖Z'.val - Z.val‖ * (Fintype.card m * (v ⬝ᵥ v)) := by
            simp [dotProduct, sq]
    have hvv_pos : 0 < v ⬝ᵥ v := by
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
      exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (v i))
        ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
    have hdiff_lt : ‖Z'.val - Z.val‖ * Fintype.card m < a := by
      rw [← lt_div_iff₀ hcard_pos]
      exact hZ'_dist
    have hsub_eq : v ⬝ᵥ ((-Z'.val) *ᵥ v) = v ⬝ᵥ ((-Z.val) *ᵥ v) - v ⬝ᵥ ((Z'.val - Z.val) *ᵥ v) := by
      simp only [neg_mulVec, sub_mulVec, dotProduct_neg, dotProduct_sub]; ring
    rw [hsub_eq]
    have hle_abs := le_abs_self (v ⬝ᵥ ((Z'.val - Z.val) *ᵥ v))
    nlinarith

private noncomputable def symElem {m : Type*} [DecidableEq m] (i j : m) :
    symmSubmodule m :=
  ⟨(1 / 2 : ℝ) • (Matrix.single i j 1 + Matrix.single j i 1), by
    ext a b
    simp only [Matrix.transpose_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.single_apply,
      smul_eq_mul, and_comm]
    ring⟩

private lemma symElem_repr {m : Type*} [Fintype m] [DecidableEq m] (Z : symmSubmodule m) :
    Z = ∑ i : m, ∑ j : m, Z.val i j • symElem i j := by
  have hcoe : (∑ i : m, ∑ j : m, Z.val i j • symElem i j).val =
      ∑ i : m, ∑ j : m, Z.val i j • (symElem i j).val := by
    simp only [Submodule.coe_sum, SetLike.val_smul]
  ext a b
  rw [hcoe]
  simp only [Matrix.sum_apply, Matrix.smul_apply, symElem, Matrix.add_apply, Matrix.single_apply,
    smul_eq_mul]
  have h1 : (∑ i : m, ∑ j : m, Z.val i j * ((1 / 2 : ℝ) *
      ((if i = a ∧ j = b then 1 else 0) + (if j = a ∧ i = b then 1 else 0)))) =
      (1 / 2 : ℝ) * (Z.val a b + Z.val b a) := by
    have ha : (∑ i : m, ∑ j : m, Z.val i j * (if i = a ∧
        j = b then (1 : ℝ) else 0)) = Z.val a b := by
      rw [Finset.sum_eq_single a (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hi])
        (fun h ↦ absurd (Finset.mem_univ a) h),
        Finset.sum_eq_single b (fun j _ hj ↦ by simp [hj])
        (fun h ↦ absurd (Finset.mem_univ b) h)]
      simp
    have hb : (∑ i : m, ∑ j : m, Z.val i j * (if j = a ∧
        i = b then (1 : ℝ) else 0)) = Z.val b a := by
      rw [Finset.sum_eq_single b (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hi])
        (fun h ↦ absurd (Finset.mem_univ b) h),
        Finset.sum_eq_single a (fun j _ hj ↦ by simp [hj])
        (fun h ↦ absurd (Finset.mem_univ a) h)]
      simp
    have hsplit : ∀ i j : m, Z.val i j * ((1 / 2 : ℝ) *
        ((if i = a ∧ j = b then (1 : ℝ) else 0) + (if j = a ∧ i = b then (1 : ℝ) else 0))) =
        (1 / 2 : ℝ) * (Z.val i j * (if i = a ∧ j = b then 1 else 0) +
          Z.val i j * (if j = a ∧ i = b then 1 else 0)) := fun _ _ ↦ by ring
    simp_rw [hsplit, ← Finset.mul_sum, Finset.sum_add_distrib, ha, hb]
  rw [h1, Z.property.apply b a]
  ring

private lemma dual_symmSubmodule_repr {m : Type*} [Fintype m]
    (f : StrongDual ℝ (symmSubmodule m)) :
    ∃ W : Matrix m m ℝ, W.IsSymm ∧
      ∀ Z : symmSubmodule m, f Z = ∑ i : m, ∑ j : m, W i j * Z.val i j := by
  classical
  refine ⟨Matrix.of fun i j ↦ f (symElem i j), ?_, fun Z ↦ ?_⟩
  · ext i j
    have hsym : symElem j i = symElem i j := by
      ext a b
      simp only [symElem, Matrix.smul_apply, Matrix.add_apply, Matrix.single_apply, smul_eq_mul,
        and_comm]
      ring
    simp [Matrix.transpose_apply, hsym]
  · conv_lhs => rw [symElem_repr Z]
    simp only [map_sum, map_smul, smul_eq_mul, Matrix.of_apply, mul_comm (Z.val _ _)]

private lemma sum_sum_unit_mul {n : Type*} [Fintype n] (W Z : Matrix (n ⊕ Unit) (n ⊕ Unit) ℝ) :
    (∑ i : n ⊕ Unit, ∑ j : n ⊕ Unit, W i j * Z i j) =
      (∑ i : n, ∑ j : n, W (Sum.inl i) (Sum.inl j) * Z (Sum.inl i) (Sum.inl j)) +
      (∑ i : n, W (Sum.inl i) (Sum.inr ()) * Z (Sum.inl i) (Sum.inr ())) +
      (∑ j : n, W (Sum.inr ()) (Sum.inl j) * Z (Sum.inr ()) (Sum.inl j)) +
      W (Sum.inr ()) (Sum.inr ()) * Z (Sum.inr ()) (Sum.inr ()) := by
  have huniv : (Finset.univ : Finset Unit) = {()} := rfl
  simp only [Fintype.sum_sum_type, huniv, Finset.sum_singleton, Finset.sum_add_distrib]
  ring

private lemma sum_mul_lyapunov {n : Type*} [Fintype n] (A W₁₁ S : Matrix n n ℝ) :
    (∑ i : n, ∑ j : n, W₁₁ i j * (Aᵀ * S + S * A) i j) =
      ∑ i : n, ∑ j : n, (A * W₁₁ + W₁₁ * Aᵀ) i j * S i j := by
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, mul_add, add_mul,
    Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  congr 1
  · have hL1 : (∑ i : n, ∑ j : n, ∑ k : n, W₁₁ i j * (A k i * S k j)) =
        ∑ j : n, ∑ k : n, ∑ i : n, W₁₁ i j * (A k i * S k j) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
    have hL2 : (∑ j : n, ∑ k : n, ∑ i : n, W₁₁ i j * (A k i * S k j)) =
        ∑ k : n, ∑ i : n, ∑ j : n, W₁₁ i j * (A k i * S k j) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
    have hR1 : (∑ i : n, ∑ j : n, ∑ k : n, A i k * W₁₁ k j * S i j) =
        ∑ i : n, ∑ k : n, ∑ j : n, A i k * W₁₁ k j * S i j :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    rw [hL1, hL2, hR1]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ by ring
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma entry_eq_of_isSymm {k : Type*} {M : Matrix k k ℝ} (hM : M.IsSymm) (a b : k) :
    M a b = M b a := by
  simpa only [Matrix.transpose_apply] using congrFun (congrFun hM.eq b) a

private lemma isSymm_mul_add_mul_transpose {n : Type*} [Fintype n] (A W₁₁ : Matrix n n ℝ)
    (hW₁₁ : W₁₁.IsSymm) : (A * W₁₁ + W₁₁ * Aᵀ).IsSymm := by
  ext i j
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [add_comm]
  congr 1 <;> refine Finset.sum_congr rfl fun k _ ↦ ?_
  · rw [entry_eq_of_isSymm hW₁₁ j k, mul_comm]
  · rw [entry_eq_of_isSymm hW₁₁ k i, mul_comm]

private lemma dotProduct_mulVec_sum_elim {n : Type*} [Fintype n]
    (W : Matrix (n ⊕ Unit) (n ⊕ Unit) ℝ) (x : n → ℝ) (y : ℝ) :
    Sum.elim x (fun _ : Unit ↦ y) ⬝ᵥ (W *ᵥ Sum.elim x (fun _ : Unit ↦ y)) =
      (∑ i : n, ∑ j : n, x i * (W (Sum.inl i) (Sum.inl j) * x j)) +
      (∑ i : n, x i * (W (Sum.inl i) (Sum.inr ()) * y)) +
      (∑ j : n, y * (W (Sum.inr ()) (Sum.inl j) * x j)) +
      y * (W (Sum.inr ()) (Sum.inr ()) * y) := by
  have huniv : (Finset.univ : Finset Unit) = {()} := rfl
  simp only [dotProduct, mulVec, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    huniv, Finset.sum_singleton]
  simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  ring

private lemma hahn_banach_kyp_dual {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (hA : A.IsHurwitzStable) (B C : n → ℝ) (γ : ℝ)
    (hno : ¬ ∃ P : Matrix n n ℝ, P.IsSymm ∧
      (-(PaperLib.Dynamics.kypMatrix A B C 0 P (2 * γ) (-1) 0)).PosDef) :
    ∃ (W₁₁ : Matrix n n ℝ) (w₁₂ : n → ℝ) (w₂₂ : ℝ),
      let W : Matrix (n ⊕ Unit) (n ⊕ Unit) ℝ :=
        Matrix.fromBlocks W₁₁ (Matrix.of fun i _ ↦ w₁₂ i)
          (Matrix.of fun _ j ↦ w₁₂ j) (Matrix.of fun _ _ ↦ w₂₂)
      W.PosSemidef ∧ 0 < w₂₂ ∧ γ * w₂₂ ≤ dotProduct C w₁₂ ∧
        A * W₁₁ + W₁₁ * Aᵀ + Matrix.vecMulVec B w₁₂ + Matrix.vecMulVec w₁₂ B = 0 := by
  set m := n ⊕ Unit
  let L_sub : symmSubmodule n → symmSubmodule m := fun P ↦
    ⟨PaperLib.Dynamics.kypMatrix A B C 0 P.val (2 * γ) (-1) 0,
      PaperLib.Dynamics.kypMatrix_isSymm A B C 0 P.property (2 * γ) (-1) 0⟩
  let L_lin : symmSubmodule n →ₗ[ℝ] symmSubmodule m :=
    { toFun := fun P ↦ ⟨PaperLib.Dynamics.kypLyapunovBlock A B P.val,
        PaperLib.Dynamics.kypLyapunovBlock_isSymm A B P.property⟩
      map_add' := fun P₁ P₂ ↦ by
        ext x y
        rcases x with i | ⟨⟩ <;> rcases y with j | ⟨⟩
        · simp [Submodule.coe_add, Matrix.mul_add, Matrix.add_mul]; ring
        · simp [Submodule.coe_add, Matrix.add_mulVec]
        · simp [Submodule.coe_add, Matrix.vecMul_add]
        · simp [PaperLib.Dynamics.kypLyapunovBlock_inr_inr]
      map_smul' := fun r P ↦ by
        ext x y
        rcases x with i | ⟨⟩ <;> rcases y with j | ⟨⟩
        · simp only [PaperLib.Dynamics.kypLyapunovBlock_inl_inl, Submodule.coe_smul,
          Matrix.add_apply,
            Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
            RingHom.id_apply]
          rw [mul_add]
          congr 1 <;> rw [Finset.mul_sum] <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring
        · simp only [PaperLib.Dynamics.kypLyapunovBlock_inl_inr, Submodule.coe_smul, Matrix.mulVec,
            Matrix.smul_apply, dotProduct, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        · simp only [PaperLib.Dynamics.kypLyapunovBlock_inr_inl, Submodule.coe_smul, Matrix.vecMul,
            Matrix.smul_apply, dotProduct, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        · simp [PaperLib.Dynamics.kypLyapunovBlock_inr_inr] }
  have hL_eq : ∀ P : symmSubmodule n, L_sub P = L_lin P + L_sub 0 := fun P ↦ by
    ext (i | u) (j | v) <;> simp [L_sub, L_lin]
  have hrange_conv : Convex ℝ (Set.range L_sub) := by
    rintro _ ⟨P₁, rfl⟩ _ ⟨P₂, rfl⟩ a b ha hb hab
    refine ⟨a • P₁ + b • P₂, ?_⟩
    rw [hL_eq (a • P₁ + b • P₂), hL_eq P₁, hL_eq P₂, map_add, map_smul, map_smul,
      smul_add, smul_add]
    have h0 : a • L_sub 0 + b • L_sub 0 = L_sub 0 := by
      rw [← add_smul, hab, one_smul]
    calc a • L_lin P₁ + b • L_lin P₂ + L_sub 0
        = a • L_lin P₁ + b • L_lin P₂ + (a • L_sub 0 + b • L_sub 0) := by rw [h0]
      _ = (a • L_lin P₁ + a • L_sub 0) + (b • L_lin P₂ + b • L_sub 0) := by abel
  have hdisj : Disjoint (negPosDefSet m) (Set.range L_sub) := by
    rw [Set.disjoint_left]
    rintro Z hZ ⟨P, rfl⟩
    exact hno ⟨P.val, P.property, hZ⟩
  obtain ⟨f, u, hf_neg, hf_range⟩ := geometric_hahn_banach_open
    (convex_negPosDefSet m) (isOpen_negPosDefSet m) hrange_conv hdisj
  obtain ⟨W, hW_symm, hf_eq⟩ := dual_symmSubmodule_repr f
  have hW_psd : W.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr hW_symm, fun v ↦ ?_⟩
    rw [star_trivial]
    have hquad_nonneg : ∀ δ : ℝ, 0 < δ →
        0 ≤ (∑ i : m, ∑ j : m, W i j * (v i * v j)) + δ * ∑ i : m, W i i := by
      intro δ hδ
      by_contra hlt; push Not at hlt
      set S : ℝ := (∑ i : m, ∑ j : m, W i j * (v i * v j)) + δ * ∑ i : m, W i i
      set t : ℝ := (|u| + 1) / (-S)
      have ht_pos : 0 < t := div_pos (by positivity) (neg_pos.mpr hlt)
      let M_sym : symmSubmodule m :=
        ⟨(-t) • (Matrix.vecMulVec v v + δ • (1 : Matrix m m ℝ)), by
          ext i j
          simp only [Matrix.transpose_apply, Matrix.smul_apply, Matrix.add_apply,
            Matrix.vecMulVec_apply, Matrix.one_apply, smul_eq_mul, eq_comm]
          ring⟩
      have hM_mem : M_sym ∈ negPosDefSet m := by
        change (-(M_sym.val)).PosDef
        rw [Matrix.posDef_iff_dotProduct_mulVec]
        refine ⟨Matrix.isHermitian_iff_isSymm.mpr M_sym.property.neg, fun x hx ↦ ?_⟩
        rw [star_trivial]
        have hvv : x ⬝ᵥ (Matrix.vecMulVec v v *ᵥ x) = (x ⬝ᵥ v) ^ 2 := by
          simp only [dotProduct, mulVec, Matrix.vecMulVec_apply, sq, Finset.sum_mul,
            Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        have hcalc : x ⬝ᵥ ((-(M_sym.val)) *ᵥ x) =
            t * ((x ⬝ᵥ v) ^ 2 + δ * (x ⬝ᵥ x)) := by
          simp only [M_sym, neg_smul, neg_neg, smul_mulVec, add_mulVec, dotProduct_smul,
            dotProduct_add, one_mulVec, smul_eq_mul, hvv]
        rw [hcalc]
        obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
        have hxx : 0 < x ⬝ᵥ x := Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (x i))
          ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
        exact mul_pos ht_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hδ hxx))
      have hlt_u := hf_neg M_sym hM_mem
      rw [hf_eq] at hlt_u
      have hfM : (∑ i : m, ∑ j : m, W i j * M_sym.val i j) = -t * S := by
        have h1 : (∑ i : m, ∑ j : m, W i j * (if i = j then (1 : ℝ) else 0)) =
            ∑ i : m, W i i := Finset.sum_congr rfl fun i _ ↦ by
          rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj.symm])
            (fun h ↦ absurd (Finset.mem_univ i) h)]
          simp
        simp only [M_sym, Matrix.smul_apply, Matrix.add_apply, Matrix.vecMulVec_apply,
          Matrix.one_apply, smul_eq_mul]
        have hsp : ∀ i j : m, W i j * (-t * (v i * v j + δ * if i = j then 1 else 0)) =
            (-t) * (W i j * (v i * v j)) + (-t * δ) * (W i j * if i = j then 1 else 0) :=
          fun _ _ ↦ by ring
        simp_rw [hsp, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [h1]
        dsimp only [S]
        ring
      rw [hfM, show -t * S = |u| + 1 by dsimp only [t]; field_simp [hlt.ne]] at hlt_u
      linarith [le_abs_self u]
    have h0 : 0 ≤ ∑ i : m, ∑ j : m, W i j * (v i * v j) := by
      by_contra hlt; push Not at hlt
      set q : ℝ := ∑ i : m, ∑ j : m, W i j * (v i * v j)
      set δ : ℝ := (-q) / (2 * (|∑ i : m, W i i| + 1))
      have hδ_pos : 0 < δ := div_pos (neg_pos.mpr hlt) (by positivity)
      have hle := hquad_nonneg δ hδ_pos
      have h1 : ∑ i : m, W i i ≤ |∑ i : m, W i i| + 1 :=
        (le_abs_self _).trans (lt_add_one _).le
      have hne : (|∑ i : m, W i i| + 1 : ℝ) ≠ 0 := by positivity
      have hbound : δ * (∑ i : m, W i i) ≤ (-q) / 2 := by
        calc δ * (∑ i : m, W i i)
            ≤ δ * (|∑ i : m, W i i| + 1) := mul_le_mul_of_nonneg_left h1 hδ_pos.le
          _ = (-q) / 2 := by dsimp only [δ]; field_simp [hne]
      linarith
    have h0' : 0 ≤ ∑ i : m, ∑ j : m, v i * (W i j * v j) :=
      h0.trans_eq (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring)
    simpa only [dotProduct, mulVec, Finset.mul_sum] using h0'
  have hu_nonneg : 0 ≤ u := by
    by_contra hlt; push Not at hlt
    set t : ℝ := (-u) / (2 * (|∑ i : m, W i i| + 1))
    have ht_pos : 0 < t := div_pos (neg_pos.mpr hlt) (by positivity)
    let negOne : symmSubmodule m := ⟨(-t) • (1 : Matrix m m ℝ), by
      ext i j
      simp only [Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        eq_comm]⟩
    have hmem : negOne ∈ negPosDefSet m := by
      change (-(negOne.val)).PosDef
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨Matrix.isHermitian_iff_isSymm.mpr negOne.property.neg, fun x hx ↦ ?_⟩
      rw [star_trivial]
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
      have hxx : 0 < x ⬝ᵥ x := Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (x i))
        ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
      simpa [negOne, smul_mulVec, dotProduct_smul] using mul_pos ht_pos hxx
    have hlt_u := hf_neg negOne hmem
    rw [hf_eq] at hlt_u
    have hf1 : (∑ i : m, ∑ j : m, W i j * negOne.val i j) = -t * ∑ i : m, W i i := by
      have h1 : (∑ i : m, ∑ j : m, W i j * (if i = j then (1 : ℝ) else 0)) =
          ∑ i : m, W i i := Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj.symm])
          (fun h ↦ absurd (Finset.mem_univ i) h)]
        simp
      simp only [negOne, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      have hmul : ∀ i j : m, W i j * (-t * if i = j then (1 : ℝ) else 0) =
          (-t) * (W i j * if i = j then 1 else 0) := fun _ _ ↦ by ring
      simp_rw [hmul, ← Finset.mul_sum]
      rw [h1]
    rw [hf1] at hlt_u
    have h1 : ∑ i : m, W i i ≤ |∑ i : m, W i i| + 1 :=
      (le_abs_self _).trans (lt_add_one _).le
    have hne : (|∑ i : m, W i i| + 1 : ℝ) ≠ 0 := by positivity
    have h2 : t * (∑ i : m, W i i) ≤ (-u) / 2 := by
      calc t * (∑ i : m, W i i)
          ≤ t * (|∑ i : m, W i i| + 1) := mul_le_mul_of_nonneg_left h1 ht_pos.le
        _ = (-u) / 2 := by dsimp only [t]; field_simp [hne]
    linarith
  have hW_ne : W ≠ 0 := by
    intro h0
    let negOne : symmSubmodule m := ⟨-(1 : Matrix m m ℝ), by
      ext i j
      simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.one_apply, eq_comm]⟩
    have hmem : negOne ∈ negPosDefSet m := by
      change (-(negOne.val)).PosDef
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨Matrix.isHermitian_iff_isSymm.mpr negOne.property.neg, fun x hx ↦ ?_⟩
      rw [star_trivial]
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
      have hxx : 0 < x ⬝ᵥ x := Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (x i))
        ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
      have hmul : (-(negOne.val)) *ᵥ x = x := by simp [negOne]
      rw [hmul]
      exact hxx
    have hlt := hf_neg negOne hmem
    have hle := hf_range (L_sub 0) ⟨0, rfl⟩
    rw [hf_eq, h0] at hlt hle
    simp only [Matrix.zero_apply, zero_mul, Finset.sum_const_zero] at hlt hle
    linarith
  have hf_lin_zero : ∀ P : symmSubmodule n, f (L_lin P) = 0 := by
    intro P
    by_contra hne
    set t : ℝ := (u - f (L_sub 0) - 1) / f (L_lin P)
    have hle := hf_range (L_sub (t • P)) ⟨t • P, rfl⟩
    have hf_smul : f (t • L_lin P) = t * f (L_lin P) := f.map_smul t (L_lin P)
    have hmul : t * f (L_lin P) = u - f (L_sub 0) - 1 := by
      dsimp only [t]; field_simp [hne]
    rw [hL_eq, map_add, map_smul, hf_smul, hmul] at hle
    linarith
  have hf_zero_nonneg : 0 ≤ f (L_sub 0) :=
    hu_nonneg.trans (hf_range (L_sub 0) ⟨0, rfl⟩)
  set W₁₁ : Matrix n n ℝ := Matrix.of fun i j ↦ W (Sum.inl i) (Sum.inl j)
  set w₁₂ : n → ℝ := fun i ↦ W (Sum.inl i) (Sum.inr ())
  set w₂₂ : ℝ := W (Sum.inr ()) (Sum.inr ())
  have hW₁₁_symm : W₁₁.IsSymm := by
    ext i j
    exact entry_eq_of_isSymm hW_symm (Sum.inl j) (Sum.inl i)
  have hW_blocks : Matrix.fromBlocks W₁₁ (Matrix.of fun i _ ↦ w₁₂ i)
      (Matrix.of fun _ j ↦ w₁₂ j) (Matrix.of fun _ _ ↦ w₂₂) = W := by
    ext x y
    rcases x with i | ⟨⟩ <;> rcases y with j | ⟨⟩
    · rfl
    · rfl
    · exact entry_eq_of_isSymm hW_symm (Sum.inl j) (Sum.inr ())
    · rfl
  have helim_quad : ∀ r : ℝ,
      Sum.elim (r • w₁₂) (fun _ : Unit ↦ (1 : ℝ)) ⬝ᵥ
        (W *ᵥ Sum.elim (r • w₁₂) (fun _ ↦ 1)) =
        r ^ 2 * (w₁₂ ⬝ᵥ (W₁₁ *ᵥ w₁₂)) + 2 * r * (w₁₂ ⬝ᵥ w₁₂) + w₂₂ := by
    intro r
    change Sum.elim (r • w₁₂) (fun _ : Unit ↦ (1 : ℝ)) ⬝ᵥ
        ((W : Matrix (n ⊕ Unit) (n ⊕ Unit) ℝ) *ᵥ Sum.elim (r • w₁₂) (fun _ ↦ 1)) = _
    rw [dotProduct_mulVec_sum_elim]
    have hsym_sum : (∑ j : n, 1 * (W (Sum.inr ()) (Sum.inl j) * (r • w₁₂) j)) =
        ∑ i : n, (r • w₁₂) i * (W (Sum.inl i) (Sum.inr ()) * 1) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [entry_eq_of_isSymm hW_symm (Sum.inr ()) (Sum.inl i)]; ring
    rw [hsym_sum]
    simp only [Pi.smul_apply, smul_eq_mul, mul_one, one_mul]
    have hsum_quad : (∑ x : n, ∑ x_1 : n, r * w₁₂ x * (W (Sum.inl x) (Sum.inl x_1) *
        (r * w₁₂ x_1))) = r ^ 2 * (w₁₂ ⬝ᵥ (W₁₁ *ᵥ w₁₂)) := by
      simp only [dotProduct, mulVec, W₁₁, Matrix.of_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hsum_lin : (∑ x : n, r * w₁₂ x * W (Sum.inl x) (Sum.inr ())) =
        r * (w₁₂ ⬝ᵥ w₁₂) := by
      simp only [dotProduct, w₁₂, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum_quad, hsum_lin]
    dsimp only [w₂₂]
    ring
  have hsq_zero : ∀ M : Matrix n n ℝ,
      (∑ i : n, ∑ j : n, (M i j) ^ 2) = 0 → M = 0 := by
    intro M hsum
    ext i j
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
      Finset.sum_nonneg fun b _ ↦ sq_nonneg (M a b)).mp hsum i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
      sq_nonneg (M i b)).mp hi j (Finset.mem_univ j))
  refine ⟨W₁₁, w₁₂, w₂₂, hW_blocks.symm ▸ hW_psd, ?_, ?_, ?_⟩
  · have hw₂₂_nonneg : 0 ≤ w₂₂ := by
      have h := hW_psd.dotProduct_mulVec_nonneg (Sum.elim (0 : n → ℝ) (fun _ ↦ 1))
      rw [star_trivial] at h
      change 0 ≤ Sum.elim (0 : n → ℝ) (fun _ : Unit ↦ (1 : ℝ)) ⬝ᵥ
        ((W : Matrix (n ⊕ Unit) (n ⊕ Unit) ℝ) *ᵥ Sum.elim (0 : n → ℝ) (fun _ ↦ 1)) at h
      rw [dotProduct_mulVec_sum_elim] at h
      simpa [w₂₂] using h
    rcases hw₂₂_nonneg.eq_or_lt with hw0 | hw_pos
    · exfalso
      have hw₁₂_zero : w₁₂ = 0 := by
        by_contra hne
        have hdot_pos : 0 < w₁₂ ⬝ᵥ w₁₂ := by
          obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
          exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (w₁₂ i))
            ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
        set c : ℝ := w₁₂ ⬝ᵥ (W₁₁ *ᵥ w₁₂)
        set t : ℝ := -1 / (2 * (w₁₂ ⬝ᵥ w₁₂))
        have hquad := hW_psd.dotProduct_mulVec_nonneg (Sum.elim (t • w₁₂) (fun _ ↦ 1))
        rw [star_trivial, helim_quad t, ← hw0, add_zero] at hquad
        have ht_eval : t ^ 2 * c + 2 * t * (w₁₂ ⬝ᵥ w₁₂) =
            1 / (4 * (w₁₂ ⬝ᵥ w₁₂) ^ 2) * c - 1 := by
          dsimp only [t, c]; field_simp [hdot_pos.ne']; ring
        have hc_nonneg : 0 ≤ c := by
          have h1 := hW_psd.dotProduct_mulVec_nonneg (Sum.elim w₁₂ (fun _ ↦ 0))
          have hexp1 : Sum.elim w₁₂ (fun _ : Unit ↦ (0 : ℝ)) ⬝ᵥ
              ((W : Matrix (n ⊕ Unit) (n ⊕ Unit) ℝ) *ᵥ Sum.elim w₁₂ (fun _ ↦ 0)) = c := by
            rw [dotProduct_mulVec_sum_elim]
            simp [dotProduct, mulVec, Finset.mul_sum, c, W₁₁]
          rwa [star_trivial, hexp1] at h1
        have hc_zero : c = 0 := by
          by_contra hc_ne
          have hc_pos : 0 < c := lt_of_le_of_ne hc_nonneg (Ne.symm hc_ne)
          set s : ℝ := -((w₁₂ ⬝ᵥ w₁₂) / c)
          have hquads := hW_psd.dotProduct_mulVec_nonneg (Sum.elim (s • w₁₂) (fun _ ↦ 1))
          rw [star_trivial, helim_quad s, ← hw0, add_zero] at hquads
          have hval : s ^ 2 * c + 2 * s * (w₁₂ ⬝ᵥ w₁₂) = -((w₁₂ ⬝ᵥ w₁₂) ^ 2 / c) := by
            dsimp only [s, c]; field_simp [hc_pos.ne']; ring
          rw [hval] at hquads
          have hpos_div : 0 < (w₁₂ ⬝ᵥ w₁₂) ^ 2 / c := div_pos (sq_pos_of_pos hdot_pos) hc_pos
          linarith
        rw [hc_zero, mul_zero, zero_add] at hquad ht_eval
        linarith
      have hlyap0 : A * W₁₁ + W₁₁ * Aᵀ = 0 := by
        let S₀ : symmSubmodule n :=
          ⟨A * W₁₁ + W₁₁ * Aᵀ, isSymm_mul_add_mul_transpose A W₁₁ hW₁₁_symm⟩
        have h0 := hf_lin_zero S₀
        rw [hf_eq] at h0
        apply hsq_zero
        have h1 : (∑ i : m, ∑ j : m, W i j * (L_lin S₀).val i j) =
            ∑ i : n, ∑ j : n, W₁₁ i j * (Aᵀ * S₀.val + S₀.val * A) i j := by
          have hw12_pt : ∀ i : n, W (Sum.inl i) (Sum.inr ()) = 0 := fun i ↦
            congrFun hw₁₂_zero i
          have hw21_pt : ∀ j : n, W (Sum.inr ()) (Sum.inl j) = 0 := fun j ↦
            (entry_eq_of_isSymm hW_symm (Sum.inr ()) (Sum.inl j)).trans (hw12_pt j)
          have hcoe : (L_lin S₀).val = PaperLib.Dynamics.kypLyapunovBlock A B S₀.val := rfl
          rw [hcoe, sum_sum_unit_mul]
          simp only [PaperLib.Dynamics.kypLyapunovBlock_inl_inl,
            PaperLib.Dynamics.kypLyapunovBlock_inl_inr,
            PaperLib.Dynamics.kypLyapunovBlock_inr_inl, PaperLib.Dynamics.kypLyapunovBlock_inr_inr,
              hw12_pt,
            hw21_pt, zero_mul, mul_zero, add_zero, Finset.sum_const_zero, W₁₁, Matrix.of_apply]
        have h2 : (∑ i : n, ∑ j : n, W₁₁ i j * (Aᵀ * S₀.val + S₀.val * A) i j) =
            ∑ i : n, ∑ j : n, (S₀.val i j) ^ 2 := by
          rw [sum_mul_lyapunov A W₁₁ S₀.val]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
            simp [S₀, sq]
        rwa [h1, h2] at h0
      have hW₁₁_zero := hA.eq_zero_of_mul_add_mul_transpose_eq_zero hlyap0
      apply hW_ne
      ext x y
      rcases x with i | ⟨⟩ <;> rcases y with j | ⟨⟩
      · exact congrFun (congrFun hW₁₁_zero i) j
      · exact congrFun hw₁₂_zero i
      · rw [entry_eq_of_isSymm hW_symm (Sum.inr ()) (Sum.inl j)]
        exact congrFun hw₁₂_zero j
      · exact hw0.symm
    · exact hw_pos
  · rw [hf_eq] at hf_zero_nonneg
    have hval : (∑ i : m, ∑ j : m, W i j * (L_sub 0).val i j) =
        2 * dotProduct C w₁₂ - 2 * γ * w₂₂ := by
      have hsym : (∑ i : n, W (Sum.inl i) (Sum.inr ()) * C i) =
          ∑ j : n, W (Sum.inr ()) (Sum.inl j) * C j :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [entry_eq_of_isSymm hW_symm (Sum.inl i) (Sum.inr ())]
      have hcoe : (L_sub 0).val =
        PaperLib.Dynamics.kypMatrix A B C 0 (0 : Matrix n n ℝ) (2 * γ) (-1) 0 :=
        rfl
      rw [hcoe, sum_sum_unit_mul]
      simp only [PaperLib.Dynamics.kypMatrix_inl_inl, PaperLib.Dynamics.kypMatrix_inl_inr,
        PaperLib.Dynamics.kypMatrix_inr_inl, PaperLib.Dynamics.kypMatrix_inr_inr, Matrix.add_apply,
        Matrix.zero_apply, mulVec, vecMul, dotProduct, zero_mul, mul_zero, add_zero, zero_add,
        neg_zero, Finset.sum_const_zero, neg_mul, one_mul, neg_neg, w₁₂, w₂₂]
      rw [← hsym]
      simp_rw [mul_comm (C _)]
      ring
    linarith
  · let S₀ : symmSubmodule n :=
      ⟨A * W₁₁ + W₁₁ * Aᵀ + Matrix.vecMulVec B w₁₂ + Matrix.vecMulVec w₁₂ B, by
        ext i j
        have hlyap_sym := congrFun (congrFun (isSymm_mul_add_mul_transpose A W₁₁ hW₁₁_symm).eq i) j
        simp only [Matrix.transpose_apply, Matrix.add_apply, Matrix.vecMulVec_apply] at hlyap_sym ⊢
        linear_combination hlyap_sym⟩
    have h0 := hf_lin_zero S₀
    rw [hf_eq] at h0
    apply hsq_zero
    have h1 : (∑ i : m, ∑ j : m, W i j * (L_lin S₀).val i j) =
        (∑ i : n, ∑ j : n, W₁₁ i j * (Aᵀ * S₀.val + S₀.val * A) i j) +
          2 * ∑ i : n, w₁₂ i * (S₀.val *ᵥ B) i := by
      have hsym : (∑ i : n, W (Sum.inl i) (Sum.inr ()) * (S₀.val *ᵥ B) i) =
          ∑ j : n, W (Sum.inr ()) (Sum.inl j) * (B ᵥ* S₀.val) j :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [entry_eq_of_isSymm hW_symm (Sum.inl i) (Sum.inr ()),
            ← Matrix.mulVec_transpose, S₀.property.eq]
      have hcoe : (L_lin S₀).val = PaperLib.Dynamics.kypLyapunovBlock A B S₀.val := rfl
      rw [hcoe, sum_sum_unit_mul]
      simp only [PaperLib.Dynamics.kypLyapunovBlock_inl_inl,
        PaperLib.Dynamics.kypLyapunovBlock_inl_inr,
        PaperLib.Dynamics.kypLyapunovBlock_inr_inl, PaperLib.Dynamics.kypLyapunovBlock_inr_inr,
          mul_zero, add_zero]
      rw [← hsym]
      simp only [W₁₁, w₁₂, Matrix.of_apply]
      ring
    have h2 : (∑ i : n, ∑ j : n, W₁₁ i j * (Aᵀ * S₀.val + S₀.val * A) i j) +
        2 * ∑ i : n, w₁₂ i * (S₀.val *ᵥ B) i = ∑ i : n, ∑ j : n, (S₀.val i j) ^ 2 := by
      have hvec : 2 * ∑ i : n, w₁₂ i * (S₀.val *ᵥ B) i =
          ∑ i : n, ∑ j : n, (Matrix.vecMulVec B w₁₂ + Matrix.vecMulVec w₁₂ B) i j *
            S₀.val i j := by
        simp only [Matrix.add_apply, Matrix.vecMulVec_apply, add_mul, Finset.sum_add_distrib]
        have hs1 : (∑ i : n, ∑ j : n, B i * w₁₂ j * S₀.val i j) =
            ∑ i : n, w₁₂ i * (S₀.val *ᵥ B) i := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [mulVec, dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by
            rw [entry_eq_of_isSymm S₀.property i j]; ring
        have hs2 : (∑ i : n, ∑ j : n, w₁₂ i * B j * S₀.val i j) =
            ∑ i : n, w₁₂ i * (S₀.val *ᵥ B) i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [mulVec, dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hs1, hs2, two_mul]
      rw [sum_mul_lyapunov A W₁₁ S₀.val, hvec]
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [S₀, Matrix.add_apply, sq]
      ring
    rwa [h1, h2] at h0

private lemma skew_factor_of_lyapunov_eq {n m : Type*} [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (B : n → ℝ) (X : Matrix n m ℝ) (u : m → ℝ)
    (hlyap : A * (X * Xᵀ) + (X * Xᵀ) * Aᵀ + Matrix.vecMulVec B (X *ᵥ u) +
      Matrix.vecMulVec (X *ᵥ u) B = 0) :
    ∃ (Xtilde : Matrix n m ℝ) (uhat : m → ℝ) (Ω : Matrix m m ℝ),
      Xtilde *ᵥ uhat = X *ᵥ u ∧ dotProduct uhat uhat ≤ dotProduct u u ∧
        Ωᵀ = -Ω ∧ Xtilde * Ω = A * Xtilde + Matrix.vecMulVec B uhat := by
  classical
  have hG_psd : (Xᵀ * X).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self X
  have hG_herm : (Xᵀ * X).IsHermitian := hG_psd.isHermitian
  set Q : Matrix m m ℝ := (hG_herm.eigenvectorUnitary : Matrix m m ℝ)
  set μ : m → ℝ := hG_herm.eigenvalues
  have hQ_orth' : Q * Qᵀ = 1 := by
    have h : Q * Qᴴ = 1 := Unitary.coe_mul_star_self hG_herm.eigenvectorUnitary
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial Q] at h
  have hdiag : Qᵀ * (Xᵀ * X) * Q = Matrix.diagonal μ := by
    have h : Qᴴ * (Xᵀ * X) * Q = Matrix.diagonal μ :=
      hG_herm.conjStarAlgAut_star_eigenvectorUnitary
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial Q] at h
  set Xtilde : Matrix n m ℝ := X * Q
  set utilde : m → ℝ := Qᵀ *ᵥ u
  have hXtX : Xtildeᵀ * Xtilde = Matrix.diagonal μ := by
    change (X * Q)ᵀ * (X * Q) = Matrix.diagonal μ
    rw [Matrix.transpose_mul, Matrix.mul_assoc Qᵀ Xᵀ (X * Q), ← Matrix.mul_assoc Xᵀ X Q,
      ← Matrix.mul_assoc Qᵀ (Xᵀ * X) Q]
    exact hdiag
  have hcol_zero : ∀ k : m, μ k = 0 → ∀ i : n, Xtilde i k = 0 := by
    intro k hk i
    have hkk : (Xtildeᵀ * Xtilde) k k = 0 := by rw [hXtX]; simp [hk]
    have hsum : (∑ r : n, (Xtilde r k) ^ 2) = 0 := by
      simpa [Matrix.mul_apply, Matrix.transpose_apply, sq] using hkk
    exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun r _ ↦
      sq_nonneg _)).mp hsum i (Finset.mem_univ i))
  set uhat : m → ℝ := fun k ↦ if μ k = 0 then 0 else utilde k
  have hXu : Xtilde *ᵥ uhat = X *ᵥ u := by
    have h1 : Xtilde *ᵥ uhat = Xtilde *ᵥ utilde := by
      ext i
      simp only [mulVec, dotProduct]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [uhat]
      split_ifs with hk
      · simp [hcol_zero k hk i]
      · rfl
    rw [h1, show Xtilde *ᵥ utilde = (X * Q) *ᵥ (Qᵀ *ᵥ u) from rfl, mulVec_mulVec,
      Matrix.mul_assoc, hQ_orth', Matrix.mul_one]
  have huhat_le : dotProduct uhat uhat ≤ dotProduct u u := by
    have h1 : dotProduct uhat uhat ≤ dotProduct utilde utilde := by
      simp only [dotProduct]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      dsimp only [uhat]
      split_ifs
      · simp [mul_self_nonneg]
      · exact le_rfl
    have h2 : dotProduct utilde utilde = dotProduct u u := by
      change dotProduct (Qᵀ *ᵥ u) (Qᵀ *ᵥ u) = dotProduct u u
      calc dotProduct (Qᵀ *ᵥ u) (Qᵀ *ᵥ u)
          = dotProduct ((Qᵀ *ᵥ u) ᵥ* Qᵀ) u := dotProduct_mulVec _ _ _
        _ = dotProduct (Q *ᵥ (Qᵀ *ᵥ u)) u := by rw [vecMul_transpose]
        _ = dotProduct ((Q * Qᵀ) *ᵥ u) u := by rw [Matrix.mulVec_mulVec]
        _ = dotProduct u u := by rw [hQ_orth', one_mulVec]
    exact h1.trans_eq h2
  have hXXt : Xtilde * Xtildeᵀ = X * Xᵀ := by
    change (X * Q) * (X * Q)ᵀ = X * Xᵀ
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q Qᵀ Xᵀ, hQ_orth',
      Matrix.one_mul]
  set Mhat : Matrix n m ℝ := A * Xtilde + Matrix.vecMulVec B uhat
  have hlyap_hat : Mhat * Xtildeᵀ + Xtilde * Mhatᵀ = 0 := by
    have hMX : Mhat * Xtildeᵀ = A * (X * Xᵀ) + Matrix.vecMulVec B (X *ᵥ u) := by
      change (A * Xtilde + Matrix.vecMulVec B uhat) * Xtildeᵀ = _
      rw [Matrix.add_mul, Matrix.mul_assoc, hXXt, Matrix.vecMulVec_mul, vecMul_transpose, hXu]
    have hXM : Xtilde * Mhatᵀ = (X * Xᵀ) * Aᵀ + Matrix.vecMulVec (X *ᵥ u) B := by
      change Xtilde * (A * Xtilde + Matrix.vecMulVec B uhat)ᵀ = _
      rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_vecMulVec, Matrix.mul_add,
        ← Matrix.mul_assoc, hXXt, Matrix.mul_vecMulVec, hXu]
    rw [hMX, hXM]
    ext i j
    have h := congrFun (congrFun hlyap i) j
    simp only [Matrix.add_apply, Matrix.zero_apply] at h ⊢
    linear_combination h
  have hcomm_entry : ∀ k l : m, (Xtildeᵀ * Mhat) k l * μ l + μ k * (Xtildeᵀ * Mhat) l k = 0 := by
    intro k l
    have hprod := congrArg (fun Z ↦ Xtildeᵀ * Z * Xtilde) hlyap_hat
    rw [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_add, Matrix.add_mul] at hprod
    have hc := congrFun (congrFun hprod k) l
    rw [Matrix.add_apply, Matrix.zero_apply] at hc
    have h1 : (Xtildeᵀ * (Mhat * Xtildeᵀ) * Xtilde) k l = (Xtildeᵀ * Mhat) k l * μ l := by
      have hassoc :
          Xtildeᵀ * (Mhat * Xtildeᵀ) * Xtilde = (Xtildeᵀ * Mhat) * (Xtildeᵀ * Xtilde) := by
        simp only [Matrix.mul_assoc]
      rw [hassoc, hXtX]
      simp [Matrix.mul_diagonal]
    have h2 : (Xtildeᵀ * (Xtilde * Mhatᵀ) * Xtilde) k l = μ k * (Xtildeᵀ * Mhat) l k := by
      have hassoc :
          Xtildeᵀ * (Xtilde * Mhatᵀ) * Xtilde = (Xtildeᵀ * Xtilde) * (Mhatᵀ * Xtilde) := by
        simp only [Matrix.mul_assoc]
      rw [hassoc, hXtX]
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply]
      rw [Finset.sum_eq_single k (fun j _ hj ↦ by simp [hj.symm])
        (fun h ↦ absurd (Finset.mem_univ k) h)]
      simp [mul_comm]
    rwa [h1, h2] at hc
  set Ω : Matrix m m ℝ := Matrix.of fun k l ↦
    if μ k = 0 ∨ μ l = 0 then 0 else (Xtildeᵀ * Mhat) k l / μ k
  refine ⟨Xtilde, uhat, Ω, hXu, huhat_le, ?_, ?_⟩
  · ext k l
    rw [Matrix.transpose_apply, Matrix.neg_apply]
    dsimp only [Ω, Matrix.of_apply]
    by_cases hk : μ k = 0
    · simp [hk]
    · by_cases hl : μ l = 0
      · simp [hl]
      · have hkl : ¬ (μ k = 0 ∨ μ l = 0) := fun h ↦ h.elim hk hl
        have hlk : ¬ (μ l = 0 ∨ μ k = 0) := fun h ↦ h.elim hl hk
        simp only [hlk, hkl, ↓reduceIte]
        have hc := hcomm_entry k l
        have hnum : (Xtildeᵀ * Mhat) l k * μ k + μ l * (Xtildeᵀ * Mhat) k l = 0 := by
          linear_combination hc
        rw [eq_neg_iff_add_eq_zero,
          div_add_div ((Xtildeᵀ * Mhat) l k) ((Xtildeᵀ * Mhat) k l) hl hk, hnum, zero_div]
  · ext i l
    by_cases hl : μ l = 0
    · have hM_zero : Mhat i l = 0 := by
        simp [Mhat, Matrix.mul_apply, Matrix.vecMulVec_apply, hcol_zero l hl, uhat, hl]
      have hXΩ_zero : (Xtilde * Ω) i l = 0 := by
        simp [Matrix.mul_apply, Ω, hl]
      change (Xtilde * Ω) i l = Mhat i l
      rw [hXΩ_zero, hM_zero]
    · have hprod := congrArg (· * Xtilde) hlyap_hat
      rw [Matrix.zero_mul, Matrix.add_mul] at hprod
      have hprod_col := congrFun (congrFun hprod i) l
      rw [Matrix.add_apply, Matrix.zero_apply] at hprod_col
      have hterm1 : (Mhat * Xtildeᵀ * Xtilde) i l = Mhat i l * μ l := by
        rw [Matrix.mul_assoc, hXtX]
        simp [Matrix.mul_diagonal]
      have hterm2 : (Xtilde * Mhatᵀ * Xtilde) i l = -(Xtilde * Ω) i l * μ l := by
        rw [Matrix.mul_assoc Xtilde Mhatᵀ Xtilde, Matrix.mul_apply, Matrix.mul_apply,
          neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp only [Ω, Matrix.of_apply]
        split_ifs with hkl
        · rcases hkl with hk | hl'
          · simp [hcol_zero k hk i]
          · exact absurd hl' hl
        · push Not at hkl
          have hMt : (Mhatᵀ * Xtilde) k l = (Xtildeᵀ * Mhat) l k := by
            rw [← Matrix.transpose_apply (Xtildeᵀ * Mhat), Matrix.transpose_mul,
              Matrix.transpose_transpose]
          have hc := hcomm_entry k l
          have hdiv_eq : (Xtildeᵀ * Mhat) l k = -((Xtildeᵀ * Mhat) k l / μ k * μ l) := by
            field_simp [hkl.1]
            linear_combination hc
          rw [hMt, hdiv_eq]
          ring
      rw [hterm1, hterm2] at hprod_col
      have hsub_zero : (Mhat i l - (Xtilde * Ω) i l) * μ l = 0 := by linear_combination hprod_col
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hsub_zero).resolve_right hl)).symm

private lemma kyp_dual_contradiction {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (hA : A.IsHurwitzStable) (B C : n → ℝ) {γ : ℝ} (hγ : 0 < γ)
    (hfreq : ∀ ω : ℝ, (sisoFreqResp A B C ω).re < γ) :
    ∃ P : Matrix n n ℝ, P.IsSymm ∧
      (-(PaperLib.Dynamics.kypMatrix A B C 0 P (2 * γ) (-1) 0)).PosDef := by
  by_contra hno
  obtain ⟨W₁₁, w₁₂, w₂₂, hW_psd, hw₂₂_pos, hCw_ge, hlyap⟩ :=
    hahn_banach_kyp_dual A hA B C γ hno
  set m := n ⊕ Unit
  let W : Matrix m m ℝ :=
    Matrix.fromBlocks W₁₁ (Matrix.of fun i _ ↦ w₁₂ i)
      (Matrix.of fun _ j ↦ w₁₂ j) (Matrix.of fun _ _ ↦ w₂₂)
  have hW_herm : W.IsHermitian := hW_psd.isHermitian
  set U : Matrix m m ℝ := (hW_herm.eigenvectorUnitary : Matrix m m ℝ)
  set lam : m → ℝ := hW_herm.eigenvalues
  have hlam_nn : ∀ a : m, 0 ≤ lam a := hW_psd.eigenvalues_nonneg
  let V : Matrix m m ℝ := Matrix.of fun a b ↦ U a b * Real.sqrt (lam b)
  have hW_fac : W = V * Vᵀ := by
    have hspec : W = U * Matrix.diagonal lam * Uᵀ := by
      have h : W = U * Matrix.diagonal lam * Uᴴ := hW_herm.spectral_theorem
      rwa [Matrix.conjTranspose_eq_transpose_of_trivial U] at h
    rw [hspec]
    ext a b
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, V, Matrix.of_apply]
    have hinner : ∀ x : m,
        (∑ y : m, U a y * (if y = x then lam y else 0)) = U a x * lam x := by
      intro x
      rw [Finset.sum_eq_single x (fun y _ hy ↦ by simp [hy])
        (fun h ↦ absurd (Finset.mem_univ x) h)]
      simp
    simp_rw [hinner]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hsq : Real.sqrt (lam x) * Real.sqrt (lam x) = lam x := Real.mul_self_sqrt (hlam_nn x)
    calc U a x * lam x * U b x
        = U a x * (Real.sqrt (lam x) * Real.sqrt (lam x)) * U b x := by rw [hsq]
      _ = U a x * Real.sqrt (lam x) * (U b x * Real.sqrt (lam x)) := by ring
  let X : Matrix n m ℝ := Matrix.of fun i b ↦ V (Sum.inl i) b
  let u : m → ℝ := fun b ↦ V (Sum.inr ()) b
  have hW₁₁_eq : W₁₁ = X * Xᵀ := by
    ext i j
    have h := congrFun (congrFun hW_fac (Sum.inl i)) (Sum.inl j)
    simpa [W, X, Matrix.mul_apply, Matrix.transpose_apply] using h
  have hw₁₂_eq : w₁₂ = X *ᵥ u := by
    ext i
    have h := congrFun (congrFun hW_fac (Sum.inl i)) (Sum.inr ())
    simpa [W, X, u, mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply] using h
  have hw₂₂_eq : w₂₂ = dotProduct u u := by
    have h := congrFun (congrFun hW_fac (Sum.inr ())) (Sum.inr ())
    simpa [W, u, dotProduct, Matrix.mul_apply, Matrix.transpose_apply] using h
  rw [hW₁₁_eq, hw₁₂_eq] at hlyap
  obtain ⟨Xtilde, uhat, Ω, hXu, huhat_le, hΩ_skew, hXΩ⟩ :=
    skew_factor_of_lyapunov_eq A B X u hlyap
  let H : Matrix m m ℂ := Complex.I • (Ω.map Complex.ofReal)
  have hH_herm : H.IsHermitian := by
    ext a b
    simp only [H, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
    have hskew : Ω b a = -Ω a b := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun hΩ_skew a) b
    rw [hskew]
    push_cast
    ring
  let b := hH_herm.eigenvectorBasis
  let μ : m → ℝ := hH_herm.eigenvalues
  set Ac : Matrix n n ℂ := A.map Complex.ofReal
  set Bc : n → ℂ := Complex.ofReal ∘ B
  set Cc : n → ℂ := Complex.ofReal ∘ C
  set Xc : Matrix n m ℂ := Xtilde.map Complex.ofReal
  set uc : m → ℂ := Complex.ofReal ∘ uhat
  set Ωc : Matrix m m ℂ := Ω.map Complex.ofReal
  have hXcΩc : Xc * Ωc = Ac * Xc + Matrix.vecMulVec Bc uc := by
    have hmap := congrArg (Matrix.map · Complex.ofReal) hXΩ
    ext i l
    have hl := congrFun (congrFun hmap i) l
    simpa [Xc, Ωc, Ac, Bc, uc, Matrix.mul_apply, Matrix.add_apply, Matrix.vecMulVec_apply] using hl
  have hmode : ∀ k : m,
      dotProduct Cc (Xc *ᵥ (b k : m → ℂ)) =
        dotProduct uc (b k : m → ℂ) * sisoFreqResp A B C (-μ k) := by
    intro k
    have heig : H *ᵥ (b k : m → ℂ) = (μ k : ℂ) • (b k : m → ℂ) :=
      hH_herm.mulVec_eigenvectorBasis k
    have hΩbk : Ωc *ᵥ (b k : m → ℂ) = (Complex.I * ((-μ k : ℝ) : ℂ)) • (b k : m → ℂ) := by
      have h1 : (-Complex.I) • (H *ᵥ (b k : m → ℂ)) = (-Complex.I) • ((μ k : ℂ) • (b k : m → ℂ)) :=
        congrArg ((-Complex.I) • ·) heig
      have h2 : (-Complex.I) • (H *ᵥ (b k : m → ℂ)) = Ωc *ᵥ (b k : m → ℂ) := by
        rw [← Matrix.smul_mulVec]
        congr 1
        dsimp only [H, Ωc]
        rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
      rw [h2, smul_smul] at h1
      rw [h1]
      congr 1
      push_cast
      ring
    set ωk : ℝ := -μ k
    set zk : n → ℂ := Xc *ᵥ (b k : m → ℂ)
    set βk : ℂ := dotProduct uc (b k : m → ℂ)
    have hlin : ((Complex.I * (ωk : ℂ)) • (1 : Matrix n n ℂ) - Ac) *ᵥ zk = βk • Bc := by
      have h1 : (Complex.I * (ωk : ℂ)) • zk = Xc *ᵥ (Ωc *ᵥ (b k : m → ℂ)) := by
        dsimp only [zk, ωk]
        rw [hΩbk, Matrix.mulVec_smul]
      have hvec : (Matrix.vecMulVec Bc uc) *ᵥ (b k : m → ℂ) = βk • Bc := by
        ext i
        simp only [mulVec, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul, βk, dotProduct,
          Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      have h2 : Xc *ᵥ (Ωc *ᵥ (b k : m → ℂ)) = Ac *ᵥ zk + βk • Bc := by
        rw [Matrix.mulVec_mulVec, hXcΩc, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hvec]
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, h1, h2, add_sub_cancel_left]
    set Mk : Matrix n n ℂ := (Complex.I * (ωk : ℂ)) • (1 : Matrix n n ℂ) - Ac
    have hMk_det : Mk.det ≠ 0 := by
      simpa only [sisoDenomPoly_eval] using
        sisoDenomPoly_imag_ne_zero_of_isHurwitzStable hA ωk
    have hzk_eq : zk = βk • (Mk⁻¹ *ᵥ Bc) := by
      have hinv := congrArg (Mk⁻¹ *ᵥ ·) hlin
      rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Mk (isUnit_iff_ne_zero.mpr hMk_det),
        one_mulVec, Matrix.mulVec_smul] at hinv
    rw [hzk_eq, dotProduct_smul, smul_eq_mul, sisoFreqResp_def]
  let v : EuclideanSpace ℂ m := WithLp.toLp 2 uc
  have hv_repr : ∑ k : m, ⟪b k, v⟫_ℂ • b k = v := b.sum_repr' v
  have hinner_eq : ∀ k : m, dotProduct uc (b k : m → ℂ) = star ⟪b k, v⟫_ℂ := by
    intro k
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Complex.star_def, map_sum, map_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [v, uc]
  have hCw_c : ((dotProduct C w₁₂ : ℝ) : ℂ) =
      ∑ k : m, ((‖⟪b k, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) * sisoFreqResp A B C (-μ k) := by
    have h1 : ((dotProduct C w₁₂ : ℝ) : ℂ) = dotProduct Cc (Xc *ᵥ uc) := by
      rw [hw₁₂_eq, ← hXu]
      simp [Cc, Xc, uc, dotProduct, mulVec, Complex.ofReal_sum, Complex.ofReal_mul]
    have huc_sum : uc = ∑ k : m, ⟪b k, v⟫_ℂ • (b k : m → ℂ) := by
      ext j
      have hj := congrArg (fun x : EuclideanSpace ℂ m ↦ x j) hv_repr.symm
      simpa [v] using hj
    rw [h1, huc_sum, Matrix.mulVec_sum, dotProduct_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, hmode k, hinner_eq k, ← mul_assoc,
      Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hCw_re : dotProduct C w₁₂ =
      ∑ k : m, ‖⟪b k, v⟫_ℂ‖ ^ 2 * (sisoFreqResp A B C (-μ k)).re := by
    simpa only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero] using congrArg Complex.re hCw_c
  obtain ⟨γ₀, hγ₀_lt, hγ₀_le⟩ := exists_lt_of_isHurwitzStable_forall_re_lt hA B C hγ hfreq
  have hparseval : (∑ k : m, ‖⟪b k, v⟫_ℂ‖ ^ 2) = dotProduct uhat uhat := by
    rw [b.sum_sq_norm_inner_right v, EuclideanSpace.norm_sq_eq]
    simp only [v, dotProduct, uc, Function.comp_apply, Complex.norm_real, Real.norm_eq_abs]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← sq, sq_abs, sq]
  have hle_sum : dotProduct C w₁₂ ≤ max (w₂₂ * γ₀) 0 := by
    rw [hCw_re]
    calc ∑ k : m, ‖⟪b k, v⟫_ℂ‖ ^ 2 * (sisoFreqResp A B C (-μ k)).re
        ≤ ∑ k : m, ‖⟪b k, v⟫_ℂ‖ ^ 2 * γ₀ := by
          refine Finset.sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_left (hγ₀_le (-μ k)) (sq_nonneg _)
      _ = (∑ k : m, ‖⟪b k, v⟫_ℂ‖ ^ 2) * γ₀ := by rw [← Finset.sum_mul]
      _ = dotProduct uhat uhat * γ₀ := by rw [hparseval]
      _ ≤ max (w₂₂ * γ₀) 0 := by
          rcases le_total 0 γ₀ with hγ₀ | hγ₀
          · exact (mul_le_mul_of_nonneg_right (hw₂₂_eq ▸ huhat_le) hγ₀).trans (le_max_left _ _)
          · have huhat_nn : 0 ≤ dotProduct uhat uhat :=
              Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (uhat i)
            exact (mul_nonpos_of_nonneg_of_nonpos huhat_nn hγ₀).trans (le_max_right _ _)
  have hstrict : max (w₂₂ * γ₀) 0 < γ * w₂₂ := by
    refine max_lt ?_ (mul_pos hγ hw₂₂_pos)
    rw [mul_comm w₂₂ γ₀]
    exact mul_lt_mul_of_pos_right hγ₀_lt hw₂₂_pos
  linarith

private lemma posDef_of_isHurwitzStable_of_lyapunov_neg_posDef {n : Type*} [Fintype n]
    [DecidableEq n] {A P : Matrix n n ℝ} (hA : A.IsHurwitzStable) (hP : P.IsSymm)
    (hneg : (-(Aᵀ * P + P * A)).PosDef) : P.PosDef := by
  by_cases hn : IsEmpty n
  · rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr hP, fun x hx ↦ ?_⟩
    exact absurd (Subsingleton.elim x 0) hx
  · rw [not_isEmpty_iff] at hn
    obtain ⟨a, _, ha_pos, _, ha_lb⟩ := TauCeti.exists_uniform_quadratic_bounds
      (fun _ : Unit ↦ -(Aᵀ * P + P * A)) continuous_const (fun _ ↦ hneg)
    set c : ℝ := a / (2 * (Fintype.card n * ‖A‖ + 1))
    have hc_pos : 0 < c := div_pos ha_pos (by positivity)
    set Q : Matrix n n ℝ := P - c • (1 : Matrix n n ℝ)
    have hQ_symm : Q.IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, hP.eq]
    have hQ_lyap : (-(Aᵀ * Q + Q * A)).PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      have hsym : (-(Aᵀ * Q + Q * A)).IsHermitian := by
        rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_neg,
          Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
          Matrix.transpose_transpose, hQ_symm.eq, add_comm]
      refine ⟨hsym, fun x ↦ ?_⟩
      rw [star_trivial]
      set ξ : EuclideanSpace ℝ n := WithLp.toLp 2 x
      have hξ_norm : ‖ξ‖ ^ 2 = x ⬝ᵥ x := by
        simpa [ξ, dotProduct, sq] using EuclideanSpace.real_norm_sq_eq ξ
      have hM_lb : a * (x ⬝ᵥ x) ≤ x ⬝ᵥ ((-(Aᵀ * P + P * A)) *ᵥ x) := by
        have h := (ha_lb () ξ).1
        simp only [ξ, hξ_norm, Matrix.toQuadraticForm'_apply] at h
        exact h
      have hcs : (∑ i : n, |x i|) ^ 2 ≤ Fintype.card n * ∑ i : n, |x i| ^ 2 :=
        sq_sum_abs_le_card_mul_sum_sq x
      have hAx_ub : |x ⬝ᵥ (A *ᵥ x)| ≤ ‖A‖ * (Fintype.card n * (x ⬝ᵥ x)) := by
        calc |x ⬝ᵥ (A *ᵥ x)|
            = |∑ i : n, x i * ∑ j : n, A i j * x j| := by simp [dotProduct, mulVec]
          _ ≤ ∑ i : n, |x i| * ∑ j : n, ‖A‖ * |x j| := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
              rw [abs_mul]
              refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun j _ ↦ ?_)) (abs_nonneg _)
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_right
                ((Matrix.norm_le_iff (norm_nonneg A)).mp le_rfl i j) (abs_nonneg _)
          _ = ‖A‖ * (∑ i : n, |x i|) ^ 2 := by
              simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]; ring
          _ ≤ ‖A‖ * (Fintype.card n * ∑ i : n, |x i| ^ 2) :=
              mul_le_mul_of_nonneg_left hcs (norm_nonneg A)
          _ = ‖A‖ * (Fintype.card n * (x ⬝ᵥ x)) := by simp [dotProduct, sq]
      have hsymA : x ⬝ᵥ (Aᵀ *ᵥ x) = x ⬝ᵥ (A *ᵥ x) := by
        rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
      have hquad_eq : x ⬝ᵥ ((-(Aᵀ * Q + Q * A)) *ᵥ x) =
          x ⬝ᵥ ((-(Aᵀ * P + P * A)) *ᵥ x) + 2 * c * (x ⬝ᵥ (A *ᵥ x)) := by
        simp only [Q, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one, Matrix.one_mul, neg_add, neg_sub, add_mulVec, sub_mulVec, neg_mulVec,
          smul_mulVec, dotProduct_add, dotProduct_sub, dotProduct_neg, dotProduct_smul,
          smul_eq_mul]
        rw [hsymA]
        ring
      rw [hquad_eq]
      have habs := neg_le_abs (x ⬝ᵥ (A *ᵥ x))
      have hden_ne : (2 * (Fintype.card n * ‖A‖ + 1) : ℝ) ≠ 0 := by positivity
      have hxx_nn : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)
      have hbound : 2 * c * (Fintype.card n * ‖A‖ * (x ⬝ᵥ x)) ≤ a * (x ⬝ᵥ x) := by
        have h1 : Fintype.card n * ‖A‖ ≤ Fintype.card n * ‖A‖ + 1 := lt_add_one _ |>.le
        calc 2 * c * (Fintype.card n * ‖A‖ * (x ⬝ᵥ x))
            ≤ 2 * c * ((Fintype.card n * ‖A‖ + 1) * (x ⬝ᵥ x)) := by gcongr
          _ = a * (x ⬝ᵥ x) := by dsimp only [c]; field_simp [hden_ne]
      nlinarith
    have hQ_psd : Q.PosSemidef := hA.posSemidef_of_lyapunov_nonpos hQ_symm hQ_lyap
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr hP, fun x hx ↦ ?_⟩
    rw [star_trivial]
    have hQ_nn : 0 ≤ x ⬝ᵥ (Q *ᵥ x) := by
      simpa only [star_trivial] using hQ_psd.dotProduct_mulVec_nonneg x
    have hdecomp : x ⬝ᵥ (P *ᵥ x) = x ⬝ᵥ (Q *ᵥ x) + c * (x ⬝ᵥ x) := by
      simp only [Q, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul]
      ring
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
    have hxx : 0 < x ⬝ᵥ x := Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (x i))
      ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
    rw [hdecomp]
    exact add_pos_of_nonneg_of_pos hQ_nn (mul_pos hc_pos hxx)

end KYPProof

/-! ### 2. Public Strict and Perturbed KYP LMI Theorems and `Fin 2` Witnesses -/

section PublicKYP

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Strict Kalman–Yakubovich–Popov LMI theorem (unperturbed)**: if `A` is Hurwitz stable,
`k > 0`, and `(sisoFreqResp A B C ω).re < k⁻¹` for all `ω : ℝ`, then there exists a symmetric
positive definite matrix `P` such that
`-(PaperLib.Dynamics.kypMatrix A B C 0 P (2 * k⁻¹) (-1) 0)` is positive definite. -/
theorem exists_posDef_kyp_strict_of_hurwitz_freq_lt
    (A : Matrix n n ℝ) (hA : A.IsHurwitzStable) (B C : n → ℝ) {k : ℝ} (hk : 0 < k)
    (hfreq : ∀ ω : ℝ, (sisoFreqResp A B C ω).re < k⁻¹) :
    ∃ P : Matrix n n ℝ, P.IsSymm ∧ P.PosDef ∧
      (-(PaperLib.Dynamics.kypMatrix A B C 0 P (2 * k⁻¹) (-1) 0)).PosDef := by
  obtain ⟨P, hP_symm, hKYP⟩ := kyp_dual_contradiction A hA B C (inv_pos.mpr hk) hfreq
  have hneg : (-(Aᵀ * P + P * A)).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    have hsym : (-(Aᵀ * P + P * A)).IsHermitian := by
      rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_neg,
        Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, hP_symm.eq, add_comm]
    refine ⟨hsym, fun x hx ↦ ?_⟩
    rw [star_trivial]
    have hne : Sum.elim x (fun _ : Unit ↦ (0 : ℝ)) ≠ 0 := by
      intro h0
      exact hx (funext fun i ↦ congrFun h0 (Sum.inl i))
    have hpos := hKYP.dotProduct_mulVec_pos hne
    rw [star_trivial, neg_mulVec, dotProduct_neg,
      PaperLib.Dynamics.dotProduct_kypMatrix_mulVec A B C 0 hP_symm (2 * k⁻¹) (-1) 0 x 0] at hpos
    have hquad_eq : x ⬝ᵥ ((-(Aᵀ * P + P * A)) *ᵥ x) =
        -(2 * dotProduct x (P *ᵥ (A *ᵥ x + (0 : ℝ) • B)) -
          (2 * k⁻¹ * (0 : ℝ) ^ 2 + 2 * (-1) * 0 * (dotProduct C x + 0 * 0) +
            0 * (dotProduct C x + 0 * 0) ^ 2)) := by
      have hsymP : dotProduct x (Aᵀ *ᵥ (P *ᵥ x)) = dotProduct x (P *ᵥ (A *ᵥ x)) := by
        rw [dotProduct_mulVec, vecMul_transpose, dotProduct_mulVec,
          ← mulVec_transpose, hP_symm.eq, dotProduct_comm]
      simp only [neg_mulVec, add_mulVec, dotProduct_neg, dotProduct_add, ← mulVec_mulVec, hsymP,
        zero_smul, add_zero]
      ring
    rwa [hquad_eq]
  exact ⟨P, hP_symm, posDef_of_isHurwitzStable_of_lyapunov_neg_posDef hA hP_symm hneg, hKYP⟩

/-- **Strict Kalman–Yakubovich–Popov LMI theorem (with Lyapunov decay margin)**: if `A` is Hurwitz
stable, `k > 0`, and `(sisoFreqResp A B C ω).re < k⁻¹` for all `ω : ℝ`, then there exist a
symmetric positive definite matrix `P` and `ε > 0` such that
`-(PaperLib.Dynamics.kypMatrix (A + (ε / 2) • 1) B C 0 P (2 * k⁻¹) (-1) 0)` is positive
definite. -/
theorem exists_posDef_kyp_of_hurwitz_freq_lt
    (A : Matrix n n ℝ) (hA : A.IsHurwitzStable) (B C : n → ℝ) {k : ℝ} (hk : 0 < k)
    (hfreq : ∀ ω : ℝ, (sisoFreqResp A B C ω).re < k⁻¹) :
    ∃ (P : Matrix n n ℝ) (ε : ℝ), P.IsSymm ∧ P.PosDef ∧ 0 < ε ∧
      (-(PaperLib.Dynamics.kypMatrix (A + (ε / 2) • (1 : Matrix n n ℝ)) B C 0 P
        (2 * k⁻¹) (-1) 0)).PosDef := by
  obtain ⟨ε, hε_pos, hA_pert, hfreq_pert⟩ :=
    exists_pos_hurwitz_add_smul_and_re_lt hA B C (inv_pos.mpr hk) hfreq
  obtain ⟨P, hP_symm, hP_pos, hKYP⟩ :=
    exists_posDef_kyp_strict_of_hurwitz_freq_lt
      (A + (ε / 2) • (1 : Matrix n n ℝ)) hA_pert B C hk hfreq_pert
  exact ⟨P, ε, hP_symm, hP_pos, hε_pos, hKYP⟩

/-- Quadratic dissipation inequality extracted from a perturbed KYP LMI certificate: for all
`x : n → ℝ` and `u : ℝ`,
`2 * dotProduct x (P *ᵥ (A *ᵥ x + u • B)) + 2 * u * (dotProduct C x - k⁻¹ * u) ≤
  -ε * dotProduct x (P *ᵥ x)`. -/
theorem dotProduct_kyp_le_neg_mul {A P : Matrix n n ℝ} {B C : n → ℝ} {k ε : ℝ}
    (hP : P.IsSymm)
    (hkyp : (-(PaperLib.Dynamics.kypMatrix (A + (ε / 2) • (1 : Matrix n n ℝ)) B C 0 P
      (2 * k⁻¹) (-1) 0)).PosDef)
    (x : n → ℝ) (u : ℝ) :
    2 * dotProduct x (P *ᵥ (A *ᵥ x + u • B)) + 2 * u * (dotProduct C x - k⁻¹ * u) ≤
      -ε * dotProduct x (P *ᵥ x) := by
  have hnn := hkyp.posSemidef.dotProduct_mulVec_nonneg (Sum.elim x (fun _ ↦ u))
  rw [star_trivial, neg_mulVec, dotProduct_neg,
    PaperLib.Dynamics.dotProduct_kypMatrix_mulVec (A + (ε / 2) • (1 : Matrix n n ℝ)) B C 0 hP
      (2 * k⁻¹) (-1) 0 x u] at hnn
  have hlin : dotProduct x (P *ᵥ ((A + (ε / 2) • (1 : Matrix n n ℝ)) *ᵥ x + u • B)) =
      dotProduct x (P *ᵥ (A *ᵥ x + u • B)) + (ε / 2) * dotProduct x (P *ᵥ x) := by
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, add_assoc,
      Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul]
    ring
  rw [hlin] at hnn
  linarith

end PublicKYP

section Witnesses

private def dampedOscA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 0, 1 => 1 | 1, 0 => -1 | 1, 1 => -2 | _, _ => 0

private def dampedOscB : Fin 2 → ℝ := fun i ↦ match i with | 0 => 0 | 1 => 1

private def dampedOscC : Fin 2 → ℝ := fun i ↦ match i with | 0 => 1 | 1 => 0

private lemma isHurwitzStable_dampedOscA : dampedOscA.IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_fin_two_iff, Matrix.trace_fin_two, Matrix.det_fin_two]
  norm_num [dampedOscA]

private lemma sisoFreqResp_dampedOsc_zero :
    (sisoFreqResp dampedOscA dampedOscB dampedOscC 0).re = 1 := by
  set M : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j : Fin 2 ↦ match i, j with
      | 0, 0 => 0 | 0, 1 => -1 | 1, 0 => 1 | 1, 1 => 2
  have h1 : ((Complex.I * ((0 : ℝ) : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      dampedOscA.map Complex.ofReal) = M := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, dampedOscA]
  set Minv : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j : Fin 2 ↦ match i, j with
      | 0, 0 => 2 | 0, 1 => 1 | 1, 0 => -1 | 1, 1 => 0
  have hmul : Minv * M = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Minv, Matrix.mul_apply, Fin.sum_univ_two]
  have hinv : M⁻¹ = Minv := Matrix.inv_eq_left_inv hmul
  rw [sisoFreqResp_def, h1, hinv]
  simp [Minv, dampedOscB, dampedOscC, dotProduct, mulVec, Fin.sum_univ_two]

private lemma re_sisoFreqResp_dampedOsc_le_one (ω : ℝ) :
    (sisoFreqResp dampedOscA dampedOscB dampedOscC ω).re ≤ 1 := by
  set z : ℂ := Complex.I * (ω : ℂ)
  set M : Matrix (Fin 2) (Fin 2) ℂ := z • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
    dampedOscA.map Complex.ofReal
  have hdet : M.det = z ^ 2 + 2 * z + 1 := by
    rw [Matrix.det_fin_two]
    simp [M, dampedOscA]
    ring
  have hdet_ne : M.det ≠ 0 := by
    rw [hdet, show z ^ 2 + 2 * z + 1 = (z + 1) ^ 2 by ring]
    apply pow_ne_zero
    intro h0
    have hre := congrArg Complex.re h0
    simp [z] at hre
  have hsol : M *ᵥ (fun i : Fin 2 ↦ match i with | 0 => 1 / M.det | 1 => z / M.det) =
      Complex.ofReal ∘ dampedOscB := by
    ext i
    fin_cases i
    · dsimp [M, dampedOscA, dampedOscB, mulVec, dotProduct]
      rw [Fin.sum_univ_two]
      simp
      ring
    · change (M *ᵥ fun i : Fin 2 ↦ match i with | 0 => 1 / M.det | 1 => z / M.det) 1 =
        (Complex.ofReal ∘ dampedOscB) 1
      have hrow1 : (M *ᵥ fun i : Fin 2 ↦ match i with | 0 => 1 / M.det | 1 => z / M.det) 1 =
          M 1 0 * (1 / M.det) + M 1 1 * (z / M.det) := by
        simp [mulVec, dotProduct, Fin.sum_univ_two]
      have hM10 : M 1 0 = 1 := by simp [M, dampedOscA]
      have hM11 : M 1 1 = z + 2 := by simp [M, dampedOscA]
      rw [hrow1, hM10, hM11, show (1 : ℂ) * (1 / M.det) + (z + 2) * (z / M.det) =
        (z ^ 2 + 2 * z + 1) / M.det by ring, ← hdet, div_self hdet_ne]
      rfl
  have hMinv : M⁻¹ *ᵥ (Complex.ofReal ∘ dampedOscB) =
      (fun i : Fin 2 ↦ match i with | 0 => 1 / M.det | 1 => z / M.det) := by
    rw [← hsol, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hdet_ne),
      one_mulVec]
  rw [sisoFreqResp_def]
  change (dotProduct (Complex.ofReal ∘ dampedOscC) (M⁻¹ *ᵥ (Complex.ofReal ∘ dampedOscB))).re ≤ 1
  rw [hMinv]
  have hdot : dotProduct (Complex.ofReal ∘ dampedOscC)
      (fun i : Fin 2 ↦ match i with | 0 => 1 / M.det | 1 => z / M.det) =
      1 / (z ^ 2 + 2 * z + 1) := by
    simp [dampedOscC, dotProduct, Fin.sum_univ_two, hdet]
  rw [hdot]
  have hdenom_eq : (z ^ 2 + 2 * z + 1 : ℂ) =
      ((1 - ω ^ 2 : ℝ) : ℂ) + ((2 * ω : ℝ) : ℂ) * Complex.I := by
    dsimp only [z]
    apply Complex.ext
    · simp [sq]; ring
    · simp [sq]
  have hnum_eq : (1 : ℂ) = ((1 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I := by simp
  have hnorm_pos : 0 < (1 - ω ^ 2) ^ 2 + (2 * ω) ^ 2 := by
    have heq : (1 - ω ^ 2) ^ 2 + (2 * ω) ^ 2 = (1 + ω ^ 2) ^ 2 := by ring
    rw [heq]
    positivity
  have hdiv_re : (1 / (z ^ 2 + 2 * z + 1)).re =
      (1 - ω ^ 2) / ((1 - ω ^ 2) ^ 2 + (2 * ω) ^ 2) := by
    rw [hdenom_eq, hnum_eq, Complex.div_re]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
      Complex.mul_im, zero_add, Complex.normSq_apply]
    ring
  rw [hdiv_re, div_le_one hnorm_pos]
  nlinarith [sq_nonneg ω]

/-- **Positive KYP certificate and Nyquist-threshold sharpness on `Fin 2`**:
there exists a Hurwitz-stable damped-oscillator triple `(A, B, C)` on `Fin 2` such that:
1. `(sisoFreqResp A B C ω).re ≤ 1` for all `ω : ℝ` and `(sisoFreqResp A B C 0).re = 1`;
2. for every gain `0 < k < 1`, `exists_posDef_kyp_of_hurwitz_freq_lt` produces a symmetric
   positive-definite `P` and `ε > 0` satisfying the strict perturbed KYP LMI;
3. at the Nyquist critical gain `k = 1`, no symmetric `P` makes
   `-(kypMatrix A B C 0 P 2 (-1) 0)` positive definite. -/
theorem kyp_finTwo_witnesses :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B C : Fin 2 → ℝ),
      A.IsHurwitzStable ∧
      (∀ ω : ℝ, (sisoFreqResp A B C ω).re ≤ 1) ∧
      (sisoFreqResp A B C 0).re = 1 ∧
      (∀ k : ℝ, 0 < k → k < 1 →
        ∃ (P : Matrix (Fin 2) (Fin 2) ℝ) (ε : ℝ), P.IsSymm ∧ P.PosDef ∧ 0 < ε ∧
          (-(PaperLib.Dynamics.kypMatrix (A + (ε / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
            B C 0 P (2 * k⁻¹) (-1) 0)).PosDef) ∧
      (¬ ∃ P : Matrix (Fin 2) (Fin 2) ℝ, P.IsSymm ∧
        (-(PaperLib.Dynamics.kypMatrix A B C 0 P 2 (-1) 0)).PosDef) ∧
      (∃ e₀ : Fin 2 → ℝ, ‖e₀‖ = 1 ∧ A *ᵥ e₀ + B = 0 ∧ dotProduct C e₀ = 1) := by
  let w : Fin 2 → ℝ := fun i ↦ match i with | 0 => 1 | 1 => 0
  have hw_mul : dampedOscA *ᵥ w + dampedOscB = 0 := by
    ext i
    fin_cases i <;> simp [w, dampedOscA, dampedOscB, mulVec, dotProduct, Fin.sum_univ_two]
  have hCw : dotProduct dampedOscC w = 1 := by
    simp [w, dampedOscC, dotProduct, Fin.sum_univ_two]
  have hw_norm : ‖w‖ = 1 := by
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro i; fin_cases i <;> simp [w]
    · exact (by simpa [w] using norm_le_pi_norm w 0 : (1 : ℝ) ≤ ‖w‖)
  refine ⟨dampedOscA, dampedOscB, dampedOscC, isHurwitzStable_dampedOscA,
    re_sisoFreqResp_dampedOsc_le_one, sisoFreqResp_dampedOsc_zero, ?_, ?_,
    ⟨w, hw_norm, hw_mul, hCw⟩⟩
  · intro k hk0 hk1
    have hlt : ∀ ω : ℝ, (sisoFreqResp dampedOscA dampedOscB dampedOscC ω).re < k⁻¹ :=
      fun ω ↦ (re_sisoFreqResp_dampedOsc_le_one ω).trans_lt ((one_lt_inv₀ hk0).mpr hk1)
    exact exists_posDef_kyp_of_hurwitz_freq_lt
      dampedOscA isHurwitzStable_dampedOscA dampedOscB dampedOscC hk0 hlt
  · rintro ⟨P, hP, hpos⟩
    let v : Fin 2 ⊕ Unit → ℝ := Sum.elim w (fun _ ↦ 1)
    have hv : v ≠ 0 := by
      intro h0
      have h := congrFun h0 (Sum.inr ())
      simp [v] at h
    have hlt := hpos.dotProduct_mulVec_pos hv
    rw [star_trivial, neg_mulVec, dotProduct_neg,
      PaperLib.Dynamics.dotProduct_kypMatrix_mulVec
        dampedOscA dampedOscB dampedOscC 0 hP 2 (-1) 0 w 1] at hlt
    have hdot0 : dotProduct w (P *ᵥ (dampedOscA *ᵥ w + (1 : ℝ) • dampedOscB)) = 0 := by
      rw [one_smul, hw_mul, mulVec_zero, dotProduct_zero]
    rw [hdot0, hCw] at hlt
    norm_num at hlt

end Witnesses

end Matrix
