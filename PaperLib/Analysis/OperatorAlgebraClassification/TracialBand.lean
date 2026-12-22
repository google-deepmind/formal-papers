/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.OperatorAlgebraClassification.CenterTrace

import Mathlib.Analysis.InnerProductSpace.Adjoint
import PaperLib.Analysis.OperatorAlgebraClassification.BandSlicing
import PaperLib.Analysis.OperatorAlgebraClassification.PopaQuantization
import PaperLib.Analysis.OperatorAlgebraClassification.TraceClass

/-!
# Tracial Polar Completion and Spectral Band-Slicing Bridge

This module provides tracial versions of Popa's quantization building blocks under standard Lean
axioms:

1. `PaperLib.VonNeumannAlgebra.exists_polar_isometry_on_proj_tracial` and
   `PaperLib.VonNeumannAlgebra.exists_unitary_polar_completion_tracial`: polar completion via
   `centerTrace` and Murray–von Neumann comparison, holding for arbitrary finite von Neumann
   algebras (more generally, any concrete von Neumann algebra `M`) equipped with a faithful
   ultraweak-norm-limit tracial state `τ` (without requiring a factor dimension `D`, diffuseness,
   or non-factor assumptions).
2. `PaperLib.VonNeumannAlgebra.quantized_unitary_defect_le_bound`: direct $L^2$ unitary defect
   bound for a quantized matrix subalgebra block allowing matrix coefficients bounded by
   `C_lam ≥ 0`.
3. `PaperLib.VonNeumannAlgebra.exists_band_slicing_of_tracial`: for any concrete von Neumann
   algebra `M` with a tracial state `τ`, applies `exists_spectral_band_slicing` on
   `EuclideanSpace ℂ (Fin k')` to turn an almost-invariant family `(a, lam)` into an exact
   `τ`-orthonormal band family `(a_new, mu)` with bounded coefficients.
-/

open scoped ComplexOrder InnerProductSpace NNReal

namespace PaperLib.VonNeumannAlgebra

open _root_.VonNeumannAlgebra

public section

section TracialPolarCompletion

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : VonNeumannAlgebra H}

/-- **Tracial polar isometry completion on a projection `Q ≤ c`**: in any concrete von Neumann
algebra `M` (in particular, any finite von Neumann algebra, without diffuseness or factor
assumptions) with a faithful ultraweak-norm-limit tracial state `τ`, for any central projection
`c`, projection `Q ≤ c`, and `X ∈ M` with `X * Q = X` and `c * X = X`, there exists a partial
isometry `V ∈ M` with `V^* V = Q`, `V Q = V`, `V V^* ≤ c`, `centerTrace (V V^*) = centerTrace Q`,
and `‖V - X‖₂ ≤ ‖X^* X - Q‖₂`. -/
theorem exists_polar_isometry_on_proj_tracial {τ : M →ₚ[ℂ] ℂ}
    (hτ_tr : τ.IsTracialState) (hfaith : τ.IsFaithful) (hτ_ul : IsUltraweakNormLimit τ)
    {c Q X : M} (hc : StarProjection.IsCentralStarProjection c)
    (hQ : IsStarProjection Q) (hQ_le_c : StarProjection.ProjLe Q c)
    (hXQ : X * Q = X) (hcX : c * X = X) :
    ∃ V : M, star V * V = Q ∧ V * Q = V ∧ IsStarProjection (V * star V) ∧
      StarProjection.ProjLe (V * star V) c ∧
      centerTrace hτ_tr hfaith hτ_ul (V * star V) = centerTrace hτ_tr hfaith hτ_ul Q ∧
      ‖τ.toGNS (V - X)‖ ≤ ‖τ.toGNS (star X * X - Q)‖ := by
  let E := centerTrace hτ_tr hfaith hτ_ul
  let T : H →L[ℂ] H := X.val
  obtain ⟨W, B, hB_nn, hB_sa, hB_sq, hB_eq, hW_eq, hWB, hW_src, hW_rng, hW_src_B, hW_pi,
    hstarW_rng⟩ := polar_factor_basic X
  have hker_sub : ∀ ξ : H, (1 - Q.val) ξ ∈ T.ker := fun ξ ↦ by
    rw [LinearMap.mem_ker]
    have h0 : X * (1 - Q) = 0 := by rw [mul_sub, mul_one, hXQ, sub_self]
    exact DFunLike.congr_fun (congrArg Subtype.val h0) ξ
  have hWQ : W * Q = W := by
    have h0 : W * (1 - Q) = 0 := by
      apply Subtype.ext; ext ξ
      change (W : H →L[ℂ] H) ((1 - Q.val) ξ) = 0
      rw [hW_eq]; exact T.polarFactor_apply_of_mem_ker (hker_sub ξ)
    rw [mul_sub, mul_one, sub_eq_zero] at h0; exact h0.symm
  have hcW : c * W = W := by
    have h0 : (1 - c) * W = 0 := by
      apply Subtype.ext; ext ξ
      change ((1 - c : M) : H →L[ℂ] H) ((W : H →L[ℂ] H) ξ) = 0
      rw [hW_eq]
      have hmem : T.polarFactor ξ ∈ ((1 - c : M) : H →L[ℂ] H).ker := by
        have hker_c : T.range ≤ ((1 - c : M) : H →L[ℂ] H).ker := by
          rintro _ ⟨η, rfl⟩
          rw [LinearMap.mem_ker]
          have h1c : (1 - c) * X = 0 := by rw [sub_mul, one_mul, hcX, sub_self]
          exact DFunLike.congr_fun (congrArg Subtype.val h1c) η
        have hclo : T.range.topologicalClosure ≤ ((1 - c : M) : H →L[ℂ] H).ker :=
          Submodule.topologicalClosure_minimal _ hker_c
            (((1 - c : M) : H →L[ℂ] H).isClosed_ker)
        have hrng : T.polarFactor ξ ∈ T.range.topologicalClosure := by
          rw [← T.range_polarFactor]; exact ⟨ξ, rfl⟩
        exact hclo hrng
      exact hmem
    rw [sub_mul, one_mul, sub_eq_zero] at h0; exact h0.symm
  have hW_rng_le_c : StarProjection.ProjLe (W * star W) c := by
    rw [StarProjection.projLe_iff, hc.mul_comm, ← mul_assoc, hcW]
  have hc_W_rng : c * (W * star W) = W * star W :=
    hW_rng_le_c.mul_eq_right hW_rng hc.isStarProjection
  have hc_Q : c * Q = Q := hQ_le_c.mul_eq_right hQ hc.isStarProjection
  have hBQ : B * Q = B := by
    have h0 : B * (1 - Q) = 0 := by
      apply Subtype.ext; ext ξ
      change (B : H →L[ℂ] H) ((1 - Q.val) ξ) = 0
      rw [hB_eq]
      change (1 - Q.val) ξ ∈ T.modulus.ker
      rw [T.ker_modulus]
      exact hker_sub ξ
    rw [mul_sub, mul_one, sub_eq_zero] at h0; exact h0.symm
  have hQB : Q * B = B := by
    have h := congrArg star hBQ
    rwa [star_mul, hQ.isSelfAdjoint.star_eq, hB_sa.star_eq] at h
  have hW_le_Q : StarProjection.ProjLe (star W * W) Q := by
    rw [StarProjection.projLe_iff, mul_assoc, hWQ]
  let Qrem : M := Q - star W * W
  have hQrem : IsStarProjection Qrem := projLe_isStarProjection_sub hQ hW_src hW_le_Q
  have hQrem_le_Q : StarProjection.ProjLe Qrem Q := projLe_sub_left hQ hW_src hW_le_Q
  have hc_Qrem : c * Qrem = Qrem := by
    have hle := hQrem_le_Q.trans hQ_le_c
    exact hle.mul_eq_right hQrem hc.isStarProjection
  have hW_src_orth : (star W * W) * Qrem = 0 := by
    dsimp only [Qrem]; rw [mul_sub, hW_le_Q.mul_eq, hW_src.isIdempotentElem.eq, sub_self]
  let Crem : M := c - W * star W
  have hCrem : IsStarProjection Crem :=
    projLe_isStarProjection_sub hc.isStarProjection hW_rng hW_rng_le_c
  have hCrem_le_c : StarProjection.ProjLe Crem c :=
    projLe_sub_left hc.isStarProjection hW_rng hW_rng_le_c
  have hc_Crem : c * Crem = Crem := hCrem_le_c.mul_eq_right hCrem hc.isStarProjection
  have hE_eq : E (star W * W) = E (W * star W) := centerTrace_mul_comm hτ_tr hfaith hτ_ul (star W) W
  have hE_le : E (c * Qrem) ≤ E (c * Crem) := by
    rw [hc_Qrem, hc_Crem]
    have hsum1 : E (star W * W) + E Qrem = E Q := by
      rw [← map_add]; congr 1; dsimp only [Qrem]; abel
    have hsum2 : E (W * star W) + E Crem = E c := by
      rw [← map_add]; congr 1; dsimp only [Crem]; abel
    have hEQ_le_Ec : E Q ≤ E c := by
      have hsub := projLe_isStarProjection_sub hc.isStarProjection hQ hQ_le_c
      have h0 : 0 ≤ E (c - Q) := map_nonneg E hsub.nonneg
      rw [map_sub] at h0
      exact sub_nonneg.mp h0
    rw [← hE_eq] at hsum2
    have h1 : E (star W * W) + E Qrem ≤ E (star W * W) + E Crem := by
      rw [hsum1, hsum2]; exact hEQ_le_Ec
    exact le_of_add_le_add_left h1
  have hsub_mvn : StarProjection.MurrayVonNeumannSubequiv Qrem Crem := by
    simpa only [hc_Qrem, hc_Crem] using
      murrayVonNeumannSubequiv_of_centerTrace_le hτ_tr hfaith hτ_ul hc hQrem hCrem hE_le
  obtain ⟨R, hRp, hR_le, hQrem_equiv_R⟩ :=
    (StarProjection.murrayVonNeumannSubequiv_iff).mp hsub_mvn
  obtain ⟨W', hW'_star, hW'_mul⟩ :=
    StarProjection.murrayVonNeumannEquiv_iff.mp hQrem_equiv_R
  let W'' : M := R * W' * Qrem
  have hW''_star : star W'' * W'' = Qrem :=
    (StarProjection.normalized_partialIsometry_of_star_mul hQrem hRp hW'_star hW'_mul).1
  have hW''_mul : W'' * star W'' = R :=
    (StarProjection.normalized_partialIsometry_of_star_mul hQrem hRp hW'_star hW'_mul).2.1
  have hW''_left : R * W'' = W'' := by
    dsimp only [W'']; rw [← mul_assoc, ← mul_assoc, hRp.isIdempotentElem.eq]
  have hW''_right : W'' * Qrem = W'' := by
    dsimp only [W'']; rw [mul_assoc, hQrem.isIdempotentElem.eq]
  let V : M := W + W''
  have hWR_orth : (W * star W) * R = 0 := by
    have h1 : (W * star W) * Crem = 0 := by
      dsimp only [Crem]
      rw [mul_sub, hc.mul_comm (W * star W), hc_W_rng, hW_rng.isIdempotentElem.eq, sub_self]
    calc (W * star W) * R = (W * star W) * (Crem * R) := by
          rw [hR_le.mul_eq_right hRp hCrem]
      _ = ((W * star W) * Crem) * R := by simp only [mul_assoc]
      _ = 0 := by rw [h1, zero_mul]
  have hWW'_star : star W * W'' = 0 := by
    calc star W * W'' = (star W * (W * star W)) * (R * W'') := by rw [hstarW_rng, hW''_left]
      _ = star W * ((W * star W) * R) * W'' := by simp only [mul_assoc]
      _ = 0 := by rw [hWR_orth, mul_zero, zero_mul]
  have hW'W_star : star W'' * W = 0 := by simpa [star_mul] using congrArg star hWW'_star
  have hV_star_V : star V * V = Q := by
    dsimp only [V]
    rw [star_add, add_mul, mul_add, mul_add, hWW'_star, hW'W_star, hW''_star, add_zero, zero_add]
    dsimp only [Qrem]; abel
  have hVQ : V * Q = V := by
    dsimp only [V]; rw [add_mul, hWQ, ← hW''_right, mul_assoc, hQrem_le_Q.mul_eq]
  have hW_W'_mul : W * star W'' = 0 := by
    have hstarW'_Qrem : Qrem * star W'' = star W'' := by
      have h := congrArg star hW''_right
      rwa [star_mul, hQrem.isSelfAdjoint.star_eq] at h
    calc W * star W'' = (W * (star W * W)) * (Qrem * star W'') := by rw [hW_pi, hstarW'_Qrem]
      _ = W * ((star W * W) * Qrem) * star W'' := by simp only [mul_assoc]
      _ = 0 := by rw [hW_src_orth, mul_zero, zero_mul]
  have hW'_W_mul : W'' * star W = 0 := by simpa [star_mul] using congrArg star hW_W'_mul
  have hV_rng_eq : V * star V = W * star W + R := by
    dsimp only [V]
    rw [star_add, add_mul, mul_add, mul_add, hW_W'_mul, hW'_W_mul, hW''_mul, add_zero, zero_add]
  have hV_rng : IsStarProjection (V * star V) := by
    rw [hV_rng_eq]; exact isStarProjection_add hW_rng hRp hWR_orth
  have hc_R : c * R = R := (hR_le.trans hCrem_le_c).mul_eq_right hRp hc.isStarProjection
  have hV_rng_le_c : StarProjection.ProjLe (V * star V) c := by
    rw [StarProjection.projLe_iff, hc.mul_comm, hV_rng_eq, mul_add, hc_W_rng, hc_R]
  have hEV_rng : E (V * star V) = E Q := by
    calc E (V * star V) = E (star V * V) := centerTrace_mul_comm hτ_tr hfaith hτ_ul V (star V)
      _ = E Q := by rw [hV_star_V]
  have hVB : V * B = X := by
    have hQremB : Qrem * B = 0 := by dsimp only [Qrem]; rw [sub_mul, hQB, hW_src_B, sub_self]
    have hW'B : W'' * B = 0 := by
      calc W'' * B = (W'' * Qrem) * B := by rw [hW''_right]
        _ = W'' * (Qrem * B) := by rw [mul_assoc]
        _ = 0 := by rw [hQremB, mul_zero]
    dsimp only [V]; rw [add_mul, hWB, hW'B, add_zero]
  exact ⟨V, hV_star_V, hVQ, hV_rng, hV_rng_le_c, hEV_rng,
    polar_isometry_on_proj_norm_le hQ hB_nn hB_sq hBQ hQB hV_star_V hVQ hVB⟩

/-- **Tracial unitary polar completion for contractions**: in any concrete von Neumann algebra `M`
(in particular, any finite von Neumann algebra, without diffuseness or factor assumptions) with a
faithful ultraweak-norm-limit tracial state `τ`, every contraction `X ∈ M` (`‖X‖ ≤ 1`) admits a
unitary `V ∈ M` satisfying `‖(V - X) p‖₂² ≤ Re τ(p (1 - X^* X) p)` for every projection `p`. -/
theorem exists_unitary_polar_completion_tracial {τ : M →ₚ[ℂ] ℂ}
    (hτ_tr : τ.IsTracialState) (hfaith : τ.IsFaithful) (hτ_ul : IsUltraweakNormLimit τ)
    {X : M} (hX : ‖X‖ ≤ 1) :
    ∃ V : M, star V * V = 1 ∧ V * star V = 1 ∧
      ∀ p : M, IsStarProjection p →
        ‖τ.toGNS ((V - X) * p)‖ ^ 2 ≤ (τ (p * (1 - star X * X) * p)).re := by
  let E := centerTrace hτ_tr hfaith hτ_ul
  obtain ⟨W, B, hB_nn, _, hB_sq, hB_eq, _, hWB, hW_src, hW_rng, hW_src_B, hW_pi, hstarW_rng⟩ :=
    polar_factor_basic X
  have hB_le1 : B ≤ 1 := by
    have hnormB : ‖B‖ ≤ 1 := by
      have h1 : ‖B‖ = ‖(B : H →L[ℂ] H)‖ := rfl
      rw [h1, hB_eq, X.val.norm_modulus]; exact hX
    calc B ≤ ((‖B‖ : ℝ) : ℂ) • (1 : M) := le_norm_smul_one_of_nonneg hB_nn
      _ ≤ ((1 : ℝ) : ℂ) • (1 : M) :=
          smul_le_smul_of_nonneg hnormB (isStarProjection_nonneg isStarProjection_one_mem)
      _ = 1 := by simp
  have hE_eq : E (1 * (1 - star W * W)) = E (1 * (1 - W * star W)) := by
    rw [one_mul, one_mul, map_sub, map_sub,
      centerTrace_mul_comm hτ_tr hfaith hτ_ul (star W) W]
  have hmvn : StarProjection.MurrayVonNeumannEquiv (1 - star W * W) (1 - W * star W) := by
    simpa only [one_mul] using murrayVonNeumannEquiv_of_centerTrace_eq hτ_tr hfaith hτ_ul
      (StarProjection.isCentralStarProjection_iff.mpr ⟨isStarProjection_one_mem, isCentral_one M⟩)
      hW_src.one_sub hW_rng.one_sub hE_eq
  obtain ⟨W₀, hW₀_star, hW₀_mul⟩ := StarProjection.murrayVonNeumannEquiv_iff.mp hmvn
  let W' : M := (1 - W * star W) * W₀ * (1 - star W * W)
  have hW'_star : star W' * W' = 1 - star W * W :=
    (StarProjection.normalized_partialIsometry_of_star_mul hW_src.one_sub hW_rng.one_sub
      hW₀_star hW₀_mul).1
  have hW'_mul : W' * star W' = 1 - W * star W :=
    (StarProjection.normalized_partialIsometry_of_star_mul hW_src.one_sub hW_rng.one_sub
      hW₀_star hW₀_mul).2.1
  have hW'_left : (1 - W * star W) * W' = W' := by
    dsimp only [W']; rw [← mul_assoc, ← mul_assoc, hW_rng.one_sub.isIdempotentElem.eq]
  have hW'_right : W' * (1 - star W * W) = W' := by
    dsimp only [W']; rw [mul_assoc, hW_src.one_sub.isIdempotentElem.eq]
  let V : M := W + W'
  have hWW'_star : star W * W' = 0 := by
    have ho : (W * star W) * (1 - W * star W) = 0 := by
      rw [mul_sub, mul_one, hW_rng.isIdempotentElem.eq, sub_self]
    calc star W * W' = (star W * (W * star W)) * ((1 - W * star W) * W') := by
          rw [hstarW_rng, hW'_left]
      _ = star W * ((W * star W) * (1 - W * star W)) * W' := by simp only [mul_assoc]
      _ = 0 := by rw [ho, mul_zero, zero_mul]
  have hW_W'_mul : W * star W' = 0 := by
    have hstarW'_r : (1 - star W * W) * star W' = star W' := by
      have h := congrArg star hW'_right
      rwa [star_mul, hW_src.one_sub.isSelfAdjoint.star_eq] at h
    have ho : (star W * W) * (1 - star W * W) = 0 := by
      rw [mul_sub, mul_one, hW_src.isIdempotentElem.eq, sub_self]
    calc W * star W' = (W * (star W * W)) * ((1 - star W * W) * star W') := by
          rw [hW_pi, hstarW'_r]
      _ = W * ((star W * W) * (1 - star W * W)) * star W' := by simp only [mul_assoc]
      _ = 0 := by rw [ho, mul_zero, zero_mul]
  have hV_star_V : star V * V = 1 := by
    have hW'W : star W' * W = 0 := by simpa [star_mul] using congrArg star hWW'_star
    dsimp only [V]
    rw [star_add, add_mul, mul_add, mul_add, hWW'_star, hW'W, hW'_star, add_zero, zero_add,
      add_sub_cancel]
  have hV_V_star : V * star V = 1 := by
    have hW'W : W' * star W = 0 := by simpa [star_mul] using congrArg star hW_W'_mul
    dsimp only [V]
    rw [star_add, add_mul, mul_add, mul_add, hW_W'_mul, hW'W, hW'_mul, add_zero, zero_add,
      add_sub_cancel]
  have hVB : V * B = X := by
    have h0 : (1 - star W * W) * B = 0 := by rw [sub_mul, one_mul, hW_src_B, sub_self]
    have hW'B : W' * B = 0 := by
      calc W' * B = (W' * (1 - star W * W)) * B := by rw [hW'_right]
        _ = W' * ((1 - star W * W) * B) := by rw [mul_assoc]
        _ = 0 := by rw [h0, mul_zero]
    dsimp only [V]; rw [add_mul, hWB, hW'B, add_zero]
  exact ⟨V, hV_star_V, hV_V_star, fun p hp ↦
    unitary_polar_completion_norm_le (one := (1 : M)) (star_one M) one_mul mul_one hB_nn hB_le1
      hB_sq (CFC.sqrt_nonneg B) (CFC.sqrt_mul_sqrt_self B hB_nn) hV_star_V hVB hp⟩

end TracialPolarCompletion

section UnitaryDefectBound

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Direct $L^2$ unitary defect bound for a quantized matrix subalgebra block with matrix
coefficients bounded by `C_lam ≥ 0`. -/
theorem quantized_unitary_defect_le_bound {τ : A →ₚ[ℂ] ℂ}
    (hτ_comm : ∀ x y : A, τ (x * y) = τ (y * x))
    (hml : ∀ x y : A, ‖τ.toGNS (x * y)‖ ≤ ‖x‖ * ‖τ.toGNS y‖)
    (hmr : ∀ x y : A, ‖τ.toGNS (x * y)‖ ≤ ‖τ.toGNS x‖ * ‖y‖)
    {m k : ℕ} {q Q : A} (hqp : IsStarProjection q)
    {v a : Fin k → A} (hv_star : ∀ r, star (v r) * v r = q)
    (hv_right : ∀ r, v r * q = v r) (hv_orth : ∀ r s, r ≠ s → star (v r) * v s = 0)
    (hvr_Q : ∀ r, star (v r) * Q = star (v r))
    {u : Fin m → A} (hu_norm : ∀ j, ‖u j‖ ≤ 1)
    {lam : Fin m → Fin k → Fin k → ℂ} {C_lam : ℝ} (hC_lam : 0 ≤ C_lam)
    (hlam_le : ∀ j r s, ‖lam j r s‖ ≤ C_lam)
    {V : A} (hV_star_V : star V * V = Q) (hVQ : V * Q = V) :
    let p : A := V * star V
    let X : A := ∑ r : Fin k, a r * star (v r)
    let y : Fin m → Fin k → A := fun j s ↦ u j * a s - ∑ r : Fin k, lam j r s • a r
    let b : Fin m → A :=
      fun j ↦ ∑ r : Fin k, ∑ s : Fin k, lam j r s • (V * v r * star (v s) * star V)
    ∑ j : Fin m, ‖τ.toGNS (u j * p - b j)‖ ^ 2 ≤
      2 * ((τ q).re * (∑ j : Fin m, ∑ s : Fin k, ‖τ.toGNS (y j s)‖ ^ 2) +
        Real.sqrt ((m : ℝ) * (k : ℝ) * (τ q).re) *
          Real.sqrt (∑ j : Fin m, ∑ s : Fin k,
            ‖τ.toGNS (q * (star (y j s) * y j s) * q - τ (star (y j s) * y j s) • q)‖ ^ 2)) +
      2 * (m : ℝ) * ((1 + C_lam * (k : ℝ) ^ 2) * ‖τ.toGNS (V - X)‖) ^ 2 := by
  intro p X y b
  have hQ_sa : star Q = Q := by rw [← hV_star_V, star_mul, star_star]
  have hq_nn : 0 ≤ (τ q).re := by rw [← norm_toGNS_proj_sq_nu τ hqp]; exact sq_nonneg _
  have hτq_real : τ q = ((τ q).re : ℂ) := by
    have hq_in : τ q = ⟪τ.toGNS q, τ.toGNS q⟫_ℂ := by
      rw [inner_toGNS_nu, hqp.isSelfAdjoint.star_eq, hqp.isIdempotentElem.eq]
    exact Complex.ext rfl (by rw [hq_in]; exact inner_self_im (𝕜 := ℂ) (τ.toGNS q))
  let K_mat : ℝ := 1 + C_lam * (k : ℝ) ^ 2
  let Mj : Fin m → A := fun j ↦ ∑ r : Fin k, ∑ s : Fin k, lam j r s • (v r * star (v s))
  have hMj_Q : ∀ j, Mj j * Q = Mj j := fun j ↦ by
    dsimp only [Mj]; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [smul_mul_assoc, mul_assoc, hvr_Q s]
  have hvr_norm : ∀ r, ‖v r‖ ≤ 1 := fun r ↦ by
    have hpi : v r * star (v r) * v r = v r := by
      rw [mul_assoc, hv_star r, hv_right r]
    exact norm_le_one_of_pi_nu hpi
  have hMj_norm : ∀ j, ‖Mj j‖ ≤ C_lam * (k : ℝ) ^ 2 := fun j ↦ by
    dsimp only [Mj]
    calc ‖∑ r : Fin k, ∑ s : Fin k, lam j r s • (v r * star (v s))‖
        ≤ ∑ r : Fin k, ‖∑ s : Fin k, lam j r s • (v r * star (v s))‖ := norm_sum_le _ _
      _ ≤ ∑ r : Fin k, ∑ s : Fin k, ‖lam j r s • (v r * star (v s))‖ :=
          Finset.sum_le_sum fun r _ ↦ norm_sum_le _ _
      _ ≤ ∑ _r : Fin k, ∑ _s : Fin k, C_lam := by
          refine Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun s _ ↦ ?_
          rw [norm_smul]
          calc ‖lam j r s‖ * ‖v r * star (v s)‖
              ≤ C_lam * (‖v r‖ * ‖star (v s)‖) :=
                mul_le_mul (hlam_le j r s) (norm_mul_le _ _) (norm_nonneg _) hC_lam
            _ ≤ C_lam * (1 * 1) := by
                rw [norm_star]
                exact mul_le_mul_of_nonneg_left
                  (mul_le_mul (hvr_norm r) (hvr_norm s) (norm_nonneg _) zero_le_one) hC_lam
            _ = C_lam := by ring
      _ = C_lam * (k : ℝ) ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hb_eq : ∀ j, b j = V * Mj j * star V := fun j ↦ by
    dsimp only [b, Mj]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ ↦ by
      rw [mul_smul_comm, smul_mul_assoc]; simp only [mul_assoc]
  have hnorm_dropV : ∀ j,
      ‖τ.toGNS (u j * p - b j)‖ = ‖τ.toGNS (u j * V - V * Mj j)‖ := fun j ↦ by
    have hfactor : u j * p - b j = (u j * V - V * Mj j) * star V := by
      rw [hb_eq j, sub_mul, mul_assoc (u j)]
    rw [hfactor]
    set Z : A := u j * V - V * Mj j
    have hZQ : Z * Q = Z := by
      dsimp only [Z]; rw [sub_mul, mul_assoc, hVQ, mul_assoc, hMj_Q j]
    have hsq : ‖τ.toGNS (Z * star V)‖ ^ 2 = ‖τ.toGNS Z‖ ^ 2 := by
      rw [norm_toGNS_sq_eq_re_nu, norm_toGNS_sq_eq_re_nu, star_mul, star_star]
      calc (τ (V * star Z * (Z * star V))).re
          = (τ ((star V * V) * star Z * Z)).re := by
            rw [← mul_assoc, hτ_comm _ (star V)]; simp only [mul_assoc]
        _ = (τ (star (Z * Q) * Z)).re := by
            rw [hV_star_V, star_mul, hQ_sa, mul_assoc]
        _ = (τ (star Z * Z)).re := by rw [hZQ]
    nlinarith [norm_nonneg (τ.toGNS (Z * star V)), norm_nonneg (τ.toGNS Z)]
  have hXM_eq : ∀ j, u j * X - X * Mj j = ∑ s : Fin k, y j s * star (v s) := fun j ↦ by
    have hXM : X * Mj j = ∑ s : Fin k, (∑ r : Fin k, lam j r s • a r) * star (v s) := by
      dsimp only [X, Mj]; rw [Finset.sum_mul]
      calc ∑ r : Fin k, (a r * star (v r)) *
              ∑ r' : Fin k, ∑ s : Fin k, lam j r' s • (v r' * star (v s))
          = ∑ r : Fin k, ∑ s : Fin k, lam j r s • (a r * star (v s)) := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [Finset.mul_sum, Finset.sum_eq_single r]
            · rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              have hq_sv : q * star (v s) = star (v s) := by
                simpa [star_mul, hqp.isSelfAdjoint.star_eq] using congrArg star (hv_right s)
              rw [mul_smul_comm]; congr 1
              calc a r * star (v r) * (v r * star (v s))
                  = a r * (star (v r) * v r) * star (v s) := by simp only [mul_assoc]
                _ = a r * (q * star (v s)) := by rw [hv_star r, mul_assoc]
                _ = a r * star (v s) := by rw [hq_sv]
            · intro r' _ hr'
              rw [Finset.mul_sum]
              exact Finset.sum_eq_zero fun s _ ↦ by
                rw [mul_smul_comm]
                have h0 : a r * star (v r) * (v r' * star (v s)) = 0 := by
                  calc a r * star (v r) * (v r' * star (v s))
                      = a r * (star (v r) * v r') * star (v s) := by simp only [mul_assoc]
                    _ = 0 := by rw [hv_orth r r' (Ne.symm hr'), mul_zero, zero_mul]
                rw [h0, smul_zero]
            · intro hr; exact absurd (Finset.mem_univ r) hr
        _ = ∑ s : Fin k, ∑ r : Fin k, lam j r s • (a r * star (v s)) := Finset.sum_comm
        _ = ∑ s : Fin k, (∑ r : Fin k, lam j r s • a r) * star (v s) := by
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun r _ ↦ (smul_mul_assoc _ _ _).symm
    rw [hXM]
    dsimp only [X, y]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [sub_mul, mul_assoc]
  have hXM_sq : ∑ j : Fin m, ‖τ.toGNS (u j * X - X * Mj j)‖ ^ 2 ≤
      (τ q).re * (∑ j : Fin m, ∑ s : Fin k, ‖τ.toGNS (y j s)‖ ^ 2) +
        Real.sqrt ((m : ℝ) * (k : ℝ) * (τ q).re) *
          Real.sqrt (∑ j : Fin m, ∑ s : Fin k,
            ‖τ.toGNS (q * (star (y j s) * y j s) * q - τ (star (y j s) * y j s) • q)‖ ^ 2) := by
    have hterm_j : ∀ j, ‖τ.toGNS (u j * X - X * Mj j)‖ ^ 2 =
        ∑ s : Fin k, (τ (q * (star (y j s) * y j s) * q)).re := fun j ↦ by
      rw [hXM_eq j, map_sum, norm_sum_sq_of_orth Finset.univ]
      · refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [norm_toGNS_sq_eq_re_nu, star_mul, star_star]
        calc (τ (v s * star (y j s) * (y j s * star (v s)))).re
            = (τ ((star (v s) * v s) * (star (y j s) * y j s))).re := by
              rw [← mul_assoc, hτ_comm _ (star (v s))]; simp only [mul_assoc]
          _ = (τ (q * (star (y j s) * y j s))).re := by rw [hv_star s]
          _ = (τ ((q * q) * (star (y j s) * y j s))).re := by rw [hqp.isIdempotentElem.eq]
          _ = (τ (q * (star (y j s) * y j s) * q)).re := by
              rw [mul_assoc q q, hτ_comm q, ← mul_assoc]
      · intro s₁ _ s₂ _ hs
        rw [inner_toGNS_nu, star_mul, star_star, ← mul_assoc, hτ_comm _ (star (v s₂))]
        calc τ (star (v s₂) * (v s₁ * star (y j s₁) * y j s₂))
            = τ ((star (v s₂) * v s₁) * (star (y j s₁) * y j s₂)) := by simp only [mul_assoc]
          _ = 0 := by rw [hv_orth s₂ s₁ (Ne.symm hs), zero_mul, map_zero]
    simp_rw [hterm_j]
    have hdiff_js : ∀ j s, (τ (q * (star (y j s) * y j s) * q)).re ≤
        (τ q).re * ‖τ.toGNS (y j s)‖ ^ 2 + Real.sqrt (τ q).re *
          ‖τ.toGNS (q * (star (y j s) * y j s) * q - τ (star (y j s) * y j s) • q)‖ :=
      fun j s ↦ by
        have h1 : τ (q * (star (y j s) * y j s) * q) - τ (star (y j s) * y j s) * τ q =
            ⟪τ.toGNS q, τ.toGNS (q * (star (y j s) * y j s) * q -
              τ (star (y j s) * y j s) • q)⟫_ℂ := by
          have hq_in : ∀ z : A, τ (q * z * q) - τ z * τ q =
              ⟪τ.toGNS q, τ.toGNS (q * z * q - τ z • q)⟫_ℂ := fun z ↦ by
            rw [inner_toGNS_nu, hqp.isSelfAdjoint.star_eq, mul_sub, mul_smul_comm, map_sub,
              map_smul, smul_eq_mul]
            congr 2 <;> simp only [← mul_assoc, hqp.isIdempotentElem.eq]
          exact hq_in (star (y j s) * y j s)
        have hre_eq : (τ (q * (star (y j s) * y j s) * q) -
            τ (star (y j s) * y j s) * τ q).re =
            (τ (q * (star (y j s) * y j s) * q)).re - (τ q).re * ‖τ.toGNS (y j s)‖ ^ 2 := by
          rw [Complex.sub_re, hτq_real, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            mul_zero, sub_zero, norm_toGNS_sq_eq_re_nu, mul_comm]
        have hle : (τ (q * (star (y j s) * y j s) * q) - τ (star (y j s) * y j s) * τ q).re ≤
            Real.sqrt (τ q).re *
              ‖τ.toGNS (q * (star (y j s) * y j s) * q - τ (star (y j s) * y j s) • q)‖ := by
          rw [h1]
          calc (⟪τ.toGNS q, _⟫_ℂ).re ≤ ‖⟪τ.toGNS q, _⟫_ℂ‖ := Complex.re_le_norm _
            _ ≤ ‖τ.toGNS q‖ * _ := norm_inner_le_norm _ _
            _ = Real.sqrt (τ q).re * _ := by
                rw [← Real.sqrt_sq (norm_nonneg (τ.toGNS q)), norm_toGNS_proj_sq_nu τ hqp]
        linarith
    have hcs_y : ∑ j : Fin m, ∑ s : Fin k,
        ‖τ.toGNS (q * (star (y j s) * y j s) * q - τ (star (y j s) * y j s) • q)‖ ≤
        Real.sqrt ((m : ℝ) * (k : ℝ)) *
          Real.sqrt (∑ j : Fin m, ∑ s : Fin k,
            ‖τ.toGNS (q * (star (y j s) * y j s) * q - τ (star (y j s) * y j s) • q)‖ ^ 2) := by
      have hprod : (∑ j : Fin m, ∑ s : Fin k,
          ‖τ.toGNS (q * (star (y j s) * y j s) * q - τ (star (y j s) * y j s) • q)‖) =
          ∑ x : Fin m × Fin k,
            ‖τ.toGNS (q * (star (y x.1 x.2) * y x.1 x.2) * q -
              τ (star (y x.1 x.2) * y x.1 x.2) • q)‖ :=
        (Fintype.sum_prod_type (fun x : Fin m × Fin k ↦
          ‖τ.toGNS (q * (star (y x.1 x.2) * y x.1 x.2) * q -
            τ (star (y x.1 x.2) * y x.1 x.2) • q)‖)).symm
      rw [hprod]
      have hsq : (∑ x : Fin m × Fin k,
          ‖τ.toGNS (q * (star (y x.1 x.2) * y x.1 x.2) * q -
            τ (star (y x.1 x.2) * y x.1 x.2) • q)‖) ^ 2 ≤
          ((m : ℝ) * (k : ℝ)) * ∑ j : Fin m, ∑ s : Fin k,
            ‖τ.toGNS (q * (star (y j s) * y j s) * q - τ (star (y j s) * y j s) • q)‖ ^ 2 := by
        have hcs0 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m × Fin k))
          (fun _ ↦ (1 : ℝ)) (fun x ↦ ‖τ.toGNS (q * (star (y x.1 x.2) * y x.1 x.2) * q -
            τ (star (y x.1 x.2) * y x.1 x.2) • q)‖)
        simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
          Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_mul] at hcs0
        simpa only [Fintype.sum_prod_type] using hcs0
      have hsqrt := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _),
        Real.sqrt_mul (by positivity)] at hsqrt
    calc ∑ j : Fin m, ∑ s : Fin k, (τ (q * (star (y j s) * y j s) * q)).re
        ≤ ∑ j : Fin m, ∑ s : Fin k, ((τ q).re * ‖τ.toGNS (y j s)‖ ^ 2 + Real.sqrt (τ q).re *
            ‖τ.toGNS (q * (star (y j s) * y j s) * q - τ (star (y j s) * y j s) • q)‖) :=
          Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun s _ ↦ hdiff_js j s
      _ = (τ q).re * (∑ j : Fin m, ∑ s : Fin k, ‖τ.toGNS (y j s)‖ ^ 2) +
            Real.sqrt (τ q).re * (∑ j : Fin m, ∑ s : Fin k,
              ‖τ.toGNS (q * (star (y j s) * y j s) * q - τ (star (y j s) * y j s) • q)‖) := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ (τ q).re * (∑ j : Fin m, ∑ s : Fin k, ‖τ.toGNS (y j s)‖ ^ 2) +
            Real.sqrt (τ q).re * (Real.sqrt ((m : ℝ) * (k : ℝ)) *
              Real.sqrt (∑ j : Fin m, ∑ s : Fin k,
                ‖τ.toGNS (q * (star (y j s) * y j s) * q - τ (star (y j s) * y j s) • q)‖ ^ 2)) :=
          add_le_add_right (mul_le_mul_of_nonneg_left hcs_y (Real.sqrt_nonneg _)) _
      _ = (τ q).re * (∑ j : Fin m, ∑ s : Fin k, ‖τ.toGNS (y j s)‖ ^ 2) +
            Real.sqrt ((m : ℝ) * (k : ℝ) * (τ q).re) *
              Real.sqrt (∑ j : Fin m, ∑ s : Fin k,
                ‖τ.toGNS (q * (star (y j s) * y j s) * q - τ (star (y j s) * y j s) • q)‖ ^ 2) := by
          rw [← mul_assoc, mul_comm (Real.sqrt (τ q).re), ← Real.sqrt_mul (by positivity)]
  have hdiff_VX : ∀ j, ‖τ.toGNS (u j * V - V * Mj j)‖ ^ 2 ≤
      2 * ‖τ.toGNS (u j * X - X * Mj j)‖ ^ 2 +
        2 * (K_mat * ‖τ.toGNS (V - X)‖) ^ 2 := fun j ↦ by
    have hdecomp : u j * V - V * Mj j =
        (u j * X - X * Mj j) + (u j * (V - X) - (V - X) * Mj j) := by
      rw [mul_sub, sub_mul]; abel
    have hpert : ‖τ.toGNS (u j * (V - X) - (V - X) * Mj j)‖ ≤
        K_mat * ‖τ.toGNS (V - X)‖ := by
      rw [map_sub]
      calc ‖τ.toGNS (u j * (V - X)) - τ.toGNS ((V - X) * Mj j)‖
          ≤ ‖τ.toGNS (u j * (V - X))‖ + ‖τ.toGNS ((V - X) * Mj j)‖ := norm_sub_le _ _
        _ ≤ ‖u j‖ * ‖τ.toGNS (V - X)‖ + ‖τ.toGNS (V - X)‖ * ‖Mj j‖ :=
            add_le_add (hml _ _) (hmr _ _)
        _ ≤ 1 * ‖τ.toGNS (V - X)‖ + ‖τ.toGNS (V - X)‖ * (C_lam * (k : ℝ) ^ 2) :=
            add_le_add (mul_le_mul_of_nonneg_right (hu_norm j) (norm_nonneg _))
              (mul_le_mul_of_nonneg_left (hMj_norm j) (norm_nonneg _))
        _ = K_mat * ‖τ.toGNS (V - X)‖ := by dsimp only [K_mat]; ring
    rw [hdecomp, map_add]
    have htr := norm_add_le (τ.toGNS (u j * X - X * Mj j))
      (τ.toGNS (u j * (V - X) - (V - X) * Mj j))
    have hpsq : ‖τ.toGNS (u j * (V - X) - (V - X) * Mj j)‖ ^ 2 ≤
        (K_mat * ‖τ.toGNS (V - X)‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hpert 2
    nlinarith [norm_nonneg (τ.toGNS (u j * X - X * Mj j) +
        τ.toGNS (u j * (V - X) - (V - X) * Mj j)),
      norm_nonneg (τ.toGNS (u j * X - X * Mj j)),
      norm_nonneg (τ.toGNS (u j * (V - X) - (V - X) * Mj j)),
      sq_nonneg (‖τ.toGNS (u j * X - X * Mj j)‖ -
        ‖τ.toGNS (u j * (V - X) - (V - X) * Mj j)‖)]
  calc ∑ j : Fin m, ‖τ.toGNS (u j * p - b j)‖ ^ 2
      = ∑ j : Fin m, ‖τ.toGNS (u j * V - V * Mj j)‖ ^ 2 := by simp_rw [hnorm_dropV]
    _ ≤ ∑ j : Fin m, (2 * ‖τ.toGNS (u j * X - X * Mj j)‖ ^ 2 +
          2 * (K_mat * ‖τ.toGNS (V - X)‖) ^ 2) := Finset.sum_le_sum fun j _ ↦ hdiff_VX j
    _ = 2 * (∑ j : Fin m, ‖τ.toGNS (u j * X - X * Mj j)‖ ^ 2) +
          2 * (m : ℝ) * (K_mat * ‖τ.toGNS (V - X)‖) ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]; ring
    _ ≤ 2 * ((τ q).re * (∑ j : Fin m, ∑ s : Fin k, ‖τ.toGNS (y j s)‖ ^ 2) +
          Real.sqrt ((m : ℝ) * (k : ℝ) * (τ q).re) *
            Real.sqrt (∑ j : Fin m, ∑ s : Fin k,
              ‖τ.toGNS (q * (star (y j s) * y j s) * q - τ (star (y j s) * y j s) • q)‖ ^ 2)) +
        2 * (m : ℝ) * (K_mat * ‖τ.toGNS (V - X)‖) ^ 2 := by linarith

end UnitaryDefectBound

section BandSlicingBridge

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : VonNeumannAlgebra H}

private lemma sum_norm_comp_adjoint_le {E K : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {n : ℕ} (e : OrthonormalBasis (Fin n) ℂ E)
    (T : E →L[ℂ] K) {S : E →L[ℂ] E} (hS : ‖S‖ ≤ 1) :
    ∑ s : Fin n, ‖T (S.adjoint (e s))‖ ^ 2 ≤ ∑ s : Fin n, ‖T (e s)‖ ^ 2 := by
  let P : E →L[ℂ] E := T.adjoint ∘L T
  have hP_sym : P.toLinearMap.IsSymmetric := fun x y ↦ by
    change ⟪T.adjoint (T x), y⟫_ℂ = ⟪x, T.adjoint (T y)⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
  have hdim : Module.finrank ℂ E = n :=
    e.repr.toLinearEquiv.finrank_eq.trans finrank_euclideanSpace_fin
  let g : OrthonormalBasis (Fin n) ℂ E := hP_sym.eigenvectorBasis hdim
  let μ : Fin n → ℝ := hP_sym.eigenvalues hdim
  have hP_eig : ∀ t : Fin n, P (g t) = (μ t : ℂ) • g t := fun t ↦ by
    change P.toLinearMap (g t) = algebraMap ℝ ℂ (μ t) • g t
    rw [algebraMap_smul]; exact hP_sym.apply_eigenvectorBasis hdim t
  have hμ_nn : ∀ t : Fin n, 0 ≤ μ t := fun t ↦ by
    have h1 : ⟪g t, P (g t)⟫_ℂ = (μ t : ℂ) := by
      rw [hP_eig t, inner_smul_right, orthonormal_iff_ite.mp g.orthonormal t t]
      simp
    have h2 : (⟪g t, P (g t)⟫_ℂ).re = ‖T (g t)‖ ^ 2 := by
      change (⟪g t, T.adjoint (T (g t))⟫_ℂ).re = ‖T (g t)‖ ^ 2
      rw [ContinuousLinearMap.adjoint_inner_right, ← RCLike.re_eq_complex_re,
        inner_self_eq_norm_sq]
    have := congrArg Complex.re h1
    rw [h2, Complex.ofReal_re] at this
    nlinarith [sq_nonneg ‖T (g t)‖]
  have hP_exp : ∀ v : E, (⟪v, P v⟫_ℂ).re = ∑ t : Fin n, μ t * ‖⟪g t, v⟫_ℂ‖ ^ 2 := fun v ↦ by
    have hrep := g.sum_repr' v
    have hPv : P v = ∑ t : Fin n, (⟪g t, v⟫_ℂ * (μ t : ℂ)) • g t := by
      conv_lhs => rw [← hrep]
      rw [map_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [map_smul, hP_eig t, smul_smul]
    have h1 : ⟪v, P v⟫_ℂ = ⟪∑ t : Fin n, ⟪g t, v⟫_ℂ • g t, P v⟫_ℂ := by rw [hrep]
    rw [h1, hPv, sum_inner]
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [inner_sum, Finset.sum_eq_single t]
    · rw [inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp g.orthonormal t t]
      simp only [↓reduceIte, mul_one]
      have hre : (starRingEnd ℂ ⟪g t, v⟫_ℂ * (⟪g t, v⟫_ℂ * (μ t : ℂ))).re =
          μ t * ‖⟪g t, v⟫_ℂ‖ ^ 2 := by
        rw [← mul_assoc, mul_comm (starRingEnd ℂ _), Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]
      exact hre
    · intro b _ hba
      rw [inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp g.orthonormal t b]
      simp [hba.symm]
    · intro ht; exact absurd (Finset.mem_univ t) ht
  have hlhs_eq : ∑ s : Fin n, ‖T (S.adjoint (e s))‖ ^ 2 =
      ∑ t : Fin n, μ t * ‖S (g t)‖ ^ 2 := by
    have h1 : ∀ s : Fin n, ‖T (S.adjoint (e s))‖ ^ 2 =
        (⟪S.adjoint (e s), P (S.adjoint (e s))⟫_ℂ).re := fun s ↦ by
      change ‖T (S.adjoint (e s))‖ ^ 2 =
        (⟪S.adjoint (e s), T.adjoint (T (S.adjoint (e s)))⟫_ℂ).re
      rw [ContinuousLinearMap.adjoint_inner_right, ← RCLike.re_eq_complex_re,
        inner_self_eq_norm_sq]
    simp_rw [h1, hP_exp]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← Finset.mul_sum]
    congr 1
    have h_adj : ∀ s : Fin n, ‖⟪g t, S.adjoint (e s)⟫_ℂ‖ ^ 2 = ‖⟪e s, S (g t)⟫_ℂ‖ ^ 2 :=
      fun s ↦ by
        rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, Complex.norm_conj]
    simp_rw [h_adj]
    exact e.sum_sq_norm_inner_right (S (g t))
  have hrhs_eq : ∑ s : Fin n, ‖T (e s)‖ ^ 2 = ∑ t : Fin n, μ t := by
    have h1 : ∀ s : Fin n, ‖T (e s)‖ ^ 2 = (⟪e s, P (e s)⟫_ℂ).re := fun s ↦ by
      change ‖T (e s)‖ ^ 2 = (⟪e s, T.adjoint (T (e s))⟫_ℂ).re
      rw [ContinuousLinearMap.adjoint_inner_right, ← RCLike.re_eq_complex_re,
        inner_self_eq_norm_sq]
    have h2 : ∑ s : Fin n, (⟪e s, P (e s)⟫_ℂ).re = (LinearMap.trace ℂ E P.toLinearMap).re := by
      have htr := congrArg Complex.re (LinearMap.trace_eq_sum_inner P.toLinearMap e)
      rw [Complex.re_sum] at htr; exact htr.symm
    have h3 : (LinearMap.trace ℂ E P.toLinearMap).re = ∑ t : Fin n, (⟪g t, P (g t)⟫_ℂ).re := by
      have htr := congrArg Complex.re (LinearMap.trace_eq_sum_inner P.toLinearMap g)
      rw [Complex.re_sum] at htr; exact htr
    have h4 : ∀ t : Fin n, (⟪g t, P (g t)⟫_ℂ).re = μ t := fun t ↦ by
      rw [hP_eig t, inner_smul_right, orthonormal_iff_ite.mp g.orthonormal t t]; simp
    simp_rw [h1, h2, h3, h4]
  rw [hlhs_eq, hrhs_eq]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  have hSgt : ‖S (g t)‖ ^ 2 ≤ 1 := by
    have hle : ‖S (g t)‖ ≤ 1 := (S.le_opNorm _).trans (by
      calc ‖S‖ * ‖g t‖ ≤ 1 * 1 := mul_le_mul hS (g.norm_eq_one t).le (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1)
    nlinarith [norm_nonneg (S (g t))]
  calc μ t * ‖S (g t)‖ ^ 2 ≤ μ t * 1 := mul_le_mul_of_nonneg_left hSgt (hμ_nn t)
    _ = μ t := mul_one _

private lemma clm_adjoint_comp_nonneg {E K : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (A : E →L[ℂ] K) : 0 ≤ A.adjoint ∘L A := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff']
  refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (fun x y ↦ by
    change ⟪A.adjoint (A x), y⟫_ℂ = ⟪x, A.adjoint (A y)⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]),
    fun x ↦ ?_⟩
  change 0 ≤ ⟪A.adjoint (A x), x⟫_ℂ
  rw [ContinuousLinearMap.adjoint_inner_left]
  exact Complex.nonneg_iff.mpr ⟨by simpa using inner_self_nonneg (𝕜 := ℂ) (x := A x),
    by simpa using (inner_self_im (𝕜 := ℂ) (A x)).symm⟩

private lemma clm_conj_nonneg {E K : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (A : E →L[ℂ] K) {T : K →L[ℂ] K} (hT : 0 ≤ T) : 0 ≤ A.adjoint ∘L (T ∘L A) := by
  have hT_pos := ContinuousLinearMap.nonneg_iff_isPositive.mp hT
  have hT_sym : T.toLinearMap.IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      ((ContinuousLinearMap.isPositive_iff' T).mp hT_pos).1
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff']
  refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (fun x y ↦ by
    change ⟪A.adjoint (T (A x)), y⟫_ℂ = ⟪x, A.adjoint (T (A y))⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
    exact hT_sym _ _), fun x ↦ ?_⟩
  change 0 ≤ ⟪A.adjoint (T (A x)), x⟫_ℂ
  rw [ContinuousLinearMap.adjoint_inner_left]
  exact hT_pos.inner_nonneg_left _

private lemma gnsStarAlgHom_unitary_inner {B : Type*} [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] (τ : B →ₚ[ℂ] ℂ) {u : B} (hu : star u * u = 1) (z₁ z₂ : τ.GNS) :
    ⟪τ.gnsStarAlgHom u z₁, τ.gnsStarAlgHom u z₂⟫_ℂ = ⟪z₁, z₂⟫_ℂ := by
  have hadj : (τ.gnsStarAlgHom u).adjoint = τ.gnsStarAlgHom (star u) := by
    rw [← ContinuousLinearMap.star_eq_adjoint (τ.gnsStarAlgHom u), ← map_star]
  rw [← ContinuousLinearMap.adjoint_inner_right (τ.gnsStarAlgHom u) z₁, hadj]
  change ⟪z₁, (τ.gnsStarAlgHom (star u) * τ.gnsStarAlgHom u) z₂⟫_ℂ = ⟪z₁, z₂⟫_ℂ
  rw [← map_mul, hu, map_one]
  rfl

private lemma band_slicing_hL_tr {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {k' m : ℕ} {η_Y ε_L : ℝ} (hηY_nn : 0 ≤ η_Y)
    (hεL_bound : 2 * Real.sqrt η_Y + η_Y ≤ ε_L)
    (A_op : EuclideanSpace ℂ (Fin k') →L[ℂ] K)
    (Δ_op : Fin m → EuclideanSpace ℂ (Fin k') →L[ℂ] K)
    (L : Fin m → EuclideanSpace ℂ (Fin k') →L[ℂ] EuclideanSpace ℂ (Fin k'))
    (U_gns : Fin m → K →L[ℂ] K)
    (hU_unit : ∀ j (z₁ z₂ : K), ⟪U_gns j z₁, U_gns j z₂⟫_ℂ = ⟪z₁, z₂⟫_ℂ)
    (hAL_eq : ∀ j (v : EuclideanSpace ℂ (Fin k')),
      A_op (L j v) = U_gns j (A_op v) - Δ_op j v)
    (hG_tr : (LinearMap.trace ℂ (EuclideanSpace ℂ (Fin k'))
      (A_op.adjoint ∘L A_op).toLinearMap).re = 1)
    (hY₀_inner : ∀ v : EuclideanSpace ℂ (Fin k'),
      (⟪v, (∑ j : Fin m, (Δ_op j).adjoint ∘L (Δ_op j)) v⟫_ℂ).re =
        ∑ j : Fin m, ‖Δ_op j v‖ ^ 2)
    (hY₀_tr : (LinearMap.trace ℂ (EuclideanSpace ℂ (Fin k'))
      (∑ j : Fin m, (Δ_op j).adjoint ∘L (Δ_op j)).toLinearMap).re ≤ η_Y) :
    ∀ j : Fin m, ∀ S : EuclideanSpace ℂ (Fin k') →L[ℂ] EuclideanSpace ℂ (Fin k'), ‖S‖ ≤ 1 →
      (LinearMap.trace ℂ (EuclideanSpace ℂ (Fin k'))
        (S * (star (L j) * (A_op.adjoint ∘L A_op) * L j -
          (A_op.adjoint ∘L A_op))).toLinearMap).re ≤ ε_L := by
  intro j S hS
  let E := EuclideanSpace ℂ (Fin k')
  let e₀ : OrthonormalBasis (Fin k') ℂ E := EuclideanSpace.basisFun (Fin k') ℂ
  let G : E →L[ℂ] E := A_op.adjoint ∘L A_op
  let Y₀ : E →L[ℂ] E := ∑ j : Fin m, (Δ_op j).adjoint ∘L (Δ_op j)
  have htr := congrArg Complex.re
    (LinearMap.trace_eq_sum_inner (S * (star (L j) * G * L j - G)).toLinearMap e₀)
  rw [htr, Complex.re_sum]
  change ∑ s : Fin k', (⟪e₀ s, (S * (star (L j) * G * L j - G)) (e₀ s)⟫_ℂ).re ≤ ε_L
  have hterm : ∀ s : Fin k',
      (⟪e₀ s, (S * (star (L j) * G * L j - G)) (e₀ s)⟫_ℂ).re =
        -(⟪U_gns j (A_op (S.adjoint (e₀ s))), Δ_op j (e₀ s)⟫_ℂ).re -
        (⟪Δ_op j (S.adjoint (e₀ s)), U_gns j (A_op (e₀ s))⟫_ℂ).re +
        (⟪Δ_op j (S.adjoint (e₀ s)), Δ_op j (e₀ s)⟫_ℂ).re := fun s ↦ by
    rw [mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left S,
      sub_apply, inner_sub_right]
    have h1 : ⟪S.adjoint (e₀ s), (star (L j) * G * L j) (e₀ s)⟫_ℂ =
        ⟪A_op (L j (S.adjoint (e₀ s))), A_op (L j (e₀ s))⟫_ℂ := by
      rw [mul_apply_eq_comp, mul_apply_eq_comp,
        ContinuousLinearMap.star_eq_adjoint (L j), ContinuousLinearMap.adjoint_inner_right]
      change ⟪L j (S.adjoint (e₀ s)), A_op.adjoint (A_op (L j (e₀ s)))⟫_ℂ = _
      rw [ContinuousLinearMap.adjoint_inner_right]
    have h2 : ⟪S.adjoint (e₀ s), G (e₀ s)⟫_ℂ =
        ⟪U_gns j (A_op (S.adjoint (e₀ s))), U_gns j (A_op (e₀ s))⟫_ℂ := by
      change ⟪S.adjoint (e₀ s), A_op.adjoint (A_op (e₀ s))⟫_ℂ = _
      rw [ContinuousLinearMap.adjoint_inner_right, hU_unit j]
    rw [h1, h2, hAL_eq j (S.adjoint (e₀ s)), hAL_eq j (e₀ s), inner_sub_left, inner_sub_right,
      inner_sub_right]
    simp only [Complex.sub_re]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  have hA_one : ∑ s : Fin k', ‖A_op (e₀ s)‖ ^ 2 = 1 := by
    have h1 : ∀ s : Fin k', ‖A_op (e₀ s)‖ ^ 2 = (⟪e₀ s, G (e₀ s)⟫_ℂ).re := fun s ↦ by
      change ‖A_op (e₀ s)‖ ^ 2 = (⟪e₀ s, A_op.adjoint (A_op (e₀ s))⟫_ℂ).re
      rw [ContinuousLinearMap.adjoint_inner_right, ← RCLike.re_eq_complex_re,
        inner_self_eq_norm_sq]
    simp_rw [h1]
    have htrG := congrArg Complex.re (LinearMap.trace_eq_sum_inner G.toLinearMap e₀)
    rw [htrG, Complex.re_sum] at hG_tr
    exact hG_tr
  have hnorm_U : ∀ v : E, ‖U_gns j (A_op v)‖ ^ 2 = ‖A_op v‖ ^ 2 := fun v ↦ by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ)]
    congr 1; exact hU_unit j _ _
  have hA_sq_le : ∑ s : Fin k', ‖U_gns j (A_op (S.adjoint (e₀ s)))‖ ^ 2 ≤ 1 := by
    calc ∑ s : Fin k', ‖U_gns j (A_op (S.adjoint (e₀ s)))‖ ^ 2
        = ∑ s : Fin k', ‖A_op (S.adjoint (e₀ s))‖ ^ 2 := Finset.sum_congr rfl fun s _ ↦ hnorm_U _
      _ ≤ ∑ s : Fin k', ‖A_op (e₀ s)‖ ^ 2 := sum_norm_comp_adjoint_le e₀ A_op hS
      _ = 1 := hA_one
  have hΔ_sq_sum : ∑ s : Fin k', ‖Δ_op j (e₀ s)‖ ^ 2 ≤ η_Y := by
    have hle_j : ∑ s : Fin k', ‖Δ_op j (e₀ s)‖ ^ 2 ≤
        ∑ s : Fin k', ∑ j' : Fin m, ‖Δ_op j' (e₀ s)‖ ^ 2 :=
      Finset.sum_le_sum fun s _ ↦
        Finset.single_le_sum (fun j' _ ↦ sq_nonneg ‖Δ_op j' (e₀ s)‖) (Finset.mem_univ j)
    have htrY : ∑ s : Fin k', ∑ j' : Fin m, ‖Δ_op j' (e₀ s)‖ ^ 2 ≤ η_Y := by
      have htr_eq := congrArg Complex.re (LinearMap.trace_eq_sum_inner Y₀.toLinearMap e₀)
      rw [htr_eq, Complex.re_sum] at hY₀_tr
      change ∑ s : Fin k', (⟪e₀ s, Y₀ (e₀ s)⟫_ℂ).re ≤ η_Y at hY₀_tr
      simpa only [Y₀, hY₀_inner] using hY₀_tr
    exact hle_j.trans htrY
  have hΔS_sq_sum : ∑ s : Fin k', ‖Δ_op j (S.adjoint (e₀ s))‖ ^ 2 ≤ η_Y :=
    (sum_norm_comp_adjoint_le e₀ (Δ_op j) hS).trans hΔ_sq_sum
  have hcs_sum : ∀ {x y : Fin k' → K} {A B : ℝ},
      0 ≤ A → 0 ≤ B → (∑ s, ‖x s‖ ^ 2 ≤ A) → (∑ s, ‖y s‖ ^ 2 ≤ B) →
      |∑ s : Fin k', (⟪x s, y s⟫_ℂ).re| ≤ Real.sqrt A * Real.sqrt B :=
    fun {x y A B} hA hB hx hy ↦ by
      have h1 : |∑ s : Fin k', (⟪x s, y s⟫_ℂ).re| ≤ ∑ s : Fin k', ‖x s‖ * ‖y s‖ :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦
          (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _))
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k'))
        (fun s ↦ ‖x s‖) (fun s ↦ ‖y s‖)
      have hsq : (∑ s : Fin k', ‖x s‖ * ‖y s‖) ^ 2 ≤ A * B :=
        hcs.trans (mul_le_mul hx hy (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hA)
      have hsqrt := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)),
        Real.sqrt_mul hA] at hsqrt
      exact h1.trans hsqrt
  have hU_sq_one : ∑ s : Fin k', ‖U_gns j (A_op (e₀ s))‖ ^ 2 ≤ 1 := by
    calc ∑ s : Fin k', ‖U_gns j (A_op (e₀ s))‖ ^ 2
        = ∑ s : Fin k', ‖A_op (e₀ s)‖ ^ 2 := Finset.sum_congr rfl fun s _ ↦ hnorm_U _
      _ ≤ 1 := hA_one.le
  have hb1 := hcs_sum zero_le_one hηY_nn hA_sq_le hΔ_sq_sum
  have hb2 := hcs_sum hηY_nn zero_le_one hΔS_sq_sum hU_sq_one
  have hb3 := hcs_sum hηY_nn hηY_nn hΔS_sq_sum hΔ_sq_sum
  rw [Real.sqrt_one, one_mul] at hb1
  rw [Real.sqrt_one, mul_one] at hb2
  rw [← Real.sqrt_mul hηY_nn, Real.sqrt_mul_self hηY_nn] at hb3
  have ha1 := abs_le.mp hb1
  have ha2 := abs_le.mp hb2
  have ha3 := abs_le.mp hb3
  linarith

private lemma exists_band_slicing_of_tracial_finish {B : Type*} [CStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B]
    {τ : B →ₚ[ℂ] ℂ} {k' m k : ℕ} (hk_pos : 0 < k) (hk_le : k ≤ k')
    {a : Fin k' → B} {u : Fin m → B} {h : B}
    {T_c M_H' η_band_Y η_band_L ε_spec η_tail s : ℝ} (_hTc_pos : 0 < T_c)
    (hε_spec : 0 < ε_spec)
    (hs_ge : η_tail / ((k' : ℝ) * (1 + ε_spec)) ≤ s) (hs_le1 : s ≤ 1)
    (hs_pos : 0 < s)
    (A_op : EuclideanSpace ℂ (Fin k') →L[ℂ] τ.GNS)
    (H_gns : τ.GNS →L[ℂ] τ.GNS)
    (Δ_op : Fin m → EuclideanSpace ℂ (Fin k') →L[ℂ] τ.GNS)
    (L : Fin m → EuclideanSpace ℂ (Fin k') →L[ℂ] EuclideanSpace ℂ (Fin k'))
    (U_gns : Fin m → τ.GNS →L[ℂ] τ.GNS)
    (hA_elem : ∀ v : EuclideanSpace ℂ (Fin k'), A_op v =
      (((Real.sqrt T_c)⁻¹ : ℝ) : ℂ) • τ.toGNS (∑ r : Fin k', v r • a r))
    (hH_apply : ∀ x : B, H_gns (τ.toGNS x) = τ.toGNS (h * x))
    (hL_norm : ∀ j, ‖L j‖ ≤ 1)
    (hU_apply : ∀ j (x : B), U_gns j (τ.toGNS x) = τ.toGNS (u j * x))
    (hAL_eq : ∀ j (v : EuclideanSpace ℂ (Fin k')),
      A_op (L j v) = U_gns j (A_op v) - Δ_op j v)
    (hH₀_nn : 0 ≤ A_op.adjoint ∘L (H_gns ∘L A_op))
    (hY₀_inner : ∀ v : EuclideanSpace ℂ (Fin k'),
      (⟪v, (∑ j : Fin m, (Δ_op j).adjoint ∘L (Δ_op j)) v⟫_ℂ).re =
        ∑ j : Fin m, ‖Δ_op j v‖ ^ 2)
    (w : Fin k → EuclideanSpace ℂ (Fin k')) (d : Fin k → ℝ)
    (hw_on : ∀ α β : Fin k, ⟪w α, w β⟫_ℂ = if α = β then 1 else 0)
    (hw_eig : ∀ α : Fin k, (A_op.adjoint ∘L A_op) (w α) = d α • w α ∧
      s ≤ d α ∧ d α < (1 + ε_spec) * s)
    (hw_H : ∑ α : Fin k, (⟪w α, (A_op.adjoint ∘L (H_gns ∘L A_op)) (w α)⟫_ℂ).re ≤
      M_H' * s * (k : ℝ))
    (hw_Y : ∑ α : Fin k, (⟪w α, (∑ j : Fin m, (Δ_op j).adjoint ∘L (Δ_op j)) (w α)⟫_ℂ).re ≤
      η_band_Y * s * (k : ℝ))
    (hw_L : ∑ j : Fin m, ∑ α : Fin k,
      (⟪L j (w α) - ∑ β : Fin k, ⟪w β, L j (w α)⟫_ℂ • w β,
        (A_op.adjoint ∘L A_op) (L j (w α) - ∑ β : Fin k, ⟪w β, L j (w α)⟫_ℂ • w β)⟫_ℂ).re ≤
      η_band_L * s * (k : ℝ)) :
    let t₀ : ℝ := η_tail / ((k' : ℝ) * (1 + ε_spec))
    ∃ (k₁ : ℕ) (w_coeff : Fin k₁ → Fin k' → ℂ) (d₁ : Fin k₁ → ℝ)
      (a_new : Fin k₁ → B) (mu : Fin m → Fin k₁ → Fin k₁ → ℂ),
      0 < k₁ ∧ k₁ ≤ k' ∧
      (∀ α, t₀ ≤ d₁ α ∧ d₁ α ≤ 1 + ε_spec) ∧
      (∀ α r, ‖w_coeff α r‖ ≤ 1) ∧
      (∀ α, a_new α = ((Real.sqrt (d₁ α * T_c))⁻¹ : ℂ) • ∑ r : Fin k', w_coeff α r • a r) ∧
      (∀ α β : Fin k₁, τ (star (a_new α) * a_new β) = if α = β then 1 else 0) ∧
      (∀ j β α, ‖mu j β α‖ ≤ Real.sqrt (1 + ε_spec)) ∧
      (∑ α : Fin k₁, (τ (star (a_new α) * h * a_new α)).re ≤ M_H' * (k₁ : ℝ)) ∧
      (∑ j : Fin m, ∑ α : Fin k₁,
        (τ (star (u j * a_new α - ∑ β : Fin k₁, mu j β α • a_new β) *
          (u j * a_new α - ∑ β : Fin k₁, mu j β α • a_new β))).re ≤
        2 * (η_band_Y + η_band_L) * (k₁ : ℝ)) := by
  let E := EuclideanSpace ℂ (Fin k')
  let G : E →L[ℂ] E := A_op.adjoint ∘L A_op
  let H₀ : E →L[ℂ] E := A_op.adjoint ∘L (H_gns ∘L A_op)
  let w_coeff : Fin k → Fin k' → ℂ := fun α r ↦ w α r
  have hw_norm1 : ∀ γ : Fin k, ‖w γ‖ = 1 := fun γ ↦ by
    have hsq : ‖w γ‖ ^ 2 = 1 := by
      have h1 := congrArg Complex.re (hw_on γ γ)
      simp only [↓reduceIte, ← RCLike.re_eq_complex_re,
        inner_self_eq_norm_sq] at h1
      exact h1
    nlinarith [norm_nonneg (w γ)]
  have hw_coeff_le1 : ∀ α r, ‖w_coeff α r‖ ≤ 1 := fun α r ↦ by
    have hle : ‖w α r‖ ^ 2 ≤ 1 := by
      have := Finset.single_le_sum (fun r' _ ↦ sq_nonneg ‖w α r'‖) (Finset.mem_univ r)
      have hsq : ∑ r' : Fin k', ‖w α r'‖ ^ 2 = 1 := by
        have h := EuclideanSpace.norm_sq_eq (w α)
        simp only [hw_norm1 α, one_pow] at h
        exact h.symm
      linarith
    nlinarith [norm_nonneg (w_coeff α r)]
  have hd_bounds : ∀ α : Fin k,
      η_tail / ((k' : ℝ) * (1 + ε_spec)) ≤ d α ∧ d α ≤ 1 + ε_spec := fun α ↦ by
    refine ⟨hs_ge.trans (hw_eig α).2.1, ?_⟩
    have hlt := (hw_eig α).2.2
    have hmul : (1 + ε_spec) * s ≤ (1 + ε_spec) * 1 :=
      mul_le_mul_of_nonneg_left hs_le1 (by positivity)
    linarith
  have hd_pos : ∀ α : Fin k, 0 < d α := fun α ↦ lt_of_lt_of_le hs_pos (hw_eig α).2.1
  let a_new : Fin k → B := fun α ↦
    ((Real.sqrt (d α * T_c))⁻¹ : ℂ) • ∑ r : Fin k', w_coeff α r • a r
  let mu : Fin m → Fin k → Fin k → ℂ := fun j β α ↦
    (Real.sqrt (d β / d α) : ℂ) * ⟪w β, L j (w α)⟫_ℂ
  have ha_new_gns : ∀ α : Fin k,
      τ.toGNS (a_new α) = ((Real.sqrt (d α))⁻¹ : ℂ) • A_op (w α) := fun α ↦ by
    dsimp only [a_new, w_coeff]
    rw [map_smul, hA_elem (w α), smul_smul, Real.sqrt_mul (hd_pos α).le, Complex.ofReal_mul,
      mul_inv, Complex.ofReal_inv]
  have ha_on : ∀ α β : Fin k, τ (star (a_new α) * a_new β) = if α = β then 1 else 0 :=
    fun α β ↦ by
      rw [← inner_toGNS_nu, ha_new_gns α, ha_new_gns β, inner_smul_left, inner_smul_right]
      have hA_in : ⟪A_op (w α), A_op (w β)⟫_ℂ = ⟪w α, G (w β)⟫_ℂ := by
        change _ = ⟪w α, A_op.adjoint (A_op (w β))⟫_ℂ
        rw [ContinuousLinearMap.adjoint_inner_right]
      rw [hA_in, (hw_eig β).1, ← algebraMap_smul ℂ (d β) (w β), Complex.coe_algebraMap,
        inner_smul_right, hw_on α β]
      by_cases hαβ : α = β
      · subst hαβ
        simp only [↓reduceIte, mul_one, map_inv₀, Complex.conj_ofReal]
        rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
        have hne : Real.sqrt (d α) ≠ 0 := Real.sqrt_ne_zero'.mpr (hd_pos α)
        have hr : (Real.sqrt (d α))⁻¹ * ((Real.sqrt (d α))⁻¹ * d α) = 1 := by
          rw [← mul_assoc, ← sq, inv_pow, Real.sq_sqrt (hd_pos α).le,
            inv_mul_cancel₀ (hd_pos α).ne']
        rw [hr, Complex.ofReal_one]
      · simp [hαβ]
  have hmu_le : ∀ j β α, ‖mu j β α‖ ≤ Real.sqrt (1 + ε_spec) := fun j β α ↦ by
    dsimp only [mu]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hin_le : ‖⟪w β, L j (w α)⟫_ℂ‖ ≤ 1 := by
      calc ‖⟪w β, L j (w α)⟫_ℂ‖ ≤ ‖w β‖ * ‖L j (w α)‖ := norm_inner_le_norm _ _
        _ ≤ 1 * (‖L j‖ * ‖w α‖) := by rw [hw_norm1 β]; gcongr; exact (L j).le_opNorm _
        _ ≤ 1 * (1 * 1) := by rw [hw_norm1 α]; gcongr; exact hL_norm j
        _ = 1 := by ring
    have hratio : d β / d α ≤ 1 + ε_spec := by
      have h1 : d β ≤ (1 + ε_spec) * s := (hw_eig β).2.2.le
      have h2 : s ≤ d α := (hw_eig α).2.1
      calc d β / d α ≤ ((1 + ε_spec) * s) / s :=
            div_le_div₀ (by positivity) h1 hs_pos h2
        _ = 1 + ε_spec := by field_simp [hs_pos.ne']
    calc Real.sqrt (d β / d α) * ‖⟪w β, L j (w α)⟫_ℂ‖
        ≤ Real.sqrt (1 + ε_spec) * 1 :=
          mul_le_mul (Real.sqrt_le_sqrt hratio) hin_le (norm_nonneg _) (Real.sqrt_nonneg _)
      _ = Real.sqrt (1 + ε_spec) := mul_one _
  have ha_H : ∑ α : Fin k, (τ (star (a_new α) * h * a_new α)).re ≤ M_H' * (k : ℝ) := by
    have hterm : ∀ α : Fin k,
        (τ (star (a_new α) * h * a_new α)).re = (d α)⁻¹ * (⟪w α, H₀ (w α)⟫_ℂ).re := fun α ↦ by
      have h1 : τ (star (a_new α) * h * a_new α) =
          ⟪τ.toGNS (a_new α), H_gns (τ.toGNS (a_new α))⟫_ℂ := by
        rw [mul_assoc, hH_apply, inner_toGNS_nu]
      rw [h1, ha_new_gns α, map_smul, inner_smul_left, inner_smul_right]
      have hH_in : ⟪A_op (w α), H_gns (A_op (w α))⟫_ℂ = ⟪w α, H₀ (w α)⟫_ℂ := by
        change _ = ⟪w α, A_op.adjoint (H_gns (A_op (w α)))⟫_ℂ
        rw [ContinuousLinearMap.adjoint_inner_right]
      rw [hH_in, map_inv₀, Complex.conj_ofReal, ← Complex.ofReal_inv, ← mul_assoc,
        ← Complex.ofReal_mul, ← sq, inv_pow, Real.sq_sqrt (hd_pos α).le, Complex.re_ofReal_mul]
    simp_rw [hterm]
    have hterm_le : ∀ α : Fin k, (d α)⁻¹ * (⟪w α, H₀ (w α)⟫_ℂ).re ≤
        s⁻¹ * (⟪w α, H₀ (w α)⟫_ℂ).re := fun α ↦ by
      have hnn : 0 ≤ (⟪w α, H₀ (w α)⟫_ℂ).re :=
        (Complex.nonneg_iff.mp
          ((ContinuousLinearMap.nonneg_iff_isPositive.mp hH₀_nn).inner_nonneg_right _)).1
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hs_pos (hw_eig α).2.1) hnn
    calc ∑ α : Fin k, (d α)⁻¹ * (⟪w α, H₀ (w α)⟫_ℂ).re
        ≤ ∑ α : Fin k, s⁻¹ * (⟪w α, H₀ (w α)⟫_ℂ).re := Finset.sum_le_sum fun α _ ↦ hterm_le α
      _ = s⁻¹ * ∑ α : Fin k, (⟪w α, H₀ (w α)⟫_ℂ).re := (Finset.mul_sum _ _ _).symm
      _ ≤ s⁻¹ * (M_H' * s * (k : ℝ)) := mul_le_mul_of_nonneg_left hw_H (inv_nonneg.mpr hs_pos.le)
      _ = M_H' * (k : ℝ) := by field_simp [hs_pos.ne']
  have hy_new_sum : ∑ j : Fin m, ∑ α : Fin k,
      (τ (star (u j * a_new α - ∑ β : Fin k, mu j β α • a_new β) *
        (u j * a_new α - ∑ β : Fin k, mu j β α • a_new β))).re ≤
      2 * (η_band_Y + η_band_L) * (k : ℝ) := by
    have hvec : ∀ j α, τ.toGNS (u j * a_new α - ∑ β : Fin k, mu j β α • a_new β) =
        ((Real.sqrt (d α))⁻¹ : ℂ) •
          (Δ_op j (w α) + A_op (L j (w α) - ∑ β : Fin k, ⟪w β, L j (w α)⟫_ℂ • w β)) :=
      fun j α ↦ by
        rw [map_sub, map_sum, ← hU_apply j (a_new α)]
        rw [ha_new_gns α, map_smul]
        have hproj : ∑ β : Fin k, τ.toGNS (mu j β α • a_new β) =
            ((Real.sqrt (d α))⁻¹ : ℂ) •
              A_op (∑ β : Fin k, ⟪w β, L j (w α)⟫_ℂ • w β) := by
          rw [map_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun β _ ↦ ?_
          rw [map_smul, ha_new_gns β, map_smul, smul_smul, smul_smul]
          congr 1
          dsimp only [mu]
          rw [Real.sqrt_div (hd_pos β).le, Complex.ofReal_div]
          have h1 : (Real.sqrt (d β) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (hd_pos β))
          field_simp [h1]
        rw [hproj, map_sub, smul_add, smul_sub, sub_eq_add_neg]
        have hAL := hAL_eq j (w α)
        have hU : U_gns j (A_op (w α)) = A_op (L j (w α)) + Δ_op j (w α) := by
          rw [hAL]; abel
        rw [hU, smul_add]
        abel
    have hterm : ∀ j α, (τ (star (u j * a_new α - ∑ β : Fin k, mu j β α • a_new β) *
        (u j * a_new α - ∑ β : Fin k, mu j β α • a_new β))).re ≤
        2 * s⁻¹ * ‖Δ_op j (w α)‖ ^ 2 +
        2 * s⁻¹ * (⟪L j (w α) - ∑ β : Fin k, ⟪w β, L j (w α)⟫_ℂ • w β,
          G (L j (w α) - ∑ β : Fin k, ⟪w β, L j (w α)⟫_ℂ • w β)⟫_ℂ).re := fun j α ↦ by
      rw [← norm_toGNS_sq_eq_re_nu, hvec j α, norm_smul, mul_pow, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (hd_pos α).le]
      set v1 : τ.GNS := Δ_op j (w α)
      set v2 : τ.GNS := A_op (L j (w α) - ∑ β : Fin k, ⟪w β, L j (w α)⟫_ℂ • w β)
      have htri : ‖v1 + v2‖ ^ 2 ≤ 2 * ‖v1‖ ^ 2 + 2 * ‖v2‖ ^ 2 := by
        have := norm_add_le v1 v2
        nlinarith [norm_nonneg (v1 + v2), norm_nonneg v1, norm_nonneg v2,
          sq_nonneg (‖v1‖ - ‖v2‖)]
      have hv2_eq : ‖v2‖ ^ 2 = (⟪L j (w α) - ∑ β : Fin k, ⟪w β, L j (w α)⟫_ℂ • w β,
          G (L j (w α) - ∑ β : Fin k, ⟪w β, L j (w α)⟫_ℂ • w β)⟫_ℂ).re := by
        dsimp only [v2]
        change ‖A_op _‖ ^ 2 = (⟪_, A_op.adjoint (A_op _)⟫_ℂ).re
        rw [ContinuousLinearMap.adjoint_inner_right, ← RCLike.re_eq_complex_re,
          inner_self_eq_norm_sq]
      have hinv_le : (d α)⁻¹ ≤ s⁻¹ := inv_anti₀ hs_pos (hw_eig α).2.1
      calc (d α)⁻¹ * ‖v1 + v2‖ ^ 2 ≤ s⁻¹ * (2 * ‖v1‖ ^ 2 + 2 * ‖v2‖ ^ 2) :=
            mul_le_mul hinv_le htri (sq_nonneg _) (inv_nonneg.mpr hs_pos.le)
        _ = 2 * s⁻¹ * ‖v1‖ ^ 2 + 2 * s⁻¹ * ‖v2‖ ^ 2 := by ring
        _ = _ := by rw [hv2_eq]
    have hsum_Δ : ∑ j : Fin m, ∑ α : Fin k, ‖Δ_op j (w α)‖ ^ 2 ≤ η_band_Y * s * (k : ℝ) := by
      rw [Finset.sum_comm]
      simp_rw [← hY₀_inner]
      exact hw_Y
    calc ∑ j : Fin m, ∑ α : Fin k,
          (τ (star (u j * a_new α - ∑ β : Fin k, mu j β α • a_new β) *
            (u j * a_new α - ∑ β : Fin k, mu j β α • a_new β))).re
        ≤ ∑ j : Fin m, ∑ α : Fin k, (2 * s⁻¹ * ‖Δ_op j (w α)‖ ^ 2 +
            2 * s⁻¹ * (⟪L j (w α) - ∑ β : Fin k, ⟪w β, L j (w α)⟫_ℂ • w β,
              G (L j (w α) - ∑ β : Fin k, ⟪w β, L j (w α)⟫_ℂ • w β)⟫_ℂ).re) :=
          Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun α _ ↦ hterm j α
      _ = 2 * s⁻¹ * (∑ j : Fin m, ∑ α : Fin k, ‖Δ_op j (w α)‖ ^ 2) +
            2 * s⁻¹ * (∑ j : Fin m, ∑ α : Fin k,
              (⟪L j (w α) - ∑ β : Fin k, ⟪w β, L j (w α)⟫_ℂ • w β,
                G (L j (w α) - ∑ β : Fin k, ⟪w β, L j (w α)⟫_ℂ • w β)⟫_ℂ).re) := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ 2 * s⁻¹ * (η_band_Y * s * (k : ℝ)) + 2 * s⁻¹ * (η_band_L * s * (k : ℝ)) := by
          gcongr
      _ = 2 * (η_band_Y + η_band_L) * (k : ℝ) := by field_simp [hs_pos.ne']
  exact ⟨k, w_coeff, d, a_new, mu, hk_pos, hk_le, hd_bounds, hw_coeff_le1, fun _ ↦ rfl, ha_on,
    hmu_le, ha_H, hy_new_sum⟩

private lemma exists_band_slicing_of_tracial_core {B : Type*} [CStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B]
    {τ : B →ₚ[ℂ] ℂ} {k' m M_bands : ℕ} (hk'_pos : 0 < k') (hM_pos : 0 < M_bands)
    {a : Fin k' → B} {u : Fin m → B}
    {h : B} {lam : Fin m → Fin k' → Fin k' → ℂ}
    {T_c M_H η_Y ε_L M_H' η_band_Y η_band_L ε_spec η_tail : ℝ}
    (hTc_def : T_c = ∑ r : Fin k', (τ (star (a r) * a r)).re) (hTc_pos : 0 < T_c)
    (hMH_nn : 0 ≤ M_H) (hηY_nn : 0 ≤ η_Y) (hεL_nn : 0 ≤ ε_L)
    (hMH'_pos : 0 < M_H') (hηbY_pos : 0 < η_band_Y) (hηbL_pos : 0 < η_band_L)
    (hε_spec : 0 < ε_spec) (hη_tail : 0 < η_tail) (hη_tail_lt : η_tail < 1)
    (hH_sum : ∑ s : Fin k', (τ (star (a s) * h * a s)).re ≤ M_H * T_c)
    (y : Fin m → Fin k' → B)
    (hy_def : ∀ j s, y j s = u j * a s - ∑ r : Fin k', lam j r s • a r)
    (hY_sum : ∑ j : Fin m, ∑ s : Fin k', (τ (star (y j s) * y j s)).re ≤ η_Y * T_c)
    (hεL_bound : 2 * Real.sqrt η_Y + η_Y ≤ ε_L)
    (hbudget : ((1 + ε_spec) / (1 - η_tail)) *
      (M_H / M_H' + η_Y / η_band_Y +
        ((m : ℝ) / η_band_L) *
          ((1 + ε_spec) / (M_bands : ℝ) +
            2 * (1 - ((1 + ε_spec) ^ ((M_bands : ℝ)⁻¹))⁻¹)⁻¹ *
              Real.sqrt (2 * ε_L + 2 * Real.sqrt ε_L))) < 1)
    (A_op : EuclideanSpace ℂ (Fin k') →L[ℂ] τ.GNS)
    (H_gns : τ.GNS →L[ℂ] τ.GNS)
    (Δ_op : Fin m → EuclideanSpace ℂ (Fin k') →L[ℂ] τ.GNS)
    (L : Fin m → EuclideanSpace ℂ (Fin k') →L[ℂ] EuclideanSpace ℂ (Fin k'))
    (hA_basis : ∀ r : Fin k', A_op (EuclideanSpace.basisFun (Fin k') ℂ r) =
      ((Real.sqrt T_c)⁻¹ : ℝ) • τ.toGNS (a r))
    (hA_elem : ∀ v : EuclideanSpace ℂ (Fin k'), A_op v =
      (((Real.sqrt T_c)⁻¹ : ℝ) : ℂ) • τ.toGNS (∑ r : Fin k', v r • a r))
    (hH_pos_op : 0 ≤ H_gns)
    (hH_apply : ∀ x : B, H_gns (τ.toGNS x) = τ.toGNS (h * x))
    (hΔ_basis : ∀ j (s : Fin k'), Δ_op j (EuclideanSpace.basisFun (Fin k') ℂ s) =
      ((Real.sqrt T_c)⁻¹ : ℝ) • τ.toGNS (y j s))
    (hL_basis : ∀ j (s : Fin k'), L j (EuclideanSpace.basisFun (Fin k') ℂ s) =
      ∑ r : Fin k', lam j r s • EuclideanSpace.basisFun (Fin k') ℂ r)
    (hL_norm : ∀ j, ‖L j‖ ≤ 1)
    (U_gns : Fin m → τ.GNS →L[ℂ] τ.GNS)
    (hU_apply : ∀ j (x : B), U_gns j (τ.toGNS x) = τ.toGNS (u j * x))
    (hU_unit : ∀ j (z₁ z₂ : τ.GNS), ⟪U_gns j z₁, U_gns j z₂⟫_ℂ = ⟪z₁, z₂⟫_ℂ) :
    let t₀ : ℝ := η_tail / ((k' : ℝ) * (1 + ε_spec))
    ∃ (k : ℕ) (w_coeff : Fin k → Fin k' → ℂ) (d : Fin k → ℝ)
      (a_new : Fin k → B) (mu : Fin m → Fin k → Fin k → ℂ),
      0 < k ∧ k ≤ k' ∧
      (∀ α, t₀ ≤ d α ∧ d α ≤ 1 + ε_spec) ∧
      (∀ α r, ‖w_coeff α r‖ ≤ 1) ∧
      (∀ α, a_new α = ((Real.sqrt (d α * T_c))⁻¹ : ℂ) • ∑ r : Fin k', w_coeff α r • a r) ∧
      (∀ α β : Fin k, τ (star (a_new α) * a_new β) = if α = β then 1 else 0) ∧
      (∀ j β α, ‖mu j β α‖ ≤ Real.sqrt (1 + ε_spec)) ∧
      (∑ α : Fin k, (τ (star (a_new α) * h * a_new α)).re ≤ M_H' * (k : ℝ)) ∧
      (∑ j : Fin m, ∑ α : Fin k,
        (τ (star (u j * a_new α - ∑ β : Fin k, mu j β α • a_new β) *
          (u j * a_new α - ∑ β : Fin k, mu j β α • a_new β))).re ≤
        2 * (η_band_Y + η_band_L) * (k : ℝ)) := by
  intro t₀
  let E := EuclideanSpace ℂ (Fin k')
  let e₀ : OrthonormalBasis (Fin k') ℂ E := EuclideanSpace.basisFun (Fin k') ℂ
  have hdim_eq : Module.finrank ℂ E = k' := finrank_euclideanSpace_fin
  have hdim_pos : 0 < Module.finrank ℂ E := hdim_eq.symm ▸ hk'_pos
  let invSqrtTc : ℂ := ((Real.sqrt T_c)⁻¹ : ℝ)
  have hinvSqrtTc_sq : (Real.sqrt T_c)⁻¹ ^ 2 = T_c⁻¹ := by
    rw [inv_pow, Real.sq_sqrt hTc_pos.le]
  let G : E →L[ℂ] E := A_op.adjoint ∘L A_op
  let H₀ : E →L[ℂ] E := A_op.adjoint ∘L (H_gns ∘L A_op)
  let Y₀ : E →L[ℂ] E := ∑ j : Fin m, (Δ_op j).adjoint ∘L (Δ_op j)
  have hG_nn : 0 ≤ G := clm_adjoint_comp_nonneg A_op
  have hG_tr : (LinearMap.trace ℂ E G.toLinearMap).re = 1 := by
    have htr := congrArg Complex.re (LinearMap.trace_eq_sum_inner G.toLinearMap e₀)
    rw [htr, Complex.re_sum]
    have hterm : ∀ r : Fin k', (⟪e₀ r, G.toLinearMap (e₀ r)⟫_ℂ).re =
        T_c⁻¹ * (τ (star (a r) * a r)).re := fun r ↦ by
      change (⟪e₀ r, A_op.adjoint (A_op (e₀ r))⟫_ℂ).re = _
      rw [ContinuousLinearMap.adjoint_inner_right, hA_basis r]
      change (⟪invSqrtTc • τ.toGNS (a r), invSqrtTc • τ.toGNS (a r)⟫_ℂ).re = _
      rw [inner_smul_left, inner_smul_right, inner_toGNS_nu]
      dsimp only [invSqrtTc]
      rw [Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, ← sq, hinvSqrtTc_sq,
        Complex.re_ofReal_mul]
    rw [Finset.sum_congr rfl fun r _ ↦ hterm r, ← Finset.mul_sum, ← hTc_def,
      inv_mul_cancel₀ hTc_pos.ne']
  have hH₀_nn : 0 ≤ H₀ := clm_conj_nonneg A_op hH_pos_op
  have hH₀_tr : (LinearMap.trace ℂ E H₀.toLinearMap).re ≤ M_H := by
    have htr := congrArg Complex.re (LinearMap.trace_eq_sum_inner H₀.toLinearMap e₀)
    rw [htr, Complex.re_sum]
    have hterm : ∀ s : Fin k',
        (⟪e₀ s, H₀.toLinearMap (e₀ s)⟫_ℂ).re = T_c⁻¹ * (τ (star (a s) * h * a s)).re := fun s ↦ by
      change (⟪e₀ s, A_op.adjoint (H_gns (A_op (e₀ s)))⟫_ℂ).re = _
      rw [ContinuousLinearMap.adjoint_inner_right, hA_basis s]
      change (⟪invSqrtTc • τ.toGNS (a s), H_gns (invSqrtTc • τ.toGNS (a s))⟫_ℂ).re = _
      rw [map_smul, hH_apply, inner_smul_left, inner_smul_right, inner_toGNS_nu, ← mul_assoc]
      dsimp only [invSqrtTc]
      rw [Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, ← sq, hinvSqrtTc_sq,
        Complex.re_ofReal_mul]
    rw [Finset.sum_congr rfl fun s _ ↦ hterm s, ← Finset.mul_sum]
    calc T_c⁻¹ * ∑ s : Fin k', (τ (star (a s) * h * a s)).re
        ≤ T_c⁻¹ * (M_H * T_c) := mul_le_mul_of_nonneg_left hH_sum (inv_nonneg.mpr hTc_pos.le)
      _ = M_H := by field_simp [hTc_pos.ne']
  have hY₀_nn : 0 ≤ Y₀ := Finset.sum_nonneg fun j _ ↦ clm_adjoint_comp_nonneg (Δ_op j)
  have hY₀_inner : ∀ v : E, (⟪v, Y₀ v⟫_ℂ).re =
      ∑ j : Fin m, ‖Δ_op j v‖ ^ 2 := fun v ↦ by
    have hY_v : Y₀ v = ∑ j : Fin m, (Δ_op j).adjoint (Δ_op j v) := by
      dsimp only [Y₀]
      simp only [sum_apply, ContinuousLinearMap.comp_apply]
    rw [hY_v, inner_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right, ← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]
  have hY₀_tr : (LinearMap.trace ℂ E Y₀.toLinearMap).re ≤ η_Y := by
    have htr := congrArg Complex.re (LinearMap.trace_eq_sum_inner Y₀.toLinearMap e₀)
    rw [htr, Complex.re_sum]
    have hcoe : ∀ v : E, (⟪v, Y₀.toLinearMap v⟫_ℂ).re = (⟪v, Y₀ v⟫_ℂ).re := fun _ ↦ rfl
    simp_rw [hcoe, hY₀_inner]
    rw [Finset.sum_comm]
    have hterm : ∀ j s, ‖Δ_op j (e₀ s)‖ ^ 2 = T_c⁻¹ * (τ (star (y j s) * y j s)).re :=
      fun j s ↦ by
        rw [hΔ_basis j s]
        change ‖invSqrtTc • τ.toGNS (y j s)‖ ^ 2 = _
        rw [norm_smul, mul_pow, norm_toGNS_sq_eq_re_nu]
        dsimp only [invSqrtTc]
        rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
          hinvSqrtTc_sq]
    simp_rw [hterm, ← Finset.mul_sum]
    calc T_c⁻¹ * ∑ j : Fin m, ∑ s : Fin k', (τ (star (y j s) * y j s)).re
        ≤ T_c⁻¹ * (η_Y * T_c) := mul_le_mul_of_nonneg_left hY_sum (inv_nonneg.mpr hTc_pos.le)
      _ = η_Y := by field_simp [hTc_pos.ne']
  have hAL_eq : ∀ j (v : E), A_op (L j v) = U_gns j (A_op v) - Δ_op j v := fun j v ↦ by
    have hs : ∀ s : Fin k', A_op (L j (e₀ s)) = U_gns j (A_op (e₀ s)) - Δ_op j (e₀ s) :=
      fun s ↦ by
        rw [hL_basis j s, map_sum]
        have hLHS : ∑ r : Fin k', A_op (lam j r s • e₀ r) =
            invSqrtTc • ∑ r : Fin k', lam j r s • τ.toGNS (a r) := by
          have hsub : ∀ r : Fin k', A_op (lam j r s • e₀ r) =
              invSqrtTc • (lam j r s • τ.toGNS (a r)) := fun r ↦ by
            rw [map_smul, hA_basis r]
            change lam j r s • (invSqrtTc • τ.toGNS (a r)) = _
            rw [smul_comm]
          rw [Finset.sum_congr rfl fun r _ ↦ hsub r, ← Finset.smul_sum]
        rw [hLHS, hA_basis s, hΔ_basis j s]
        change invSqrtTc • ∑ r : Fin k', lam j r s • τ.toGNS (a r) =
          U_gns j (invSqrtTc • τ.toGNS (a s)) - invSqrtTc • τ.toGNS (y j s)
        rw [map_smul, hU_apply j, ← smul_sub]
        congr 1
        simp_rw [← map_smul]
        rw [← map_sum, ← map_sub, hy_def j s]
        abel_nf
    conv_lhs => rw [← e₀.sum_repr' v]
    conv_rhs => rw [← e₀.sum_repr' v]
    simp only [map_sum, map_smul, Finset.sum_sub_distrib, hs, smul_sub]
  have hL_tr := band_slicing_hL_tr hηY_nn hεL_bound A_op Δ_op L U_gns hU_unit hAL_eq hG_tr
    hY₀_inner hY₀_tr
  obtain ⟨s, k, w, d, hs_ge, hs_le1, hk_pos, hk_le, hw_on, hw_eig, hw_H, hw_Y, hw_L⟩ :=
    exists_spectral_band_slicing hdim_pos hG_nn hG_tr hH₀_nn hY₀_nn hM_pos L hL_norm
      hMH_nn hηY_nn hεL_nn hMH'_pos hηbY_pos hηbL_pos hε_spec hη_tail hη_tail_lt
      hH₀_tr hY₀_tr hL_tr hbudget
  rw [hdim_eq] at hk_le hs_ge
  have hs_pos : 0 < s := lt_of_lt_of_le (by positivity) hs_ge
  exact exists_band_slicing_of_tracial_finish hk_pos hk_le hTc_pos hε_spec hs_ge hs_le1 hs_pos
    A_op H_gns Δ_op L U_gns hA_elem hH_apply hL_norm hU_apply hAL_eq hH₀_nn hY₀_inner
    w d hw_on hw_eig hw_H hw_Y hw_L

/-- **Tracial spectral band-slicing bridge**: given a tracial state `τ`, a nonempty finite family
`a : Fin k' → M` with `T_c := ∑ r, (τ (a r^* a r)).re > 0`, unitaries `u : Fin m → M`, `h ≥ 0`,
and contractive matrix coefficients `lam` whose defect `y j s = u j * a s - ∑ r, lam j r s • a r`
and `h`-energy satisfy normalized bounds relative to `T_c` and `band-slicing` budget parameters,
constructs a nonempty band family `a_new : Fin k → M` (`k ≤ k'`) orthonormal in `L^2(τ)` with
explicit bounded coefficients in terms of `a`, bounded `h`-energy, and bounded defect `y_new`. -/
theorem exists_band_slicing_of_tracial {τ : M →ₚ[ℂ] ℂ} (_hτ_tr : τ.IsTracialState)
    {k' m M_bands : ℕ} (hk'_pos : 0 < k') (hM_pos : 0 < M_bands)
    {a : Fin k' → M} {u : Fin m → M}
    (hu : ∀ j, star (u j) * u j = 1 ∧ u j * star (u j) = 1)
    {h : M} (hh : 0 ≤ h)
    {lam : Fin m → Fin k' → Fin k' → ℂ}
    (hL_contr : ∀ (j : Fin m) (v : Fin k' → ℂ),
      ∑ r : Fin k', ‖∑ s : Fin k', lam j r s * v s‖ ^ 2 ≤ ∑ r : Fin k', ‖v r‖ ^ 2)
    {T_c M_H η_Y ε_L M_H' η_band_Y η_band_L ε_spec η_tail : ℝ}
    (hTc_def : T_c = ∑ r : Fin k', (τ (star (a r) * a r)).re) (hTc_pos : 0 < T_c)
    (hMH_nn : 0 ≤ M_H) (hηY_nn : 0 ≤ η_Y) (hεL_nn : 0 ≤ ε_L)
    (hMH'_pos : 0 < M_H') (hηbY_pos : 0 < η_band_Y) (hηbL_pos : 0 < η_band_L)
    (hε_spec : 0 < ε_spec) (hη_tail : 0 < η_tail) (hη_tail_lt : η_tail < 1)
    (hH_sum : ∑ s : Fin k', (τ (star (a s) * h * a s)).re ≤ M_H * T_c)
    (hY_sum : ∑ j : Fin m, ∑ s : Fin k',
      (τ (star (u j * a s - ∑ r : Fin k', lam j r s • a r) *
        (u j * a s - ∑ r : Fin k', lam j r s • a r))).re ≤ η_Y * T_c)
    (hεL_bound : 2 * Real.sqrt η_Y + η_Y ≤ ε_L)
    (hbudget : ((1 + ε_spec) / (1 - η_tail)) *
      (M_H / M_H' + η_Y / η_band_Y +
        ((m : ℝ) / η_band_L) *
          ((1 + ε_spec) / (M_bands : ℝ) +
            2 * (1 - ((1 + ε_spec) ^ ((M_bands : ℝ)⁻¹))⁻¹)⁻¹ *
              Real.sqrt (2 * ε_L + 2 * Real.sqrt ε_L))) < 1) :
    let t₀ : ℝ := η_tail / ((k' : ℝ) * (1 + ε_spec))
    ∃ (k : ℕ) (w_coeff : Fin k → Fin k' → ℂ) (d : Fin k → ℝ)
      (a_new : Fin k → M) (mu : Fin m → Fin k → Fin k → ℂ),
      0 < k ∧ k ≤ k' ∧
      (∀ α, t₀ ≤ d α ∧ d α ≤ 1 + ε_spec) ∧
      (∀ α r, ‖w_coeff α r‖ ≤ 1) ∧
      (∀ α, a_new α = ((Real.sqrt (d α * T_c))⁻¹ : ℂ) • ∑ r : Fin k', w_coeff α r • a r) ∧
      (∀ α β : Fin k, τ (star (a_new α) * a_new β) = if α = β then 1 else 0) ∧
      (∀ j β α, ‖mu j β α‖ ≤ Real.sqrt (1 + ε_spec)) ∧
      (∑ α : Fin k, (τ (star (a_new α) * h * a_new α)).re ≤ M_H' * (k : ℝ)) ∧
      (∑ j : Fin m, ∑ α : Fin k,
        (τ (star (u j * a_new α - ∑ β : Fin k, mu j β α • a_new β) *
          (u j * a_new α - ∑ β : Fin k, mu j β α • a_new β))).re ≤
        2 * (η_band_Y + η_band_L) * (k : ℝ)) := by
  let E := EuclideanSpace ℂ (Fin k')
  let e₀ : OrthonormalBasis (Fin k') ℂ E := EuclideanSpace.basisFun (Fin k') ℂ
  let y : Fin m → Fin k' → M := fun j s ↦ u j * a s - ∑ r : Fin k', lam j r s • a r
  let invSqrtTc : ℂ := ((Real.sqrt T_c)⁻¹ : ℝ)
  let A_op : E →L[ℂ] τ.GNS :=
    ({ toFun := fun v ↦ invSqrtTc • ∑ r : Fin k', v r • τ.toGNS (a r)
       map_add' := fun v w ↦ by
         change invSqrtTc • ∑ r : Fin k', (v r + w r) • τ.toGNS (a r) =
           invSqrtTc • ∑ r : Fin k', v r • τ.toGNS (a r) +
           invSqrtTc • ∑ r : Fin k', w r • τ.toGNS (a r)
         simp only [add_smul, Finset.sum_add_distrib, smul_add]
       map_smul' := fun c v ↦ by
         change invSqrtTc • ∑ r : Fin k', (c * v r) • τ.toGNS (a r) =
           c • (invSqrtTc • ∑ r : Fin k', v r • τ.toGNS (a r))
         simp only [mul_smul, ← Finset.smul_sum]; rw [smul_comm] } :
      E →ₗ[ℂ] τ.GNS).toContinuousLinearMap
  let H_gns : τ.GNS →L[ℂ] τ.GNS := τ.gnsStarAlgHom h
  let Δ_op : Fin m → E →L[ℂ] τ.GNS := fun j ↦
    ({ toFun := fun v ↦ invSqrtTc • ∑ s : Fin k', v s • τ.toGNS (y j s)
       map_add' := fun v w ↦ by
         change invSqrtTc • ∑ s : Fin k', (v s + w s) • τ.toGNS (y j s) =
           invSqrtTc • ∑ s : Fin k', v s • τ.toGNS (y j s) +
           invSqrtTc • ∑ s : Fin k', w s • τ.toGNS (y j s)
         simp only [add_smul, Finset.sum_add_distrib, smul_add]
       map_smul' := fun c v ↦ by
         change invSqrtTc • ∑ s : Fin k', (c * v s) • τ.toGNS (y j s) =
           c • (invSqrtTc • ∑ s : Fin k', v s • τ.toGNS (y j s))
         simp only [mul_smul, ← Finset.smul_sum]; rw [smul_comm] } :
      E →ₗ[ℂ] τ.GNS).toContinuousLinearMap
  let L : Fin m → E →L[ℂ] E := fun j ↦
    ({ toFun := fun v ↦ WithLp.toLp 2 (fun r ↦ ∑ s : Fin k', lam j r s * v s)
       map_add' := fun v w ↦ by
         ext r
         change ∑ s : Fin k', lam j r s * (v s + w s) =
           (∑ s : Fin k', lam j r s * v s) + ∑ s : Fin k', lam j r s * w s
         simp only [mul_add, Finset.sum_add_distrib]
       map_smul' := fun c v ↦ by
         ext r
         change ∑ s : Fin k', lam j r s * (c * v s) =
           c * ∑ s : Fin k', lam j r s * v s
         rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ by ring } :
      E →ₗ[ℂ] E).toContinuousLinearMap
  have he₀_apply : ∀ (r s : Fin k'), e₀ r s = if s = r then 1 else 0 := fun r s ↦ by
    rw [EuclideanSpace.basisFun_apply, PiLp.single_apply]
  have hA_basis : ∀ r : Fin k', A_op (e₀ r) =
      ((Real.sqrt T_c)⁻¹ : ℝ) • τ.toGNS (a r) := fun r ↦ by
    change invSqrtTc • ∑ s : Fin k', e₀ r s • τ.toGNS (a s) =
      ((Real.sqrt T_c)⁻¹ : ℝ) • τ.toGNS (a r)
    rw [Finset.sum_eq_single r]
    · simp only [he₀_apply r r, ↓reduceIte, one_smul]; rfl
    · intro s _ hsr; simp [he₀_apply r s, hsr]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  have hA_elem : ∀ v : E, A_op v =
      invSqrtTc • τ.toGNS (∑ r : Fin k', v r • a r) := fun v ↦ by
    change invSqrtTc • ∑ r : Fin k', v r • τ.toGNS (a r) = _
    rw [map_sum]; congr 1; exact Finset.sum_congr rfl fun r _ ↦ (map_smul _ _ _).symm
  have hH_pos_op : (0 : τ.GNS →L[ℂ] τ.GNS) ≤ H_gns := map_nonneg τ.gnsStarAlgHom hh
  have hH_apply : ∀ x : M, H_gns (τ.toGNS x) = τ.toGNS (h * x) :=
    fun x ↦ gnsStarAlgHom_apply_toGNS τ h x
  have hΔ_basis : ∀ j (s : Fin k'), Δ_op j (e₀ s) =
      ((Real.sqrt T_c)⁻¹ : ℝ) • τ.toGNS (y j s) := fun j s ↦ by
    change invSqrtTc • ∑ r : Fin k', e₀ s r • τ.toGNS (y j r) =
      ((Real.sqrt T_c)⁻¹ : ℝ) • τ.toGNS (y j s)
    rw [Finset.sum_eq_single s]
    · simp only [he₀_apply s s, ↓reduceIte, one_smul]; rfl
    · intro r _ hrs; simp [he₀_apply s r, hrs]
    · intro hs; exact absurd (Finset.mem_univ s) hs
  have hL_basis : ∀ j (s : Fin k'), L j (e₀ s) = ∑ r : Fin k', lam j r s • e₀ r := fun j s ↦ by
    ext r
    change (L j (e₀ s)) r = (∑ r' : Fin k', lam j r' s • e₀ r') r
    have hlhs : (L j (e₀ s)) r = ∑ s' : Fin k', lam j r s' * e₀ s s' := rfl
    rw [hlhs]
    have hsum : (∑ s' : Fin k', lam j r s' * e₀ s s') = lam j r s := by
      rw [Finset.sum_eq_single s]
      · simp [he₀_apply s s]
      · intro s' _ hs'; simp [he₀_apply s s', hs']
      · intro hs; exact absurd (Finset.mem_univ s) hs
    rw [hsum]
    let evalR : E →+ ℂ :=
      { toFun := fun v ↦ v r
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl }
    have hsum_e : (∑ r' : Fin k', lam j r' s • e₀ r') r =
        ∑ r' : Fin k', lam j r' s * e₀ r' r := by
      change evalR (∑ r' : Fin k', lam j r' s • e₀ r') = _
      rw [map_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ rfl
    rw [hsum_e]
    symm
    rw [Finset.sum_eq_single r]
    · simp [he₀_apply r r]
    · intro r' _ hr'; simp [he₀_apply r' r, hr'.symm]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  have hL_norm : ∀ j, ‖L j‖ ≤ 1 := fun j ↦
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
      have hn1 : ‖L j v‖ ^ 2 = ∑ r : Fin k', ‖∑ s : Fin k', lam j r s * v s‖ ^ 2 :=
        EuclideanSpace.norm_sq_eq (L j v)
      have hn2 : ‖v‖ ^ 2 = ∑ r : Fin k', ‖v r‖ ^ 2 := EuclideanSpace.norm_sq_eq v
      rw [hn1, hn2]; exact hL_contr j v
  let U_gns : Fin m → τ.GNS →L[ℂ] τ.GNS := fun j ↦ τ.gnsStarAlgHom (u j)
  have hU_apply : ∀ j (x : M), U_gns j (τ.toGNS x) = τ.toGNS (u j * x) :=
    fun j x ↦ gnsStarAlgHom_apply_toGNS τ (u j) x
  have hU_unit : ∀ j (z₁ z₂ : τ.GNS), ⟪U_gns j z₁, U_gns j z₂⟫_ℂ = ⟪z₁, z₂⟫_ℂ :=
    fun j z₁ z₂ ↦ gnsStarAlgHom_unitary_inner τ (hu j).1 z₁ z₂
  exact exists_band_slicing_of_tracial_core hk'_pos hM_pos hTc_def hTc_pos hMH_nn hηY_nn
    hεL_nn hMH'_pos hηbY_pos hηbL_pos hε_spec hη_tail hη_tail_lt hH_sum y (fun _ _ ↦ rfl)
    hY_sum hεL_bound hbudget A_op H_gns Δ_op L hA_basis hA_elem hH_pos_op hH_apply hΔ_basis
    hL_basis hL_norm U_gns hU_apply hU_unit

end BandSlicingBridge

end

end PaperLib.VonNeumannAlgebra
