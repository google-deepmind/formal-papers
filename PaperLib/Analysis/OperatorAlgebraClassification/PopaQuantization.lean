module

public import PaperLib.Analysis.OperatorAlgebraClassification.FolnerProjection
public import PaperLib.Analysis.OperatorAlgebraClassification.PopaPaving

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import TauCeti.Analysis.InnerProductSpace.Modulus
import TauCeti.Analysis.InnerProductSpace.Polar.Bounded

/-!
# Polar Isometry Completion and Popa Single-Projection Quantization

This module proves:
1. `VonNeumannAlgebra.exists_polar_isometry_on_proj`: polar-factor completion on a projection $Q$
   in a Type $\mathrm{II}_1$ factor giving a partial isometry $V$ with $V^* V = Q$ and
   $\|V - X\|_2 \le \|X^* X - Q\|_2$, together with the unitary contractive specialization
   `VonNeumannAlgebra.exists_unitary_polar_completion`
   ($\|V - X\|_2^2 \le \mathrm{Re}\,\tau(1 - X^* X)$).
2. `VonNeumannAlgebra.exists_quantized_matrix_subalgebra`: Popa's single-projection quantization
   lemma combining hypertraces, Følner orthonormal families, multi-element equal-trace paving,
   and polar orthonormalization of $X = \sum_r a_r v_r^*$.
-/

public section

open scoped InnerProductSpace ComplexOrder ENNReal NNReal

namespace VonNeumannAlgebra

section AbstractQuantization

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

theorem norm_toGNS_proj_sq_nu (τ : A →ₚ[ℂ] ℂ) {p : A} (hp : IsStarProjection p) :
    ‖τ.toGNS p‖ ^ 2 = (τ p).re := by
  rw [norm_toGNS_sq_eq_re_nu, hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq]

omit [PartialOrder A] [StarOrderedRing A] in
theorem norm_le_one_of_pi_nu {u : A} (hu : u * star u * u = u) : ‖u‖ ≤ 1 := by
  have hidem : (u * star u) * (u * star u) = u * star u := by
    calc (u * star u) * (u * star u) = (u * star u * u) * star u := by simp only [mul_assoc]
      _ = u * star u := by rw [hu]
  have hcs : ‖u * star u‖ * ‖u * star u‖ = ‖u * star u‖ := by
    have hsa : star (u * star u) = u * star u := by rw [star_mul, star_star]
    calc ‖u * star u‖ * ‖u * star u‖ = ‖star (u * star u) * (u * star u)‖ :=
          (CStarRing.norm_star_mul_self).symm
      _ = ‖(u * star u) * (u * star u)‖ := by rw [hsa]
      _ = ‖u * star u‖ := by rw [hidem]
  have hle1 : ‖u * star u‖ ≤ 1 := by nlinarith [norm_nonneg (u * star u)]
  have hsq : ‖u‖ * ‖u‖ ≤ 1 := by rwa [← CStarRing.norm_self_mul_star]
  nlinarith [norm_nonneg u]

theorem norm_toGNS_mul_left_abs (τ : A →ₚ[ℂ] ℂ) {one : A}
    (h_le1 : ∀ x : A, star x * x ≤ ((‖x‖ ^ 2 : ℝ) : ℂ) • one)
    (hmul1 : ∀ x : A, one * x = x) (a b : A) :
    ‖τ.toGNS (a * b)‖ ≤ ‖a‖ * ‖τ.toGNS b‖ := by
  have h2 : 0 ≤ ((‖a‖ ^ 2 : ℝ) : ℂ) • (star b * b) - star (a * b) * (a * b) := by
    have h := star_left_conjugate_nonneg (sub_nonneg.mpr (h_le1 a)) b
    simpa only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, star_mul, mul_assoc, hmul1] using h
  have hnn := map_nonneg τ h2
  rw [map_sub, map_smul, smul_eq_mul] at hnn
  have hre := (Complex.nonneg_iff.mp hnn).1
  rw [Complex.sub_re, Complex.re_ofReal_mul] at hre
  have hsq : ‖τ.toGNS (a * b)‖ ^ 2 ≤ (‖a‖ * ‖τ.toGNS b‖) ^ 2 := by
    rw [norm_toGNS_sq_eq_re_nu, mul_pow, norm_toGNS_sq_eq_re_nu]; linarith
  have hnn_rhs : 0 ≤ ‖a‖ * ‖τ.toGNS b‖ := by positivity
  nlinarith [norm_nonneg (τ.toGNS (a * b))]

theorem norm_toGNS_mul_right_abs {τ : A →ₚ[ℂ] ℂ}
    (hτ_comm : ∀ x y : A, τ (x * y) = τ (y * x))
    (hml : ∀ x y : A, ‖τ.toGNS (x * y)‖ ≤ ‖x‖ * ‖τ.toGNS y‖) (a b : A) :
    ‖τ.toGNS (a * b)‖ ≤ ‖τ.toGNS a‖ * ‖b‖ := by
  have hstar : ∀ x : A, ‖τ.toGNS (star x)‖ = ‖τ.toGNS x‖ := fun x ↦ by
    have hsq : ‖τ.toGNS (star x)‖ ^ 2 = ‖τ.toGNS x‖ ^ 2 := by
      rw [norm_toGNS_sq_eq_re_nu, norm_toGNS_sq_eq_re_nu, star_star, hτ_comm]
    nlinarith [norm_nonneg (τ.toGNS (star x)), norm_nonneg (τ.toGNS x)]
  rw [← hstar (a * b), star_mul, mul_comm]
  calc ‖τ.toGNS (star b * star a)‖ ≤ ‖star b‖ * ‖τ.toGNS (star a)‖ := hml _ _
    _ = ‖b‖ * ‖τ.toGNS a‖ := by rw [norm_star, hstar a]

/-- Abstract $L^2$ polar-completion estimate on a projection `Q`:
`‖V - X‖₂ ≤ ‖X* X - Q‖₂`. -/
theorem polar_isometry_on_proj_norm_le {τ : A →ₚ[ℂ] ℂ} {Q X V B : A}
    (hQ : IsStarProjection Q) (hB_nn : 0 ≤ B) (hB_sq : B * B = star X * X)
    (hBQ : B * Q = B) (hQB : Q * B = B)
    (hV_src : star V * V = Q) (hVQ : V * Q = V) (hVB : V * B = X) :
    ‖τ.toGNS (V - X)‖ ≤ ‖τ.toGNS (star X * X - Q)‖ := by
  have hB_sa : IsSelfAdjoint B := hB_nn.isSelfAdjoint
  have hsq1 : ‖τ.toGNS (V - X)‖ ^ 2 = (τ ((Q - B) * (Q - B))).re := by
    rw [show V - X = V * (Q - B) by rw [mul_sub, hVQ, hVB], norm_toGNS_sq_eq_re_nu, star_mul,
      star_sub, hQ.isSelfAdjoint.star_eq, hB_sa.star_eq]
    have h1 : (Q - B) * star V * (V * (Q - B)) = (Q - B) * (Q - B) := by
      calc (Q - B) * star V * (V * (Q - B))
          = (Q - B) * (star V * V) * (Q - B) := by simp only [mul_assoc]
        _ = ((Q - B) * Q) * (Q - B) := by rw [hV_src]
        _ = (Q - B) * (Q - B) := by rw [sub_mul, hQ.isIdempotentElem.eq, hBQ]
    rw [h1]
  have hsq2 : ‖τ.toGNS (star X * X - Q)‖ ^ 2 = (τ ((Q - B * B) * (Q - B * B))).re := by
    rw [show star X * X - Q = -(Q - B * B) by rw [hB_sq]; abel, norm_toGNS_sq_eq_re_nu,
      star_neg, neg_mul_neg, star_sub, hQ.isSelfAdjoint.star_eq, star_mul, hB_sa.star_eq]
  have hdiff_nn : 0 ≤ (Q - B * B) * (Q - B * B) - (Q - B) * (Q - B) := by
    have hfac1 : (Q - B) * (Q + B) = Q - B * B := by
      rw [sub_mul, mul_add, mul_add, hQ.isIdempotentElem.eq, hQB, hBQ]; abel
    have hfac2 : (Q + B) * (Q - B) = Q - B * B := by
      rw [add_mul, mul_sub, mul_sub, hQ.isIdempotentElem.eq, hQB, hBQ]; abel
    have hmid : (Q + B) * (Q + B) - Q = (2 : ℝ) • B + star B * B := by
      rw [add_mul, mul_add, mul_add, hQ.isIdempotentElem.eq, hQB, hBQ, hB_sa.star_eq, two_smul]
      abel
    have hident : (Q - B * B) * (Q - B * B) - (Q - B) * (Q - B) =
        star (Q - B) * ((2 : ℝ) • B + star B * B) * (Q - B) := by
      have hQB_Q : (Q - B) * Q * (Q - B) = (Q - B) * (Q - B) := by
        rw [sub_mul, hQ.isIdempotentElem.eq, hBQ]
      symm
      rw [← hmid, star_sub, hQ.isSelfAdjoint.star_eq, hB_sa.star_eq]
      calc (Q - B) * ((Q + B) * (Q + B) - Q) * (Q - B)
          = ((Q - B) * ((Q + B) * (Q + B)) - (Q - B) * Q) * (Q - B) := by
            rw [mul_sub (Q - B) ((Q + B) * (Q + B)) Q]
        _ = (Q - B) * ((Q + B) * (Q + B)) * (Q - B) - (Q - B) * Q * (Q - B) := by rw [sub_mul]
        _ = ((Q - B) * (Q + B)) * ((Q + B) * (Q - B)) - (Q - B) * (Q - B) := by
            rw [hQB_Q]; simp only [mul_assoc]
        _ = (Q - B * B) * (Q - B * B) - (Q - B) * (Q - B) := by rw [hfac1, hfac2]
    rw [hident]
    exact star_left_conjugate_nonneg
      (add_nonneg (smul_nonneg (by positivity) hB_nn) (star_mul_self_nonneg B)) (Q - B)
  have hτ_le : (τ ((Q - B) * (Q - B))).re ≤ (τ ((Q - B * B) * (Q - B * B))).re := by
    have hnn := map_nonneg τ hdiff_nn
    rw [map_sub] at hnn
    have hre := (Complex.nonneg_iff.mp hnn).1
    rw [Complex.sub_re] at hre; linarith
  nlinarith [norm_nonneg (τ.toGNS (V - X)), norm_nonneg (τ.toGNS (star X * X - Q))]

/-- Abstract Step 6 of single-projection quantization: `‖V - X‖₂ ≤ θ * √(τ p)`. -/
theorem quantized_polar_norm_le {τ : A →ₚ[ℂ] ℂ}
    (hτ_comm : ∀ x y : A, τ (x * y) = τ (y * x))
    {k : ℕ} (hk_pos : 0 < k) {q Q : A} (hqp : IsStarProjection q) (hq_pos : 0 < (τ q).re)
    {v a : Fin k → A} (hv_star : ∀ r, star (v r) * v r = q)
    (hv_mul : ∀ r, v r * star (v r) = v r * star (v r))
    (hv_right : ∀ r, v r * q = v r) (hv_orth : ∀ r s, r ≠ s → star (v r) * v s = 0)
    (hQ_sum : ∑ r : Fin k, v r * star (v r) = Q)
    {V X : A} (hX_def : X = ∑ r : Fin k, a r * star (v r))
    (hVX_le : ‖τ.toGNS (V - X)‖ ≤ ‖τ.toGNS (star X * X - Q)‖)
    {θ ρ ε_p p_re : ℝ} (hθ_pos : 0 < θ)
    (hp_re : p_re = (k : ℝ) * (τ q).re)
    (ha_inner : ∀ r s, ‖τ (star (a r) * a s) - (if r = s then (1 : ℂ) else 0)‖ ≤ 3 * ρ)
    (hpave_aa : ∑ r : Fin k, ∑ s : Fin k,
      ‖τ.toGNS (q * (star (a r) * a s) * q - τ (star (a r) * a s) • q)‖ ^ 2 ≤ ε_p * (τ q).re)
    (hρ_theta : 2 * (k : ℝ) ^ 2 * (3 * ρ) ^ 2 ≤ θ ^ 2 * (k : ℝ) / 2)
    (hε_theta : 2 * ε_p ≤ θ ^ 2 * (k : ℝ) / 2) :
    ‖τ.toGNS (V - X)‖ ≤ θ * Real.sqrt p_re := by
  have _ := hv_mul
  have hk_posR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hp_pos : 0 < p_re := hp_re ▸ mul_pos hk_posR hq_pos
  have hXXQ : star X * X - Q =
      ∑ r : Fin k, ∑ s : Fin k,
        v r * (q * (star (a r) * a s) * q - (if r = s then (1 : ℂ) else 0) • q) * star (v s) := by
    have hX_star : star X = ∑ r : Fin k, v r * star (a r) := by
      rw [hX_def, star_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [star_mul, star_star]
    have hQ_eq : Q = ∑ r : Fin k, ∑ s : Fin k,
        v r * ((if r = s then (1 : ℂ) else 0) • q) * star (v s) := by
      rw [← hQ_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_eq_single r]
      · simp only [↓reduceIte, one_smul, hv_right r]
      · intro s _ hsr; simp only [Ne.symm hsr, ↓reduceIte, zero_smul, mul_zero, zero_mul]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    have hXX : star X * X = ∑ r : Fin k, ∑ s : Fin k,
        v r * (q * (star (a r) * a s) * q) * star (v s) := by
      rw [hX_star, hX_def, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hq_sv : q * star (v s) = star (v s) := by
        have h1 := congrArg star (hv_right s)
        rwa [star_mul, hqp.isSelfAdjoint.star_eq] at h1
      calc v r * star (a r) * (a s * star (v s))
          = (v r * q) * (star (a r) * a s) * (q * star (v s)) := by
            rw [hv_right r, hq_sv]; simp only [mul_assoc]
        _ = v r * (q * (star (a r) * a s) * q) * star (v s) := by simp only [mul_assoc]
    rw [hXX, hQ_eq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [mul_sub, sub_mul]
  have hnorm_XXQ : ‖τ.toGNS (star X * X - Q)‖ ^ 2 =
      ∑ r : Fin k, ∑ s : Fin k,
        ‖τ.toGNS (q * (star (a r) * a s) * q - (if r = s then (1 : ℂ) else 0) • q)‖ ^ 2 := by
    have hprod : (∑ r : Fin k, ∑ s : Fin k,
        v r * (q * (star (a r) * a s) * q - (if r = s then (1 : ℂ) else 0) • q) * star (v s)) =
        ∑ p : Fin k × Fin k,
          v p.1 * (q * (star (a p.1) * a p.2) * q - (if p.1 = p.2 then (1 : ℂ) else 0) • q) *
            star (v p.2) :=
      (Fintype.sum_prod_type (fun p : Fin k × Fin k ↦
        v p.1 * (q * (star (a p.1) * a p.2) * q - (if p.1 = p.2 then (1 : ℂ) else 0) • q) *
          star (v p.2))).symm
    rw [hXXQ, hprod, map_sum, norm_sum_sq_of_orth Finset.univ]
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
      set W₀ : A := q * (star (a r) * a s) * q - (if r = s then (1 : ℂ) else 0) • q
      have hW₀_q : q * W₀ * q = W₀ := by
        dsimp only [W₀]
        rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
        have h1 : q * (q * (star (a r) * a s) * q) * q = q * (star (a r) * a s) * q := by
          calc q * (q * (star (a r) * a s) * q) * q
              = ((q * q) * (star (a r) * a s)) * (q * q) := by simp only [mul_assoc]
            _ = q * (star (a r) * a s) * q := by rw [hqp.isIdempotentElem.eq]
        rw [h1, hqp.isIdempotentElem.eq, hqp.isIdempotentElem.eq]
      rw [norm_toGNS_sq_eq_re_nu, norm_toGNS_sq_eq_re_nu]
      have htr : τ (star (v r * W₀ * star (v s)) * (v r * W₀ * star (v s))) =
          τ (star W₀ * W₀) := by
        rw [star_mul, star_mul, star_star]
        calc τ (v s * (star W₀ * star (v r)) * (v r * W₀ * star (v s)))
            = τ (v s * star W₀ * (star (v r) * v r) * W₀ * star (v s)) := by simp only [mul_assoc]
          _ = τ ((star (v s) * v s) * star W₀ * q * W₀) := by
              rw [hv_star r, hτ_comm _ (star (v s))]; simp only [mul_assoc]
          _ = τ (q * star W₀ * q * W₀) := by rw [hv_star s]
          _ = τ (star W₀ * W₀) := by
              have hW₀s : q * star W₀ * q = star W₀ := by
                have h1 := congrArg star hW₀_q
                rwa [star_mul, star_mul, hqp.isSelfAdjoint.star_eq, ← mul_assoc] at h1
              rw [hW₀s]
      rw [htr]
    · intro x _ z _ hxz
      rw [inner_toGNS_nu, star_mul, star_mul, star_star]
      set W₁ : A := q * (star (a x.1) * a x.2) * q - (if x.1 = x.2 then (1 : ℂ) else 0) • q
      set W₂ : A := q * (star (a z.1) * a z.2) * q - (if z.1 = z.2 then (1 : ℂ) else 0) • q
      by_cases h1 : x.1 = z.1
      · have h2 : x.2 ≠ z.2 := fun h2 ↦ hxz (Prod.ext h1 h2)
        rw [← mul_assoc, hτ_comm _ (star (v z.2))]
        calc τ (star (v z.2) * (v x.2 * (star W₁ * star (v x.1)) * (v z.1 * W₂)))
            = τ ((star (v z.2) * v x.2) * (star W₁ * star (v x.1)) * (v z.1 * W₂)) := by
              simp only [mul_assoc]
          _ = 0 := by rw [hv_orth z.2 x.2 (Ne.symm h2), zero_mul, zero_mul, map_zero]
      · calc τ (v x.2 * (star W₁ * star (v x.1)) * (v z.1 * W₂ * star (v z.2)))
            = τ (v x.2 * star W₁ * (star (v x.1) * v z.1) * (W₂ * star (v z.2))) := by
              simp only [mul_assoc]
          _ = 0 := by rw [hv_orth x.1 z.1 h1, mul_zero, zero_mul, map_zero]
  have hsplit : ∀ r s : Fin k,
      ‖τ.toGNS (q * (star (a r) * a s) * q - (if r = s then (1 : ℂ) else 0) • q)‖ ^ 2 ≤
        2 * ‖τ.toGNS (q * (star (a r) * a s) * q - τ (star (a r) * a s) • q)‖ ^ 2 +
          2 * (3 * ρ) ^ 2 * (τ q).re := fun r s ↦ by
    have hdecomp : q * (star (a r) * a s) * q - (if r = s then (1 : ℂ) else 0) • q =
        (q * (star (a r) * a s) * q - τ (star (a r) * a s) • q) +
          (τ (star (a r) * a s) - (if r = s then (1 : ℂ) else 0)) • q := by
      rw [sub_smul]; abel
    rw [hdecomp, map_add, map_smul]
    have htr := norm_add_le
      (τ.toGNS (q * (star (a r) * a s) * q - τ (star (a r) * a s) • q))
      ((τ (star (a r) * a s) - (if r = s then (1 : ℂ) else 0)) • τ.toGNS q)
    have h1 : ‖(τ (star (a r) * a s) - (if r = s then (1 : ℂ) else 0)) • τ.toGNS q‖ ^ 2 ≤
        (3 * ρ) ^ 2 * (τ q).re := by
      rw [norm_smul, mul_pow, norm_toGNS_proj_sq_nu τ hqp]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (ha_inner r s) 2) hq_pos.le
    nlinarith [norm_nonneg (τ.toGNS (q * (star (a r) * a s) * q - τ (star (a r) * a s) • q) +
        (τ (star (a r) * a s) - (if r = s then (1 : ℂ) else 0)) • τ.toGNS q),
      norm_nonneg (τ.toGNS (q * (star (a r) * a s) * q - τ (star (a r) * a s) • q)),
      norm_nonneg ((τ (star (a r) * a s) - (if r = s then (1 : ℂ) else 0)) • τ.toGNS q),
      sq_nonneg (‖τ.toGNS (q * (star (a r) * a s) * q - τ (star (a r) * a s) • q)‖ -
        ‖(τ (star (a r) * a s) - (if r = s then (1 : ℂ) else 0)) • τ.toGNS q‖)]
  have hsq_le : ‖τ.toGNS (star X * X - Q)‖ ^ 2 ≤ (θ * Real.sqrt p_re) ^ 2 := by
    calc ‖τ.toGNS (star X * X - Q)‖ ^ 2
        = ∑ r : Fin k, ∑ s : Fin k,
            ‖τ.toGNS (q * (star (a r) * a s) * q - (if r = s then (1 : ℂ) else 0) • q)‖ ^ 2 :=
          hnorm_XXQ
      _ ≤ ∑ r : Fin k, ∑ s : Fin k,
            (2 * ‖τ.toGNS (q * (star (a r) * a s) * q - τ (star (a r) * a s) • q)‖ ^ 2 +
              2 * (3 * ρ) ^ 2 * (τ q).re) :=
          Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun s _ ↦ hsplit r s
      _ = 2 * (∑ r : Fin k, ∑ s : Fin k,
            ‖τ.toGNS (q * (star (a r) * a s) * q - τ (star (a r) * a s) • q)‖ ^ 2) +
            (2 * (k : ℝ) ^ 2 * (3 * ρ) ^ 2) * (τ q).re := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ 2 * (ε_p * (τ q).re) + (θ ^ 2 * (k : ℝ) / 2) * (τ q).re := by
          have h1 := mul_le_mul_of_nonneg_right hρ_theta hq_pos.le; linarith
      _ ≤ (θ ^ 2 * (k : ℝ) / 2) * (τ q).re + (θ ^ 2 * (k : ℝ) / 2) * (τ q).re := by
          have h1 := mul_le_mul_of_nonneg_right hε_theta hq_pos.le; linarith
      _ = θ ^ 2 * ((k : ℝ) * (τ q).re) := by ring
      _ = (θ * Real.sqrt p_re) ^ 2 := by rw [mul_pow, Real.sq_sqrt hp_pos.le, hp_re]
  have hnorm_XXQ_le : ‖τ.toGNS (star X * X - Q)‖ ≤ θ * Real.sqrt p_re := by
    have hnn : 0 ≤ θ * Real.sqrt p_re := by positivity
    nlinarith [norm_nonneg (τ.toGNS (star X * X - Q))]
  exact hVX_le.trans hnorm_XXQ_le

/-- Abstract Step 8 of single-projection quantization:
`∑ j, ‖u j * p - b j‖₂² ≤ η * (τ p).re`. -/
theorem quantized_unitary_defect_le {τ : A →ₚ[ℂ] ℂ}
    (hτ_comm : ∀ x y : A, τ (x * y) = τ (y * x))
    (hml : ∀ x y : A, ‖τ.toGNS (x * y)‖ ≤ ‖x‖ * ‖τ.toGNS y‖)
    (hmr : ∀ x y : A, ‖τ.toGNS (x * y)‖ ≤ ‖τ.toGNS x‖ * ‖y‖)
    {m k : ℕ} (hk_pos : 0 < k) {q Q p : A}
    (hqp : IsStarProjection q) (hQp : IsStarProjection Q)
    (hq_pos : 0 < (τ q).re) (hτq_real : τ q = ((τ q).re : ℂ))
    (hp_re : (τ p).re = (k : ℝ) * (τ q).re)
    {v a : Fin k → A} (hv_star : ∀ r, star (v r) * v r = q)
    (hv_right : ∀ r, v r * q = v r) (hv_orth : ∀ r s, r ≠ s → star (v r) * v s = 0)
    (hvr_Q : ∀ r, star (v r) * Q = star (v r))
    {u : Fin m → A} (hu_norm : ∀ j, ‖u j‖ ≤ 1)
    {lam : Fin m → Fin k → Fin k → ℂ} (hlam_le1 : ∀ j r s, ‖lam j r s‖ ≤ 1)
    {y : Fin m → Fin k → A}
    (hy_def : ∀ j s, y j s = u j * a s - ∑ r : Fin k, lam j r s • a r)
    {V X : A} (hV_star_V : star V * V = Q) (hVQ : V * Q = V)
    (hp_def : p = V * star V) (hX_def : X = ∑ r : Fin k, a r * star (v r))
    {e : Fin k → Fin k → A} (he_def : ∀ r s, e r s = V * v r * star (v s) * star V)
    {b : Fin m → A} (hb_def : ∀ j, b j = ∑ r : Fin k, ∑ s : Fin k, lam j r s • e r s)
    {θ η ε_p : ℝ} (hη : 0 < η) (hε_p_pos : 0 < ε_p)
    (hy_sum : ∑ j : Fin m, ∑ s : Fin k, (τ (star (y j s) * y j s)).re ≤ (3 * η / 16) * (k : ℝ))
    (hpave_y : ∑ j : Fin m, ∑ s : Fin k,
      ‖τ.toGNS (q * (star (y j s) * y j s) * q - τ (star (y j s) * y j s) • q)‖ ^ 2 ≤
      ε_p * (τ q).re)
    (hVX_bound : ‖τ.toGNS (V - X)‖ ≤ θ * Real.sqrt (τ p).re)
    (hθ_eta : ((m : ℝ) + 1) * ((1 + (k : ℝ) ^ 2) * θ) ^ 2 ≤ η / 16)
    (hε_y : Real.sqrt (((m : ℝ) + 1) * (k : ℝ)) * Real.sqrt ε_p ≤ (η / 16) * (k : ℝ)) :
    ∑ j : Fin m, ‖τ.toGNS (u j * p - b j)‖ ^ 2 ≤ η * (τ p).re := by
  have hk_posR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hp_pos : 0 < (τ p).re := hp_re ▸ mul_pos hk_posR hq_pos
  let K_mat : ℝ := 1 + (k : ℝ) ^ 2
  have hKmat_pos : 0 < K_mat := by positivity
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
  have hMj_norm : ∀ j, ‖Mj j‖ ≤ (k : ℝ) ^ 2 := fun j ↦ by
    dsimp only [Mj]
    calc ‖∑ r : Fin k, ∑ s : Fin k, lam j r s • (v r * star (v s))‖
        ≤ ∑ r : Fin k, ‖∑ s : Fin k, lam j r s • (v r * star (v s))‖ := norm_sum_le _ _
      _ ≤ ∑ r : Fin k, ∑ s : Fin k, ‖lam j r s • (v r * star (v s))‖ :=
          Finset.sum_le_sum fun r _ ↦ norm_sum_le _ _
      _ ≤ ∑ _r : Fin k, ∑ _s : Fin k, (1 : ℝ) := by
          refine Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun s _ ↦ ?_
          rw [norm_smul]
          calc ‖lam j r s‖ * ‖v r * star (v s)‖
              ≤ 1 * (‖v r‖ * ‖star (v s)‖) :=
                mul_le_mul (hlam_le1 j r s) (norm_mul_le _ _) (norm_nonneg _) zero_le_one
            _ ≤ 1 * (1 * 1) := by
                rw [norm_star]
                exact mul_le_mul_of_nonneg_left
                  (mul_le_mul (hvr_norm r) (hvr_norm s) (norm_nonneg _) zero_le_one) zero_le_one
            _ = 1 := by ring
      _ = (k : ℝ) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul, sq]
  have hb_eq : ∀ j, b j = V * Mj j * star V := fun j ↦ by
    rw [hb_def j]; dsimp only [Mj]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ ↦ by
      rw [he_def r s, mul_smul_comm, smul_mul_assoc]; simp only [mul_assoc]
  have hnorm_dropV : ∀ j,
      ‖τ.toGNS (u j * p - b j)‖ = ‖τ.toGNS (u j * V - V * Mj j)‖ := fun j ↦ by
    have hfactor : u j * p - b j = (u j * V - V * Mj j) * star V := by
      rw [hb_eq j, hp_def, sub_mul, mul_assoc (u j)]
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
            rw [hV_star_V, star_mul, hQp.isSelfAdjoint.star_eq, mul_assoc]
        _ = (τ (star Z * Z)).re := by rw [hZQ]
    nlinarith [norm_nonneg (τ.toGNS (Z * star V)), norm_nonneg (τ.toGNS Z)]
  have hXM_eq : ∀ j, u j * X - X * Mj j = ∑ s : Fin k, y j s * star (v s) := fun j ↦ by
    have hXM : X * Mj j = ∑ s : Fin k, (∑ r : Fin k, lam j r s • a r) * star (v s) := by
      rw [hX_def]; dsimp only [Mj]; rw [Finset.sum_mul]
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
    rw [hXM, hX_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [hy_def j s, sub_mul, mul_assoc]
  have hXM_sq : ∑ j : Fin m, ‖τ.toGNS (u j * X - X * Mj j)‖ ^ 2 ≤ (η / 4) * (τ p).re := by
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
        (τ (star (y j s) * y j s)).re * (τ q).re + Real.sqrt (τ q).re *
          ‖τ.toGNS (q * (star (y j s) * y j s) * q - τ (star (y j s) * y j s) • q)‖ :=
      fun j s ↦ by
        have h1 : τ (q * (star (y j s) * y j s) * q) - τ (star (y j s) * y j s) * τ q =
            ⟪τ.toGNS q, τ.toGNS (q * (star (y j s) * y j s) * q -
              τ (star (y j s) * y j s) • q)⟫_ℂ := by
          rw [inner_toGNS_nu, hqp.isSelfAdjoint.star_eq, mul_sub, mul_smul_comm, map_sub,
            map_smul, smul_eq_mul]
          congr 2 <;> simp only [← mul_assoc, hqp.isIdempotentElem.eq]
        have hre_eq : (τ (q * (star (y j s) * y j s) * q) -
            τ (star (y j s) * y j s) * τ q).re =
            (τ (q * (star (y j s) * y j s) * q)).re - (τ (star (y j s) * y j s)).re * (τ q).re := by
          rw [Complex.sub_re, hτq_real, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            mul_zero, sub_zero]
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
        Real.sqrt (((m : ℝ) + 1) * (k : ℝ)) * Real.sqrt (ε_p * (τ q).re) := by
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
          (((m : ℝ) + 1) * (k : ℝ)) * (ε_p * (τ q).re) := by
        have hcs0 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m × Fin k))
          (fun _ ↦ (1 : ℝ)) (fun x ↦ ‖τ.toGNS (q * (star (y x.1 x.2) * y x.1 x.2) * q -
            τ (star (y x.1 x.2) * y x.1 x.2) • q)‖)
        simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
          Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_mul] at hcs0
        calc (∑ x : Fin m × Fin k,
              ‖τ.toGNS (q * (star (y x.1 x.2) * y x.1 x.2) * q -
                τ (star (y x.1 x.2) * y x.1 x.2) • q)‖) ^ 2
            ≤ ((m : ℝ) * (k : ℝ)) * ∑ x : Fin m × Fin k,
                ‖τ.toGNS (q * (star (y x.1 x.2) * y x.1 x.2) * q -
                  τ (star (y x.1 x.2) * y x.1 x.2) • q)‖ ^ 2 := hcs0
          _ = ((m : ℝ) * (k : ℝ)) * ∑ j : Fin m, ∑ s : Fin k,
                ‖τ.toGNS (q * (star (y j s) * y j s) * q -
                  τ (star (y j s) * y j s) • q)‖ ^ 2 := by rw [Fintype.sum_prod_type]
          _ ≤ (((m : ℝ) + 1) * (k : ℝ)) * (ε_p * (τ q).re) :=
              mul_le_mul (by nlinarith) hpave_y
                (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
                (by positivity)
      have hsqrt := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _),
        Real.sqrt_mul (by positivity)] at hsqrt
    calc ∑ j : Fin m, ∑ s : Fin k, (τ (q * (star (y j s) * y j s) * q)).re
        ≤ ∑ j : Fin m, ∑ s : Fin k, ((τ (star (y j s) * y j s)).re * (τ q).re +
            Real.sqrt (τ q).re *
              ‖τ.toGNS (q * (star (y j s) * y j s) * q - τ (star (y j s) * y j s) • q)‖) :=
          Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun s _ ↦ hdiff_js j s
      _ = (∑ j : Fin m, ∑ s : Fin k, (τ (star (y j s) * y j s)).re) * (τ q).re +
            Real.sqrt (τ q).re * (∑ j : Fin m, ∑ s : Fin k,
              ‖τ.toGNS (q * (star (y j s) * y j s) * q - τ (star (y j s) * y j s) • q)‖) := by
          simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ ((3 * η / 16) * (k : ℝ)) * (τ q).re + Real.sqrt (τ q).re *
            (Real.sqrt (((m : ℝ) + 1) * (k : ℝ)) * Real.sqrt (ε_p * (τ q).re)) :=
          add_le_add (mul_le_mul_of_nonneg_right hy_sum hq_pos.le)
            (mul_le_mul_of_nonneg_left hcs_y (Real.sqrt_nonneg _))
      _ = ((3 * η / 16) * (k : ℝ)) * (τ q).re +
            (Real.sqrt (((m : ℝ) + 1) * (k : ℝ)) * Real.sqrt ε_p) * (τ q).re := by
          rw [Real.sqrt_mul hε_p_pos.le]
          have hsq := Real.mul_self_sqrt hq_pos.le
          linear_combination (Real.sqrt (((m : ℝ) + 1) * (k : ℝ)) * Real.sqrt ε_p) * hsq
      _ ≤ ((3 * η / 16) * (k : ℝ)) * (τ q).re + ((η / 16) * (k : ℝ)) * (τ q).re := by
          have := mul_le_mul_of_nonneg_right hε_y hq_pos.le; linarith
      _ = (η / 4) * (τ p).re := by rw [hp_re]; ring
  have hdiff_VX : ∀ j, ‖τ.toGNS (u j * V - V * Mj j)‖ ^ 2 ≤
      2 * ‖τ.toGNS (u j * X - X * Mj j)‖ ^ 2 + 2 * (K_mat * θ) ^ 2 * (τ p).re := fun j ↦ by
    have hdecomp : u j * V - V * Mj j =
        (u j * X - X * Mj j) + (u j * (V - X) - (V - X) * Mj j) := by
      rw [mul_sub, sub_mul]; abel
    have hpert : ‖τ.toGNS (u j * (V - X) - (V - X) * Mj j)‖ ≤
        K_mat * θ * Real.sqrt (τ p).re := by
      rw [map_sub]
      calc ‖τ.toGNS (u j * (V - X)) - τ.toGNS ((V - X) * Mj j)‖
          ≤ ‖τ.toGNS (u j * (V - X))‖ + ‖τ.toGNS ((V - X) * Mj j)‖ := norm_sub_le _ _
        _ ≤ ‖u j‖ * ‖τ.toGNS (V - X)‖ + ‖τ.toGNS (V - X)‖ * ‖Mj j‖ :=
            add_le_add (hml _ _) (hmr _ _)
        _ ≤ 1 * ‖τ.toGNS (V - X)‖ + ‖τ.toGNS (V - X)‖ * (k : ℝ) ^ 2 :=
            add_le_add (mul_le_mul_of_nonneg_right (hu_norm j) (norm_nonneg _))
              (mul_le_mul_of_nonneg_left (hMj_norm j) (norm_nonneg _))
        _ = K_mat * ‖τ.toGNS (V - X)‖ := by dsimp only [K_mat]; ring
        _ ≤ K_mat * (θ * Real.sqrt (τ p).re) := mul_le_mul_of_nonneg_left hVX_bound hKmat_pos.le
        _ = K_mat * θ * Real.sqrt (τ p).re := by ring
    rw [hdecomp, map_add]
    have htr := norm_add_le (τ.toGNS (u j * X - X * Mj j))
      (τ.toGNS (u j * (V - X) - (V - X) * Mj j))
    have hpsq : ‖τ.toGNS (u j * (V - X) - (V - X) * Mj j)‖ ^ 2 ≤
        (K_mat * θ) ^ 2 * (τ p).re := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) hpert 2
      rwa [mul_pow, Real.sq_sqrt hp_pos.le] at h1
    nlinarith [norm_nonneg (τ.toGNS (u j * X - X * Mj j) +
        τ.toGNS (u j * (V - X) - (V - X) * Mj j)),
      norm_nonneg (τ.toGNS (u j * X - X * Mj j)),
      norm_nonneg (τ.toGNS (u j * (V - X) - (V - X) * Mj j)),
      sq_nonneg (‖τ.toGNS (u j * X - X * Mj j)‖ -
        ‖τ.toGNS (u j * (V - X) - (V - X) * Mj j)‖)]
  calc ∑ j : Fin m, ‖τ.toGNS (u j * p - b j)‖ ^ 2
      = ∑ j : Fin m, ‖τ.toGNS (u j * V - V * Mj j)‖ ^ 2 := by simp_rw [hnorm_dropV]
    _ ≤ ∑ j : Fin m, (2 * ‖τ.toGNS (u j * X - X * Mj j)‖ ^ 2 +
          2 * (K_mat * θ) ^ 2 * (τ p).re) := Finset.sum_le_sum fun j _ ↦ hdiff_VX j
    _ = 2 * (∑ j : Fin m, ‖τ.toGNS (u j * X - X * Mj j)‖ ^ 2) +
          2 * (m : ℝ) * (K_mat * θ) ^ 2 * (τ p).re := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]; ring
    _ ≤ 2 * ((η / 4) * (τ p).re) + 2 * (η / 16) * (τ p).re := by
        have h1 : (m : ℝ) * (K_mat * θ) ^ 2 ≤ η / 16 := by
          have := hθ_eta; nlinarith [sq_nonneg (K_mat * θ)]
        have h2 := mul_le_mul_of_nonneg_right h1 hp_pos.le; linarith
    _ ≤ η * (τ p).re := by nlinarith [hp_pos, hη]

/-- Abstract Step 9 of single-projection quantization:
`(τ (p * h * p)).re ≤ ((τ h).re + δ) * (τ p).re`. -/
theorem quantized_energy_bound {τ : A →ₚ[ℂ] ℂ}
    (hτ_comm : ∀ x y : A, τ (x * y) = τ (y * x))
    (hml : ∀ x y : A, ‖τ.toGNS (x * y)‖ ≤ ‖x‖ * ‖τ.toGNS y‖)
    {k : ℕ} (hk_pos : 0 < k) {q Q p h : A}
    (hqp : IsStarProjection q) (hQp : IsStarProjection Q)
    (hq_pos : 0 < (τ q).re) (hτq_real : τ q = ((τ q).re : ℂ))
    (hp_Q : (τ p).re = (τ Q).re) (hp_re : (τ p).re = (k : ℝ) * (τ q).re)
    {v a : Fin k → A} (hv_star : ∀ r, star (v r) * v r = q)
    (hv_orth : ∀ r s, r ≠ s → star (v r) * v s = 0)
    {V X : A} (hV_star_V : star V * V = Q) (hVQ : V * Q = V)
    (hp_def : p = V * star V) (hX_def : X = ∑ r : Fin k, a r * star (v r))
    {M_h θ δ ε_p : ℝ} (hMh_pos : 0 < M_h) (hh_le : ‖h‖ ≤ M_h)
    (hθ_pos : 0 < θ) (hθ_le1 : θ ≤ 1) (hε_p_pos : 0 < ε_p)
    (hθ_delta : 3 * M_h * θ ≤ δ / 6) (hε_H : Real.sqrt (k : ℝ) * Real.sqrt ε_p ≤ (δ / 6) * (k : ℝ))
    (ha_H : ∑ s : Fin k, (τ (star (a s) * h * a s)).re ≤ ((τ h).re + 2 * δ / 3) * (k : ℝ))
    (hpave_H : ∑ s : Fin k,
      ‖τ.toGNS (q * (star (a s) * h * a s) * q - τ (star (a s) * h * a s) • q)‖ ^ 2 ≤
      ε_p * (τ q).re)
    (hVX_bound : ‖τ.toGNS (V - X)‖ ≤ θ * Real.sqrt (τ p).re) :
    (τ (p * h * p)).re ≤ ((τ h).re + δ) * (τ p).re := by
  have hk_posR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hp_pos : 0 < (τ p).re := hp_re ▸ mul_pos hk_posR hq_pos
  have hphp_V : τ (p * h * p) = τ (star V * h * V) := by
    rw [hp_def]
    calc τ (V * star V * h * (V * star V))
        = τ (star V * (V * star V) * h * V) := by
          rw [← mul_assoc, hτ_comm _ (star V)]; simp only [mul_assoc]
      _ = τ (star V * h * V) := by
          have hV_star_p : star V * (V * star V) = star V := by
            rw [← mul_assoc, hV_star_V,
              show Q * star V = star V by
                simpa [star_mul, hQp.isSelfAdjoint.star_eq] using congrArg star hVQ]
          rw [hV_star_p]
  have hX_h_X : τ (star X * h * X) = ∑ s : Fin k, τ (q * (star (a s) * h * a s) * q) := by
    have hX_star : star X = ∑ r : Fin k, v r * star (a r) := by
      rw [hX_def, star_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [star_mul, star_star]
    rw [hX_star, hX_def, Finset.sum_mul, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum, map_sum, Finset.sum_eq_single r]
    · calc τ (v r * star (a r) * h * (a r * star (v r)))
          = τ ((star (v r) * v r) * (star (a r) * h * a r)) := by
            rw [← mul_assoc, hτ_comm _ (star (v r))]; simp only [mul_assoc]
        _ = τ (q * (star (a r) * h * a r)) := by rw [hv_star r]
        _ = τ ((q * q) * (star (a r) * h * a r)) := by rw [hqp.isIdempotentElem.eq]
        _ = τ (q * (star (a r) * h * a r) * q) := by
            rw [mul_assoc q q, hτ_comm q, ← mul_assoc]
    · intro s _ hsr
      rw [← mul_assoc, hτ_comm _ (star (v s))]
      calc τ (star (v s) * (v r * star (a r) * h * a s))
          = τ ((star (v s) * v r) * (star (a r) * h * a s)) := by simp only [mul_assoc]
        _ = 0 := by rw [hv_orth s r hsr, zero_mul, map_zero]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  have hV_sub_X : (τ (star V * h * V)).re - (τ (star X * h * X)).re ≤ (δ / 6) * (τ p).re := by
    have hdiff : star V * h * V - star X * h * X =
        star (V - X) * h * V + star X * h * (V - X) := by
      rw [star_sub, sub_mul, sub_mul, mul_sub]; abel
    have hV_norm : ‖τ.toGNS V‖ = Real.sqrt (τ p).re := by
      rw [← Real.sqrt_sq (norm_nonneg _), norm_toGNS_sq_eq_re_nu, hV_star_V, hp_Q]
    have hX_norm : ‖τ.toGNS X‖ ≤ 2 * Real.sqrt (τ p).re := by
      calc ‖τ.toGNS X‖ = ‖τ.toGNS V - τ.toGNS (V - X)‖ := by rw [← map_sub, sub_sub_cancel]
        _ ≤ ‖τ.toGNS V‖ + ‖τ.toGNS (V - X)‖ := norm_sub_le _ _
        _ ≤ Real.sqrt (τ p).re + θ * Real.sqrt (τ p).re := by rw [hV_norm]; linarith
        _ ≤ 2 * Real.sqrt (τ p).re := by nlinarith [Real.sqrt_nonneg (τ p).re]
    have h1 : ‖τ (star (V - X) * h * V)‖ ≤ M_h * θ * (τ p).re := by
      rw [mul_assoc, ← inner_toGNS_nu]
      calc ‖⟪τ.toGNS (V - X), τ.toGNS (h * V)⟫_ℂ‖
          ≤ ‖τ.toGNS (V - X)‖ * ‖τ.toGNS (h * V)‖ := norm_inner_le_norm _ _
        _ ≤ (θ * Real.sqrt (τ p).re) * (‖h‖ * ‖τ.toGNS V‖) :=
            mul_le_mul hVX_bound (hml h V) (norm_nonneg _) (by positivity)
        _ ≤ (θ * Real.sqrt (τ p).re) * (M_h * Real.sqrt (τ p).re) := by rw [hV_norm]; gcongr
        _ = M_h * θ * (τ p).re := by
            have hsq := Real.mul_self_sqrt hp_pos.le; linear_combination M_h * θ * hsq
    have h2 : ‖τ (star X * h * (V - X))‖ ≤ 2 * M_h * θ * (τ p).re := by
      rw [mul_assoc, ← inner_toGNS_nu]
      calc ‖⟪τ.toGNS X, τ.toGNS (h * (V - X))⟫_ℂ‖
          ≤ ‖τ.toGNS X‖ * ‖τ.toGNS (h * (V - X))‖ := norm_inner_le_norm _ _
        _ ≤ (2 * Real.sqrt (τ p).re) * (‖h‖ * ‖τ.toGNS (V - X)‖) :=
            mul_le_mul hX_norm (hml h (V - X)) (norm_nonneg _) (by positivity)
        _ ≤ (2 * Real.sqrt (τ p).re) * (M_h * (θ * Real.sqrt (τ p).re)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hh_le hVX_bound (norm_nonneg _) hMh_pos.le) (by positivity)
        _ = 2 * M_h * θ * (τ p).re := by
            have hsq := Real.mul_self_sqrt hp_pos.le; linear_combination 2 * M_h * θ * hsq
    rw [← Complex.sub_re, ← map_sub, hdiff, map_add]
    calc (τ (star (V - X) * h * V) + τ (star X * h * (V - X))).re
        ≤ ‖τ (star (V - X) * h * V) + τ (star X * h * (V - X))‖ := Complex.re_le_norm _
      _ ≤ ‖τ (star (V - X) * h * V)‖ + ‖τ (star X * h * (V - X))‖ := norm_add_le _ _
      _ ≤ M_h * θ * (τ p).re + 2 * M_h * θ * (τ p).re := add_le_add h1 h2
      _ = (3 * M_h * θ) * (τ p).re := by ring
      _ ≤ (δ / 6) * (τ p).re := mul_le_mul_of_nonneg_right hθ_delta hp_pos.le
  have hX_H_bound : (τ (star X * h * X)).re ≤ ((τ h).re + 2 * δ / 3) * (τ p).re +
      (δ / 6) * (τ p).re := by
    rw [hX_h_X, Complex.re_sum]
    have hdiff_s : ∀ s : Fin k, (τ (q * (star (a s) * h * a s) * q)).re ≤
        (τ (star (a s) * h * a s)).re * (τ q).re + Real.sqrt (τ q).re *
          ‖τ.toGNS (q * (star (a s) * h * a s) * q - τ (star (a s) * h * a s) • q)‖ := fun s ↦ by
      have h1 : τ (q * (star (a s) * h * a s) * q) - τ (star (a s) * h * a s) * τ q =
          ⟪τ.toGNS q, τ.toGNS (q * (star (a s) * h * a s) * q -
            τ (star (a s) * h * a s) • q)⟫_ℂ := by
        rw [inner_toGNS_nu, hqp.isSelfAdjoint.star_eq, mul_sub, mul_smul_comm, map_sub,
          map_smul, smul_eq_mul]
        congr 2 <;> simp only [← mul_assoc, hqp.isIdempotentElem.eq]
      have hre_eq : (τ (q * (star (a s) * h * a s) * q) - τ (star (a s) * h * a s) * τ q).re =
          (τ (q * (star (a s) * h * a s) * q)).re - (τ (star (a s) * h * a s)).re * (τ q).re := by
        rw [Complex.sub_re, hτq_real, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, sub_zero]
      have hle : (τ (q * (star (a s) * h * a s) * q) - τ (star (a s) * h * a s) * τ q).re ≤
          Real.sqrt (τ q).re *
            ‖τ.toGNS (q * (star (a s) * h * a s) * q - τ (star (a s) * h * a s) • q)‖ := by
        rw [h1]
        calc (⟪τ.toGNS q, _⟫_ℂ).re ≤ ‖⟪τ.toGNS q, _⟫_ℂ‖ := Complex.re_le_norm _
          _ ≤ ‖τ.toGNS q‖ * _ := norm_inner_le_norm _ _
          _ = Real.sqrt (τ q).re * _ := by
              rw [← Real.sqrt_sq (norm_nonneg (τ.toGNS q)), norm_toGNS_proj_sq_nu τ hqp]
      linarith
    have hcs_H : ∑ s : Fin k,
        ‖τ.toGNS (q * (star (a s) * h * a s) * q - τ (star (a s) * h * a s) • q)‖ ≤
        Real.sqrt (k : ℝ) * Real.sqrt (ε_p * (τ q).re) := by
      have hsq : (∑ s : Fin k,
          ‖τ.toGNS (q * (star (a s) * h * a s) * q - τ (star (a s) * h * a s) • q)‖) ^ 2 ≤
          (k : ℝ) * (ε_p * (τ q).re) := by
        have hcs0 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k))
          (fun _ ↦ (1 : ℝ)) (fun s ↦ ‖τ.toGNS (q * (star (a s) * h * a s) * q -
            τ (star (a s) * h * a s) • q)‖)
        simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one] at hcs0
        exact hcs0.trans (mul_le_mul_of_nonneg_left hpave_H hk_posR.le)
      have hsqrt := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _),
        Real.sqrt_mul hk_posR.le] at hsqrt
    calc ∑ s : Fin k, (τ (q * (star (a s) * h * a s) * q)).re
        ≤ ∑ s : Fin k, ((τ (star (a s) * h * a s)).re * (τ q).re + Real.sqrt (τ q).re *
            ‖τ.toGNS (q * (star (a s) * h * a s) * q - τ (star (a s) * h * a s) • q)‖) :=
          Finset.sum_le_sum fun s _ ↦ hdiff_s s
      _ = (∑ s : Fin k, (τ (star (a s) * h * a s)).re) * (τ q).re + Real.sqrt (τ q).re *
            ∑ s : Fin k,
              ‖τ.toGNS (q * (star (a s) * h * a s) * q - τ (star (a s) * h * a s) • q)‖ := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ (((τ h).re + 2 * δ / 3) * (k : ℝ)) * (τ q).re +
            Real.sqrt (τ q).re * (Real.sqrt (k : ℝ) * Real.sqrt (ε_p * (τ q).re)) :=
          add_le_add (mul_le_mul_of_nonneg_right ha_H hq_pos.le)
            (mul_le_mul_of_nonneg_left hcs_H (Real.sqrt_nonneg _))
      _ = ((τ h).re + 2 * δ / 3) * ((k : ℝ) * (τ q).re) +
            (Real.sqrt (k : ℝ) * Real.sqrt ε_p) * (τ q).re := by
          rw [Real.sqrt_mul hε_p_pos.le]
          have hsq := Real.mul_self_sqrt hq_pos.le
          linear_combination (Real.sqrt (k : ℝ) * Real.sqrt ε_p) * hsq
      _ ≤ ((τ h).re + 2 * δ / 3) * (τ p).re + (δ / 6) * (τ p).re := by
          rw [hp_re]
          have h1 := mul_le_mul_of_nonneg_right hε_H hq_pos.le; linarith
  rw [hphp_V]; linarith

/-- Pure real triple-sum splitter over `(Fin k × Fin k) ⊕ Fin k ⊕ (Fin m × Fin k)`. -/
theorem sum_triple_split {k m : ℕ} {c : ℝ}
    (g : (Fin k × Fin k) ⊕ Fin k ⊕ (Fin m × Fin k) → ℝ) (hg : ∀ x, 0 ≤ g x)
    (hsum : ∑ i : Fin (Fintype.card ((Fin k × Fin k) ⊕ Fin k ⊕ (Fin m × Fin k))),
      g ((Fintype.equivFin _).symm i) < c) :
    (∑ r : Fin k, ∑ s : Fin k, g (Sum.inl (r, s)) ≤ c) ∧
    (∑ s : Fin k, g (Sum.inr (Sum.inl s)) ≤ c) ∧
    (∑ j : Fin m, ∑ s : Fin k, g (Sum.inr (Sum.inr (j, s))) ≤ c) := by
  have hsum' : ∑ x : (Fin k × Fin k) ⊕ Fin k ⊕ (Fin m × Fin k), g x < c := by
    rwa [← Equiv.sum_comp (Fintype.equivFin _).symm g]
  have hsplit : ∑ x : (Fin k × Fin k) ⊕ Fin k ⊕ (Fin m × Fin k), g x =
      (∑ r : Fin k, ∑ s : Fin k, g (Sum.inl (r, s))) + (∑ s : Fin k, g (Sum.inr (Sum.inl s))) +
      (∑ j : Fin m, ∑ s : Fin k, g (Sum.inr (Sum.inr (j, s)))) := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type,
      add_assoc]
  have h1 : 0 ≤ ∑ r : Fin k, ∑ s : Fin k, g (Sum.inl (r, s)) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hg _
  have h2 : 0 ≤ ∑ s : Fin k, g (Sum.inr (Sum.inl s)) := Finset.sum_nonneg fun _ _ ↦ hg _
  have h3 : 0 ≤ ∑ j : Fin m, ∑ s : Fin k, g (Sum.inr (Sum.inr (j, s))) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hg _
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Pure-real positivity and square-root bounds for the quantization paving tolerance `ε_p`. -/
theorem quantized_eps_bounds {m k : ℕ} (hk_pos : 0 < k) {δ η θ : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (hθ : 0 < θ) :
    let ε_p : ℝ := min (θ ^ 2 * (k : ℝ) / 4) (min ((δ * Real.sqrt (k : ℝ) / 6) ^ 2)
      ((η * (k : ℝ) / (16 * Real.sqrt (((m : ℝ) + 1) * (k : ℝ)))) ^ 2))
    0 < ε_p ∧ 2 * ε_p ≤ θ ^ 2 * (k : ℝ) / 2 ∧
      Real.sqrt (((m : ℝ) + 1) * (k : ℝ)) * Real.sqrt ε_p ≤ (η / 16) * (k : ℝ) ∧
      Real.sqrt (k : ℝ) * Real.sqrt ε_p ≤ (δ / 6) * (k : ℝ) := by
  intro ε_p
  have hk_posR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  refine ⟨lt_min (by positivity) (lt_min (by positivity) (by positivity)),
    by have h1 : ε_p ≤ θ ^ 2 * (k : ℝ) / 4 := min_le_left _ _; linarith, ?_, ?_⟩
  · have h1 : ε_p ≤ (η * (k : ℝ) / (16 * Real.sqrt (((m : ℝ) + 1) * (k : ℝ)))) ^ 2 :=
      (min_le_right _ _).trans (min_le_right _ _)
    have h2 : Real.sqrt ε_p ≤ η * (k : ℝ) / (16 * Real.sqrt (((m : ℝ) + 1) * (k : ℝ))) :=
      (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
    have h3 := mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg (((m : ℝ) + 1) * (k : ℝ)))
    have hne : Real.sqrt (((m : ℝ) + 1) * (k : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have heq : Real.sqrt (((m : ℝ) + 1) * (k : ℝ)) *
        (η * (k : ℝ) / (16 * Real.sqrt (((m : ℝ) + 1) * (k : ℝ)))) = (η / 16) * (k : ℝ) := by
      field_simp
    linarith
  · have h1 : ε_p ≤ (δ * Real.sqrt (k : ℝ) / 6) ^ 2 := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : Real.sqrt ε_p ≤ δ * Real.sqrt (k : ℝ) / 6 :=
      (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
    have h3 := mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg (k : ℝ))
    have hsq := Real.mul_self_sqrt hk_posR.le; nlinarith

/-- Conjugating orthogonal partial isometries `v` by `V` yields matrix units summing to `V*V*`. -/
theorem matrixUnits_of_partialIsometries {R : Type*} [Ring R] [StarRing R]
    {k : ℕ} {q Q V : R} {v : Fin k → R}
    (hv_star : ∀ r, star (v r) * v r = q) (hv_right : ∀ r, v r * q = v r)
    (hv_orth : ∀ r s, r ≠ s → star (v r) * v s = 0) (hvr_Q : ∀ r, star (v r) * Q = star (v r))
    (hQ_sum : ∑ r : Fin k, v r * star (v r) = Q) (hV_star_V : star V * V = Q) (hVQ : V * Q = V) :
    let e : Fin k → Fin k → R := fun r s ↦ V * v r * star (v s) * star V
    (∀ r s, star (e r s) = e s r) ∧ (∀ r s t w, e r s * e t w = if s = t then e r w else 0) ∧
      (∑ r : Fin k, e r r = V * star V) := by
  intro e
  refine ⟨fun r s ↦ by simp only [e, star_mul, star_star, mul_assoc], fun r s t w ↦ by
      dsimp only [e]
      have hmid : star (v s) * (star V * V) * v t = if s = t then q else 0 := by
        rw [hV_star_V, hvr_Q s]; by_cases hst : s = t
        · subst hst; simp only [↓reduceIte, hv_star s]
        · simp only [hst, ↓reduceIte, hv_orth s t hst]
      calc V * v r * star (v s) * star V * (V * v t * star (v w) * star V)
          = V * v r * (star (v s) * (star V * V) * v t) * star (v w) * star V := by
            simp only [mul_assoc]
        _ = V * v r * (if s = t then q else 0) * star (v w) * star V := by rw [hmid]
        _ = if s = t then V * v r * star (v w) * star V else 0 := by
            split_ifs with hst
            · rw [mul_assoc V (v r) q, hv_right r]
            · simp, by
      dsimp only [e]
      calc ∑ r : Fin k, V * v r * star (v r) * star V
          = (∑ r : Fin k, V * (v r * star (v r))) * star V := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun r _ ↦ by simp only [mul_assoc]
        _ = V * (∑ r : Fin k, v r * star (v r)) * star V := by rw [← Finset.mul_sum]
        _ = V * star V := by rw [hQ_sum, hVQ]⟩

end AbstractQuantization

section AbstractCStarQuantization

variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- Abstract C*-algebra wrapper proving `τ.gnsStarAlgHom u` is unitary with norm `≤ 1` whenever
`u` is unitary (avoids concrete von Neumann algebra typeclass diamonds). -/
private lemma gnsStarAlgHom_unitary_and_norm (τ : B →ₚ[ℂ] ℂ) {u : B}
    (hu : star u * u = 1 ∧ u * star u = 1) (h1 : ‖(1 : B)‖ ≤ 1) :
    star (τ.gnsStarAlgHom u) * τ.gnsStarAlgHom u = 1 ∧
      τ.gnsStarAlgHom u * star (τ.gnsStarAlgHom u) = 1 ∧
      ‖u‖ ≤ 1 ∧ ‖τ.gnsStarAlgHom u‖ ≤ 1 := by
  have hu_norm : ‖u‖ ≤ 1 := by
    have hsq := CStarRing.norm_star_mul_self (x := u); rw [hu.1] at hsq; nlinarith [norm_nonneg u]
  exact ⟨by rw [← map_star, ← map_mul, hu.1, map_one],
    by rw [← map_star, ← map_mul, hu.2, map_one],
    hu_norm, (NonUnitalStarAlgHom.norm_apply_le _ u).trans hu_norm⟩

/-- Abstract Step 2 of single-projection quantization: approximate a Følner orthonormal family `ξ`
in `τ.GNS` by elements `a : Fin k → B`. -/
private lemma quantized_folner_approx (τ : B →ₚ[ℂ] ℂ) {m k : ℕ} (hk_pos : 0 < k)
    {u : Fin m → B} {h : B} {ξ : Fin k → τ.GNS}
    (hU_norm : ∀ j, ‖τ.gnsStarAlgHom (u j)‖ ≤ 1)
    (hξ_on : ∀ r s, ⟪ξ r, ξ s⟫_ℂ = if r = s then 1 else 0)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (hξ_H : ∑ s : Fin k, (⟪ξ s, τ.gnsStarAlgHom h (ξ s)⟫_ℂ).re ≤ ((τ h).re + δ / 3) * (k : ℝ))
    (hξ_def : ∑ j : Fin m, ∑ s : Fin k,
      ‖τ.gnsStarAlgHom (u j) (ξ s) -
        ∑ r : Fin k, ⟪ξ r, τ.gnsStarAlgHom (u j) (ξ s)⟫_ℂ • ξ r‖ ^ 2 ≤ (η / 16) * (k : ℝ)) :
    let lam : Fin m → Fin k → Fin k → ℂ := fun j r s ↦ ⟪ξ r, τ.gnsStarAlgHom (u j) (ξ s)⟫_ℂ
    ∃ (a : Fin k → B) (θ ρ : ℝ),
      0 < θ ∧ θ ≤ 1 ∧ 0 < ρ ∧
      (∀ j r s, ‖lam j r s‖ ≤ 1) ∧
      ((m : ℝ) + 1) * ((1 + (k : ℝ) ^ 2) * θ) ^ 2 ≤ η / 16 ∧
      3 * (‖h‖ + 1) * θ ≤ δ / 6 ∧
      2 * (k : ℝ) ^ 2 * (3 * ρ) ^ 2 ≤ θ ^ 2 * (k : ℝ) / 2 ∧
      (∀ r s, ‖τ (star (a r) * a s) - (if r = s then 1 else 0)‖ ≤ 3 * ρ) ∧
      (∑ s : Fin k, (τ (star (a s) * h * a s)).re ≤ ((τ h).re + 2 * δ / 3) * (k : ℝ)) ∧
      (∑ j : Fin m, ∑ s : Fin k,
        (τ (star (u j * a s - ∑ r : Fin k, lam j r s • a r) *
          (u j * a s - ∑ r : Fin k, lam j r s • a r))).re ≤ (3 * η / 16) * (k : ℝ)) := by
  intro lam
  have hk_posR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  let U : Fin m → τ.GNS →L[ℂ] τ.GNS := fun j ↦ τ.gnsStarAlgHom (u j)
  let H₀ : τ.GNS →L[ℂ] τ.GNS := τ.gnsStarAlgHom h
  have hξ_norm : ∀ r : Fin k, ‖ξ r‖ = 1 := fun r ↦ by
    have hsq : ‖ξ r‖ ^ 2 = 1 := by
      have h1 := congrArg Complex.re (hξ_on r r)
      simp only [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq, ↓reduceIte] at h1
      exact h1
    nlinarith [norm_nonneg (ξ r)]
  have hlam_le1 : ∀ j r s, ‖lam j r s‖ ≤ 1 := fun j r s ↦ by
    calc ‖⟪ξ r, U j (ξ s)⟫_ℂ‖ ≤ ‖ξ r‖ * ‖U j (ξ s)‖ := norm_inner_le_norm _ _
      _ ≤ 1 * (‖U j‖ * ‖ξ s‖) := by rw [hξ_norm r]; gcongr; exact (U j).le_opNorm _
      _ ≤ 1 * (1 * 1) := by rw [hξ_norm s]; gcongr; exact hU_norm j
      _ = 1 := by ring
  set M_h : ℝ := ‖h‖ + 1
  have hMh_pos : 0 < M_h := by positivity
  set K_mat : ℝ := 1 + (k : ℝ) ^ 2
  have hKmat_pos : 0 < K_mat := by positivity
  set θ : ℝ := min 1 (min (Real.sqrt (η / (16 * ((m : ℝ) + 1) * K_mat ^ 2))) (δ / (18 * M_h)))
  have hθ_pos : 0 < θ := lt_min one_pos (lt_min (Real.sqrt_pos.mpr (by positivity)) (by positivity))
  have hθ_le1 : θ ≤ 1 := min_le_left _ _
  have hθ_eta : ((m : ℝ) + 1) * (K_mat * θ) ^ 2 ≤ η / 16 := by
    have h1 : θ ≤ Real.sqrt (η / (16 * ((m : ℝ) + 1) * K_mat ^ 2)) :=
      (min_le_right _ _).trans (min_le_left _ _)
    have h2 : θ ^ 2 ≤ η / (16 * ((m : ℝ) + 1) * K_mat ^ 2) := by
      have hsq := pow_le_pow_left₀ hθ_pos.le h1 2
      rwa [Real.sq_sqrt (by positivity)] at hsq
    have h3 : ((m : ℝ) + 1) * K_mat ^ 2 * θ ^ 2 ≤ η / 16 := by
      have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ ((m : ℝ) + 1) * K_mat ^ 2 by positivity)
      have heq : ((m : ℝ) + 1) * K_mat ^ 2 * (η / (16 * ((m : ℝ) + 1) * K_mat ^ 2)) = η / 16 := by
        have hne1 : ((m : ℝ) + 1) ≠ 0 := by positivity
        have hne2 : K_mat ≠ 0 := hKmat_pos.ne'
        field_simp
      linarith
    linarith [show ((m : ℝ) + 1) * (K_mat * θ) ^ 2 = ((m : ℝ) + 1) * K_mat ^ 2 * θ ^ 2 by ring]
  have hθ_delta : 3 * M_h * θ ≤ δ / 6 := by
    have h1 : θ ≤ δ / (18 * M_h) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 3 * M_h by positivity)
    have heq : 3 * M_h * (δ / (18 * M_h)) = δ / 6 := by
      have hne : M_h ≠ 0 := hMh_pos.ne'
      field_simp; ring
    linarith
  set ρ : ℝ := min 1 (min (δ / (9 * M_h)) (min (θ / (6 * (k : ℝ)))
    (Real.sqrt (η / (32 * ((m : ℝ) + 1))) / (1 + (k : ℝ)))))
  have hρ_pos : 0 < ρ :=
    lt_min one_pos (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hρ_le1 : ρ ≤ 1 := min_le_left _ _
  have hρ_theta : 2 * (k : ℝ) ^ 2 * (3 * ρ) ^ 2 ≤ θ ^ 2 * (k : ℝ) / 2 := by
    have h1 : ρ ≤ θ / (6 * (k : ℝ)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : 6 * (k : ℝ) * ρ ≤ θ := by
      have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 6 * (k : ℝ) by positivity)
      rwa [mul_div_cancel₀ _ (show 6 * (k : ℝ) ≠ 0 by positivity)] at this
    have h3 : (6 * (k : ℝ) * ρ) ^ 2 ≤ θ ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
    nlinarith
  have hρ_approx : ∀ r : Fin k, ∃ a : B, ‖τ.toGNS a - ξ r‖ < ρ := fun r ↦ by
    obtain ⟨_, ⟨a, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp (τ.denseRange_toGNS (ξ r)) ρ hρ_pos
    exact ⟨a, by rwa [dist_comm, dist_eq_norm] at hdist⟩
  choose a ha_close using hρ_approx
  have ha_norm_le : ∀ r : Fin k, ‖τ.toGNS (a r)‖ ≤ 2 := fun r ↦ by
    calc ‖τ.toGNS (a r)‖ = ‖(τ.toGNS (a r) - ξ r) + ξ r‖ := by rw [sub_add_cancel]
      _ ≤ ‖τ.toGNS (a r) - ξ r‖ + ‖ξ r‖ := norm_add_le _ _
      _ ≤ ρ + 1 := by rw [hξ_norm r]; linarith [ha_close r]
      _ ≤ 2 := by linarith
  have ha_inner : ∀ r s : Fin k, ‖τ (star (a r) * a s) - (if r = s then 1 else 0)‖ ≤ 3 * ρ :=
    fun r s ↦ by
      rw [← inner_toGNS, ← hξ_on r s]
      have hdiff : ⟪τ.toGNS (a r), τ.toGNS (a s)⟫_ℂ - ⟪ξ r, ξ s⟫_ℂ =
          ⟪τ.toGNS (a r) - ξ r, τ.toGNS (a s)⟫_ℂ + ⟪ξ r, τ.toGNS (a s) - ξ s⟫_ℂ := by
        rw [inner_sub_left, inner_sub_right]; ring
      rw [hdiff]
      calc ‖⟪τ.toGNS (a r) - ξ r, τ.toGNS (a s)⟫_ℂ + ⟪ξ r, τ.toGNS (a s) - ξ s⟫_ℂ‖
          ≤ ‖⟪τ.toGNS (a r) - ξ r, τ.toGNS (a s)⟫_ℂ‖ + ‖⟪ξ r, τ.toGNS (a s) - ξ s⟫_ℂ‖ :=
            norm_add_le _ _
        _ ≤ ‖τ.toGNS (a r) - ξ r‖ * ‖τ.toGNS (a s)‖ + ‖ξ r‖ * ‖τ.toGNS (a s) - ξ s‖ :=
            add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
        _ ≤ ρ * 2 + 1 * ρ := by
            rw [hξ_norm r]
            exact add_le_add (mul_le_mul (ha_close r).le (ha_norm_le s) (norm_nonneg _) hρ_pos.le)
              (by linarith [ha_close s])
        _ = 3 * ρ := by ring
  have ha_H : ∑ s : Fin k, (τ (star (a s) * h * a s)).re ≤ ((τ h).re + 2 * δ / 3) * (k : ℝ) := by
    have hH₀_norm : ‖H₀‖ ≤ M_h :=
      (NonUnitalStarAlgHom.norm_apply_le _ h).trans (by dsimp only [M_h]; linarith)
    have hterm : ∀ s : Fin k,
        (τ (star (a s) * h * a s)).re ≤ (⟪ξ s, H₀ (ξ s)⟫_ℂ).re + δ / 3 := fun s ↦ by
      have heq : τ (star (a s) * h * a s) = ⟪τ.toGNS (a s), H₀ (τ.toGNS (a s))⟫_ℂ := by
        rw [mul_assoc, ← inner_toGNS, gnsStarAlgHom_apply_toGNS]
      rw [heq]
      have hdiff : ⟪τ.toGNS (a s), H₀ (τ.toGNS (a s))⟫_ℂ - ⟪ξ s, H₀ (ξ s)⟫_ℂ =
          ⟪τ.toGNS (a s) - ξ s, H₀ (τ.toGNS (a s))⟫_ℂ + ⟪ξ s, H₀ (τ.toGNS (a s) - ξ s)⟫_ℂ := by
        rw [map_sub, inner_sub_left, inner_sub_right]; ring
      have hle : ‖⟪τ.toGNS (a s), H₀ (τ.toGNS (a s))⟫_ℂ - ⟪ξ s, H₀ (ξ s)⟫_ℂ‖ ≤ 3 * M_h * ρ := by
        rw [hdiff]
        calc ‖⟪τ.toGNS (a s) - ξ s, H₀ (τ.toGNS (a s))⟫_ℂ + ⟪ξ s, H₀ (τ.toGNS (a s) - ξ s)⟫_ℂ‖
            ≤ ‖⟪τ.toGNS (a s) - ξ s, H₀ (τ.toGNS (a s))⟫_ℂ‖ +
                ‖⟪ξ s, H₀ (τ.toGNS (a s) - ξ s)⟫_ℂ‖ := norm_add_le _ _
          _ ≤ ‖τ.toGNS (a s) - ξ s‖ * ‖H₀ (τ.toGNS (a s))‖ +
                ‖ξ s‖ * ‖H₀ (τ.toGNS (a s) - ξ s)‖ :=
              add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
          _ ≤ ‖τ.toGNS (a s) - ξ s‖ * (‖H₀‖ * ‖τ.toGNS (a s)‖) +
                ‖ξ s‖ * (‖H₀‖ * ‖τ.toGNS (a s) - ξ s‖) :=
              add_le_add (mul_le_mul_of_nonneg_left (H₀.le_opNorm _) (norm_nonneg _))
                (mul_le_mul_of_nonneg_left (H₀.le_opNorm _) (norm_nonneg _))
          _ ≤ ρ * (M_h * 2) + 1 * (M_h * ρ) := by
              rw [hξ_norm s]
              refine add_le_add
                (mul_le_mul (ha_close s).le
                  (mul_le_mul hH₀_norm (ha_norm_le s) (norm_nonneg _) hMh_pos.le)
                  (by positivity) hρ_pos.le) ?_
              rw [one_mul, one_mul]
              exact mul_le_mul hH₀_norm (ha_close s).le (norm_nonneg _) hMh_pos.le
          _ = 3 * M_h * ρ := by ring
      have hre : (⟪τ.toGNS (a s), H₀ (τ.toGNS (a s))⟫_ℂ).re - (⟪ξ s, H₀ (ξ s)⟫_ℂ).re ≤
          3 * M_h * ρ := by rw [← Complex.sub_re]; exact (Complex.re_le_norm _).trans hle
      have h3ρ : 3 * M_h * ρ ≤ δ / 3 := by
        have h1 : ρ ≤ δ / (9 * M_h) := (min_le_right _ _).trans (min_le_left _ _)
        have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 3 * M_h by positivity)
        have heq3 : 3 * M_h * (δ / (9 * M_h)) = δ / 3 := by
          have hne : M_h ≠ 0 := hMh_pos.ne'
          field_simp; ring
        linarith
      linarith
    calc ∑ s : Fin k, (τ (star (a s) * h * a s)).re
        ≤ ∑ s : Fin k, ((⟪ξ s, H₀ (ξ s)⟫_ℂ).re + δ / 3) := Finset.sum_le_sum fun s _ ↦ hterm s
      _ = (∑ s : Fin k, (⟪ξ s, H₀ (ξ s)⟫_ℂ).re) + (k : ℝ) * (δ / 3) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
      _ ≤ ((τ h).re + δ / 3) * (k : ℝ) + (k : ℝ) * (δ / 3) := by linarith
      _ = ((τ h).re + 2 * δ / 3) * (k : ℝ) := by ring
  have hy_sum : ∑ j : Fin m, ∑ s : Fin k,
      ‖τ.toGNS (u j * a s - ∑ r : Fin k, lam j r s • a r)‖ ^ 2 ≤ (3 * η / 16) * (k : ℝ) := by
    let y : Fin m → Fin k → B := fun j s ↦ u j * a s - ∑ r : Fin k, lam j r s • a r
    have hterm : ∀ j s, ‖τ.toGNS (y j s)‖ ^ 2 ≤
        2 * ‖U j (ξ s) - ∑ r : Fin k, lam j r s • ξ r‖ ^ 2 + 2 * ((1 + (k : ℝ)) * ρ) ^ 2 :=
      fun j s ↦ by
        have hvec : τ.toGNS (y j s) =
            U j (τ.toGNS (a s)) - ∑ r : Fin k, lam j r s • τ.toGNS (a r) := by
          dsimp only [y, U]
          rw [map_sub, map_sum, gnsStarAlgHom_apply_toGNS]
          congr 1; exact Finset.sum_congr rfl fun r _ ↦ map_smul τ.toGNS _ _
        have hdiff : ‖τ.toGNS (y j s) - (U j (ξ s) - ∑ r : Fin k, lam j r s • ξ r)‖ ≤
            (1 + (k : ℝ)) * ρ := by
          rw [hvec]
          have hrearr : U j (τ.toGNS (a s)) - ∑ r : Fin k, lam j r s • τ.toGNS (a r) -
              (U j (ξ s) - ∑ r : Fin k, lam j r s • ξ r) =
              U j (τ.toGNS (a s) - ξ s) +
                ∑ r : Fin k, (-lam j r s) • (τ.toGNS (a r) - ξ r) := by
            rw [map_sub]
            simp only [neg_smul, smul_sub, Finset.sum_neg_distrib, Finset.sum_sub_distrib]; abel
          rw [hrearr]
          calc ‖U j (τ.toGNS (a s) - ξ s) + ∑ r : Fin k, (-lam j r s) • (τ.toGNS (a r) - ξ r)‖
              ≤ ‖U j (τ.toGNS (a s) - ξ s)‖ +
                  ‖∑ r : Fin k, (-lam j r s) • (τ.toGNS (a r) - ξ r)‖ := norm_add_le _ _
            _ ≤ ‖U j‖ * ‖τ.toGNS (a s) - ξ s‖ +
                  ∑ r : Fin k, ‖(-lam j r s) • (τ.toGNS (a r) - ξ r)‖ :=
                add_le_add ((U j).le_opNorm _) (norm_sum_le _ _)
            _ ≤ 1 * ρ + ∑ _r : Fin k, ρ := by
                refine add_le_add
                  (mul_le_mul (hU_norm j) (ha_close s).le (norm_nonneg _) zero_le_one)
                  (Finset.sum_le_sum fun r _ ↦ ?_)
                rw [norm_smul, norm_neg]
                calc ‖lam j r s‖ * ‖τ.toGNS (a r) - ξ r‖ ≤ 1 * ρ :=
                      mul_le_mul (hlam_le1 j r s) (ha_close r).le (norm_nonneg _) zero_le_one
                  _ = ρ := one_mul ρ
            _ = (1 + (k : ℝ)) * ρ := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        have htri : ‖τ.toGNS (y j s)‖ ≤
            ‖U j (ξ s) - ∑ r : Fin k, lam j r s • ξ r‖ + (1 + (k : ℝ)) * ρ := by
          calc ‖τ.toGNS (y j s)‖
              = ‖(U j (ξ s) - ∑ r : Fin k, lam j r s • ξ r) +
                  (τ.toGNS (y j s) - (U j (ξ s) - ∑ r : Fin k, lam j r s • ξ r))‖ := by
                rw [add_sub_cancel]
            _ ≤ ‖U j (ξ s) - ∑ r : Fin k, lam j r s • ξ r‖ +
                  ‖τ.toGNS (y j s) - (U j (ξ s) - ∑ r : Fin k, lam j r s • ξ r)‖ := norm_add_le _ _
            _ ≤ _ := by linarith
        nlinarith [norm_nonneg (τ.toGNS (y j s)),
          norm_nonneg (U j (ξ s) - ∑ r : Fin k, lam j r s • ξ r),
          mul_nonneg (show 0 ≤ 1 + (k : ℝ) by positivity) hρ_pos.le,
          sq_nonneg (‖U j (ξ s) - ∑ r : Fin k, lam j r s • ξ r‖ - (1 + (k : ℝ)) * ρ)]
    have hρ_err : 2 * (m : ℝ) * ((1 + (k : ℝ)) * ρ) ^ 2 ≤ η / 16 := by
      have h1 : ρ ≤ Real.sqrt (η / (32 * ((m : ℝ) + 1))) / (1 + (k : ℝ)) :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      have h2 : (1 + (k : ℝ)) * ρ ≤ Real.sqrt (η / (32 * ((m : ℝ) + 1))) := by
        have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 + (k : ℝ) by positivity)
        rwa [mul_div_cancel₀ _ (show (1 + (k : ℝ)) ≠ 0 by positivity)] at this
      have h3 : ((1 + (k : ℝ)) * ρ) ^ 2 ≤ η / (32 * ((m : ℝ) + 1)) := by
        have hsq := pow_le_pow_left₀ (by positivity) h2 2
        rwa [Real.sq_sqrt (by positivity)] at hsq
      calc 2 * (m : ℝ) * ((1 + (k : ℝ)) * ρ) ^ 2
          ≤ 2 * ((m : ℝ) + 1) * (η / (32 * ((m : ℝ) + 1))) :=
            mul_le_mul (by linarith) h3 (sq_nonneg _) (by positivity)
        _ = η / 16 := by
            have hne : ((m : ℝ) + 1) ≠ 0 := by positivity
            field_simp; ring
    calc ∑ j : Fin m, ∑ s : Fin k, ‖τ.toGNS (y j s)‖ ^ 2
        ≤ ∑ j : Fin m, ∑ s : Fin k,
            (2 * ‖U j (ξ s) - ∑ r : Fin k, lam j r s • ξ r‖ ^ 2 +
              2 * ((1 + (k : ℝ)) * ρ) ^ 2) :=
          Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun s _ ↦ hterm j s
      _ = 2 * (∑ j : Fin m, ∑ s : Fin k, ‖U j (ξ s) - ∑ r : Fin k, lam j r s • ξ r‖ ^ 2) +
            (k : ℝ) * (2 * (m : ℝ) * ((1 + (k : ℝ)) * ρ) ^ 2) := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ 2 * ((η / 16) * (k : ℝ)) + (k : ℝ) * (η / 16) := by
          have h2 := mul_le_mul_of_nonneg_left hρ_err hk_posR.le; linarith
      _ = (3 * η / 16) * (k : ℝ) := by ring
  exact ⟨a, θ, ρ, hθ_pos, hθ_le1, hρ_pos, hlam_le1, hθ_eta, hθ_delta, hρ_theta, ha_inner, ha_H,
    by simpa only [norm_toGNS_sq_eq_re] using hy_sum⟩

/-- Abstract Steps 1–2: from a hypertrace `Φ` on `B(τ.GNS)` to an almost-orthonormal family
`a : Fin k → B` and matrix coefficients `lam`. -/
private lemma quantized_folner_from_hypertrace (τ : B →ₚ[ℂ] ℂ)
    {Φ : (τ.GNS →L[ℂ] τ.GNS) →ₚ[ℂ] ℂ} (hΦ1 : Φ 1 = 1)
    (hΦ_tr : ∀ x : B, Φ (τ.gnsStarAlgHom x) = τ x)
    (hΦ_comm : ∀ (x : B) (S : τ.GNS →L[ℂ] τ.GNS),
      Φ (τ.gnsStarAlgHom x * S) = Φ (S * τ.gnsStarAlgHom x))
    {m : ℕ} {u : Fin m → B} (hu : ∀ j, star (u j) * u j = 1 ∧ u j * star (u j) = 1)
    (h1B : ‖(1 : B)‖ ≤ 1) {h : B} (hh : 0 ≤ h) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∃ (k : ℕ) (a : Fin k → B) (lam : Fin m → Fin k → Fin k → ℂ) (θ ρ : ℝ),
      0 < k ∧ (∀ j, ‖u j‖ ≤ 1) ∧ 0 < θ ∧ θ ≤ 1 ∧ (∀ j r s, ‖lam j r s‖ ≤ 1) ∧
      ((m : ℝ) + 1) * ((1 + (k : ℝ) ^ 2) * θ) ^ 2 ≤ η / 16 ∧
      3 * (‖h‖ + 1) * θ ≤ δ / 6 ∧ 2 * (k : ℝ) ^ 2 * (3 * ρ) ^ 2 ≤ θ ^ 2 * (k : ℝ) / 2 ∧
      (∀ r s, ‖τ (star (a r) * a s) - (if r = s then 1 else 0)‖ ≤ 3 * ρ) ∧
      (∑ s : Fin k, (τ (star (a s) * h * a s)).re ≤ ((τ h).re + 2 * δ / 3) * (k : ℝ)) ∧
      (∑ j : Fin m, ∑ s : Fin k,
        (τ (star (u j * a s - ∑ r : Fin k, lam j r s • a r) *
          (u j * a s - ∑ r : Fin k, lam j r s • a r))).re ≤ (3 * η / 16) * (k : ℝ)) := by
  have hU_all := fun j ↦ gnsStarAlgHom_unitary_and_norm τ (hu j) h1B
  obtain ⟨k, ξ, hk_pos, hξ_on, hξ_H, hξ_def⟩ :=
    exists_folner_orthonormal_family (fun j ↦ τ.gnsStarAlgHom (u j))
      (fun j ↦ ⟨(hU_all j).1, (hU_all j).2.1⟩) (τ.gnsStarAlgHom h)
      (map_nonneg τ.gnsStarAlgHom hh) Φ hΦ1 (fun j S ↦ hΦ_comm (u j) S)
      (div_pos hδ (by norm_num : (0 : ℝ) < 3)) (div_pos hη (by norm_num : (0 : ℝ) < 16))
  rw [hΦ_tr h] at hξ_H
  obtain ⟨a, θ, ρ, hθ_pos, hθ_le1, _, hlam_le1, hθ_eta, hθ_delta, hρ_theta, ha_inner, ha_H,
    hy_sum⟩ := quantized_folner_approx τ hk_pos (fun j ↦ (hU_all j).2.2.2) hξ_on hδ hη hξ_H hξ_def
  exact ⟨k, a, _, θ, ρ, hk_pos, fun j ↦ (hU_all j).2.2.1, hθ_pos, hθ_le1, hlam_le1, hθ_eta,
    hθ_delta, hρ_theta, ha_inner, ha_H, hy_sum⟩

end AbstractCStarQuantization
end VonNeumannAlgebra

namespace PaperLib.VonNeumannAlgebra
open _root_.VonNeumannAlgebra

/-- Abstract $L^2$ contractive unitary polar-completion estimate on a projection `p`:
`‖(V - X) * p‖₂² ≤ Re τ(p * (1 - X* X) * p)`. -/
lemma unitary_polar_completion_norm_le {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {τ : A →ₚ[ℂ] ℂ} {one X V B S p : A}
    (h1_star : star one = one) (h1_mul : ∀ x : A, one * x = x) (hmul_1 : ∀ x : A, x * one = x)
    (hB_nn : 0 ≤ B) (hB_le1 : B ≤ one) (hB_sq : B * B = star X * X)
    (hS_nn : 0 ≤ S) (hS_sq : S * S = B)
    (hV_src : star V * V = one) (hVB : V * B = X) (hp : IsStarProjection p) :
    ‖τ.toGNS ((V - X) * p)‖ ^ 2 ≤ (τ (p * (one - star X * X) * p)).re := by
  have hB_sa : IsSelfAdjoint B := hB_nn.isSelfAdjoint
  have hS_sa : IsSelfAdjoint S := hS_nn.isSelfAdjoint
  have hSA : S * B * S = B * B := by
    calc S * B * S = S * (S * S) * S := by rw [hS_sq]
      _ = (S * S) * (S * S) := by simp only [mul_assoc]
      _ = B * B := by rw [hS_sq]
  have hdiff_nn : 0 ≤ (one - star X * X) - (one - B) * (one - B) := by
    have hdiff : (one - star X * X) - (one - B) * (one - B) =
        (2 : ℝ) • (star S * (one - B) * S) := by
      rw [← hB_sq, hS_sa.star_eq, two_smul]
      have h1 : (one - B) * (one - B) = one - B - B + B * B := by
        simp only [sub_mul, mul_sub, h1_mul, hmul_1]; abel
      have h2 : S * (one - B) * S = B - B * B := by rw [mul_sub, sub_mul, hmul_1, hS_sq, hSA]
      rw [h1, h2]; abel
    rw [hdiff]
    exact smul_nonneg (by positivity) (star_left_conjugate_nonneg (sub_nonneg.mpr hB_le1) S)
  have hconj : 0 ≤ p * (one - star X * X) * p - p * ((one - B) * (one - B)) * p := by
    simpa only [hp.isSelfAdjoint.star_eq, mul_sub, sub_mul] using
      star_left_conjugate_nonneg hdiff_nn p
  have hVX : V - X = V * (one - B) := by rw [mul_sub, hmul_1, hVB]
  rw [norm_toGNS_sq_eq_re_nu, hVX]
  have hlhs : star (V * (one - B) * p) * (V * (one - B) * p) = p * ((one - B) * (one - B)) * p := by
    rw [star_mul, star_mul, hp.isSelfAdjoint.star_eq, star_sub, h1_star, hB_sa.star_eq]
    calc p * ((one - B) * star V) * (V * (one - B) * p)
        = p * (one - B) * (star V * V) * (one - B) * p := by simp only [mul_assoc]
      _ = p * ((one - B) * (one - B)) * p := by rw [hV_src, hmul_1]; simp only [mul_assoc]
  rw [hlhs]
  have hnn := map_nonneg τ hconj; rw [map_sub] at hnn
  have hre := (Complex.nonneg_iff.mp hnn).1; rw [Complex.sub_re] at hre; linarith

/-- Polar decomposition identities in a concrete von Neumann algebra `M`. -/
lemma polar_factor_basic {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {M : VonNeumannAlgebra H} (X : M) :
    ∃ W B : M,
      0 ≤ B ∧ IsSelfAdjoint B ∧ B * B = star X * X ∧
      (B : H →L[ℂ] H) = X.val.modulus ∧ (W : H →L[ℂ] H) = X.val.polarFactor ∧
      W * B = X ∧ IsStarProjection (star W * W) ∧ IsStarProjection (W * star W) ∧
      (star W * W) * B = B ∧ W * (star W * W) = W ∧ star W * (W * star W) = star W := by
  let T : H →L[ℂ] H := X.val; let W : M := ⟨T.polarFactor, M.polarFactor_mem X.property⟩
  let B : M := CFC.sqrt (star X * X); have hB_nn : 0 ≤ B := CFC.sqrt_nonneg (star X * X)
  have hB_sa : IsSelfAdjoint B := hB_nn.isSelfAdjoint
  have hB_sq : B * B = star X * X := CFC.sqrt_mul_sqrt_self (star X * X) (star_mul_self_nonneg X)
  have hB_eq : (B : H →L[ℂ] H) = T.modulus := by
    have h1 : (B : H →L[ℂ] H) * (B : H →L[ℂ] H) = T.modulus * T.modulus :=
      (congrArg Subtype.val hB_sq).trans T.modulus_comp_modulus.symm
    exact (CFC.mul_self_eq_mul_self_iff (B : H →L[ℂ] H) T.modulus
      (Subtype.coe_le_coe.mpr hB_nn) T.modulus_nonneg).mp h1
  have hWB : W * B = X := by
    apply Subtype.ext; change T.polarFactor ∘L (B : H →L[ℂ] H) = T
    rw [hB_eq]; exact T.polarFactor_comp_modulus
  have hW_src : IsStarProjection (star W * W) :=
    let hpi := T.isPartialIsometry_polarFactor.isStarProjection_adjoint_comp_self
    ⟨Subtype.ext hpi.isIdempotentElem, Subtype.ext hpi.isSelfAdjoint⟩
  have hW_rng : IsStarProjection (W * star W) :=
    let hpi := T.isPartialIsometry_polarFactor.isStarProjection_comp_adjoint
    ⟨Subtype.ext hpi.isIdempotentElem, Subtype.ext hpi.isSelfAdjoint⟩
  have hW_src_B : (star W * W) * B = B := by
    have hB_src : B * (star W * W) = B := by
      apply Subtype.ext; ext ξ
      change (B : H →L[ℂ] H) ((T.polarFactor.adjoint ∘L T.polarFactor) ξ) = (B : H →L[ℂ] H) ξ
      rw [hB_eq, T.adjoint_polarFactor_comp_polarFactor]
      have h0 : T.modulus (ξ - T.kerᗮ.starProjection ξ) = 0 := by
        change ξ - T.kerᗮ.starProjection ξ ∈ T.modulus.ker; rw [T.ker_modulus]
        have horth := Submodule.sub_starProjection_mem_orthogonal (K := T.kerᗮ) ξ
        rwa [Submodule.orthogonal_orthogonal] at horth
      rw [map_sub, sub_eq_zero] at h0; exact h0.symm
    have h := congrArg star hB_src
    rwa [star_mul, hW_src.isSelfAdjoint.star_eq, hB_sa.star_eq] at h
  have hW_pi : W * (star W * W) = W := Subtype.ext T.isPartialIsometry_polarFactor.comp_adjoint_comp
  have hstarW_rng : star W * (W * star W) = star W := by
    simpa only [star_mul, star_star, mul_assoc] using congrArg star hW_pi
  exact ⟨W, B, hB_nn, hB_sa, hB_sq, hB_eq, rfl, hWB, hW_src, hW_rng, hW_src_B, hW_pi, hstarW_rng⟩

end PaperLib.VonNeumannAlgebra
namespace VonNeumannAlgebra

section PolarCompletion

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : VonNeumannAlgebra H}

/-- **Polar isometry completion on a projection $Q$**: if $X \in M$ satisfies $X Q = X$ in a
concrete Type $\mathrm{II}_1$ factor $(M, D)$ with tracial state $\tau$, then there exists
$V \in M$ with $V^* V = Q$, $V Q = V$, $V V^* \in \mathcal{P}(M)$, $D(V V^*) = D(Q)$, and
$\|V - X\|_2 \le \|X^* X - Q\|_2$. -/
theorem exists_polar_isometry_on_proj {D : M → ℝ≥0∞}
    (hT : StarProjection.IsTypeII1Factor M D) {τ : M →ₚ[ℂ] ℂ}
    {Q X : M} (hQ : IsStarProjection Q) (hXQ : X * Q = X) :
    ∃ V : M, star V * V = Q ∧ V * Q = V ∧ IsStarProjection (V * star V) ∧
      D (V * star V) = D Q ∧
      ‖τ.toGNS (V - X)‖ ≤ ‖τ.toGNS (star X * X - Q)‖ := by
  have hD := hT.2.2.1
  let T : H →L[ℂ] H := X.val
  obtain ⟨W, B, hB_nn, hB_sa, hB_sq, hB_eq, hW_eq, hWB, hW_src, hW_rng, hW_src_B, hW_pi,
    hstarW_rng⟩ := PaperLib.VonNeumannAlgebra.polar_factor_basic X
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
  have hBQ : B * Q = B := by
    have h0 : B * (1 - Q) = 0 := by
      apply Subtype.ext; ext ξ
      change (B : H →L[ℂ] H) ((1 - Q.val) ξ) = 0
      rw [hB_eq]
      have hmem : (1 - Q.val) ξ ∈ T.modulus.ker := T.ker_modulus.symm ▸ hker_sub ξ
      exact hmem
    rw [mul_sub, mul_one, sub_eq_zero] at h0; exact h0.symm
  have hQB : Q * B = B := by
    have h := congrArg star hBQ
    rwa [star_mul, hQ.isSelfAdjoint.star_eq, hB_sa.star_eq] at h
  have hW_le_Q : StarProjection.ProjLe (star W * W) Q := by
    rw [StarProjection.projLe_iff, mul_assoc, hWQ]
  let Qrem : M := Q - star W * W
  have hQrem : IsStarProjection Qrem := projLe_isStarProjection_sub hQ hW_src hW_le_Q
  have hQrem_le_Q : StarProjection.ProjLe Qrem Q := projLe_sub_left hQ hW_src hW_le_Q
  have hW_src_orth : (star W * W) * Qrem = 0 := by
    dsimp only [Qrem]; rw [mul_sub, hW_le_Q.mul_eq, hW_src.isIdempotentElem.eq, sub_self]
  have hD_eq_src_rng : D (star W * W) = D (W * star W) :=
    hD.congr_of_murrayVonNeumannEquiv hW_src hW_rng
      (StarProjection.murrayVonNeumannEquiv_iff.mpr ⟨W, rfl, rfl⟩)
  have hD_Qrem_le : D Qrem ≤ D (1 - W * star W) := by
    have hDQ_le1 : D Q ≤ 1 := by
      have hm : D Q ∈ StarProjection.dimensionRange M D :=
        StarProjection.mem_dimensionRange_iff.mpr ⟨Q, hQ, rfl⟩
      rwa [hT.2.2.2, StarProjection.mem_typeII1Range_iff] at hm
    have hsum1 : D (star W * W) + D Qrem = D Q := by
      rw [← hD.map_add_of_mul_eq_zero hW_src hQrem hW_src_orth]
      congr 1; dsimp only [Qrem]; abel
    have hsum2 : D (W * star W) + D (1 - W * star W) = 1 := by
      have horth : (W * star W) * (1 - W * star W) = 0 := by
        rw [mul_sub, mul_one, hW_rng.isIdempotentElem.eq, sub_self]
      rw [← hD.map_add_of_mul_eq_zero hW_rng hW_rng.one_sub horth, add_sub_cancel,
        hT.apply_one_eq_one]
    have hne : D (star W * W) ≠ ⊤ := by
      have hle : D (star W * W) ≤ 1 := by rw [← hsum1] at hDQ_le1; exact le_self_add.trans hDQ_le1
      exact (hle.trans_lt ENNReal.one_lt_top).ne
    have hadd_le : D (star W * W) + D Qrem ≤ D (star W * W) + D (1 - W * star W) := by
      rw [hsum1, hD_eq_src_rng, hsum2]; exact hDQ_le1
    exact (ENNReal.add_le_add_iff_left hne).mp hadd_le
  obtain ⟨R, hRp, hR_le, hDR⟩ := exists_projLe_with_dimension hT hW_rng.one_sub hD_Qrem_le
  obtain ⟨W', hW'_star, hW'_mul, hW'_left, hW'_right⟩ :=
    exists_partialIsometry_of_dimension_eq hT hQrem hRp hDR.symm
  let V : M := W + W'
  have hWR_orth : (W * star W) * R = 0 := by
    have h1 : (W * star W) * (1 - W * star W) = 0 := by
      rw [mul_sub, mul_one, hW_rng.isIdempotentElem.eq, sub_self]
    calc (W * star W) * R = (W * star W) * ((1 - W * star W) * R) := by
          rw [hR_le.mul_eq_right hRp hW_rng.one_sub]
      _ = ((W * star W) * (1 - W * star W)) * R := by simp only [mul_assoc]
      _ = 0 := by rw [h1, zero_mul]
  have hWW'_star : star W * W' = 0 := by
    calc star W * W' = (star W * (W * star W)) * (R * W') := by rw [hstarW_rng, hW'_left]
      _ = star W * ((W * star W) * R) * W' := by simp only [mul_assoc]
      _ = 0 := by rw [hWR_orth, mul_zero, zero_mul]
  have hW'W_star : star W' * W = 0 := by simpa [star_mul] using congrArg star hWW'_star
  have hV_star_V : star V * V = Q := by
    dsimp only [V]
    rw [star_add, add_mul, mul_add, mul_add, hWW'_star, hW'W_star, hW'_star, add_zero, zero_add]
    dsimp only [Qrem]; abel
  have hVQ : V * Q = V := by
    dsimp only [V]; rw [add_mul, hWQ, ← hW'_right, mul_assoc, hQrem_le_Q.mul_eq]
  have hW_W'_mul : W * star W' = 0 := by
    have hstarW'_Qrem : Qrem * star W' = star W' := by
      have h := congrArg star hW'_right
      rwa [star_mul, hQrem.isSelfAdjoint.star_eq] at h
    calc W * star W' = (W * (star W * W)) * (Qrem * star W') := by rw [hW_pi, hstarW'_Qrem]
      _ = W * ((star W * W) * Qrem) * star W' := by simp only [mul_assoc]
      _ = 0 := by rw [hW_src_orth, mul_zero, zero_mul]
  have hW'_W_mul : W' * star W = 0 := by simpa [star_mul] using congrArg star hW_W'_mul
  have hV_rng : IsStarProjection (V * star V) := by
    have hmul : V * star V = W * star W + R := by
      dsimp only [V]
      rw [star_add, add_mul, mul_add, mul_add, hW_W'_mul, hW'_W_mul, hW'_mul, add_zero, zero_add]
    rw [hmul]; exact isStarProjection_add hW_rng hRp hWR_orth
  have hDV_rng : D (V * star V) = D Q :=
    (hD.congr_of_murrayVonNeumannEquiv hQ hV_rng
      (StarProjection.murrayVonNeumannEquiv_iff.mpr ⟨V, hV_star_V, rfl⟩)).symm
  have hVB : V * B = X := by
    have hQremB : Qrem * B = 0 := by dsimp only [Qrem]; rw [sub_mul, hQB, hW_src_B, sub_self]
    have hW'B : W' * B = 0 := by
      calc W' * B = (W' * Qrem) * B := by rw [hW'_right]
        _ = W' * (Qrem * B) := by rw [mul_assoc]
        _ = 0 := by rw [hQremB, mul_zero]
    dsimp only [V]; rw [add_mul, hWB, hW'B, add_zero]
  exact ⟨V, hV_star_V, hVQ, hV_rng, hDV_rng,
    polar_isometry_on_proj_norm_le hQ hB_nn hB_sq hBQ hQB hV_star_V hVQ hVB⟩

/-- **Unitary polar completion for contractions**: in a concrete Type $\mathrm{II}_1$ factor
$(M, D)$ with tracial state $\tau$, every contraction $X \in M$ ($\|X\| \le 1$) admits a unitary
$V \in M$ ($V^* V = 1$ and $V V^* = 1$) with $\|V - X\|_2^2 \le \mathrm{Re}\,\tau(1 - X^* X)$
and moreover for every projection $p \in \mathcal{P}(M)$,
$\|(V - X) p\|_2^2 \le \mathrm{Re}\,\tau(p (1 - X^* X) p)$. -/
theorem exists_unitary_polar_completion {D : M → ℝ≥0∞}
    (hT : StarProjection.IsTypeII1Factor M D) {τ : M →ₚ[ℂ] ℂ}
    {X : M} (hX : ‖X‖ ≤ 1) :
    ∃ V : M, star V * V = 1 ∧ V * star V = 1 ∧
      ∀ p : M, IsStarProjection p →
        ‖τ.toGNS ((V - X) * p)‖ ^ 2 ≤ (τ (p * (1 - star X * X) * p)).re := by
  have hD := hT.2.2.1
  obtain ⟨W, B, hB_nn, _, hB_sq, hB_eq, _, hWB, hW_src, hW_rng, hW_src_B, hW_pi, hstarW_rng⟩ :=
    PaperLib.VonNeumannAlgebra.polar_factor_basic X
  have hB_le1 : B ≤ 1 := by
    have hnormB : ‖B‖ ≤ 1 := by
      have h1 : ‖B‖ = ‖(B : H →L[ℂ] H)‖ := rfl
      rw [h1, hB_eq, X.val.norm_modulus]; exact hX
    calc B ≤ ((‖B‖ : ℝ) : ℂ) • (1 : M) := le_norm_smul_one_of_nonneg hB_nn
      _ ≤ ((1 : ℝ) : ℂ) • (1 : M) :=
          smul_le_smul_of_nonneg hnormB (isStarProjection_nonneg isStarProjection_one_mem)
      _ = 1 := by simp
  have hD_comp : D (1 - star W * W) = D (1 - W * star W) := by
    have h1 : D (star W * W) = D (W * star W) :=
      hD.congr_of_murrayVonNeumannEquiv hW_src hW_rng
        (StarProjection.murrayVonNeumannEquiv_iff.mpr ⟨W, rfl, rfl⟩)
    have h2 : D (star W * W) + D (1 - star W * W) = 1 := by
      have ho : (star W * W) * (1 - star W * W) = 0 := by
        rw [mul_sub, mul_one, hW_src.isIdempotentElem.eq, sub_self]
      rw [← hD.map_add_of_mul_eq_zero hW_src hW_src.one_sub ho, add_sub_cancel,
        hT.apply_one_eq_one]
    have h3 : D (W * star W) + D (1 - W * star W) = 1 := by
      have ho : (W * star W) * (1 - W * star W) = 0 := by
        rw [mul_sub, mul_one, hW_rng.isIdempotentElem.eq, sub_self]
      rw [← hD.map_add_of_mul_eq_zero hW_rng hW_rng.one_sub ho, add_sub_cancel,
        hT.apply_one_eq_one]
    have hne : D (star W * W) ≠ ⊤ := by
      have hm : D (star W * W) ∈ StarProjection.dimensionRange M D :=
        StarProjection.mem_dimensionRange_iff.mpr ⟨star W * W, hW_src, rfl⟩
      rw [hT.2.2.2, StarProjection.mem_typeII1Range_iff] at hm
      exact (hm.trans_lt ENNReal.one_lt_top).ne
    exact (ENNReal.add_right_inj hne).mp (h2.trans (h1 ▸ h3.symm))
  obtain ⟨W', hW'_star, hW'_mul, hW'_left, hW'_right⟩ :=
    exists_partialIsometry_of_dimension_eq hT hW_src.one_sub hW_rng.one_sub hD_comp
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
    PaperLib.VonNeumannAlgebra.unitary_polar_completion_norm_le (one := (1 : M)) (star_one M)
      one_mul mul_one hB_nn hB_le1 hB_sq (CFC.sqrt_nonneg B) (CFC.sqrt_mul_sqrt_self B hB_nn)
      hV_star_V hVB hp⟩

end PolarCompletion

section SingleProjectionQuantization

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : VonNeumannAlgebra H}

private lemma norm_toGNS_mul_left_local (τ : M →ₚ[ℂ] ℂ) (x y : M) :
    ‖τ.toGNS (x * y)‖ ≤ ‖x‖ * ‖τ.toGNS y‖ :=
  norm_toGNS_mul_left_abs τ (one := (1 : M))
    (fun z ↦ by
      have h := le_norm_smul_one_of_nonneg (star_mul_self_nonneg z)
      rwa [CStarRing.norm_star_mul_self, ← sq] at h) one_mul x y

/-- **Popa's single-projection quantization lemma**: in an injective concrete Type $\mathrm{II}_1$
factor $(M, D)$ with unique tracial state $\tau$, given unitaries $u_0, \dots, u_{m-1} \in M$,
a positive element $h \in M$, and tolerances $\delta, \eta, \tau_{\max} > 0$, there exist a
nonzero projection $p \in \mathcal{P}(M)$ with $\tau(p) \le \tau_{\max}$, a finite matrix unit
system $\{e_{rs}\}_{r, s < k}$ summing to $p$, and elements $b_j \in \mathrm{span}\{e_{rs}\}$
such that $\sum_j \|u_j p - b_j\|_2^2 \le \eta \tau(p)$ and
$\mathrm{Re}\,\tau(p h p) \le (\mathrm{Re}\,\tau(h) + \delta) \tau(p)$. -/
theorem exists_quantized_matrix_subalgebra {D : M → ℝ≥0∞}
    (hM : M.IsInjective) (hT : StarProjection.IsTypeII1Factor M D)
    {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState)
    (hτ_proj : ∀ p : M, IsStarProjection p → τ p = ((D p).toReal : ℂ))
    {m : ℕ} (u : Fin m → M) (hu : ∀ j, star (u j) * u j = 1 ∧ u j * star (u j) = 1)
    {h : M} (hh : 0 ≤ h) {δ η τ_max : ℝ} (hδ : 0 < δ) (hη : 0 < η) (hτ_max : 0 < τ_max) :
    ∃ (p : M) (k : ℕ) (e : Fin k → Fin k → M) (b : Fin m → M),
      IsStarProjection p ∧ 0 < (τ p).re ∧ (τ p).re ≤ τ_max ∧ 0 < k ∧
      (∀ r s, star (e r s) = e s r) ∧
      (∀ r s t w, e r s * e t w = if s = t then e r w else 0) ∧
      (∑ r : Fin k, e r r = p) ∧
      (∀ j, ∃ c : Fin k → Fin k → ℂ, b j = ∑ r : Fin k, ∑ s : Fin k, c r s • e r s) ∧
      (∑ j : Fin m, ‖τ.toGNS (u j * p - b j)‖ ^ 2 ≤ η * (τ p).re) ∧
      ((τ (p * h * p)).re ≤ ((τ h).re + δ) * (τ p).re) := by
  -- Steps 1–2: Hypertrace, Følner orthonormal family, and approximation in `M`
  obtain ⟨Φ, hΦ1, hΦ_tr, hΦ_comm⟩ := exists_hypertrace_of_isInjective hM hT hτ hτ_proj
  obtain ⟨k, a, lam, θ, ρ, hk_pos, hu_norm, hθ_pos, hθ_le1, hlam_le1, hθ_eta, hθ_delta, hρ_theta,
    ha_inner, ha_H, hy_sum⟩ :=
    quantized_folner_from_hypertrace τ hΦ1 hΦ_tr hΦ_comm hu ContinuousLinearMap.norm_id_le hh hδ hη
  have hk_posR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  let y : Fin m → Fin k → M := fun j s ↦ u j * a s - ∑ r : Fin k, lam j r s • a r
  -- Step 3: Multi-element equal-trace paving
  let ι := (Fin k × Fin k) ⊕ Fin k ⊕ (Fin m × Fin k)
  let d : ℕ := Fintype.card ι
  let eqF : Fin d ≃ ι := (Fintype.equivFin ι).symm
  let F_ι : ι → M := Sum.elim (fun p ↦ star (a p.1) * a p.2)
    (Sum.elim (fun s ↦ star (a s) * h * a s) (fun p ↦ star (y p.1 p.2) * y p.1 p.2))
  let F : Fin d → M := fun i ↦ F_ι (eqF i)
  let ε_p : ℝ := min (θ ^ 2 * (k : ℝ) / 4) (min ((δ * Real.sqrt (k : ℝ) / 6) ^ 2)
    ((η * (k : ℝ) / (16 * Real.sqrt (((m : ℝ) + 1) * (k : ℝ)))) ^ 2))
  obtain ⟨hε_p_pos, hε_theta, hε_y, hε_H⟩ := quantized_eps_bounds (m := m) hk_pos hδ hη hθ_pos
  obtain ⟨q, hqp, hq_pos, hq_le, hq_pave⟩ := exists_paving_projection hT hτ hτ_proj F hε_p_pos
    (lt_min (div_pos hτ_max hk_posR) (inv_pos.mpr hk_posR))
  have hτq_real : τ q = ((τ q).re : ℂ) := by rw [hτ_proj q hqp, Complex.ofReal_re]
  have hDq_toReal : (D q).toReal = (τ q).re := by
    have h1 := congrArg Complex.re (hτ_proj q hqp); simpa using h1.symm
  have hDq_ne_top : D q ≠ ⊤ := by
    have hm : D q ∈ StarProjection.dimensionRange M D :=
      StarProjection.mem_dimensionRange_iff.mpr ⟨q, hqp, rfl⟩
    rw [hT.2.2.2, StarProjection.mem_typeII1Range_iff] at hm
    exact (hm.trans_lt ENNReal.one_lt_top).ne
  have hkDq_le1 : (k : ℝ≥0∞) * D q ≤ D (1 : M) := by
    rw [hT.apply_one_eq_one, ← ENNReal.ofReal_toReal hDq_ne_top, ← ENNReal.ofReal_natCast k,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg k), hDq_toReal]
    refine ENNReal.ofReal_le_one.mpr ?_
    have h1 := mul_le_mul_of_nonneg_left (hq_le.trans (min_le_right _ _)) hk_posR.le
    rwa [mul_inv_cancel₀ hk_posR.ne'] at h1
  -- Step 4: Carve `k` pairwise orthogonal projections `qr` of dimension `D q` summing to `Q`
  obtain ⟨Q, hQp, _, hDQ⟩ := exists_projLe_with_dimension hT isStarProjection_one_mem hkDq_le1
  obtain ⟨qr, hqrp, hqro, hqrD, hqrsum⟩ := exists_equal_partition_of_proj hT k hQp hDQ
  choose v hv_star hv_mul hv_left hv_right using fun r : Fin k ↦
    exists_partialIsometry_of_dimension_eq hT hqp (hqrp r) (hqrD r).symm
  have hvr_qr : ∀ r : Fin k, star (v r) = star (v r) * qr r := fun r ↦ by
    simpa [star_mul, (hqrp r).isSelfAdjoint.star_eq] using congrArg star (hv_left r).symm
  have hv_orth : ∀ r s : Fin k, r ≠ s → star (v r) * v s = 0 := fun r s hrs ↦ by
    calc star (v r) * v s = star (v r) * (qr r * qr s) * v s := by
          rw [← mul_assoc, ← hvr_qr r, mul_assoc, hv_left s]
      _ = 0 := by rw [hqro r s hrs, mul_zero, zero_mul]
  have hQ_sum : ∑ r : Fin k, v r * star (v r) = Q := by simp_rw [hv_mul]; exact hqrsum
  have hQ_τ : (τ Q).re = (k : ℝ) * (τ q).re := by
    rw [hτ_proj Q hQp, hDQ, Complex.ofReal_re, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      hDq_toReal]
  have hQ_pos : 0 < (τ Q).re := hQ_τ ▸ mul_pos hk_posR hq_pos
  have hQ_le_max : (τ Q).re ≤ τ_max := by
    rw [hQ_τ]; have h1 := mul_le_mul_of_nonneg_left (hq_le.trans (min_le_left _ _)) hk_posR.le
    rwa [mul_div_cancel₀ _ hk_posR.ne'] at h1
  -- Step 5: Build `X := ∑ r, a r * star (v r)` and polar-complete to `V`
  let X : M := ∑ r : Fin k, a r * star (v r)
  have hvr_Q : ∀ r : Fin k, star (v r) * Q = star (v r) := fun r ↦ by
    have hle : StarProjection.ProjLe (qr r) Q := hqrsum ▸
      projLe_finset_sum (fun i _ ↦ hqrp i) (fun i _ j _ hij ↦ hqro i j hij) (Finset.mem_univ r)
    calc star (v r) * Q = star (v r) * (qr r * Q) := by rw [← mul_assoc, ← hvr_qr r]
      _ = star (v r) := by rw [hle.mul_eq, ← hvr_qr r]
  have hXQ : X * Q = X := by
    dsimp only [X]; rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [mul_assoc, hvr_Q r]
  obtain ⟨V, hV_star_V, hVQ, hVp, hDVp, hVX_le⟩ :=
    exists_polar_isometry_on_proj hT (τ := τ) hQp hXQ
  let p : M := V * star V
  have hp_τ : (τ p).re = (τ Q).re := by rw [hτ_proj p hVp, hDVp, ← hτ_proj Q hQp]
  have hp_re : (τ p).re = (k : ℝ) * (τ q).re := hp_τ.trans hQ_τ
  obtain ⟨hpave_aa, hpave_H, hpave_y⟩ :=
    sum_triple_split (fun x : ι ↦ ‖τ.toGNS (q * F_ι x * q - τ (F_ι x) • q)‖ ^ 2)
      (fun _ ↦ sq_nonneg _) hq_pave
  -- Steps 6–9: Polar bound, matrix units, unitary defect, and energy bound via abstract helpers
  have hVX_bound : ‖τ.toGNS (V - X)‖ ≤ θ * Real.sqrt (τ p).re :=
    quantized_polar_norm_le hτ.map_mul_comm hk_pos hqp hq_pos hv_star (fun _ ↦ rfl) hv_right
      hv_orth hQ_sum rfl hVX_le hθ_pos hp_re ha_inner hpave_aa hρ_theta hε_theta
  let e : Fin k → Fin k → M := fun r s ↦ V * v r * star (v s) * star V
  obtain ⟨he_star, he_mul, he_sum⟩ :=
    matrixUnits_of_partialIsometries hv_star hv_right hv_orth hvr_Q hQ_sum hV_star_V hVQ
  let b : Fin m → M := fun j ↦ ∑ r : Fin k, ∑ s : Fin k, lam j r s • e r s
  have hml : ∀ x y : M, ‖τ.toGNS (x * y)‖ ≤ ‖x‖ * ‖τ.toGNS y‖ := norm_toGNS_mul_left_local τ
  have hmr : ∀ x y : M, ‖τ.toGNS (x * y)‖ ≤ ‖τ.toGNS x‖ * ‖y‖ :=
    norm_toGNS_mul_right_abs hτ.map_mul_comm hml
  have hdefect : ∑ j : Fin m, ‖τ.toGNS (u j * p - b j)‖ ^ 2 ≤ η * (τ p).re :=
    quantized_unitary_defect_le hτ.map_mul_comm hml hmr hk_pos hqp hQp hq_pos hτq_real hp_re
      hv_star hv_right hv_orth hvr_Q hu_norm hlam_le1 (fun _ _ ↦ rfl)
      hV_star_V hVQ rfl rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) hη hε_p_pos hy_sum hpave_y hVX_bound
      hθ_eta hε_y
  have hH_bound : (τ (p * h * p)).re ≤ ((τ h).re + δ) * (τ p).re :=
    quantized_energy_bound hτ.map_mul_comm hml hk_pos hqp hQp hq_pos hτq_real hp_τ hp_re
      hv_star hv_orth hV_star_V hVQ rfl rfl (add_pos_of_nonneg_of_pos (norm_nonneg h) one_pos)
      (le_add_of_nonneg_right zero_le_one) hθ_pos hθ_le1 hε_p_pos hθ_delta hε_H ha_H hpave_H
      hVX_bound
  exact ⟨p, k, e, b, hVp, hp_τ.symm ▸ hQ_pos, hp_τ.symm ▸ hQ_le_max, hk_pos, he_star, he_mul,
    he_sum, fun j ↦ ⟨lam j, rfl⟩, hdefect, hH_bound⟩

end SingleProjectionQuantization

end VonNeumannAlgebra
