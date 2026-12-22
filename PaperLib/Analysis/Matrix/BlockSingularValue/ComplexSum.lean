module

public import Mathlib.Analysis.Matrix.Order
public import TauCeti.Analysis.InnerProductSpace.FanDominance

import TauCeti.Analysis.InnerProductSpace.SingularValues.Planar
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Ando's Weak Majorization for Complex Combinations of Positive Semidefinite Matrices

This module formalizes Ando's weak majorization theorem for complex linear combinations of
positive operators and positive semidefinite matrices, together with its unitarily invariant
seminorm consequences, its commuting pointwise singular-value specialization, and the explicit
`2 × 2` separation example showing that weak majorization cannot be strengthened to pointwise
singular-value domination.

For positive operators `Sₗ` on a finite-dimensional inner product space `E` and scalars `αₗ`, Ky
Fan's variational characterization reduces bounding the `k`-th Ky Fan sum of `∑ₗ αₗ • Sₗ` to
bounding `‖∑ᵢ ⟪uᵢ, (∑ₗ αₗ • Sₗ) vᵢ⟫‖` over orthonormal tuples `(uᵢ), (vᵢ)` of length `m ≤ k`.
Factoring each positive operator through its symmetric positive square root `Rₗ` (`Rₗ² = Sₗ`) and
applying Cauchy–Schwarz twice (first on `Fin m`, then across `l ∈ s`) bounds this pairing by
`√(∑ᵢ re ⟪uᵢ, P uᵢ⟫) * √(∑ᵢ re ⟪vᵢ, P vᵢ⟫) ≤ K_k(P)` for `P = ∑ₗ ‖αₗ‖ • Sₗ`. Fan dominance then
transfers this weak majorization to every unitarily invariant seminorm.

When `S, T ≥ 0` commute, `(S + i T)ᴴ (S + i T) = S² + T² ≤ (S + T)²` in the Loewner order,
yielding pointwise singular-value domination `σⱼ(S + i T) ≤ σⱼ(S + T)` for every `j : ℕ`. In
general, however, the explicit rank-one matrices `andoSepS = diag(1, 0)` and
`andoSepT = [[1, 1], [1, 1]]` satisfy `σ₀(S + i T) < σ₀(S + T)` and `K₂(S + i T) < K₂(S + T)`
while reversing strictly at the second singular value: `σ₁(S + T) < σ₁(S + i T)`. Perturbing by a
small multiple of the identity yields strictly positive definite `2 × 2` witnesses with the same
second-singular-value reversal.

## Main declarations

- **Operator-level weak majorization (`LinearMap`)**:
  `LinearMap.kyFanSum_sum_smul_le_of_isPositive`,
  `LinearMap.isWeaklyMajorizedBy_singularValues_sum_smul_of_isPositive`,
  `LinearMap.kyFanSum_smul_add_smul_le_of_isPositive`,
  `LinearMap.kyFanSum_add_I_smul_le_of_isPositive`,
  `LinearMap.kyFanSum_sub_I_smul_le_of_isPositive`,
  `LinearMap.singularValues_zero_add_I_smul_le_of_isPositive`,
  `LinearMap.singularValues_zero_sub_I_smul_le_of_isPositive`,
  `LinearMap.norm_toContinuousLinearMap_add_I_smul_le_of_isPositive`,
  `LinearMap.IsPositive.comp_of_commute`.
- **Unitarily invariant seminorm domination (`TauCeti.UnitarilyInvariantSeminorm`)**:
  `TauCeti.UnitarilyInvariantSeminorm.map_sum_smul_le_of_isPositive`,
  `TauCeti.UnitarilyInvariantSeminorm.map_smul_add_smul_le_of_isPositive`,
  `TauCeti.UnitarilyInvariantSeminorm.map_add_I_smul_le_of_isPositive`,
  `TauCeti.UnitarilyInvariantSeminorm.map_sub_I_smul_le_of_isPositive`,
  `TauCeti.UnitarilyInvariantSeminorm.map_toEuclideanLin_sum_smul_le_of_posSemidef`,
  `TauCeti.UnitarilyInvariantSeminorm.map_toEuclideanLin_smul_add_smul_le_of_posSemidef`,
  `TauCeti.UnitarilyInvariantSeminorm.map_toEuclideanLin_add_I_smul_le_of_posSemidef`,
  `TauCeti.UnitarilyInvariantSeminorm.map_toEuclideanLin_sub_I_smul_le_of_posSemidef`.
- **Matrix weak majorization, operator norm, and commuting specialization (`Matrix`)**:
  `Matrix.kyFanSum_toEuclideanLin_sum_smul_le_of_posSemidef`,
  `Matrix.isWeaklyMajorizedBy_singularValues_sum_smul_of_posSemidef`,
  `Matrix.kyFanSum_toEuclideanLin_smul_add_smul_le_of_posSemidef`,
  `Matrix.isWeaklyMajorizedBy_singularValues_smul_add_smul_of_posSemidef`,
  `Matrix.singularValues_zero_toEuclideanLin_sum_smul_le_of_posSemidef`,
  `Matrix.singularValues_zero_toEuclideanLin_smul_add_smul_le_of_posSemidef`,
  `Matrix.kyFanSum_toEuclideanLin_add_I_smul_le_of_posSemidef`,
  `Matrix.kyFanSum_toEuclideanLin_sub_I_smul_le_of_posSemidef`,
  `Matrix.isWeaklyMajorizedBy_singularValues_add_I_smul_of_posSemidef`,
  `Matrix.isWeaklyMajorizedBy_singularValues_sub_I_smul_of_posSemidef`,
  `Matrix.singularValues_zero_toEuclideanLin_add_I_smul_le_of_posSemidef`,
  `Matrix.singularValues_zero_toEuclideanLin_sub_I_smul_le_of_posSemidef`,
  `Matrix.l2_opNorm_sum_smul_le_of_posSemidef`,
  `Matrix.l2_opNorm_smul_add_smul_le_of_posSemidef`,
  `Matrix.l2_opNorm_add_I_smul_le_of_posSemidef`,
  `Matrix.l2_opNorm_sub_I_smul_le_of_posSemidef`,
  `Matrix.PosSemidef.mul_of_commute`,
  `Matrix.conjTranspose_mul_self_add_I_smul_of_commute`,
  `Matrix.sq_add_sq_le_add_sq_of_posSemidef_of_commute`,
  `Matrix.singularValues_toEuclideanLin_add_I_smul_le_of_commute`,
  `Matrix.singularValues_toEuclideanLin_sub_I_smul_le_of_commute`,
  `Matrix.singularValues_toEuclideanLin_smul_add_smul_le_of_commute`.
- **`2 × 2` separation between weak majorization and pointwise singular values (`Matrix`)**:
  `Matrix.andoSepS`, `Matrix.andoSepT`,
  `Matrix.posSemidef_andoSepS`, `Matrix.posSemidef_andoSepT`,
  `Matrix.singularValues_toEuclideanLin_andoSep_add_zero`,
  `Matrix.singularValues_toEuclideanLin_andoSep_add_one`,
  `Matrix.singularValues_toEuclideanLin_andoSep_add_I_smul_zero`,
  `Matrix.singularValues_toEuclideanLin_andoSep_add_I_smul_one`,
  `Matrix.singularValues_zero_andoSep_add_I_smul_lt`,
  `Matrix.kyFanSum_two_andoSep_add_I_smul_lt`,
  `Matrix.singularValues_one_andoSep_add_lt`,
  `Matrix.not_forall_posSemidef_singularValues_add_I_smul_le`,
  `Matrix.exists_posDef_singularValues_one_add_lt_add_I_smul`.

## References

* Mohammad Sababheh, Hamid Reza Moradi, *New Orders Among Hilbert Space Operators*,
  arXiv:2212.06382 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Module
open scoped InnerProductSpace ComplexOrder MatrixOrder

/-! ### Operator-Level Ando Weak Majorization -/

namespace LinearMap

section OperatorAndo

variable {𝕜 E : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]

/-- Cauchy–Schwarz bound for the Frobenius pairing of a positive operator on two families of
vectors: `‖∑ i, ⟪u i, T (v i)⟫‖ ≤ √(∑ i, re ⟪u i, T (u i)⟫) * √(∑ i, re ⟪v i, T (v i)⟫)`. -/
private lemma norm_sum_inner_le_sqrt_mul_sqrt_of_isPositive {ι : Type*} [Fintype ι]
    {T : E →ₗ[𝕜] E} (hT : T.IsPositive) (u v : ι → E) :
    ‖∑ i, ⟪u i, T (v i)⟫_𝕜‖ ≤
      √(∑ i, RCLike.re ⟪u i, T (u i)⟫_𝕜) * √(∑ i, RCLike.re ⟪v i, T (v i)⟫_𝕜) := by
  let R := hT.sqrt
  have hR_inner (x y : E) : ⟪x, T y⟫_𝕜 = ⟪R x, R y⟫_𝕜 := by
    calc ⟪x, T y⟫_𝕜 = ⟪x, (R ∘ₗ R) y⟫_𝕜 := by rw [hT.sqrt_sq]
      _ = ⟪R x, R y⟫_𝕜 := by rw [comp_apply, (hT.sqrt_isSymmetric x (R y)).symm]
  have hR_norm_sq (x : E) : ‖R x‖ ^ 2 = RCLike.re ⟪x, T x⟫_𝕜 := by
    rw [hT.norm_sqrt_apply_sq x, inner_re_symm]
  calc ‖∑ i, ⟪u i, T (v i)⟫_𝕜‖
      = ‖∑ i, ⟪R (u i), R (v i)⟫_𝕜‖ := by simp_rw [hR_inner]
    _ ≤ ∑ i, ‖⟪R (u i), R (v i)⟫_𝕜‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖R (u i)‖ * ‖R (v i)‖ := Finset.sum_le_sum fun i _ ↦ norm_inner_le_norm _ _
    _ ≤ √(∑ i, ‖R (u i)‖ ^ 2) * √(∑ i, ‖R (v i)‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i ↦ ‖R (u i)‖) (fun i ↦ ‖R (v i)‖)
    _ = √(∑ i, RCLike.re ⟪u i, T (u i)⟫_𝕜) * √(∑ i, RCLike.re ⟪v i, T (v i)⟫_𝕜) := by
        simp_rw [hR_norm_sq]

/-- **Ando's Ky Fan inequality for finite combinations of positive operators.** For positive
operators `S l` on a finite-dimensional inner product space `E` and scalars `α l`, every Ky Fan
sum of `∑ l ∈ s, α l • S l` is at most the corresponding Ky Fan sum of `∑ l ∈ s, ‖α l‖ • S l`. -/
theorem kyFanSum_sum_smul_le_of_isPositive {ι : Type*} (s : Finset ι)
    {S : ι → (E →ₗ[𝕜] E)} (hS : ∀ l ∈ s, (S l).IsPositive) (α : ι → 𝕜) (k : ℕ) :
    (∑ l ∈ s, α l • S l).kyFanSum k ≤ (∑ l ∈ s, (‖α l‖ : 𝕜) • S l).kyFanSum k := by
  let P : E →ₗ[𝕜] E := ∑ l ∈ s, (‖α l‖ : 𝕜) • S l
  refine (kyFanSum_le_iff _).mpr fun m hm u v hu hv ↦ ?_
  let a : ι → ℝ := fun l ↦ ∑ i : Fin m, RCLike.re ⟪u i, S l (u i)⟫_𝕜
  let b : ι → ℝ := fun l ↦ ∑ i : Fin m, RCLike.re ⟪v i, S l (v i)⟫_𝕜
  have ha_nonneg : ∀ l ∈ s, 0 ≤ a l := fun l hl ↦
    Finset.sum_nonneg fun i _ ↦ (hS l hl).re_inner_nonneg_right (u i)
  have hb_nonneg : ∀ l ∈ s, 0 ≤ b l := fun l hl ↦
    Finset.sum_nonneg fun i _ ↦ (hS l hl).re_inner_nonneg_right (v i)
  have hsum_expand : ∑ i : Fin m, ⟪u i, (∑ l ∈ s, α l • S l) (v i)⟫_𝕜 =
      ∑ l ∈ s, α l * ∑ i : Fin m, ⟪u i, S l (v i)⟫_𝕜 := by
    simp_rw [LinearMap.sum_apply, LinearMap.smul_apply, inner_sum, inner_smul_right]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
  have hP_diag (w : Fin m → E) :
      ∑ l ∈ s, ‖α l‖ * ∑ i : Fin m, RCLike.re ⟪w i, S l (w i)⟫_𝕜 =
        ∑ i : Fin m, RCLike.re ⟪w i, P (w i)⟫_𝕜 := by
    simp only [P, LinearMap.sum_apply, LinearMap.smul_apply, inner_sum, inner_smul_right,
      map_sum, RCLike.re_ofReal_mul, Finset.mul_sum]
    exact Finset.sum_comm
  have hPu : ∑ l ∈ s, ‖α l‖ * a l ≤ P.kyFanSum k := by
    rw [hP_diag u]
    have h1 := P.sum_re_inner_apply_le_kyFanSum u u hu hu
    rw [Fintype.card_fin] at h1
    exact h1.trans (P.kyFanSum_mono hm)
  have hPv : ∑ l ∈ s, ‖α l‖ * b l ≤ P.kyFanSum k := by
    rw [hP_diag v]
    have h1 := P.sum_re_inner_apply_le_kyFanSum v v hv hv
    rw [Fintype.card_fin] at h1
    exact h1.trans (P.kyFanSum_mono hm)
  calc ‖∑ i : Fin m, ⟪u i, (∑ l ∈ s, α l • S l) (v i)⟫_𝕜‖
      = ‖∑ l ∈ s, α l * ∑ i : Fin m, ⟪u i, S l (v i)⟫_𝕜‖ := by rw [hsum_expand]
    _ ≤ ∑ l ∈ s, ‖α l * ∑ i : Fin m, ⟪u i, S l (v i)⟫_𝕜‖ := norm_sum_le _ _
    _ = ∑ l ∈ s, ‖α l‖ * ‖∑ i : Fin m, ⟪u i, S l (v i)⟫_𝕜‖ := by simp_rw [norm_mul]
    _ ≤ ∑ l ∈ s, ‖α l‖ * (√(a l) * √(b l)) := Finset.sum_le_sum fun l hl ↦
        mul_le_mul_of_nonneg_left (norm_sum_inner_le_sqrt_mul_sqrt_of_isPositive (hS l hl) u v)
          (norm_nonneg _)
    _ = ∑ l ∈ s, √(‖α l‖ * a l) * √(‖α l‖ * b l) := Finset.sum_congr rfl fun l _ ↦ by
        rw [Real.sqrt_mul (norm_nonneg _), Real.sqrt_mul (norm_nonneg _)]
        have hsqrt : √‖α l‖ * √‖α l‖ = ‖α l‖ := Real.mul_self_sqrt (norm_nonneg _)
        calc ‖α l‖ * (√(a l) * √(b l)) = (√‖α l‖ * √‖α l‖) * (√(a l) * √(b l)) := by rw [hsqrt]
          _ = (√‖α l‖ * √(a l)) * (√‖α l‖ * √(b l)) := by ring
    _ ≤ √(∑ l ∈ s, (√(‖α l‖ * a l)) ^ 2) * √(∑ l ∈ s, (√(‖α l‖ * b l)) ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt s (fun l ↦ √(‖α l‖ * a l)) (fun l ↦ √(‖α l‖ * b l))
    _ = √(∑ l ∈ s, ‖α l‖ * a l) * √(∑ l ∈ s, ‖α l‖ * b l) := by
        congr 2 <;> refine Finset.sum_congr rfl fun l hl ↦ Real.sq_sqrt ?_
        · exact mul_nonneg (norm_nonneg _) (ha_nonneg l hl)
        · exact mul_nonneg (norm_nonneg _) (hb_nonneg l hl)
    _ ≤ √(P.kyFanSum k) * √(P.kyFanSum k) := mul_le_mul (Real.sqrt_le_sqrt hPu)
        (Real.sqrt_le_sqrt hPv) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = P.kyFanSum k := Real.mul_self_sqrt (P.kyFanSum_nonneg k)

/-- **Ando's weak majorization for finite combinations of positive operators.** For positive
operators `S l` on a finite-dimensional inner product space `E` and scalars `α l`, the leading `d`
singular values of `∑ l ∈ s, α l • S l` are weakly majorized by those of `∑ l ∈ s, ‖α l‖ • S l`. -/
theorem isWeaklyMajorizedBy_singularValues_sum_smul_of_isPositive {ι : Type*}
    (s : Finset ι) {S : ι → (E →ₗ[𝕜] E)} (hS : ∀ l ∈ s, (S l).IsPositive)
    (α : ι → 𝕜) (d : ℕ) :
    TauCeti.IsWeaklyMajorizedBy
      (fun i : Fin d ↦ (∑ l ∈ s, α l • S l).singularValues i)
      (fun i : Fin d ↦ (∑ l ∈ s, (‖α l‖ : 𝕜) • S l).singularValues i) where
  antitone_left _ _ h := singularValues_antitone _ h
  antitone_right _ _ h := singularValues_antitone _ h
  nonneg_left i := singularValues_nonneg _ i
  nonneg_right i := singularValues_nonneg _ i
  prefixSum_le k := by
    rw [TauCeti.prefixSum_eq_sum_range k fun j ↦ (∑ l ∈ s, α l • S l).singularValues j,
      TauCeti.prefixSum_eq_sum_range k fun j ↦ (∑ l ∈ s, (‖α l‖ : 𝕜) • S l).singularValues j]
    simpa only [LinearMap.kyFanSum_def] using kyFanSum_sum_smul_le_of_isPositive s hS α (min k d)

/-- Two-operator specialization of Ando's Ky Fan inequality:
`K_k(α • S + β • T) ≤ K_k(‖α‖ • S + ‖β‖ • T)` for positive operators `S, T`. -/
theorem kyFanSum_smul_add_smul_le_of_isPositive {S T : E →ₗ[𝕜] E}
    (hS : S.IsPositive) (hT : T.IsPositive) (α β : 𝕜) (k : ℕ) :
    (α • S + β • T).kyFanSum k ≤ ((‖α‖ : 𝕜) • S + (‖β‖ : 𝕜) • T).kyFanSum k := by
  have h := kyFanSum_sum_smul_le_of_isPositive (s := Finset.univ)
    (S := ![S, T]) (fun l _ ↦ by fin_cases l <;> assumption) ![α, β] k
  simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using h

/-- If two positive endomorphisms commute, their composition is again positive. -/
theorem IsPositive.comp_of_commute {S T : E →ₗ[𝕜] E}
    (hS : S.IsPositive) (hT : T.IsPositive) (hcomm : Commute S T) :
    (S ∘ₗ T).IsPositive := by
  set R := hT.sqrt
  have hcommR : Commute S R := hT.commute_sqrt hcomm
  have hadj : R.adjoint = R := hT.sqrt_isPositive.adjoint_eq
  have hsq : R ∘ₗ R = T := hT.sqrt_sq
  have hcomp : S ∘ₗ T = R.adjoint ∘ₗ S ∘ₗ R := by
    calc S ∘ₗ T = S ∘ₗ (R ∘ₗ R) := by rw [hsq]
      _ = (S * R) * R := by simp only [← Module.End.mul_eq_comp, mul_assoc]
      _ = (R * S) * R := by rw [hcommR.eq]
      _ = R.adjoint ∘ₗ S ∘ₗ R := by rw [hadj]; simp only [← Module.End.mul_eq_comp, mul_assoc]
  rw [hcomp]
  exact hS.adjoint_conj R

end OperatorAndo

section ComplexOperatorAndo

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- Specialization of Ando's Ky Fan inequality to `S + i • T` for positive endomorphisms `S, T` on
a finite-dimensional complex inner product space. -/
theorem kyFanSum_add_I_smul_le_of_isPositive {S T : E →ₗ[ℂ] E}
    (hS : S.IsPositive) (hT : T.IsPositive) (k : ℕ) :
    (S + Complex.I • T).kyFanSum k ≤ (S + T).kyFanSum k := by
  simpa using kyFanSum_smul_add_smul_le_of_isPositive hS hT (1 : ℂ) Complex.I k

/-- Specialization of Ando's Ky Fan inequality to `S - i • T` for positive endomorphisms `S, T` on
a finite-dimensional complex inner product space. -/
theorem kyFanSum_sub_I_smul_le_of_isPositive {S T : E →ₗ[ℂ] E}
    (hS : S.IsPositive) (hT : T.IsPositive) (k : ℕ) :
    (S - Complex.I • T).kyFanSum k ≤ (S + T).kyFanSum k := by
  simpa [sub_eq_add_neg, neg_smul] using
    kyFanSum_smul_add_smul_le_of_isPositive hS hT (1 : ℂ) (-Complex.I) k

/-- Top singular-value bound `σ₀(S + i • T) ≤ σ₀(S + T)` for positive endomorphisms `S, T` on
a finite-dimensional complex inner product space. -/
theorem singularValues_zero_add_I_smul_le_of_isPositive {S T : E →ₗ[ℂ] E}
    (hS : S.IsPositive) (hT : T.IsPositive) :
    (S + Complex.I • T).singularValues 0 ≤ (S + T).singularValues 0 := by
  simpa using kyFanSum_add_I_smul_le_of_isPositive hS hT 1

/-- Top singular-value bound `σ₀(S - i • T) ≤ σ₀(S + T)` for positive endomorphisms `S, T` on
a finite-dimensional complex inner product space. -/
theorem singularValues_zero_sub_I_smul_le_of_isPositive {S T : E →ₗ[ℂ] E}
    (hS : S.IsPositive) (hT : T.IsPositive) :
    (S - Complex.I • T).singularValues 0 ≤ (S + T).singularValues 0 := by
  simpa using kyFanSum_sub_I_smul_le_of_isPositive hS hT 1

/-- Operator-norm bound `‖S + i • T‖ ≤ ‖S + T‖` for positive endomorphisms `S, T` on a
finite-dimensional complex inner product space. -/
theorem norm_toContinuousLinearMap_add_I_smul_le_of_isPositive {S T : E →ₗ[ℂ] E}
    (hS : S.IsPositive) (hT : T.IsPositive) :
    ‖(S + Complex.I • T).toContinuousLinearMap‖ ≤ ‖(S + T).toContinuousLinearMap‖ := by
  rw [norm_toContinuousLinearMap_eq_singularValues_zero,
    norm_toContinuousLinearMap_eq_singularValues_zero]
  exact singularValues_zero_add_I_smul_le_of_isPositive hS hT

end ComplexOperatorAndo

end LinearMap

/-! ### Unitarily Invariant Seminorms -/

namespace TauCeti.UnitarilyInvariantSeminorm

section OperatorSeminorm

variable {𝕜 E : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]

/-- **Ando's inequality for unitarily invariant seminorms (finite operator sum).** -/
theorem map_sum_smul_le_of_isPositive (N : UnitarilyInvariantSeminorm 𝕜 E E) {ι : Type*}
    (s : Finset ι) {S : ι → (E →ₗ[𝕜] E)} (hS : ∀ l ∈ s, (S l).IsPositive) (α : ι → 𝕜) :
    N (∑ l ∈ s, α l • S l) ≤ N (∑ l ∈ s, (‖α l‖ : 𝕜) • S l) :=
  N.map_le_of_kyFanSum_le fun k ↦ LinearMap.kyFanSum_sum_smul_le_of_isPositive s hS α k

/-- **Ando's inequality for unitarily invariant seminorms (two positive operators).** -/
theorem map_smul_add_smul_le_of_isPositive (N : UnitarilyInvariantSeminorm 𝕜 E E)
    {S T : E →ₗ[𝕜] E} (hS : S.IsPositive) (hT : T.IsPositive) (α β : 𝕜) :
    N (α • S + β • T) ≤ N ((‖α‖ : 𝕜) • S + (‖β‖ : 𝕜) • T) :=
  N.map_le_of_kyFanSum_le fun k ↦ LinearMap.kyFanSum_smul_add_smul_le_of_isPositive hS hT α β k

end OperatorSeminorm

section ComplexOperatorSeminorm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- **Ando's inequality for unitarily invariant seminorms at `S + i • T` (operators).** -/
theorem map_add_I_smul_le_of_isPositive (N : UnitarilyInvariantSeminorm ℂ E E)
    {S T : E →ₗ[ℂ] E} (hS : S.IsPositive) (hT : T.IsPositive) :
    N (S + Complex.I • T) ≤ N (S + T) :=
  N.map_le_of_kyFanSum_le fun k ↦ LinearMap.kyFanSum_add_I_smul_le_of_isPositive hS hT k

/-- **Ando's inequality for unitarily invariant seminorms at `S - i • T` (operators).** -/
theorem map_sub_I_smul_le_of_isPositive (N : UnitarilyInvariantSeminorm ℂ E E)
    {S T : E →ₗ[ℂ] E} (hS : S.IsPositive) (hT : T.IsPositive) :
    N (S - Complex.I • T) ≤ N (S + T) :=
  N.map_le_of_kyFanSum_le fun k ↦ LinearMap.kyFanSum_sub_I_smul_le_of_isPositive hS hT k

end ComplexOperatorSeminorm

section MatrixSeminorm

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- **Ando's inequality for unitarily invariant seminorms (finite PSD matrix sum).** -/
theorem map_toEuclideanLin_sum_smul_le_of_posSemidef
    (N : UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 n))
    {ι : Type*} (s : Finset ι) {S : ι → Matrix n n 𝕜}
    (hS : ∀ l ∈ s, (S l).PosSemidef) (α : ι → 𝕜) :
    N (Matrix.toEuclideanLin (∑ l ∈ s, α l • S l)) ≤
      N (Matrix.toEuclideanLin (∑ l ∈ s, (‖α l‖ : 𝕜) • S l)) := by
  simp only [map_sum, map_smul]
  exact N.map_sum_smul_le_of_isPositive s
    (fun l hl ↦ Matrix.isPositive_toEuclideanLin_iff.mpr (hS l hl)) α

/-- **Ando's inequality for unitarily invariant seminorms (two PSD matrices).** -/
theorem map_toEuclideanLin_smul_add_smul_le_of_posSemidef
    (N : UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 n))
    {S T : Matrix n n 𝕜} (hS : S.PosSemidef) (hT : T.PosSemidef) (α β : 𝕜) :
    N (Matrix.toEuclideanLin (α • S + β • T)) ≤
      N (Matrix.toEuclideanLin ((‖α‖ : 𝕜) • S + (‖β‖ : 𝕜) • T)) := by
  simp only [map_add, map_smul]
  exact N.map_smul_add_smul_le_of_isPositive
    (Matrix.isPositive_toEuclideanLin_iff.mpr hS)
    (Matrix.isPositive_toEuclideanLin_iff.mpr hT) α β

end MatrixSeminorm

section ComplexMatrixSeminorm

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Ando's inequality for unitarily invariant seminorms at `S + i • T` (PSD matrices).** -/
theorem map_toEuclideanLin_add_I_smul_le_of_posSemidef
    (N : UnitarilyInvariantSeminorm ℂ (EuclideanSpace ℂ n) (EuclideanSpace ℂ n))
    {S T : Matrix n n ℂ} (hS : S.PosSemidef) (hT : T.PosSemidef) :
    N (Matrix.toEuclideanLin (S + Complex.I • T)) ≤ N (Matrix.toEuclideanLin (S + T)) := by
  simp only [map_add, map_smul]
  exact N.map_add_I_smul_le_of_isPositive
    (Matrix.isPositive_toEuclideanLin_iff.mpr hS)
    (Matrix.isPositive_toEuclideanLin_iff.mpr hT)

/-- **Ando's inequality for unitarily invariant seminorms at `S - i • T` (PSD matrices).** -/
theorem map_toEuclideanLin_sub_I_smul_le_of_posSemidef
    (N : UnitarilyInvariantSeminorm ℂ (EuclideanSpace ℂ n) (EuclideanSpace ℂ n))
    {S T : Matrix n n ℂ} (hS : S.PosSemidef) (hT : T.PosSemidef) :
    N (Matrix.toEuclideanLin (S - Complex.I • T)) ≤ N (Matrix.toEuclideanLin (S + T)) := by
  simp only [map_sub, map_add, map_smul]
  exact N.map_sub_I_smul_le_of_isPositive
    (Matrix.isPositive_toEuclideanLin_iff.mpr hS)
    (Matrix.isPositive_toEuclideanLin_iff.mpr hT)

end ComplexMatrixSeminorm

end TauCeti.UnitarilyInvariantSeminorm

/-! ### Matrix Weak Majorization and Commuting Specialization -/

namespace Matrix

section MatrixAndo

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- **Ando's Ky Fan inequality for finite combinations of PSD matrices.** For positive semidefinite
matrices `S l` and scalars `α l`, every Ky Fan sum of `∑ l ∈ s, α l • S l` is at most that of
`∑ l ∈ s, ‖α l‖ • S l`. -/
theorem kyFanSum_toEuclideanLin_sum_smul_le_of_posSemidef {ι : Type*} (s : Finset ι)
    {S : ι → Matrix n n 𝕜} (hS : ∀ l ∈ s, (S l).PosSemidef) (α : ι → 𝕜) (k : ℕ) :
    (toEuclideanLin (∑ l ∈ s, α l • S l)).kyFanSum k ≤
      (toEuclideanLin (∑ l ∈ s, (‖α l‖ : 𝕜) • S l)).kyFanSum k := by
  simp only [map_sum, map_smul]
  exact LinearMap.kyFanSum_sum_smul_le_of_isPositive s
    (fun l hl ↦ isPositive_toEuclideanLin_iff.mpr (hS l hl)) α k

/-- **Ando's weak majorization for finite combinations of PSD matrices.** For positive semidefinite
matrices `S l` and scalars `α l`, the leading `d` singular values of `∑ l ∈ s, α l • S l` are
weakly majorized by those of `∑ l ∈ s, ‖α l‖ • S l`. -/
theorem isWeaklyMajorizedBy_singularValues_sum_smul_of_posSemidef {ι : Type*} (s : Finset ι)
    {S : ι → Matrix n n 𝕜} (hS : ∀ l ∈ s, (S l).PosSemidef) (α : ι → 𝕜) (d : ℕ) :
    TauCeti.IsWeaklyMajorizedBy
      (fun i : Fin d ↦ (toEuclideanLin (∑ l ∈ s, α l • S l)).singularValues i)
      (fun i : Fin d ↦ (toEuclideanLin (∑ l ∈ s, (‖α l‖ : 𝕜) • S l)).singularValues i) := by
  simp only [map_sum, map_smul]
  exact LinearMap.isWeaklyMajorizedBy_singularValues_sum_smul_of_isPositive s
    (fun l hl ↦ isPositive_toEuclideanLin_iff.mpr (hS l hl)) α d

/-- Two-matrix specialization of Ando's Ky Fan inequality for positive semidefinite matrices. -/
theorem kyFanSum_toEuclideanLin_smul_add_smul_le_of_posSemidef
    {S T : Matrix n n 𝕜} (hS : S.PosSemidef) (hT : T.PosSemidef) (α β : 𝕜) (k : ℕ) :
    (toEuclideanLin (α • S + β • T)).kyFanSum k ≤
      (toEuclideanLin ((‖α‖ : 𝕜) • S + (‖β‖ : 𝕜) • T)).kyFanSum k := by
  simp only [map_add, map_smul]
  exact LinearMap.kyFanSum_smul_add_smul_le_of_isPositive
    (isPositive_toEuclideanLin_iff.mpr hS) (isPositive_toEuclideanLin_iff.mpr hT) α β k

/-- Two-matrix weak majorization for positive semidefinite matrices. -/
theorem isWeaklyMajorizedBy_singularValues_smul_add_smul_of_posSemidef
    {S T : Matrix n n 𝕜} (hS : S.PosSemidef) (hT : T.PosSemidef) (α β : 𝕜) (d : ℕ) :
    TauCeti.IsWeaklyMajorizedBy
      (fun i : Fin d ↦ (toEuclideanLin (α • S + β • T)).singularValues i)
      (fun i : Fin d ↦ (toEuclideanLin ((‖α‖ : 𝕜) • S + (‖β‖ : 𝕜) • T)).singularValues i) := by
  have h := isWeaklyMajorizedBy_singularValues_sum_smul_of_posSemidef (s := Finset.univ)
    (S := ![S, T]) (fun l _ ↦ by fin_cases l <;> assumption) ![α, β] d
  simpa only [Fin.sum_univ_two, cons_val_zero, cons_val_one] using h

/-- Top singular-value bound for finite combinations of positive semidefinite matrices. -/
theorem singularValues_zero_toEuclideanLin_sum_smul_le_of_posSemidef {ι : Type*} (s : Finset ι)
    {S : ι → Matrix n n 𝕜} (hS : ∀ l ∈ s, (S l).PosSemidef) (α : ι → 𝕜) :
    (toEuclideanLin (∑ l ∈ s, α l • S l)).singularValues 0 ≤
      (toEuclideanLin (∑ l ∈ s, (‖α l‖ : 𝕜) • S l)).singularValues 0 := by
  simpa using kyFanSum_toEuclideanLin_sum_smul_le_of_posSemidef s hS α 1

/-- Top singular-value bound for two-matrix combinations of positive semidefinite matrices. -/
theorem singularValues_zero_toEuclideanLin_smul_add_smul_le_of_posSemidef
    {S T : Matrix n n 𝕜} (hS : S.PosSemidef) (hT : T.PosSemidef) (α β : 𝕜) :
    (toEuclideanLin (α • S + β • T)).singularValues 0 ≤
      (toEuclideanLin ((‖α‖ : 𝕜) • S + (‖β‖ : 𝕜) • T)).singularValues 0 := by
  simpa using kyFanSum_toEuclideanLin_smul_add_smul_le_of_posSemidef hS hT α β 1

section L2OpNorm

open scoped Matrix.Norms.L2Operator

private lemma l2_opNorm_eq_singularValues_zero (A : Matrix n n 𝕜) :
    ‖A‖ = (toEuclideanLin A).singularValues 0 := by
  rw [Matrix.l2_opNorm_def]
  exact LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero (toEuclideanLin A)

/-- Euclidean `ℓ²` operator-norm bound `‖∑ l ∈ s, α l • S l‖ ≤ ‖∑ l ∈ s, ‖α l‖ • S l‖` for
positive semidefinite matrices `S l`. -/
theorem l2_opNorm_sum_smul_le_of_posSemidef {ι : Type*} (s : Finset ι)
    {S : ι → Matrix n n 𝕜} (hS : ∀ l ∈ s, (S l).PosSemidef) (α : ι → 𝕜) :
    ‖∑ l ∈ s, α l • S l‖ ≤ ‖∑ l ∈ s, (‖α l‖ : 𝕜) • S l‖ := by
  rw [l2_opNorm_eq_singularValues_zero, l2_opNorm_eq_singularValues_zero]
  exact singularValues_zero_toEuclideanLin_sum_smul_le_of_posSemidef s hS α

/-- Euclidean `ℓ²` operator-norm bound `‖α • S + β • T‖ ≤ ‖‖α‖ • S + ‖β‖ • T‖` for positive
semidefinite matrices `S, T`. -/
theorem l2_opNorm_smul_add_smul_le_of_posSemidef
    {S T : Matrix n n 𝕜} (hS : S.PosSemidef) (hT : T.PosSemidef) (α β : 𝕜) :
    ‖α • S + β • T‖ ≤ ‖(‖α‖ : 𝕜) • S + (‖β‖ : 𝕜) • T‖ := by
  rw [l2_opNorm_eq_singularValues_zero, l2_opNorm_eq_singularValues_zero]
  exact singularValues_zero_toEuclideanLin_smul_add_smul_le_of_posSemidef hS hT α β

end L2OpNorm

end MatrixAndo

section ComplexMatrixAndo

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Specialization of Ando's Ky Fan inequality to `S + i • T` for complex PSD matrices `S, T`. -/
theorem kyFanSum_toEuclideanLin_add_I_smul_le_of_posSemidef
    {S T : Matrix n n ℂ} (hS : S.PosSemidef) (hT : T.PosSemidef) (k : ℕ) :
    (toEuclideanLin (S + Complex.I • T)).kyFanSum k ≤ (toEuclideanLin (S + T)).kyFanSum k := by
  simpa using kyFanSum_toEuclideanLin_smul_add_smul_le_of_posSemidef hS hT (1 : ℂ) Complex.I k

/-- Specialization of Ando's Ky Fan inequality to `S - i • T` for complex PSD matrices `S, T`. -/
theorem kyFanSum_toEuclideanLin_sub_I_smul_le_of_posSemidef
    {S T : Matrix n n ℂ} (hS : S.PosSemidef) (hT : T.PosSemidef) (k : ℕ) :
    (toEuclideanLin (S - Complex.I • T)).kyFanSum k ≤ (toEuclideanLin (S + T)).kyFanSum k := by
  simpa [sub_eq_add_neg, neg_smul] using
    kyFanSum_toEuclideanLin_smul_add_smul_le_of_posSemidef hS hT (1 : ℂ) (-Complex.I) k

/-- Weak majorization `σ(S + i • T) ≺_w σ(S + T)` for complex positive semidefinite matrices. -/
theorem isWeaklyMajorizedBy_singularValues_add_I_smul_of_posSemidef
    {S T : Matrix n n ℂ} (hS : S.PosSemidef) (hT : T.PosSemidef) (d : ℕ) :
    TauCeti.IsWeaklyMajorizedBy
      (fun i : Fin d ↦ (toEuclideanLin (S + Complex.I • T)).singularValues i)
      (fun i : Fin d ↦ (toEuclideanLin (S + T)).singularValues i) := by
  simpa using isWeaklyMajorizedBy_singularValues_smul_add_smul_of_posSemidef
    hS hT (1 : ℂ) Complex.I d

/-- Weak majorization `σ(S - i • T) ≺_w σ(S + T)` for complex positive semidefinite matrices. -/
theorem isWeaklyMajorizedBy_singularValues_sub_I_smul_of_posSemidef
    {S T : Matrix n n ℂ} (hS : S.PosSemidef) (hT : T.PosSemidef) (d : ℕ) :
    TauCeti.IsWeaklyMajorizedBy
      (fun i : Fin d ↦ (toEuclideanLin (S - Complex.I • T)).singularValues i)
      (fun i : Fin d ↦ (toEuclideanLin (S + T)).singularValues i) := by
  simpa [sub_eq_add_neg, neg_smul] using
    isWeaklyMajorizedBy_singularValues_smul_add_smul_of_posSemidef hS hT (1 : ℂ) (-Complex.I) d

/-- Top singular-value bound `σ₀(S + i • T) ≤ σ₀(S + T)` for complex PSD matrices `S, T`. -/
theorem singularValues_zero_toEuclideanLin_add_I_smul_le_of_posSemidef
    {S T : Matrix n n ℂ} (hS : S.PosSemidef) (hT : T.PosSemidef) :
    (toEuclideanLin (S + Complex.I • T)).singularValues 0 ≤
      (toEuclideanLin (S + T)).singularValues 0 := by
  simpa using kyFanSum_toEuclideanLin_add_I_smul_le_of_posSemidef hS hT 1

/-- Top singular-value bound `σ₀(S - i • T) ≤ σ₀(S + T)` for complex PSD matrices `S, T`. -/
theorem singularValues_zero_toEuclideanLin_sub_I_smul_le_of_posSemidef
    {S T : Matrix n n ℂ} (hS : S.PosSemidef) (hT : T.PosSemidef) :
    (toEuclideanLin (S - Complex.I • T)).singularValues 0 ≤
      (toEuclideanLin (S + T)).singularValues 0 := by
  simpa using kyFanSum_toEuclideanLin_sub_I_smul_le_of_posSemidef hS hT 1

open scoped Matrix.Norms.L2Operator in
/-- Euclidean `ℓ²` operator-norm bound `‖S + i • T‖ ≤ ‖S + T‖` for complex PSD matrices `S, T`. -/
theorem l2_opNorm_add_I_smul_le_of_posSemidef
    {S T : Matrix n n ℂ} (hS : S.PosSemidef) (hT : T.PosSemidef) :
    ‖S + Complex.I • T‖ ≤ ‖S + T‖ := by
  simpa using l2_opNorm_smul_add_smul_le_of_posSemidef hS hT (1 : ℂ) Complex.I

open scoped Matrix.Norms.L2Operator in
/-- Euclidean `ℓ²` operator-norm bound `‖S - i • T‖ ≤ ‖S + T‖` for complex PSD matrices `S, T`. -/
theorem l2_opNorm_sub_I_smul_le_of_posSemidef
    {S T : Matrix n n ℂ} (hS : S.PosSemidef) (hT : T.PosSemidef) :
    ‖S - Complex.I • T‖ ≤ ‖S + T‖ := by
  simpa [sub_eq_add_neg, neg_smul] using
    l2_opNorm_smul_add_smul_le_of_posSemidef hS hT (1 : ℂ) (-Complex.I)

end ComplexMatrixAndo

section CommutingPSD

/-- The product of two commuting positive semidefinite matrices is positive semidefinite. -/
theorem PosSemidef.mul_of_commute {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    {S T : Matrix n n 𝕜} (hS : S.PosSemidef) (hT : T.PosSemidef) (hcomm : Commute S T) :
    (S * T).PosSemidef := by
  classical
  rw [← isPositive_toEuclideanLin_iff, toEuclideanLin, toLpLin_mul_same]
  refine LinearMap.IsPositive.comp_of_commute
    (isPositive_toEuclideanLin_iff.mpr hS) (isPositive_toEuclideanLin_iff.mpr hT) ?_
  simpa only [commute_iff_eq, Module.End.mul_eq_comp, ← toLpLin_mul_same] using
    congrArg (toEuclideanLin (𝕜 := 𝕜) (m := n) (n := n)) hcomm.eq

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Helper: Gram expansion of `(a • S + b • T)ᴴ * (a • S + b • T)` for commuting Hermitian
matrices `S, T`. -/
private lemma gram_smul_add_smul_of_commute
    {S T : Matrix n n ℂ} (hS : S.IsHermitian) (hT : T.IsHermitian) (hcomm : Commute S T)
    (a b : ℂ) :
    (a • S + b • T)ᴴ * (a • S + b • T) =
      ((‖a‖ ^ 2 : ℝ) : ℂ) • S ^ 2 +
        ((2 * (star a * b).re : ℝ) : ℂ) • (S * T) +
        ((‖b‖ ^ 2 : ℝ) : ℂ) • T ^ 2 := by
  have hsq_norm (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, RCLike.conj_mul]
    push_cast
    rfl
  have hc : star a * b + star b * a = ((2 * (star a * b).re : ℝ) : ℂ) := by
    have hconj : star b * a = star (star a * b) := by simp [mul_comm]
    rw [hconj, Complex.star_def, Complex.add_conj]
  calc (a • S + b • T)ᴴ * (a • S + b • T)
      = (star a • S + star b • T) * (a • S + b • T) := by
        simp only [conjTranspose_add, conjTranspose_smul, hS.eq, hT.eq]
    _ = (star a * a) • (S * S) + (star a * b) • (S * T) +
          ((star b * a) • (T * S) + (star b * b) • (T * T)) := by
        rw [add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
          mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
          smul_smul, smul_smul, smul_smul, smul_smul]
    _ = ((‖a‖ ^ 2 : ℝ) : ℂ) • S ^ 2 +
          ((star a * b) • (S * T) + (star b * a) • (S * T)) +
          ((‖b‖ ^ 2 : ℝ) : ℂ) • T ^ 2 := by
        rw [hsq_norm a, hsq_norm b, ← sq, ← sq, ← hcomm.eq]
        abel
    _ = ((‖a‖ ^ 2 : ℝ) : ℂ) • S ^ 2 +
          ((2 * (star a * b).re : ℝ) : ℂ) • (S * T) +
          ((‖b‖ ^ 2 : ℝ) : ℂ) • T ^ 2 := by
        rw [← add_smul, hc]

/-- For commuting Hermitian complex matrices `S, T`,
`(S + i • T)ᴴ * (S + i • T) = S ^ 2 + T ^ 2`. -/
theorem conjTranspose_mul_self_add_I_smul_of_commute
    {S T : Matrix n n ℂ} (hS : S.IsHermitian) (hT : T.IsHermitian) (hcomm : Commute S T) :
    (S + Complex.I • T)ᴴ * (S + Complex.I • T) = S ^ 2 + T ^ 2 := by
  simpa using gram_smul_add_smul_of_commute hS hT hcomm 1 Complex.I

/-- For commuting positive semidefinite complex matrices `S, T`, `S ^ 2 + T ^ 2 ≤ (S + T) ^ 2` in
the Loewner order. -/
theorem sq_add_sq_le_add_sq_of_posSemidef_of_commute
    {S T : Matrix n n ℂ} (hS : S.PosSemidef) (hT : T.PosSemidef) (hcomm : Commute S T) :
    S ^ 2 + T ^ 2 ≤ (S + T) ^ 2 := by
  rw [le_iff]
  have hdiff : (S + T) ^ 2 - (S ^ 2 + T ^ 2) = (2 : ℝ) • (S * T) := by
    rw [sq, sq, sq, add_mul, mul_add, mul_add, hcomm.eq, two_smul]
    abel
  rw [hdiff]
  exact (hS.mul_of_commute hT hcomm).smul (by positivity)

/-- Helper: Loewner domination of Gram matrices `Aᴴ * A ≤ Bᴴ * B` implies pointwise singular-value
domination `σⱼ(A) ≤ σⱼ(B)` for all `j : ℕ`. -/
private lemma singularValues_toEuclideanLin_le_of_gram_le
    {A B : Matrix n n ℂ} (h : Aᴴ * A ≤ Bᴴ * B) (j : ℕ) :
    (toEuclideanLin A).singularValues j ≤ (toEuclideanLin B).singularValues j := by
  have hnorm : ∀ x : EuclideanSpace ℂ n, ‖toEuclideanLin A x‖ ≤ 1 * ‖toEuclideanLin B x‖ := by
    intro x
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    have hpos : 0 ≤ RCLike.re ⟪x, (Bᴴ * B - Aᴴ * A).toEuclideanLin x⟫_ℂ :=
      (isPositive_toEuclideanLin_iff.mpr (Matrix.le_iff.mp h)).re_inner_nonneg_right x
    have hre (M : Matrix n n ℂ) :
        RCLike.re ⟪x, (Mᴴ * M).toEuclideanLin x⟫_ℂ = ‖toEuclideanLin M x‖ ^ 2 := by
      have h1 := M.inner_toEuclideanLin_toEuclideanLin (1 : Matrix n n ℂ) x
      simp only [toEuclideanLin, toLpLin_one, LinearMap.id_apply, Matrix.mul_one] at h1
      rw [← h1, inner_self_eq_norm_sq]
    rw [map_sub, LinearMap.sub_apply, inner_sub_right, map_sub, hre B, hre A, sub_nonneg] at hpos
    exact hpos
  simpa using LinearMap.singularValues_le_mul_of_norm_apply_le hnorm j

/-- **Commuting PSD specialization at `S + i • T`.** If `S, T` are commuting positive semidefinite
matrices, then `σⱼ(S + i • T) ≤ σⱼ(S + T)` pointwise for every `j : ℕ`. -/
theorem singularValues_toEuclideanLin_add_I_smul_le_of_commute
    {S T : Matrix n n ℂ} (hS : S.PosSemidef) (hT : T.PosSemidef) (hcomm : Commute S T)
    (j : ℕ) :
    (toEuclideanLin (S + Complex.I • T)).singularValues j ≤
      (toEuclideanLin (S + T)).singularValues j := by
  refine singularValues_toEuclideanLin_le_of_gram_le ?_ j
  rw [conjTranspose_mul_self_add_I_smul_of_commute hS.isHermitian hT.isHermitian hcomm,
    (hS.add hT).isHermitian.eq, ← sq]
  exact sq_add_sq_le_add_sq_of_posSemidef_of_commute hS hT hcomm

/-- **Commuting PSD specialization at `S - i • T`.** If `S, T` are commuting positive semidefinite
matrices, then `σⱼ(S - i • T) ≤ σⱼ(S + T)` pointwise for every `j : ℕ`. -/
theorem singularValues_toEuclideanLin_sub_I_smul_le_of_commute
    {S T : Matrix n n ℂ} (hS : S.PosSemidef) (hT : T.PosSemidef) (hcomm : Commute S T)
    (j : ℕ) :
    (toEuclideanLin (S - Complex.I • T)).singularValues j ≤
      (toEuclideanLin (S + T)).singularValues j := by
  have hgram : (S - Complex.I • T)ᴴ * (S - Complex.I • T) = S ^ 2 + T ^ 2 := by
    simpa [sub_eq_add_neg, neg_smul] using
      conjTranspose_mul_self_add_I_smul_of_commute hS.isHermitian hT.isHermitian.neg hcomm.neg_right
  refine singularValues_toEuclideanLin_le_of_gram_le ?_ j
  rw [hgram, (hS.add hT).isHermitian.eq, ← sq]
  exact sq_add_sq_le_add_sq_of_posSemidef_of_commute hS hT hcomm

/-- **Commuting PSD specialization for general complex coefficients.** If `S, T` are commuting
positive semidefinite matrices and `α, β : ℂ`, then `σⱼ(α • S + β • T) ≤ σⱼ(‖α‖ • S + ‖β‖ • T)`
pointwise for every `j : ℕ`. -/
theorem singularValues_toEuclideanLin_smul_add_smul_le_of_commute
    {S T : Matrix n n ℂ} (hS : S.PosSemidef) (hT : T.PosSemidef) (hcomm : Commute S T)
    (α β : ℂ) (j : ℕ) :
    (toEuclideanLin (α • S + β • T)).singularValues j ≤
      (toEuclideanLin ((‖α‖ : ℂ) • S + (‖β‖ : ℂ) • T)).singularValues j := by
  refine singularValues_toEuclideanLin_le_of_gram_le ?_ j
  rw [le_iff, gram_smul_add_smul_of_commute hS.isHermitian hT.isHermitian hcomm α β,
    gram_smul_add_smul_of_commute hS.isHermitian hT.isHermitian hcomm (‖α‖ : ℂ) (‖β‖ : ℂ)]
  have hdiff : (((‖(‖α‖ : ℂ)‖ ^ 2 : ℝ) : ℂ) • S ^ 2 +
        ((2 * (star (‖α‖ : ℂ) * (‖β‖ : ℂ)).re : ℝ) : ℂ) • (S * T) +
        ((‖(‖β‖ : ℂ)‖ ^ 2 : ℝ) : ℂ) • T ^ 2) -
        (((‖α‖ ^ 2 : ℝ) : ℂ) • S ^ 2 + ((2 * (star α * β).re : ℝ) : ℂ) • (S * T) +
        ((‖β‖ ^ 2 : ℝ) : ℂ) • T ^ 2) =
      (2 * (‖α‖ * ‖β‖ - (star α * β).re)) • (S * T) := by
    simp only [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), Complex.star_def,
      Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
    calc (((‖α‖ ^ 2 : ℝ) : ℂ) • S ^ 2 + ((2 * (‖α‖ * ‖β‖) : ℝ) : ℂ) • (S * T) +
          ((‖β‖ ^ 2 : ℝ) : ℂ) • T ^ 2) -
          (((‖α‖ ^ 2 : ℝ) : ℂ) • S ^ 2 + ((2 * (star α * β).re : ℝ) : ℂ) • (S * T) +
          ((‖β‖ ^ 2 : ℝ) : ℂ) • T ^ 2)
        = ((2 * (‖α‖ * ‖β‖) : ℝ) : ℂ) • (S * T) - ((2 * (star α * β).re : ℝ) : ℂ) • (S * T) := by
            abel
      _ = (2 * (‖α‖ * ‖β‖ - (star α * β).re)) • (S * T) := by
            rw [← sub_smul, RCLike.real_smul_eq_coe_smul (K := ℂ)]
            congr 1; simp only [Complex.coe_algebraMap]; push_cast; ring
  rw [hdiff]
  have hle : (star α * β).re ≤ ‖α‖ * ‖β‖ :=
    (Complex.re_le_norm _).trans_eq (by rw [norm_mul, norm_star])
  exact (hS.mul_of_commute hT hcomm).smul (by linarith)

end CommutingPSD

/-! ### `2 × 2` Separation Between Weak Majorization and Pointwise Singular Values -/

section Separation

/-- Rank-one `2 × 2` positive semidefinite witness `S = [[1, 0], [0, 0]]`. -/
def andoSepS : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![1, 0], ![0, 0]]

/-- Rank-one `2 × 2` positive semidefinite witness `T = [[1, 1], [1, 1]]`. -/
def andoSepT : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![1, 1], ![1, 1]]

@[simp]
theorem andoSepS_apply (i j : Fin 2) : andoSepS i j = ![![1, 0], ![0, 0]] i j := rfl

@[simp]
theorem andoSepT_apply (i j : Fin 2) : andoSepT i j = ![![1, 1], ![1, 1]] i j := rfl

/-- `andoSepS` is positive semidefinite (`andoSepS = andoSepSᴴ * andoSepS`). -/
theorem posSemidef_andoSepS : andoSepS.PosSemidef := by
  have hfac : andoSepS = andoSepSᴴ * andoSepS := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [hfac]
  exact posSemidef_conjTranspose_mul_self andoSepS

/-- `andoSepT` is positive semidefinite (`andoSepT = Bᴴ * B` for `B = [[1, 1], [0, 0]]`). -/
theorem posSemidef_andoSepT : andoSepT.PosSemidef := by
  let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 1], ![0, 0]]
  have hfac : andoSepT = Bᴴ * B := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hfac]
  exact posSemidef_conjTranspose_mul_self B

/-- Helper: compute `σ₀²` and `σ₁²` of a `2 × 2` complex matrix from the trace and determinant
of `Aᴴ * A`. -/
private lemma sq_singularValues_fin_two_of_trace_det (A : Matrix (Fin 2) (Fin 2) ℂ) {t δ : ℝ}
    (ht : (Aᴴ * A).trace = (t : ℂ)) (hd : (Aᴴ * A).det = (δ : ℂ)) :
    (toEuclideanLin A).singularValues 0 ^ 2 = (t + √(t ^ 2 - 4 * δ)) / 2 ∧
      (toEuclideanLin A).singularValues 1 ^ 2 = (t - √(t ^ 2 - 4 * δ)) / 2 := by
  have hgram : LinearMap.adjoint (toEuclideanLin A) ∘ₗ toEuclideanLin A =
      toEuclideanLin (Aᴴ * A) := by
    rw [← toEuclideanLin_conjTranspose_eq_adjoint, toEuclideanLin, toLpLin_mul_same]
  have htr : LinearMap.trace ℂ (EuclideanSpace ℂ (Fin 2))
      (LinearMap.adjoint (toEuclideanLin A) ∘ₗ toEuclideanLin A) = (t : ℂ) := by
    rw [hgram, toEuclideanLin_eq_toLin_orthonormal, Matrix.trace_toLin_eq, ht]
  have hdet : (LinearMap.adjoint (toEuclideanLin A) ∘ₗ toEuclideanLin A).det = (δ : ℂ) := by
    rw [hgram, LinearMap.det_toLpLin, hd]
  have h0 := (toEuclideanLin A).sq_singularValues_zero_of_finrank_eq_two finrank_euclideanSpace_fin
  have h1 := (toEuclideanLin A).sq_singularValues_one_of_finrank_eq_two finrank_euclideanSpace_fin
  simp only [htr, hdet, RCLike.re_to_complex, Complex.ofReal_re] at h0 h1
  exact ⟨h0, h1⟩

private lemma gram_andoSep_add_trace_det :
    ((andoSepS + andoSepT)ᴴ * (andoSepS + andoSepT)).trace = ((7 : ℝ) : ℂ) ∧
      ((andoSepS + andoSepT)ᴴ * (andoSepS + andoSepT)).det = ((1 : ℝ) : ℂ) := by
  have hG : (andoSepS + andoSepT)ᴴ * (andoSepS + andoSepT) = Matrix.of ![![5, 3], ![3, 2]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  rw [hG, trace_fin_two, det_fin_two]
  norm_num

private lemma gram_andoSep_add_I_smul_trace_det :
    ((andoSepS + Complex.I • andoSepT)ᴴ * (andoSepS + Complex.I • andoSepT)).trace =
        ((5 : ℝ) : ℂ) ∧
      ((andoSepS + Complex.I • andoSepT)ᴴ * (andoSepS + Complex.I • andoSepT)).det =
        ((1 : ℝ) : ℂ) := by
  have hG : (andoSepS + Complex.I • andoSepT)ᴴ * (andoSepS + Complex.I • andoSepT) =
      Matrix.of ![![3, 2 + Complex.I], ![2 - Complex.I, 2]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  rw [hG, trace_fin_two, det_fin_two]
  simp only [of_apply, cons_val_zero, cons_val_one, cons_val_fin_one]
  constructor
  · norm_num
  · ring_nf; simp [Complex.I_sq]; norm_num

private lemma sqrt_45_eq : √(7 ^ 2 - 4 * 1) = 3 * √5 := by
  rw [show (7 ^ 2 - 4 * 1 : ℝ) = 3 ^ 2 * 5 by norm_num, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by positivity)]

/-- Exact top singular value of `andoSepS + andoSepT`: `σ₀(S + T) = (3 + √5) / 2`. -/
theorem singularValues_toEuclideanLin_andoSep_add_zero :
    (toEuclideanLin (andoSepS + andoSepT)).singularValues 0 = (3 + √5) / 2 := by
  have hsq := (sq_singularValues_fin_two_of_trace_det (andoSepS + andoSepT)
    gram_andoSep_add_trace_det.1 gram_andoSep_add_trace_det.2).1
  rw [sqrt_45_eq] at hsq
  have hsq_eq :
      (toEuclideanLin (andoSepS + andoSepT)).singularValues 0 ^ 2 = ((3 + √5) / 2) ^ 2 := by
    rw [hsq]; ring_nf; rw [Real.sq_sqrt (by positivity)]; ring
  exact (sq_eq_sq₀ (LinearMap.singularValues_nonneg _ _) (by positivity)).mp hsq_eq

/-- Exact second singular value of `andoSepS + andoSepT`: `σ₁(S + T) = (3 - √5) / 2`. -/
theorem singularValues_toEuclideanLin_andoSep_add_one :
    (toEuclideanLin (andoSepS + andoSepT)).singularValues 1 = (3 - √5) / 2 := by
  have hsq := (sq_singularValues_fin_two_of_trace_det (andoSepS + andoSepT)
    gram_andoSep_add_trace_det.1 gram_andoSep_add_trace_det.2).2
  rw [sqrt_45_eq] at hsq
  have hnonneg : 0 ≤ (3 - √5) / 2 := by
    have hlt : √5 < 3 := (Real.sqrt_lt' (by positivity)).mpr (by norm_num)
    linarith
  have hsq_eq :
      (toEuclideanLin (andoSepS + andoSepT)).singularValues 1 ^ 2 = ((3 - √5) / 2) ^ 2 := by
    rw [hsq]; ring_nf; rw [Real.sq_sqrt (by positivity)]; ring
  exact (sq_eq_sq₀ (LinearMap.singularValues_nonneg _ _) hnonneg).mp hsq_eq

/-- Exact top singular value of `andoSepS + i • andoSepT`: `σ₀(S + i • T) = √((5 + √21) / 2)`. -/
theorem singularValues_toEuclideanLin_andoSep_add_I_smul_zero :
    (toEuclideanLin (andoSepS + Complex.I • andoSepT)).singularValues 0 = √((5 + √21) / 2) := by
  have hsq := (sq_singularValues_fin_two_of_trace_det (andoSepS + Complex.I • andoSepT)
    gram_andoSep_add_I_smul_trace_det.1 gram_andoSep_add_I_smul_trace_det.2).1
  rw [show (5 : ℝ) ^ 2 - 4 * 1 = 21 by norm_num,
    ← Real.sq_sqrt (show 0 ≤ (5 + √21) / 2 by positivity)] at hsq
  exact (sq_eq_sq₀ (LinearMap.singularValues_nonneg _ _) (Real.sqrt_nonneg _)).mp hsq

/-- Exact second singular value of `andoSepS + i • andoSepT`:
`σ₁(S + i • T) = √((5 - √21) / 2)`. -/
theorem singularValues_toEuclideanLin_andoSep_add_I_smul_one :
    (toEuclideanLin (andoSepS + Complex.I • andoSepT)).singularValues 1 = √((5 - √21) / 2) := by
  have hsq := (sq_singularValues_fin_two_of_trace_det (andoSepS + Complex.I • andoSepT)
    gram_andoSep_add_I_smul_trace_det.1 gram_andoSep_add_I_smul_trace_det.2).2
  have hnonneg : 0 ≤ (5 - √21) / 2 := by
    have hlt : √21 < 5 := (Real.sqrt_lt' (by positivity)).mpr (by norm_num)
    linarith
  rw [show (5 : ℝ) ^ 2 - 4 * 1 = 21 by norm_num, ← Real.sq_sqrt hnonneg] at hsq
  exact (sq_eq_sq₀ (LinearMap.singularValues_nonneg _ _) (Real.sqrt_nonneg _)).mp hsq

/-- Strict inequality at the top singular value: `σ₀(S + i • T) < σ₀(S + T)`. -/
theorem singularValues_zero_andoSep_add_I_smul_lt :
    (toEuclideanLin (andoSepS + Complex.I • andoSepT)).singularValues 0 <
      (toEuclideanLin (andoSepS + andoSepT)).singularValues 0 := by
  rw [singularValues_toEuclideanLin_andoSep_add_I_smul_zero,
    singularValues_toEuclideanLin_andoSep_add_zero]
  rw [← sq_lt_sq₀ (Real.sqrt_nonneg _) (by positivity), Real.sq_sqrt (by positivity)]
  have h21 : √21 < 5 := (Real.sqrt_lt' (by positivity)).mpr (by norm_num)
  have hsq_gap : (2 + √21) ^ 2 < (3 * √5) ^ 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 21 by norm_num),
      Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]
  have hgap : 2 + √21 < 3 * √5 :=
    (sq_lt_sq₀ (by positivity) (by positivity)).mp hsq_gap
  have hhalf : (5 + √21) / 2 < (7 + 3 * √5) / 2 := by linarith
  calc (5 + √21) / 2 < (7 + 3 * √5) / 2 := hhalf
    _ = ((3 + √5) / 2) ^ 2 := by
        ring_nf
        rw [Real.sq_sqrt (by positivity)]
        ring

/-- Strict inequality at the trace norm (`k = 2`): `K₂(S + i • T) < K₂(S + T)`. -/
theorem kyFanSum_two_andoSep_add_I_smul_lt :
    (toEuclideanLin (andoSepS + Complex.I • andoSepT)).kyFanSum 2 <
      (toEuclideanLin (andoSepS + andoSepT)).kyFanSum 2 := by
  simp only [LinearMap.kyFanSum_succ, LinearMap.kyFanSum_zero_right, zero_add]
  rw [singularValues_toEuclideanLin_andoSep_add_zero, singularValues_toEuclideanLin_andoSep_add_one,
    singularValues_toEuclideanLin_andoSep_add_I_smul_zero,
    singularValues_toEuclideanLin_andoSep_add_I_smul_one]
  have hrhs : (3 + √5) / 2 + (3 - √5) / 2 = (3 : ℝ) := by ring
  rw [hrhs]
  have h21 : √21 < 5 := (Real.sqrt_lt' (by positivity)).mpr (by norm_num)
  have hprod : √((5 + √21) / 2) * √((5 - √21) / 2) = 1 := by
    rw [← Real.sqrt_mul (by positivity)]
    have hmul : (5 + √21) / 2 * ((5 - √21) / 2) = 1 := by
      have hsq21 : √21 ^ 2 = 21 := Real.sq_sqrt (by positivity)
      nlinarith
    rw [hmul, Real.sqrt_one]
  have hsum_sq : (√((5 + √21) / 2) + √((5 - √21) / 2)) ^ 2 = 7 := by
    calc (√((5 + √21) / 2) + √((5 - √21) / 2)) ^ 2
        = √((5 + √21) / 2) ^ 2 + 2 * (√((5 + √21) / 2) * √((5 - √21) / 2)) +
            √((5 - √21) / 2) ^ 2 := by ring
      _ = (5 + √21) / 2 + 2 * 1 + (5 - √21) / 2 := by
            rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by linarith), hprod]
      _ = 7 := by ring
  have hlt_sq : (√((5 + √21) / 2) + √((5 - √21) / 2)) ^ 2 < (3 : ℝ) ^ 2 := by
    rw [hsum_sq]; norm_num
  exact (sq_lt_sq₀ (by positivity) (by positivity)).mp hlt_sq

/-- Strict reversal at the second singular value: `σ₁(S + T) < σ₁(S + i • T)`. -/
theorem singularValues_one_andoSep_add_lt :
    (toEuclideanLin (andoSepS + andoSepT)).singularValues 1 <
      (toEuclideanLin (andoSepS + Complex.I • andoSepT)).singularValues 1 := by
  have h0_pos_I : 0 < (toEuclideanLin (andoSepS + Complex.I • andoSepT)).singularValues 0 := by
    rw [singularValues_toEuclideanLin_andoSep_add_I_smul_zero]
    positivity
  have h1_pos_add : 0 < (toEuclideanLin (andoSepS + andoSepT)).singularValues 1 := by
    rw [singularValues_toEuclideanLin_andoSep_add_one]
    have h5 : √5 < 3 := (Real.sqrt_lt' (by positivity)).mpr (by norm_num)
    linarith
  have hprod_add : (toEuclideanLin (andoSepS + andoSepT)).singularValues 0 *
      (toEuclideanLin (andoSepS + andoSepT)).singularValues 1 = 1 := by
    rw [singularValues_toEuclideanLin_andoSep_add_zero,
      singularValues_toEuclideanLin_andoSep_add_one]
    have hsq5 : √5 ^ 2 = 5 := Real.sq_sqrt (by positivity)
    nlinarith
  have hprod_I : (toEuclideanLin (andoSepS + Complex.I • andoSepT)).singularValues 0 *
      (toEuclideanLin (andoSepS + Complex.I • andoSepT)).singularValues 1 = 1 := by
    rw [singularValues_toEuclideanLin_andoSep_add_I_smul_zero,
      singularValues_toEuclideanLin_andoSep_add_I_smul_one, ← Real.sqrt_mul (by positivity)]
    have hsq21 : √21 ^ 2 = 21 := Real.sq_sqrt (by positivity)
    have hmul : (5 + √21) / 2 * ((5 - √21) / 2) = 1 := by nlinarith
    rw [hmul, Real.sqrt_one]
  nlinarith [singularValues_zero_andoSep_add_I_smul_lt]

/-- Pointwise singular-value domination `σⱼ(S + i • T) ≤ σⱼ(S + T)` fails in general for
positive semidefinite matrices in `M₂(ℂ)`. -/
theorem not_forall_posSemidef_singularValues_add_I_smul_le :
    ¬ ∀ (S T : Matrix (Fin 2) (Fin 2) ℂ), S.PosSemidef → T.PosSemidef →
      ∀ j < 2, (toEuclideanLin (S + Complex.I • T)).singularValues j ≤
        (toEuclideanLin (S + T)).singularValues j := by
  intro h
  have hle := h andoSepS andoSepT posSemidef_andoSepS posSemidef_andoSepT 1 (by norm_num)
  exact hle.not_gt singularValues_one_andoSep_add_lt

/-- **Strictly positive definite separation witness.** There exist strictly positive definite
matrices `S, T ∈ M₂(ℂ)` with `σ₁(S + T) < σ₁(S + i • T)`, obtained by adding a small positive
multiple of the identity to `andoSepS` and `andoSepT`. -/
theorem exists_posDef_singularValues_one_add_lt_add_I_smul :
    ∃ S T : Matrix (Fin 2) (Fin 2) ℂ, S.PosDef ∧ T.PosDef ∧
      (toEuclideanLin (S + T)).singularValues 1 <
        (toEuclideanLin (S + Complex.I • T)).singularValues 1 := by
  let σ₁_add : ℝ := (toEuclideanLin (andoSepS + andoSepT)).singularValues 1
  let σ₁_I : ℝ := (toEuclideanLin (andoSepS + Complex.I • andoSepT)).singularValues 1
  have hgap : 0 < σ₁_I - σ₁_add := sub_pos.mpr singularValues_one_andoSep_add_lt
  let ε : ℝ := (σ₁_I - σ₁_add) / 5
  have hε : 0 < ε := by positivity
  let S : Matrix (Fin 2) (Fin 2) ℂ := andoSepS + (ε : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  let T : Matrix (Fin 2) (Fin 2) ℂ := andoSepT + (ε : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have hε_pd : ((ε : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosDef := by
    have hcoe : (ε : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) = ε • (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
      (RCLike.real_smul_eq_coe_smul (K := ℂ) ε _).symm
    rw [hcoe]
    exact PosDef.one.smul hε
  have hS_pd : S.PosDef := hε_pd.posSemidef_add posSemidef_andoSepS
  have hT_pd : T.PosDef := hε_pd.posSemidef_add posSemidef_andoSepT
  have hnorm_smul_one (c : ℂ) :
      ‖(toEuclideanLin (c • (1 : Matrix (Fin 2) (Fin 2) ℂ))).toContinuousLinearMap‖ ≤ ‖c‖ := by
    have hclm : (toEuclideanLin (c • (1 : Matrix (Fin 2) (Fin 2) ℂ))).toContinuousLinearMap =
        c • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)) := by
      ext x i
      simp [toEuclideanLin]
    rw [hclm, norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le
  have hpert_add : (toEuclideanLin (S + T)).singularValues 1 ≤ σ₁_add + 2 * ε := by
    have hweyl := LinearMap.abs_singularValues_sub_singularValues_le
      (toEuclideanLin (S + T)) (toEuclideanLin (andoSepS + andoSepT)) 1
    have hdiff : S + T - (andoSepS + andoSepT) =
        ((2 * ε : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      simp only [S, T]
      ext i j
      simp [two_mul]
      ring
    rw [← map_sub, hdiff] at hweyl
    have hnb : ‖(toEuclideanLin (((2 * ε : ℝ) : ℂ) •
        (1 : Matrix (Fin 2) (Fin 2) ℂ))).toContinuousLinearMap‖ ≤ 2 * ε := by
      refine (hnorm_smul_one _).trans_eq ?_
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith [(abs_le.mp (hweyl.trans hnb)).2]
  have hpert_I : σ₁_I - 2 * ε ≤ (toEuclideanLin (S + Complex.I • T)).singularValues 1 := by
    have hweyl := LinearMap.abs_singularValues_sub_singularValues_le
      (toEuclideanLin (andoSepS + Complex.I • andoSepT))
      (toEuclideanLin (S + Complex.I • T)) 1
    have hdiff : (andoSepS + Complex.I • andoSepT) - (S + Complex.I • T) =
        (-((1 + Complex.I) * (ε : ℂ))) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      simp only [S, T]
      ext i j
      simp [smul_add]
      ring
    rw [← map_sub, hdiff] at hweyl
    have hnb : ‖(toEuclideanLin ((-((1 + Complex.I) * (ε : ℂ))) •
        (1 : Matrix (Fin 2) (Fin 2) ℂ))).toContinuousLinearMap‖ ≤ 2 * ε := by
      refine (hnorm_smul_one _).trans ?_
      rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.le]
      have h1I : ‖1 + Complex.I‖ ≤ 2 := by
        calc ‖1 + Complex.I‖ ≤ ‖(1 : ℂ)‖ + ‖Complex.I‖ := norm_add_le _ _
          _ = 2 := by norm_num
      nlinarith
    linarith [(abs_le.mp (hweyl.trans hnb)).2]
  have hε_def : 5 * ε = σ₁_I - σ₁_add := by dsimp [ε]; ring
  refine ⟨S, T, hS_pd, hT_pd, ?_⟩
  linarith

end Separation

end Matrix
