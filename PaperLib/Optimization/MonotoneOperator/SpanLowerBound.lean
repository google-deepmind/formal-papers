/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap

import Mathlib.Data.Nat.Choose.Sum

/-!
# Span-Based Fixed-Point Residual Lower Bounds for Nonexpansive Operators

Exact finite-horizon $O(1 / K)$ fixed-point residual lower bounds for span-respecting iterations on
finite-dimensional Euclidean spaces (`EuclideanSpace ℝ (Fin d)`), corresponding to Park and Ryu
(*Exact Optimal Accelerated Complexity for Fixed-Point Iterations*, ICML 2022, Theorem 4.6).

Given a horizon $K \ge 2$, ambient dimension $d \ge K$, and any initial point
$x_0 \in \mathbb{R}^d$, we construct a linear isometry (hence $1$-Lipschitz operator)
$T : \mathbb{R}^d \to \mathbb{R}^d$ with a fixed point $x_* \in \mathrm{Fix}(T)$ such that every
sequence $(x_k)_{k \ge 0}$ satisfying the affine-span condition
\[
  x_k \in x_0 + \mathrm{span}\{x_0 - T(x_0), \dots, x_{k-1} - T(x_{k-1})\}
  \qquad (1 \le k \le K - 1)
\]
obeys $\|x_{K-1} - T(x_{K-1})\| \ge \frac{2\|x_0 - x_*\|}{K}$.

The construction acts on the first $K$ coordinates as the cyclic signed shift
$(z_0, z_1, \dots, z_{K-1}) \mapsto (-z_{K-1}, z_0, \dots, z_{K-2})$ and as the identity on the
remaining $d - K$ coordinates, conjugated by a Householder reflection and translation so that the
unit diagonal vector $\frac{1}{\sqrt{K}}\sum_{i < K} e_i$ aligns with $x_0 - x_*$.

## Main declarations

* `InnerProductSpace.orthoReflection`, `InnerProductSpace.orthoReflection_apply`,
  `InnerProductSpace.norm_orthoReflection`, `InnerProductSpace.lipschitzWith_one_orthoReflection`,
  `InnerProductSpace.orthoReflection_map_of_norm_eq`,
  `InnerProductSpace.orthoReflection_involutive`: Householder reflection in a real inner
  product space mapping one equal-norm vector to another isometrically and involutively.
* `MonotoneOperator.blockDiagVec`, `MonotoneOperator.blockDiagVec_apply`,
  `MonotoneOperator.norm_sq_blockDiagVec`: indicator vector of the first `K` coordinates in
  `EuclideanSpace ℝ (Fin d)`.
* `MonotoneOperator.cyclicSignedShift`, `MonotoneOperator.cyclicSignedShift_apply`,
  `MonotoneOperator.norm_cyclicSignedShift`, `MonotoneOperator.lipschitzWith_one_cyclicSignedShift`:
  isometric cyclic signed shift on `EuclideanSpace ℝ (Fin d)` for a block size `K ≤ d`.
* `MonotoneOperator.inner_diag_sub_cyclicSignedShift_pow`: exact binomial orthogonality
  $\langle w, (I - T_0)^m w \rangle = 0$ for $2 \le m \le K$ and
  $\langle w, (I - T_0) w \rangle = 2$ along `blockDiagVec K d`.
* `MonotoneOperator.exists_nonexpansive_span_residual_lower_bound_of_fixedPt`,
  `MonotoneOperator.exists_nonexpansive_span_residual_lower_bound`: exact
  Park–Ryu $2\|x_0 - x_*\| / K$ lower bound for arbitrary span-respecting iterations on
  `EuclideanSpace ℝ (Fin d)` ($d \ge K \ge 2$).

## Formalization notes

None.

## References

* Radu Ioan Boț, Dang-Khoa Nguyen, *Fast Krasnosel'skii-Mann algorithm with a convergence rate
  of the fixed point iteration of $o\left(\frac{1}{k}\right)$*, arXiv:2206.09462 (2022) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Real Set
open scoped BigOperators InnerProductSpace RealInnerProductSpace

namespace InnerProductSpace

section Householder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Householder reflection sending `u` to `v` (and reducing to the identity when `u = v`) in a real
inner product space `E`. -/
noncomputable def orthoReflection (u v : E) (z : E) : E :=
  @ite _ (u = v) (Classical.propDecidable _) z
    (z - (2 * ⟪u - v, z⟫_ℝ / ‖u - v‖ ^ 2) • (u - v))

/-- Definitional unfolding of `InnerProductSpace.orthoReflection`. -/
theorem orthoReflection_apply (u v z : E) :
    orthoReflection u v z =
      @ite _ (u = v) (Classical.propDecidable _) z
        (z - (2 * ⟪u - v, z⟫_ℝ / ‖u - v‖ ^ 2) • (u - v)) :=
  rfl

/-- `InnerProductSpace.orthoReflection u u` is the identity map. -/
@[simp]
theorem orthoReflection_self (u z : E) : orthoReflection u u z = z := by
  simp [orthoReflection_apply]

/-- `InnerProductSpace.orthoReflection u v` preserves norms for any `u, v : E`. -/
theorem norm_orthoReflection (u v z : E) : ‖orthoReflection u v z‖ = ‖z‖ := by
  rw [orthoReflection_apply]
  split_ifs with huv
  · rfl
  · have hne : ‖u - v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr huv))
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right, real_inner_comm z (u - v)]
    field_simp [hne]
    ring

/-- `InnerProductSpace.orthoReflection u v` is `1`-Lipschitz (in fact an isometry). -/
theorem lipschitzWith_one_orthoReflection (u v : E) : LipschitzWith 1 (orthoReflection u v) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  have hsub : orthoReflection u v x - orthoReflection u v y = orthoReflection u v (x - y) := by
    simp only [orthoReflection_apply]
    split_ifs
    · rfl
    · rw [inner_sub_right]
      module
  rw [hsub, norm_orthoReflection]

/-- Whenever `‖u‖ = ‖v‖`, `InnerProductSpace.orthoReflection u v` maps `u` to `v`. -/
theorem orthoReflection_map_of_norm_eq {u v : E} (huv : ‖u‖ = ‖v‖) :
    orthoReflection u v u = v := by
  rw [orthoReflection_apply]
  split_ifs with heq
  · exact heq
  · have hne : ‖u - v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr heq))
    have hnorm_sq : ‖u - v‖ ^ 2 = 2 * ⟪u - v, u⟫_ℝ := by
      rw [norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq, huv, real_inner_comm v u]
      ring
    rw [← hnorm_sq, div_self hne, one_smul, sub_sub_cancel]

/-- `InnerProductSpace.orthoReflection u v` is an involution (`Q (Q z) = z`). -/
theorem orthoReflection_involutive (u v : E) :
    Function.Involutive (orthoReflection u v) := by
  intro z
  by_cases heq : u = v
  · subst heq
    simp [orthoReflection_self]
  · have hq : orthoReflection u v z = z - (2 * ⟪u - v, z⟫_ℝ / ‖u - v‖ ^ 2) • (u - v) := by
      rw [orthoReflection_apply]
      split_ifs
      rfl
    have hq2 : orthoReflection u v (orthoReflection u v z) =
        orthoReflection u v z -
          (2 * ⟪u - v, orthoReflection u v z⟫_ℝ / ‖u - v‖ ^ 2) • (u - v) := by
      rw [orthoReflection_apply]
      split_ifs
      rfl
    have hne : ‖u - v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr heq))
    rw [hq2, hq, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hdiv : 2 * ⟪u - v, z⟫_ℝ / ‖u - v‖ ^ 2 * ‖u - v‖ ^ 2 = 2 * ⟪u - v, z⟫_ℝ :=
      div_mul_cancel₀ _ hne
    rw [hdiv]
    have hnum : 2 * (⟪u - v, z⟫_ℝ - 2 * ⟪u - v, z⟫_ℝ) = -(2 * ⟪u - v, z⟫_ℝ) := by ring
    rw [hnum, neg_div, neg_smul, sub_neg_eq_add, sub_add_cancel]

private noncomputable def orthoReflectionLinearMap (u v : E) : E →ₗ[ℝ] E where
  toFun := orthoReflection u v
  map_add' x y := by
    simp only [orthoReflection_apply]
    split_ifs
    · rfl
    · rw [inner_add_right]
      module
  map_smul' c x := by
    simp only [orthoReflection_apply, RingHom.id_apply]
    split_ifs
    · rfl
    · rw [real_inner_smul_right]
      module

end Householder

end InnerProductSpace

namespace MonotoneOperator

section CyclicSignedShift

/-- Block-diagonal indicator vector `∑ i < K, e_i` in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def blockDiagVec (K d : ℕ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i : Fin d ↦ if (i : ℕ) < K then (1 : ℝ) else 0)

/-- Coordinate evaluation of `MonotoneOperator.blockDiagVec`. -/
@[simp]
theorem blockDiagVec_apply (K d : ℕ) (i : Fin d) :
    blockDiagVec K d i = if (i : ℕ) < K then (1 : ℝ) else 0 :=
  rfl

/-- Squared norm of `MonotoneOperator.blockDiagVec K d` when `K ≤ d`:
`‖blockDiagVec K d‖ ^ 2 = K`. -/
theorem norm_sq_blockDiagVec {K d : ℕ} (hKd : K ≤ d) :
    ‖blockDiagVec K d‖ ^ 2 = (K : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [blockDiagVec_apply, Real.norm_eq_abs, sq_abs]
  have himg : (Finset.univ.filter fun i : Fin d ↦ (i : ℕ) < K).image Fin.val = Finset.range K := by
    ext a
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    exact ⟨fun ⟨_, hi, ha⟩ ↦ ha ▸ hi, fun ha ↦ ⟨⟨a, lt_of_lt_of_le ha hKd⟩, ha, rfl⟩⟩
  have hfilter : (Finset.univ.filter fun i : Fin d ↦ (i : ℕ) < K).card = K := by
    rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]
  have hsum : ∑ i : Fin d, (if (i : ℕ) < K then (1 : ℝ) else 0) ^ 2 =
      ∑ _ ∈ Finset.univ.filter (fun i : Fin d ↦ (i : ℕ) < K), (1 : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> norm_num
  rw [hsum, Finset.sum_const, hfilter, nsmul_eq_mul, mul_one]

/-- Linear cyclic signed shift on the first `K` coordinates of `EuclideanSpace ℝ (Fin d)` (fixing
coordinates `≥ K`): sends `e_0 ↦ e_1 ↦ ⋯ ↦ e_{K-1} ↦ -e_0`. -/
noncomputable def cyclicSignedShift (K d : ℕ) :
    EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun z := WithLp.toLp 2 fun i : Fin d ↦
    if (i : ℕ) < K then
      if (i : ℕ) = 0 then
        if h : K - 1 < d then -z ⟨K - 1, h⟩ else 0
      else z ⟨(i : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
    else z i
  map_add' x y := by
    ext i
    simp only [PiLp.add_apply]
    split_ifs <;> simp [add_comm]
  map_smul' c x := by
    ext i
    simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]
    split_ifs <;> simp [mul_neg]

/-- Coordinate formula for `MonotoneOperator.cyclicSignedShift K d` when `K ≤ d`. -/
theorem cyclicSignedShift_apply {K d : ℕ} (hKd : K ≤ d)
    (z : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    cyclicSignedShift K d z i =
      if hi : (i : ℕ) < K then
        if (i : ℕ) = 0 then
          -z ⟨K - 1, Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.zero_lt_of_lt hi) zero_lt_one) hKd⟩
        else z ⟨(i : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
      else z i := by
  change (if (i : ℕ) < K then
      if (i : ℕ) = 0 then
        if h : K - 1 < d then -z ⟨K - 1, h⟩ else 0
      else z ⟨(i : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
    else z i) = _
  split_ifs with hi h0 hlt
  · rfl
  · exact absurd (Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.zero_lt_of_lt hi) zero_lt_one) hKd) hlt
  · rfl
  · rfl

private def cyclicShiftPerm (K d : ℕ) (hKd : K ≤ d) : Equiv.Perm (Fin d) where
  toFun i :=
    if hi : (i : ℕ) < K then
      if (i : ℕ) = 0 then
        ⟨K - 1, Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.zero_lt_of_lt hi) zero_lt_one) hKd⟩
      else ⟨(i : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
    else i
  invFun i :=
    if hi : (i : ℕ) < K then
      if hK : (i : ℕ) + 1 = K then ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_of_lt hi) hKd⟩
      else ⟨(i : ℕ) + 1, Nat.lt_of_lt_of_le (Nat.lt_of_le_of_ne hi hK) hKd⟩
    else i
  left_inv i := by
    ext
    dsimp only
    by_cases hi : (i : ℕ) < K
    · simp only [hi, ↓reduceDIte]
      by_cases h0 : (i : ℕ) = 0
      · have hK1 : K - 1 < K := by omega
        have hKeq : K - 1 + 1 = K := by omega
        simp only [h0, ↓reduceIte, hK1, ↓reduceDIte, hKeq]
      · have hi1 : (i : ℕ) - 1 < K := by omega
        have hne : (i : ℕ) - 1 + 1 ≠ K := by omega
        simp only [h0, ↓reduceIte, hi1, ↓reduceDIte, hne]
        omega
    · simp only [hi, ↓reduceDIte]
  right_inv i := by
    ext
    dsimp only
    by_cases hi : (i : ℕ) < K
    · simp only [hi, ↓reduceDIte]
      by_cases hK : (i : ℕ) + 1 = K
      · have h0K : 0 < K := by omega
        simp only [hK, ↓reduceDIte, h0K, ↓reduceIte]
        omega
      · have hi1 : (i : ℕ) + 1 < K := by omega
        have hne0 : (i : ℕ) + 1 ≠ 0 := by omega
        simp only [hK, ↓reduceDIte, hi1, hne0, ↓reduceIte]
        omega
    · simp only [hi, ↓reduceDIte]

/-- `MonotoneOperator.cyclicSignedShift K d` is a linear isometry whenever `K ≤ d`. -/
theorem norm_cyclicSignedShift {K d : ℕ} (hKd : K ≤ d) (z : EuclideanSpace ℝ (Fin d)) :
    ‖cyclicSignedShift K d z‖ = ‖z‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  have hsq : ∀ i : Fin d,
      ‖cyclicSignedShift K d z i‖ ^ 2 = ‖z (cyclicShiftPerm K d hKd i)‖ ^ 2 := by
    intro i
    rw [cyclicSignedShift_apply hKd]
    dsimp only [cyclicShiftPerm, Equiv.coe_fn_mk]
    by_cases hi : (i : ℕ) < K
    · simp only [hi, ↓reduceDIte]
      by_cases h0 : (i : ℕ) = 0
      · simp only [h0, ↓reduceIte, norm_neg]
      · simp only [h0, ↓reduceIte]
    · simp only [hi, ↓reduceDIte]
  simp_rw [hsq]
  exact Fintype.sum_equiv (cyclicShiftPerm K d hKd) _ _ fun _ ↦ rfl

/-- `MonotoneOperator.cyclicSignedShift K d` is `1`-Lipschitz whenever `K ≤ d`. -/
theorem lipschitzWith_one_cyclicSignedShift {K d : ℕ} (hKd : K ≤ d) :
    LipschitzWith 1 (cyclicSignedShift K d) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← map_sub]
  exact le_of_eq (norm_cyclicSignedShift hKd (x - y))

private lemma cyclicSignedShift_pow_blockDiagVec {K d : ℕ} (hKd : K ≤ d) :
    ∀ (r : ℕ), r ≤ K → ∀ i : Fin d,
      ((cyclicSignedShift K d) ^ r) (blockDiagVec K d) i =
        if (i : ℕ) < K then (if (i : ℕ) < r then (-1 : ℝ) else 1) else 0
  | 0, _, i => by
    simp [one_apply_eq_self, blockDiagVec_apply]
  | r + 1, hr, i => by
    have ih := cyclicSignedShift_pow_blockDiagVec hKd r (Nat.le_of_succ_le hr)
    rw [pow_succ', mul_apply_eq_comp, cyclicSignedShift_apply hKd]
    by_cases hi : (i : ℕ) < K
    · simp only [hi, ↓reduceDIte, ↓reduceIte]
      by_cases h0 : (i : ℕ) = 0
      · have hk1 : K - 1 < K := by omega
        have hk_ge : ¬ (K - 1 < r) := by omega
        simp only [h0, ↓reduceIte, Nat.zero_lt_succ]
        rw [ih ⟨K - 1, Nat.lt_of_lt_of_le hk1 hKd⟩]
        simp only [hk1, ↓reduceIte, hk_ge]
      · have hi1 : (i : ℕ) - 1 < K := by omega
        simp only [h0, ↓reduceIte]
        rw [ih ⟨(i : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩]
        simp only [hi1, ↓reduceIte]
        by_cases hir : (i : ℕ) < r + 1
        · have hi1r : (i : ℕ) - 1 < r := by omega
          simp only [hir, ↓reduceIte, hi1r]
        · have hi1r : ¬ ((i : ℕ) - 1 < r) := by omega
          simp only [hir, ↓reduceIte, hi1r]
    · simp only [hi, ↓reduceDIte, ↓reduceIte]
      rw [ih i]
      simp only [hi, ↓reduceIte]

private lemma inner_blockDiagVec_cyclicSignedShift_pow {K d : ℕ} (hKd : K ≤ d)
    {r : ℕ} (hr : r ≤ K) :
    ⟪blockDiagVec K d, ((cyclicSignedShift K d) ^ r) (blockDiagVec K d)⟫_ℝ =
      (K : ℝ) - 2 * (r : ℝ) := by
  rw [PiLp.inner_apply]
  have hterm : ∀ i : Fin d,
      ⟪blockDiagVec K d i, ((cyclicSignedShift K d) ^ r) (blockDiagVec K d) i⟫_ℝ =
        if (i : ℕ) < K then (1 : ℝ) - (if (i : ℕ) < r then 2 else 0) else 0 := by
    intro i
    rw [cyclicSignedShift_pow_blockDiagVec hKd r hr i, blockDiagVec_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    split_ifs <;> ring
  simp_rw [hterm]
  have hsplit : ∑ i : Fin d, (if (i : ℕ) < K then (1 : ℝ) - (if (i : ℕ) < r then 2 else 0) else 0) =
      (∑ i : Fin d, if (i : ℕ) < K then (1 : ℝ) else 0) -
        ∑ i : Fin d, if (i : ℕ) < r then (2 : ℝ) else 0 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hiK : (i : ℕ) < K
    · by_cases hir : (i : ℕ) < r
      · simp only [hiK, ↓reduceIte, hir]
      · simp only [hiK, ↓reduceIte, hir]
    · have hir : ¬ ((i : ℕ) < r) := by omega
      simp only [hiK, ↓reduceIte, hir, sub_zero]
  have himgK : (Finset.univ.filter fun i : Fin d ↦ (i : ℕ) < K).image Fin.val = Finset.range K := by
    ext a
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    exact ⟨fun ⟨_, hi, ha⟩ ↦ ha ▸ hi, fun ha ↦ ⟨⟨a, lt_of_lt_of_le ha hKd⟩, ha, rfl⟩⟩
  have hcardK : (Finset.univ.filter fun i : Fin d ↦ (i : ℕ) < K).card = K := by
    rw [← Finset.card_image_of_injective _ Fin.val_injective, himgK, Finset.card_range]
  have himgr : (Finset.univ.filter fun i : Fin d ↦ (i : ℕ) < r).image Fin.val = Finset.range r := by
    ext a
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    exact ⟨fun ⟨_, hi, ha⟩ ↦ ha ▸ hi,
      fun ha ↦ ⟨⟨a, lt_of_lt_of_le (lt_of_lt_of_le ha hr) hKd⟩, ha, rfl⟩⟩
  have hcardr : (Finset.univ.filter fun i : Fin d ↦ (i : ℕ) < r).card = r := by
    rw [← Finset.card_image_of_injective _ Fin.val_injective, himgr, Finset.card_range]
  rw [hsplit, ← Finset.sum_filter, Finset.sum_const, hcardK, nsmul_eq_mul, mul_one,
    ← Finset.sum_filter, Finset.sum_const, hcardr, nsmul_eq_mul]
  ring

private lemma alternated_sum_range_succ_mul_choose {m : ℕ} (hm : 2 ≤ m) :
    ∑ r ∈ Finset.range (m + 1), (-1 : ℝ) ^ r * (r : ℝ) * (Nat.choose m r : ℝ) = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hsum :
      ∑ r ∈ Finset.range (n + 2 + 1), (-1 : ℝ) ^ r * (r : ℝ) * (Nat.choose (n + 2) r : ℝ) =
        -((n + 2 : ℝ) *
          ∑ j ∈ Finset.range ((n + 1) + 1), (-1 : ℝ) ^ j * (Nat.choose (n + 1) j : ℝ)) := by
    rw [Finset.sum_range_succ', Finset.mul_sum]
    simp only [CharP.cast_eq_zero, mul_zero, zero_mul, add_zero]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hchoose : ((j + 1 : ℕ) : ℝ) * (Nat.choose (n + 2) (j + 1) : ℝ) =
        ((n + 2 : ℕ) : ℝ) * (Nat.choose (n + 1) j : ℝ) := by
      have hn : Nat.choose (n + 2) (j + 1) * (j + 1) = (n + 2) * Nat.choose (n + 1) j :=
        (Nat.add_one_mul_choose_eq (n + 1) j).symm
      have hnR : ((Nat.choose (n + 2) (j + 1) * (j + 1) : ℕ) : ℝ) =
          (((n + 2) * Nat.choose (n + 1) j : ℕ) : ℝ) := congrArg Nat.cast hn
      push_cast at hnR ⊢
      linarith
    rw [pow_succ']
    push_cast
    calc -1 * (-1 : ℝ) ^ j * ((j : ℝ) + 1) * (Nat.choose (n + 2) (j + 1) : ℝ)
        = -((-1 : ℝ) ^ j * (((j + 1 : ℕ) : ℝ) * (Nat.choose (n + 2) (j + 1) : ℝ))) := by
          push_cast; ring
      _ = -((-1 : ℝ) ^ j * (((n + 2 : ℕ) : ℝ) * (Nat.choose (n + 1) j : ℝ))) := by rw [hchoose]
      _ = -(((n : ℝ) + 2) * ((-1 : ℝ) ^ j * (Nat.choose (n + 1) j : ℝ))) := by push_cast; ring
  have halt : ∑ j ∈ Finset.range ((n + 1) + 1), (-1 : ℝ) ^ j * (Nat.choose (n + 1) j : ℝ) = 0 := by
    have hbin := Int.alternating_sum_range_choose_of_ne (n := n + 1) (by omega)
    exact_mod_cast hbin
  rw [hsum, halt, mul_zero, neg_zero]

/-- Exact binomial orthogonality for `M := 1 - cyclicSignedShift K d` along `blockDiagVec K d`:
- for `m = 1`, `⟪blockDiagVec K d, (1 - T₀) (blockDiagVec K d)⟫ = 2`;
- for `2 ≤ m ≤ K`, `⟪blockDiagVec K d, (1 - T₀)^m (blockDiagVec K d)⟫ = 0`. -/
theorem inner_diag_sub_cyclicSignedShift_pow {K d : ℕ} (hKd : K ≤ d)
    {m : ℕ} (hm1 : 1 ≤ m) (hmK : m ≤ K) :
    ⟪blockDiagVec K d,
        (((1 : Module.End ℝ (EuclideanSpace ℝ (Fin d))) - cyclicSignedShift K d) ^ m)
          (blockDiagVec K d)⟫_ℝ =
      if m = 1 then 2 else 0 := by
  have hcomm : Commute (-cyclicSignedShift K d)
      (1 : Module.End ℝ (EuclideanSpace ℝ (Fin d))) := Commute.one_right _
  have hneg_pow : ∀ r : ℕ, (-cyclicSignedShift K d) ^ r =
      (-1 : ℝ) ^ r • (cyclicSignedShift K d) ^ r := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ, ih, pow_succ]
      ext z i
      simp [mul_apply_eq_comp, pow_succ, mul_comm]
  have hpow : ((1 : Module.End ℝ (EuclideanSpace ℝ (Fin d))) - cyclicSignedShift K d) ^ m =
      ∑ r ∈ Finset.range (m + 1),
        (Nat.choose m r : ℝ) • ((-1 : ℝ) ^ r • (cyclicSignedShift K d) ^ r) := by
    rw [sub_eq_neg_add, hcomm.add_pow]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [one_pow, mul_one, hneg_pow r]
    ext z i
    simp [Nat.cast_smul_eq_nsmul]
  rw [hpow]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, inner_sum, real_inner_smul_right]
  have hterm : ∀ r ∈ Finset.range (m + 1),
      (Nat.choose m r : ℝ) * ((-1 : ℝ) ^ r *
        ⟪blockDiagVec K d, ((cyclicSignedShift K d) ^ r) (blockDiagVec K d)⟫_ℝ) =
      (K : ℝ) * ((-1 : ℝ) ^ r * (Nat.choose m r : ℝ)) -
        2 * ((-1 : ℝ) ^ r * (r : ℝ) * (Nat.choose m r : ℝ)) := by
    intro r hr
    have hrK : r ≤ K := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)).trans hmK
    rw [inner_blockDiagVec_cyclicSignedShift_pow hKd hrK]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have halt0 : ∑ r ∈ Finset.range (m + 1), (-1 : ℝ) ^ r * (Nat.choose m r : ℝ) = 0 := by
    have hbin := Int.alternating_sum_range_choose_of_ne (n := m) (by omega)
    exact_mod_cast hbin
  rw [halt0, mul_zero, zero_sub]
  split_ifs with hm
  · subst hm
    simp [Finset.sum_range_succ]
  · have hm2 : 2 ≤ m := by omega
    rw [alternated_sum_range_succ_mul_choose hm2, mul_zero, neg_zero]

end CyclicSignedShift

section ParkRyuLowerBound

private lemma span_sub_apply_subset_krylov {d : ℕ}
    (T₀ : Module.End ℝ (EuclideanSpace ℝ (Fin d)))
    (x₀ : EuclideanSpace ℝ (Fin d)) (x : ℕ → EuclideanSpace ℝ (Fin d))
    (hx0 : x 0 = x₀) (N : ℕ)
    (hspan : ∀ k : ℕ, 1 ≤ k → k ≤ N →
      x k - x₀ ∈ Submodule.span ℝ
        (Set.image (fun j : Fin k ↦ x j - T₀ (x j)) Set.univ)) :
    ∀ k : ℕ, k ≤ N →
      Submodule.span ℝ (Set.image (fun j : Fin (k + 1) ↦ x j - T₀ (x j)) Set.univ) ≤
        Submodule.span ℝ
          (Set.image (fun m : Fin (k + 1) ↦
            (((1 : Module.End ℝ (EuclideanSpace ℝ (Fin d))) - T₀) ^ ((m : ℕ) + 1)) x₀)
            Set.univ)
  | 0, _ => by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, _, rfl⟩
    have hj : j = 0 := Fin.ext (by omega)
    subst hj
    refine Submodule.subset_span ⟨0, Set.mem_univ _, ?_⟩
    simp [hx0]
  | k + 1, hk => by
    have ih := span_sub_apply_subset_krylov T₀ x₀ x hx0 N hspan k (by omega)
    let M : Module.End ℝ (EuclideanSpace ℝ (Fin d)) := 1 - T₀
    let KSpan : ℕ → Submodule ℝ (EuclideanSpace ℝ (Fin d)) := fun n ↦
      Submodule.span ℝ (Set.image (fun m : Fin (n + 1) ↦ (M ^ ((m : ℕ) + 1)) x₀) Set.univ)
    have hKSpan_mono : KSpan k ≤ KSpan (k + 1) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨m, _, rfl⟩
      exact Submodule.subset_span ⟨⟨m, by omega⟩, Set.mem_univ _, rfl⟩
    have hKSpan_map : Submodule.map M (KSpan k) ≤ KSpan (k + 1) := by
      rw [Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨m, _, rfl⟩, rfl⟩
      refine Submodule.subset_span ⟨⟨(m : ℕ) + 1, by omega⟩, Set.mem_univ _, ?_⟩
      rw [← mul_apply_eq_comp, ← pow_succ']
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, _, rfl⟩
    by_cases hj : (j : ℕ) < k + 1
    · have hmem : x j - T₀ (x j) ∈
          Submodule.span ℝ (Set.image (fun l : Fin (k + 1) ↦ x l - T₀ (x l)) Set.univ) :=
        Submodule.subset_span ⟨⟨j, hj⟩, Set.mem_univ _, rfl⟩
      exact hKSpan_mono (ih hmem)
    · have hjk : (j : ℕ) = k + 1 := by omega
      have hjeq : j = ⟨k + 1, by omega⟩ := Fin.ext hjk
      rw [hjeq]
      have hx_diff : x (k + 1) - x₀ ∈ KSpan k := ih (hspan (k + 1) (by omega) hk)
      have hres_eq : x (k + 1) - T₀ (x (k + 1)) = (x₀ - T₀ x₀) + M (x (k + 1) - x₀) := by
        simp only [M, LinearMap.sub_apply, one_apply_eq_self, map_sub]
        abel
      change x (k + 1) - T₀ (x (k + 1)) ∈ KSpan (k + 1)
      rw [hres_eq]
      have hx0_mem : x₀ - T₀ x₀ ∈ KSpan (k + 1) := by
        refine Submodule.subset_span ⟨⟨0, by omega⟩, Set.mem_univ _, ?_⟩
        simp [M]
      exact Submodule.add_mem _ hx0_mem (hKSpan_map (Submodule.mem_map_of_mem hx_diff))

private lemma base_cyclicSignedShift_span_lower_bound {K d : ℕ} (hK : 2 ≤ K) (hKd : K ≤ d)
    (y : ℕ → EuclideanSpace ℝ (Fin d)) (hy0 : y 0 = blockDiagVec K d)
    (hspan : ∀ k : ℕ, 1 ≤ k → k ≤ K - 1 →
      y k - blockDiagVec K d ∈ Submodule.span ℝ
        (Set.image (fun j : Fin k ↦ y j - cyclicSignedShift K d (y j)) Set.univ)) :
    2 / Real.sqrt (K : ℝ) ≤ ‖y (K - 1) - cyclicSignedShift K d (y (K - 1))‖ := by
  let w : EuclideanSpace ℝ (Fin d) := blockDiagVec K d
  let T₀ : Module.End ℝ (EuclideanSpace ℝ (Fin d)) := cyclicSignedShift K d
  let M : Module.End ℝ (EuclideanSpace ℝ (Fin d)) := 1 - T₀
  have hKeq : (K - 2) + 1 = K - 1 := by omega
  have hy_mem_span : y (K - 1) - w ∈
      Submodule.span ℝ (Set.image (fun j : Fin ((K - 2) + 1) ↦ y j - T₀ (y j)) Set.univ) := by
    have h := hspan (K - 1) (by omega) le_rfl
    have himg :
        (Set.image (fun j : Fin (K - 1) ↦ y j - T₀ (y j)) Set.univ) =
          (Set.image (fun j : Fin ((K - 2) + 1) ↦ y j - T₀ (y j)) Set.univ) := by
      ext z
      simp only [Set.mem_image, Set.mem_univ, true_and]
      constructor
      · rintro ⟨j, rfl⟩
        exact ⟨⟨j, by omega⟩, rfl⟩
      · rintro ⟨j, rfl⟩
        exact ⟨⟨j, by omega⟩, rfl⟩
    rw [← himg]
    exact h
  have hy_mem_krylov : y (K - 1) - w ∈
      Submodule.span ℝ
        (Set.image (fun m : Fin ((K - 2) + 1) ↦ (M ^ ((m : ℕ) + 1)) w) Set.univ) :=
    span_sub_apply_subset_krylov T₀ w y hy0 (K - 1) hspan (K - 2) (by omega) hy_mem_span
  have h_orth : ⟪w, M (y (K - 1) - w)⟫_ℝ = 0 := by
    refine Submodule.span_induction (p := fun v _ ↦ ⟪w, M v⟫_ℝ = 0) ?_ ?_ ?_ ?_ hy_mem_krylov
    · rintro _ ⟨m, _, rfl⟩
      have hpow : M ((M ^ ((m : ℕ) + 1)) w) = (M ^ ((m : ℕ) + 2)) w := by
        rw [← mul_apply_eq_comp, ← pow_succ']
      rw [hpow]
      have hbin := inner_diag_sub_cyclicSignedShift_pow hKd (m := (m : ℕ) + 2) (by omega) (by omega)
      simpa only [w, T₀, M, show (m : ℕ) + 2 ≠ 1 by omega, ↓reduceIte] using hbin
    · simp
    · intro a b _ _ ha hb
      rw [map_add, inner_add_right, ha, hb, add_zero]
    · intro c a _ ha
      rw [map_smul, real_inner_smul_right, ha, mul_zero]
  have hres : y (K - 1) - T₀ (y (K - 1)) = M w + M (y (K - 1) - w) := by
    simp only [M, LinearMap.sub_apply, one_apply_eq_self, map_sub]
    abel
  have h_inner_one : ⟪w, M w⟫_ℝ = 2 := by
    have hbin := inner_diag_sub_cyclicSignedShift_pow hKd (m := 1) le_rfl (by omega)
    simpa only [w, T₀, M, pow_one, ↓reduceIte] using hbin
  have h_inner : ⟪w, y (K - 1) - T₀ (y (K - 1))⟫_ℝ = 2 := by
    rw [hres, inner_add_right, h_inner_one, h_orth, add_zero]
  have h_cs : 2 ≤ ‖w‖ * ‖y (K - 1) - T₀ (y (K - 1))‖ := by
    rw [← h_inner]
    exact real_inner_le_norm w _
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hsqrt_pos : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr hK_pos
  have hnorm_w : ‖w‖ = Real.sqrt (K : ℝ) := by
    rw [← Real.sqrt_sq (norm_nonneg w), norm_sq_blockDiagVec hKd]
  rw [hnorm_w] at h_cs
  exact (div_le_iff₀' hsqrt_pos).mpr h_cs

/-- Park–Ryu finite-horizon fixed-point residual lower bound with a prescribed fixed point `xStar`.
For any `K ≥ 2`, `d ≥ K`, and `x₀, xStar ∈ ℝ^d`, there exists a `1`-Lipschitz (isometric) operator
`T` fixing `xStar` such that every span-respecting sequence starting at `x₀` satisfies
`2 * ‖x₀ - xStar‖ / K ≤ ‖x (K - 1) - T (x (K - 1))‖`. -/
theorem exists_nonexpansive_span_residual_lower_bound_of_fixedPt {K d : ℕ}
    (hK : 2 ≤ K) (hKd : K ≤ d) (x₀ xStar : EuclideanSpace ℝ (Fin d)) :
    ∃ T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      LipschitzWith 1 T ∧ Function.IsFixedPt T xStar ∧
        ∀ x : ℕ → EuclideanSpace ℝ (Fin d), x 0 = x₀ →
          (∀ k : ℕ, 1 ≤ k → k ≤ K - 1 →
            x k - x₀ ∈ Submodule.span ℝ
              (Set.image (fun j : Fin k ↦ x j - T (x j)) Set.univ)) →
          2 * ‖x₀ - xStar‖ / (K : ℝ) ≤ ‖x (K - 1) - T (x (K - 1))‖ := by
  by_cases h0 : x₀ = xStar
  · refine ⟨id, LipschitzWith.id, rfl, fun x _ _ ↦ ?_⟩
    subst h0
    simp
  · let w : EuclideanSpace ℝ (Fin d) := blockDiagVec K d
    let T₀ : Module.End ℝ (EuclideanSpace ℝ (Fin d)) := cyclicSignedShift K d
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    have hsqrt_pos : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr hK_pos
    have hv_pos : 0 < ‖x₀ - xStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h0)
    let r : ℝ := ‖x₀ - xStar‖ / Real.sqrt (K : ℝ)
    have hr_pos : 0 < r := div_pos hv_pos hsqrt_pos
    have hr_ne : r ≠ 0 := ne_of_gt hr_pos
    let u : EuclideanSpace ℝ (Fin d) := r • w
    let v : EuclideanSpace ℝ (Fin d) := x₀ - xStar
    let Qlin : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
      InnerProductSpace.orthoReflectionLinearMap u v
    have hnorm_w : ‖w‖ = Real.sqrt (K : ℝ) := by
      rw [← Real.sqrt_sq (norm_nonneg w), norm_sq_blockDiagVec hKd]
    have hnorm_uv : ‖u‖ = ‖v‖ := by
      simp only [u, v, norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos, hnorm_w, r]
      exact div_mul_cancel₀ _ (ne_of_gt hsqrt_pos)
    have hQu : Qlin u = v := InnerProductSpace.orthoReflection_map_of_norm_eq hnorm_uv
    have hQ_inv : ∀ z, Qlin (Qlin z) = z := InnerProductSpace.orthoReflection_involutive u v
    have hQv : Qlin v = u := by
      rw [← hQu, hQ_inv]
    let T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun z ↦ xStar + Qlin (T₀ (Qlin (z - xStar)))
    refine ⟨T, ?_, ?_, ?_⟩
    · refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
      have hdiff : T a - T b = Qlin (T₀ (Qlin (a - b))) := by
        simp only [T, add_sub_add_left_eq_sub, ← map_sub, sub_sub_sub_cancel_right]
      change ‖T a - T b‖ ≤ ‖a - b‖
      rw [hdiff]
      change ‖InnerProductSpace.orthoReflection u v
          (T₀ (InnerProductSpace.orthoReflection u v (a - b)))‖ ≤ ‖a - b‖
      rw [InnerProductSpace.norm_orthoReflection, norm_cyclicSignedShift hKd,
        InnerProductSpace.norm_orthoReflection]
    · simp only [Function.IsFixedPt, T, sub_self, map_zero, add_zero]
    · intro x hx0 hspan
      let L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) := r⁻¹ • Qlin
      let y : ℕ → EuclideanSpace ℝ (Fin d) := fun k ↦ L (x k - xStar)
      have hy0 : y 0 = w := by
        simp only [y, L, LinearMap.smul_apply, hx0]
        change r⁻¹ • Qlin v = w
        rw [hQv]
        simp only [u, inv_smul_smul₀ hr_ne]
      have hy_diff : ∀ k : ℕ, y k - w = L (x k - x₀) := by
        intro k
        calc y k - w = y k - y 0 := by rw [hy0]
          _ = L (x k - xStar) - L (x₀ - xStar) := by simp only [y, hx0]
          _ = L ((x k - xStar) - (x₀ - xStar)) := (map_sub L _ _).symm
          _ = L (x k - x₀) := by rw [sub_sub_sub_cancel_right]
      have hy_res : ∀ k : ℕ, y k - T₀ (y k) = L (x k - T (x k)) := by
        intro k
        have hx_res : x k - T (x k) = (x k - xStar) - Qlin (T₀ (Qlin (x k - xStar))) := by
          simp only [T]
          abel
        rw [hx_res, map_sub]
        simp only [y, L, LinearMap.smul_apply, map_smul, hQ_inv]
      have hy_span : ∀ k : ℕ, 1 ≤ k → k ≤ K - 1 →
          y k - w ∈ Submodule.span ℝ
            (Set.image (fun j : Fin k ↦ y j - T₀ (y j)) Set.univ) := by
        intro k hk1 hkK
        rw [hy_diff k]
        have hmem : L (x k - x₀) ∈ Submodule.map L (Submodule.span ℝ
            (Set.image (fun j : Fin k ↦ x j - T (x j)) Set.univ)) :=
          Submodule.mem_map_of_mem (hspan k hk1 hkK)
        rw [Submodule.map_span, ← Set.image_comp] at hmem
        have himg : (L ∘ fun j : Fin k ↦ x j - T (x j)) = (fun j : Fin k ↦ y j - T₀ (y j)) := by
          funext j
          exact (hy_res j).symm
        simpa only [himg] using hmem
      have hbase := base_cyclicSignedShift_span_lower_bound hK hKd y hy0 hy_span
      have hnorm_res : ‖y (K - 1) - T₀ (y (K - 1))‖ =
          r⁻¹ * ‖x (K - 1) - T (x (K - 1))‖ := by
        rw [hy_res (K - 1)]
        simp only [L, LinearMap.smul_apply, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hr_pos)]
        exact congrArg (r⁻¹ * ·) (InnerProductSpace.norm_orthoReflection u v _)
      rw [hnorm_res] at hbase
      have hmul := mul_le_mul_of_nonneg_left hbase (le_of_lt hr_pos)
      rw [← mul_assoc, mul_inv_cancel₀ hr_ne, one_mul] at hmul
      have hcalc : r * (2 / Real.sqrt (K : ℝ)) = 2 * ‖x₀ - xStar‖ / (K : ℝ) := by
        simp only [r]
        rw [div_mul_div_comm, mul_comm ‖x₀ - xStar‖ 2, Real.mul_self_sqrt (le_of_lt hK_pos)]
      rwa [hcalc] at hmul

/-- Park–Ryu finite-horizon fixed-point residual lower bound on `EuclideanSpace ℝ (Fin d)` for
`d ≥ K ≥ 2`: for any initial point `x₀`, there exists a `1`-Lipschitz operator `T` with a distinct
fixed point `xStar ≠ x₀` such that every span-respecting sequence starting at `x₀` satisfies
`2 * ‖x₀ - xStar‖ / K ≤ ‖x (K - 1) - T (x (K - 1))‖`. -/
theorem exists_nonexpansive_span_residual_lower_bound {K d : ℕ}
    (hK : 2 ≤ K) (hKd : K ≤ d) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (xStar : EuclideanSpace ℝ (Fin d)),
      LipschitzWith 1 T ∧ Function.IsFixedPt T xStar ∧ x₀ ≠ xStar ∧
        ∀ x : ℕ → EuclideanSpace ℝ (Fin d), x 0 = x₀ →
          (∀ k : ℕ, 1 ≤ k → k ≤ K - 1 →
            x k - x₀ ∈ Submodule.span ℝ
              (Set.image (fun j : Fin k ↦ x j - T (x j)) Set.univ)) →
          2 * ‖x₀ - xStar‖ / (K : ℝ) ≤ ‖x (K - 1) - T (x (K - 1))‖ := by
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  let xStar : EuclideanSpace ℝ (Fin d) := x₀ - e₀
  have hne : x₀ ≠ xStar := by
    intro h
    have he0 : e₀ = 0 := by
      have hsub : x₀ - xStar = 0 := sub_eq_zero.mpr h
      simpa only [xStar, sub_sub_cancel] using hsub
    have hval := congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z ⟨0, by omega⟩) he0
    simp [e₀] at hval
  obtain ⟨T, hLip, hFix, hBound⟩ :=
    exists_nonexpansive_span_residual_lower_bound_of_fixedPt hK hKd x₀ xStar
  exact ⟨T, xStar, hLip, hFix, hne, hBound⟩

end ParkRyuLowerBound

end MonotoneOperator
