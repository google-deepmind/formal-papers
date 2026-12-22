/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Fredholm.BlockToeplitzSection

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Cosine--Sine Finite-Section Partition and Compact Cutoff Estimates

For block Toeplitz finite sections `blockFiniteSection A m` on
`EuclideanSpace ℂ (Fin (m + 1) × Fin n)`, this module establishes the two technical analytic
ingredients behind Bottcher's K-splitting lower bound:

1. **Cosine--sine partition of unity and commutator decay** (`PaperLib.BlockToeplitz.cosScaleOp`,
   `PaperLib.BlockToeplitz.sinScaleOp`,
   `PaperLib.BlockToeplitz.norm_cosScaleOp_sq_add_sinScaleOp_sq`,
   `PaperLib.BlockToeplitz.tendsto_commutator_cosScaleOp_sinScaleOp`):
   diagonal scaling operators `cos(π r / (2m))` and `sin(π r / (2m))` satisfy
   `‖C_m x‖^2 + ‖S_m x‖^2 = ‖x‖^2` and commute asymptotically in operator norm with
   `blockFiniteSection A m` (`‖[H_m(A), C_m]‖ → 0` and `‖[H_m(A), S_m]‖ → 0`) via uniform
   trigonometric-polynomial approximation.
2. **Semicommutator energy identities and boundary cutoff decay**
   (`PaperLib.BlockToeplitz.blockSemicommutator`,
   `PaperLib.BlockToeplitz.isCompactOperator_blockSemicommutator`,
   `PaperLib.BlockToeplitz.norm_continuousBlockToeplitz_inclusion_sq`,
   `PaperLib.BlockToeplitz.norm_reflected_continuousBlockToeplitz_reflection_sq`,
   `PaperLib.BlockToeplitz.norm_blockFiniteProjection_inclusion_sinScaleOp_le`,
   `PaperLib.BlockToeplitz.norm_blockFiniteProjection_reflection_cosScaleOp_le`,
   `PaperLib.BlockToeplitz.inner_compact_bound_of_blockFiniteProjection`):
   exact quadratic-form Widom--Silbermann identities relating `‖T_A(ι_m y)‖^2` and
   `‖T_{\widetilde{A}}(W_m ι_m y)‖^2` to `‖H_m(A) y‖^2` plus compact semicommutator pairings,
   together with `O(k_0 / m)` projection decay near the opposite boundary.

## Main declarations

* `PaperLib.BlockToeplitz.cosScaleOp`, `PaperLib.BlockToeplitz.sinScaleOp`,
  `PaperLib.BlockToeplitz.norm_cosScaleOp_sq_add_sinScaleOp_sq`,
  `PaperLib.BlockToeplitz.tendsto_commutator_cosScaleOp_sinScaleOp`.
* `PaperLib.BlockToeplitz.blockSemicommutator`,
  `PaperLib.BlockToeplitz.isCompactOperator_blockSemicommutator`,
  `PaperLib.BlockToeplitz.blockFiniteProjection_blockFiniteInclusion`,
  `PaperLib.BlockToeplitz.norm_blockFiniteReflection_blockFiniteInclusion`,
  `PaperLib.BlockToeplitz.norm_continuousBlockToeplitz_inclusion_sq`,
  `PaperLib.BlockToeplitz.norm_reflected_continuousBlockToeplitz_reflection_sq`,
  `PaperLib.BlockToeplitz.norm_blockFiniteProjection_inclusion_sinScaleOp_le`,
  `PaperLib.BlockToeplitz.norm_blockFiniteProjection_reflection_cosScaleOp_le`,
  `PaperLib.BlockToeplitz.inner_compact_bound_of_blockFiniteProjection`.

## References

* K. Monkman, J. Sirker, *Hidden zero modes and topology of multiband non-Hermitian systems*,
  arXiv:2405.09728 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti
open _root_ (Matrix)
open scoped BigOperators InnerProductSpace Matrix Topology

namespace PaperLib.BlockToeplitz

section CosineSinePartition

private lemma euclideanSpace_inner_single_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : EuclideanSpace ℂ ι) (p : ι) :
    ⟪PiLp.single 2 p (1 : ℂ), x⟫_ℂ = x p := by
  rw [PiLp.inner_apply, Finset.sum_eq_single p]
  · simp
  · intro q _ hqp; simp [hqp]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private lemma euclideanSpace_eq_sum_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : EuclideanSpace ℂ ι) :
    x = ∑ p : ι, x p • PiLp.single 2 p (1 : ℂ) := by
  ext p
  rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single p]
  · simp [PiLp.smul_apply]
  · intro q _ hqp; simp [PiLp.smul_apply, hqp.symm]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private def diagScaleOp (n m : ℕ) (f : Fin (m + 1) → ℝ) {B : ℝ} (hB_nn : 0 ≤ B)
    (hB : ∀ r : Fin (m + 1), |f r| ≤ B) :
    EuclideanSpace ℂ (Fin (m + 1) × Fin n) →L[ℂ]
      EuclideanSpace ℂ (Fin (m + 1) × Fin n) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 fun p : Fin (m + 1) × Fin n ↦ (f p.1 : ℂ) * x p
      map_add' := fun x y ↦ by ext p; simp [mul_add]
      map_smul' := fun c x ↦ by ext p; simp; ring }
    B
    fun x ↦ by
      have hsq : ‖WithLp.toLp 2 (fun p : Fin (m + 1) × Fin n ↦ (f p.1 : ℂ) * x p)‖ ^ 2 ≤
          (B * ‖x‖) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
        refine Finset.sum_le_sum fun p _ ↦ ?_
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (abs_nonneg _) (hB p.1) 2) (sq_nonneg _)
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hB_nn (norm_nonneg _))
        two_ne_zero).mp hsq

private lemma diagScaleOp_apply (n m : ℕ) (f : Fin (m + 1) → ℝ) {B : ℝ} (hB_nn : 0 ≤ B)
    (hB : ∀ r : Fin (m + 1), |f r| ≤ B)
    (x : EuclideanSpace ℂ (Fin (m + 1) × Fin n)) (p : Fin (m + 1) × Fin n) :
    diagScaleOp n m f hB_nn hB x p = (f p.1 : ℂ) * x p := rfl

private lemma diagScaleOp_norm_le (n m : ℕ) (f : Fin (m + 1) → ℝ) {B : ℝ} (hB_nn : 0 ≤ B)
    (hB : ∀ r : Fin (m + 1), |f r| ≤ B) :
    ‖diagScaleOp n m f hB_nn hB‖ ≤ B :=
  LinearMap.mkContinuous_norm_le _ hB_nn _

private lemma diagScaleOp_single (n m : ℕ) (f : Fin (m + 1) → ℝ) {B : ℝ} (hB_nn : 0 ≤ B)
    (hB : ∀ r : Fin (m + 1), |f r| ≤ B) (r : Fin (m + 1)) (a : Fin n) :
    diagScaleOp n m f hB_nn hB (PiLp.single 2 (r, a) (1 : ℂ)) =
      (f r : ℂ) • PiLp.single 2 (r, a) (1 : ℂ) := by
  ext p
  rw [diagScaleOp_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
  by_cases hp : p = (r, a)
  · subst hp; simp
  · simp [hp]

private def trigPolySymbol {n : ℕ} (coeff : Fin n → Fin n → ℤ →₀ ℂ) :
    C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ) :=
  ofMatrixContinuousMap
    (Matrix.of fun i j ↦ ∑ k ∈ (coeff i j).support, coeff i j k • AddCircle.fourier (T := 1) k)

private lemma continuous_fourier_term (c : ℤ → ℂ) (z k : ℤ) :
    Continuous (fun t : UnitAddCircle ↦
      c k * ((AddCircle.fourier (T := 1) (-z) t : ℂ) *
        (AddCircle.fourier (T := 1) k t : ℂ))) :=
  continuous_const.mul ((AddCircle.fourier (T := 1) (-z)).continuous.mul
    (AddCircle.fourier (T := 1) k).continuous)

private lemma continuous_fourier_sum (s : Finset ℤ) (c : ℤ → ℂ) (z : ℤ) :
    Continuous (fun t : UnitAddCircle ↦
      ∑ j ∈ s, c j * ((AddCircle.fourier (T := 1) (-z) t : ℂ) *
        (AddCircle.fourier (T := 1) j t : ℂ))) := by
  have h : (fun t : UnitAddCircle ↦
      ∑ j ∈ s, c j * ((AddCircle.fourier (T := 1) (-z) t : ℂ) *
        (AddCircle.fourier (T := 1) j t : ℂ))) =
      ⇑(∑ j ∈ s, c j • (AddCircle.fourier (T := 1) (-z) *
        AddCircle.fourier (T := 1) j) : C(UnitAddCircle, ℂ)) := by
    ext t; simp [smul_eq_mul]
  rw [h]
  exact ContinuousMap.continuous _

private lemma fourierCoeff_sum_fourier (s : Finset ℤ) (c : ℤ → ℂ) (z : ℤ) :
    AddCircle.fourierCoeff (⇑(∑ k ∈ s, c k • AddCircle.fourier (T := 1) k)) z =
      ∑ k ∈ s, if z = k then c k else 0 := by
  have heq : (fun t : UnitAddCircle ↦
      AddCircle.fourier (T := 1) (-z) t • (∑ k ∈ s, c k • AddCircle.fourier (T := 1) k) t) =
      fun t : UnitAddCircle ↦
        ∑ k ∈ s, c k * ((AddCircle.fourier (T := 1) (-z) t : ℂ) *
          (AddCircle.fourier (T := 1) k t : ℂ)) := by
    ext t
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  change ∫ t : UnitAddCircle,
      AddCircle.fourier (T := 1) (-z) t • (∑ k ∈ s, c k • AddCircle.fourier (T := 1) k) t
        ∂AddCircle.haarAddCircle = _
  rw [heq]
  clear heq
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    have hc1 : Continuous (fun t : UnitAddCircle ↦
        c k * ((AddCircle.fourier (T := 1) (-z) t : ℂ) *
          (AddCircle.fourier (T := 1) k t : ℂ))) :=
      continuous_fourier_term c z k
    have hc2 : Continuous (fun t : UnitAddCircle ↦
        ∑ j ∈ s, c j * ((AddCircle.fourier (T := 1) (-z) t : ℂ) *
          (AddCircle.fourier (T := 1) j t : ℂ))) :=
      continuous_fourier_sum s c z
    have hi1 : Integrable (fun t : UnitAddCircle ↦
        c k * ((AddCircle.fourier (T := 1) (-z) t : ℂ) *
          (AddCircle.fourier (T := 1) k t : ℂ)))
        AddCircle.haarAddCircle :=
      hc1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hi2 : Integrable (fun t : UnitAddCircle ↦
        ∑ j ∈ s, c j * ((AddCircle.fourier (T := 1) (-z) t : ℂ) *
          (AddCircle.fourier (T := 1) j t : ℂ)))
        AddCircle.haarAddCircle :=
      hc2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hsplit : (fun t : UnitAddCircle ↦
        ∑ j ∈ insert k s, c j * ((AddCircle.fourier (T := 1) (-z) t : ℂ) *
          (AddCircle.fourier (T := 1) j t : ℂ))) =
        fun t : UnitAddCircle ↦
          c k * ((AddCircle.fourier (T := 1) (-z) t : ℂ) *
            (AddCircle.fourier (T := 1) k t : ℂ)) +
          ∑ j ∈ s, c j * ((AddCircle.fourier (T := 1) (-z) t : ℂ) *
            (AddCircle.fourier (T := 1) j t : ℂ)) := by
      ext t; exact Finset.sum_insert hk
    rw [hsplit, integral_add hi1 hi2, ih, Finset.sum_insert hk, integral_const_mul]
    have hf := congrFun (AddCircle.fourierCoeff_fourier (T := 1) k) z
    simp only [AddCircle.fourierCoeff, smul_eq_mul, Pi.single_apply] at hf
    rw [hf]
    split_ifs <;> ring

private lemma norm_sum_ite_unique_sq_le {α : Type*} [Fintype α]
    (P : α → Prop) [DecidablePred P] (huniq : ∀ a b, P a → P b → a = b) (g : α → ℂ) :
    ‖∑ a : α, if P a then g a else 0‖ ^ 2 = ∑ a : α, if P a then ‖g a‖ ^ 2 else 0 := by
  classical
  by_cases hex : ∃ a : α, P a
  · obtain ⟨a₀, ha₀⟩ := hex
    rw [Finset.sum_eq_single a₀, Finset.sum_eq_single a₀]
    · simp [ha₀]
    · intro b _ hba; simp [mt (fun hb ↦ huniq b a₀ hb ha₀) hba]
    · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro b _ hba; simp [mt (fun hb ↦ huniq b a₀ hb ha₀) hba]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · push Not at hex
    simp [hex]

private lemma sum_ite_unique_le_of_nonneg {α : Type*} [Fintype α]
    (P : α → Prop) [DecidablePred P] (huniq : ∀ a b, P a → P b → a = b)
    (c : ℝ) (hc : 0 ≤ c) :
    (∑ a : α, if P a then c else 0) ≤ c := by
  classical
  by_cases hex : ∃ a : α, P a
  · obtain ⟨a₀, ha₀⟩ := hex
    rw [Finset.sum_eq_single a₀]
    · simp [ha₀]
    · intro b _ hba; simp [mt (fun hb ↦ huniq b a₀ hb ha₀) hba]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · push Not at hex
    simpa [hex] using hc

private lemma norm_commutator_trigPolySymbol_le {n m : ℕ} (hm : 0 < m)
    (coeff : Fin n → Fin n → ℤ →₀ ℂ) (f : Fin (m + 1) → ℝ)
    {B L : ℝ} (hB_nn : 0 ≤ B) (hB : ∀ r : Fin (m + 1), |f r| ≤ B) (hL_nn : 0 ≤ L)
    (hLip : ∀ r c : Fin (m + 1), |f r - f c| ≤ L * |(r : ℝ) - c| / (m : ℝ)) :
    ‖blockFiniteSection (trigPolySymbol coeff) m ∘L diagScaleOp n m f hB_nn hB -
      diagScaleOp n m f hB_nn hB ∘L blockFiniteSection (trigPolySymbol coeff) m‖ ≤
      ∑ a : Fin n, ∑ b : Fin n,
        ∑ k ∈ (coeff a b).support, ‖coeff a b k‖ * L * (k.natAbs : ℝ) / (m : ℝ) := by
  let D := diagScaleOp n m f hB_nn hB
  let P := trigPolySymbol coeff
  have _hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsum_nn : 0 ≤ ∑ a : Fin n, ∑ b : Fin n,
      ∑ k ∈ (coeff a b).support, ‖coeff a b k‖ * L * (k.natAbs : ℝ) / (m : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
      positivity
  refine ContinuousLinearMap.opNorm_le_bound _ hsum_nn fun x ↦ ?_
  let v : Fin n → Fin n → ℤ → EuclideanSpace ℂ (Fin (m + 1) × Fin n) := fun a b k ↦
    WithLp.toLp 2 fun p : Fin (m + 1) × Fin n ↦
      if p.2 = a then ∑ c₀ : Fin (m + 1),
        if (p.1 : ℤ) - c₀ = k then coeff a b k * ((f c₀ : ℂ) - (f p.1 : ℂ)) * x (c₀, b) else 0
      else 0
  have hv_apply (a b : Fin n) (k : ℤ) (r : Fin (m + 1)) (a' : Fin n) :
      v a b k (r, a') = if a' = a then ∑ c₀ : Fin (m + 1),
        if (r : ℤ) - c₀ = k then coeff a b k * ((f c₀ : ℂ) - (f r : ℂ)) * x (c₀, b) else 0
      else 0 := rfl
  have hw_eq : (blockFiniteSection P m ∘L D - D ∘L blockFiniteSection P m) x =
      ∑ a : Fin n, ∑ b : Fin n, ∑ k ∈ (coeff a b).support, v a b k := by
    ext ⟨r, a'⟩
    have hsum_v : (∑ a : Fin n, ∑ b : Fin n, ∑ k ∈ (coeff a b).support, v a b k) (r, a') =
        ∑ a : Fin n, ∑ b : Fin n, ∑ k ∈ (coeff a b).support, v a b k (r, a') := by
      rw [← euclideanSpace_inner_single_left _ (r, a'), inner_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [inner_sum]
      exact Finset.sum_congr rfl fun k _ ↦ euclideanSpace_inner_single_left _ _
    rw [hsum_v]
    have hlhs : ((blockFiniteSection P m ∘L D - D ∘L blockFiniteSection P m) x) (r, a') =
        ∑ b : Fin n, ∑ c₀ : Fin (m + 1),
          ((f c₀ : ℂ) - (f r : ℂ)) * x (c₀, b) *
            ⟪PiLp.single 2 (r, a') (1 : ℂ),
              blockFiniteSection P m (PiLp.single 2 (c₀, b) (1 : ℂ))⟫_ℂ := by
      rw [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        PiLp.sub_apply, diagScaleOp_apply,
        ← euclideanSpace_inner_single_left (blockFiniteSection P m (D x)) (r, a'),
        ← euclideanSpace_inner_single_left (blockFiniteSection P m x) (r, a')]
      have houter :
          ⟪PiLp.single 2 (r, a') (1 : ℂ), blockFiniteSection P m (D x)⟫_ℂ -
            (f r : ℂ) * ⟪PiLp.single 2 (r, a') (1 : ℂ), blockFiniteSection P m x⟫_ℂ =
          ∑ c₀ : Fin (m + 1), ∑ b : Fin n,
            ((f c₀ : ℂ) - (f r : ℂ)) * x (c₀, b) *
              ⟪PiLp.single 2 (r, a') (1 : ℂ),
                blockFiniteSection P m (PiLp.single 2 (c₀, b) (1 : ℂ))⟫_ℂ := by
        conv_lhs => rw [euclideanSpace_eq_sum_single x, Fintype.sum_prod_type]
        rw [map_sum D, map_sum (blockFiniteSection P m), map_sum (blockFiniteSection P m),
          inner_sum, inner_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun c₀ _ ↦ ?_
        dsimp only [D]
        rw [map_sum, map_sum, map_sum, inner_sum, inner_sum, Finset.mul_sum,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        simp only [map_smul, diagScaleOp_single, inner_smul_right]
        ring
      exact houter.trans Finset.sum_comm
    have hentry (b : Fin n) (c₀ : Fin (m + 1)) :
        ⟪PiLp.single 2 (r, a') (1 : ℂ),
          blockFiniteSection P m (PiLp.single 2 (c₀, b) (1 : ℂ))⟫_ℂ =
          ∑ k ∈ (coeff a' b).support, if (r : ℤ) - c₀ = k then coeff a' b k else 0 := by
      rw [blockFiniteSection_single_inner]
      have hce : continuousMatrixEntry P a' b =
          ∑ k ∈ (coeff a' b).support, coeff a' b k • AddCircle.fourier (T := 1) k := by
        simp [P, trigPolySymbol]
      rw [hce, fourierCoeff_sum_fourier]
    rw [hlhs]
    simp_rw [hentry, Finset.mul_sum, hv_apply]
    have hrhs : (∑ a : Fin n, ∑ b : Fin n, ∑ k ∈ (coeff a b).support,
        if a' = a then ∑ c₀ : Fin (m + 1),
          if (r : ℤ) - c₀ = k then coeff a b k * ((f c₀ : ℂ) - (f r : ℂ)) * x (c₀, b) else 0
        else 0) =
        ∑ b : Fin n, ∑ k ∈ (coeff a' b).support, ∑ c₀ : Fin (m + 1),
          if (r : ℤ) - c₀ = k then coeff a' b k * ((f c₀ : ℂ) - (f r : ℂ)) * x (c₀, b)
          else 0 := by
      rw [Finset.sum_eq_single a']
      · simp
      · intro a _ haa; simp [Ne.symm haa]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hrhs]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c₀ _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> ring
  have hv_norm (a b : Fin n) (k : ℤ) :
      ‖v a b k‖ ≤ (‖coeff a b k‖ * L * (k.natAbs : ℝ) / (m : ℝ)) * ‖x‖ := by
    let C : ℝ := ‖coeff a b k‖ * L * (k.natAbs : ℝ) / (m : ℝ)
    have hC_nn : 0 ≤ C := by positivity
    have hsq : ‖v a b k‖ ^ 2 ≤ (C * ‖x‖) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
      have ha_only : (∑ r : Fin (m + 1), ∑ a' : Fin n, ‖v a b k (r, a')‖ ^ 2) =
          ∑ r : Fin (m + 1), ‖v a b k (r, a)‖ ^ 2 := by
        refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_eq_single a ?_ ?_
        · intro a' _ ha'
          have h0 : v a b k (r, a') = 0 := by simp [hv_apply, ha']
          simp [h0]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [ha_only]
      have hr_sq (r : Fin (m + 1)) : ‖v a b k (r, a)‖ ^ 2 =
          ∑ c₀ : Fin (m + 1), if (r : ℤ) - c₀ = k then
            ‖coeff a b k * ((f c₀ : ℂ) - (f r : ℂ)) * x (c₀, b)‖ ^ 2 else 0 := by
        have hval : ‖v a b k (r, a)‖ ^ 2 = ‖∑ c₀ : Fin (m + 1), if (r : ℤ) - c₀ = k then
            coeff a b k * ((f c₀ : ℂ) - (f r : ℂ)) * x (c₀, b) else 0‖ ^ 2 := by
          simp only [hv_apply, ↓reduceIte]
        rw [hval]
        exact norm_sum_ite_unique_sq_le (fun c₀ : Fin (m + 1) ↦ (r : ℤ) - c₀ = k)
          (fun c₁ c₂ h1 h2 ↦ Fin.ext (by omega)) _
      simp_rw [hr_sq]
      calc (∑ r : Fin (m + 1), ∑ c₀ : Fin (m + 1),
              if (r : ℤ) - c₀ = k then
                ‖coeff a b k * ((f c₀ : ℂ) - (f r : ℂ)) * x (c₀, b)‖ ^ 2 else 0)
          ≤ ∑ r : Fin (m + 1), ∑ c₀ : Fin (m + 1),
              if (r : ℤ) - c₀ = k then C ^ 2 * ‖x (c₀, b)‖ ^ 2 else 0 := by
            refine Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun c₀ _ ↦ ?_
            split_ifs with hrc
            · have hdiff : |(r : ℝ) - c₀| = (k.natAbs : ℝ) := by
                have hcast : ((r : ℝ) - c₀) = (k : ℝ) := by exact_mod_cast hrc
                rw [hcast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
              have hf_le : ‖(f c₀ : ℂ) - (f r : ℂ)‖ ≤ L * (k.natAbs : ℝ) / (m : ℝ) := by
                rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
                simpa [hdiff] using hLip r c₀
              have hn : ‖coeff a b k * ((f c₀ : ℂ) - (f r : ℂ)) * x (c₀, b)‖ ≤
                  C * ‖x (c₀, b)‖ := by
                rw [norm_mul, norm_mul]
                calc ‖coeff a b k‖ * ‖(f c₀ : ℂ) - (f r : ℂ)‖ * ‖x (c₀, b)‖
                    ≤ ‖coeff a b k‖ * (L * (k.natAbs : ℝ) / (m : ℝ)) * ‖x (c₀, b)‖ := by
                      gcongr
                  _ = C * ‖x (c₀, b)‖ := by dsimp [C]; ring
              simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hn 2
            · exact le_rfl
        _ = ∑ c₀ : Fin (m + 1), ∑ r : Fin (m + 1),
              if (r : ℤ) - c₀ = k then C ^ 2 * ‖x (c₀, b)‖ ^ 2 else 0 := Finset.sum_comm
        _ ≤ ∑ c₀ : Fin (m + 1), C ^ 2 * ‖x (c₀, b)‖ ^ 2 := by
            refine Finset.sum_le_sum fun c₀ _ ↦ ?_
            exact sum_ite_unique_le_of_nonneg (fun r : Fin (m + 1) ↦ (r : ℤ) - c₀ = k)
              (fun r₁ r₂ h1 h2 ↦ Fin.ext (by omega)) _ (by positivity)
        _ = C ^ 2 * ∑ c₀ : Fin (m + 1), ‖x (c₀, b)‖ ^ 2 := (Finset.mul_sum _ _ _).symm
        _ ≤ C ^ 2 * ‖x‖ ^ 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg C)
            rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
            refine Finset.sum_le_sum fun c₀ _ ↦ Finset.single_le_sum
              (f := fun b' : Fin n ↦ ‖x (c₀, b')‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ b)
        _ = (C * ‖x‖) ^ 2 := by ring
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hC_nn (norm_nonneg _)) two_ne_zero).mp
      hsq
  rw [hw_eq]
  calc ‖∑ a : Fin n, ∑ b : Fin n, ∑ k ∈ (coeff a b).support, v a b k‖
      ≤ ∑ a : Fin n, ∑ b : Fin n, ∑ k ∈ (coeff a b).support, ‖v a b k‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _))
    _ ≤ ∑ a : Fin n, ∑ b : Fin n, ∑ k ∈ (coeff a b).support,
          (‖coeff a b k‖ * L * (k.natAbs : ℝ) / (m : ℝ)) * ‖x‖ :=
          Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦
            Finset.sum_le_sum fun k _ ↦ hv_norm a b k
    _ = (∑ a : Fin n, ∑ b : Fin n, ∑ k ∈ (coeff a b).support,
          ‖coeff a b k‖ * L * (k.natAbs : ℝ) / (m : ℝ)) * ‖x‖ := by
          simp_rw [← Finset.sum_mul]

private lemma exists_trigPoly_close_entry (φ : C(UnitAddCircle, ℂ)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (c : ℤ →₀ ℂ),
      ‖(∑ k ∈ c.support, c k • AddCircle.fourier (T := 1) k) - φ‖ < δ := by
  have hd : Dense (Submodule.span ℂ
      (Set.range (@AddCircle.fourier 1)) : Set C(UnitAddCircle, ℂ)) := by
    simpa [Submodule.dense_iff_topologicalClosure_eq_top] using
      (AddCircle.span_fourier_closure_eq_top (T := 1))
  obtain ⟨p, hp_mem, hp_dist⟩ := Metric.mem_closure_iff.mp (hd.closure_eq ▸ Set.mem_univ φ) δ hδ
  rw [SetLike.mem_coe, Finsupp.mem_span_range_iff_exists_finsupp] at hp_mem
  obtain ⟨c, rfl⟩ := hp_mem
  refine ⟨c, ?_⟩
  simpa [dist_eq_norm, Finsupp.sum, norm_sub_rev] using hp_dist

/-- Diagonal cosine scaling operator `cos(π r / (2m))` on finite block-section vectors
`EuclideanSpace ℂ (Fin (m + 1) × Fin n)` (at `m = 0`, `r = 0` gives `cos 0 = 1`). -/
def cosScaleOp (n m : ℕ) :
    EuclideanSpace ℂ (Fin (m + 1) × Fin n) →L[ℂ]
      EuclideanSpace ℂ (Fin (m + 1) × Fin n) :=
  diagScaleOp n m (fun r ↦ Real.cos (Real.pi * (r : ℝ) / (2 * (m : ℝ)))) zero_le_one
    fun _ ↦ Real.abs_cos_le_one _

/-- Diagonal sine scaling operator `sin(π r / (2m))` on finite block-section vectors
`EuclideanSpace ℂ (Fin (m + 1) × Fin n)` (at `m = 0`, `r = 0` gives `sin 0 = 0`). -/
def sinScaleOp (n m : ℕ) :
    EuclideanSpace ℂ (Fin (m + 1) × Fin n) →L[ℂ]
      EuclideanSpace ℂ (Fin (m + 1) × Fin n) :=
  diagScaleOp n m (fun r ↦ Real.sin (Real.pi * (r : ℝ) / (2 * (m : ℝ)))) zero_le_one
    fun _ ↦ Real.abs_sin_le_one _

@[simp]
theorem cosScaleOp_apply (n m : ℕ)
    (x : EuclideanSpace ℂ (Fin (m + 1) × Fin n)) (p : Fin (m + 1) × Fin n) :
    cosScaleOp n m x p =
      (Real.cos (Real.pi * (p.1 : ℝ) / (2 * (m : ℝ))) : ℂ) * x p := by
  rw [cosScaleOp, diagScaleOp_apply]

@[simp]
theorem sinScaleOp_apply (n m : ℕ)
    (x : EuclideanSpace ℂ (Fin (m + 1) × Fin n)) (p : Fin (m + 1) × Fin n) :
    sinScaleOp n m x p =
      (Real.sin (Real.pi * (p.1 : ℝ) / (2 * (m : ℝ))) : ℂ) * x p := by
  rw [sinScaleOp, diagScaleOp_apply]

theorem norm_cosScaleOp_le (n m : ℕ) : ‖cosScaleOp n m‖ ≤ 1 :=
  diagScaleOp_norm_le n m _ zero_le_one _

theorem norm_sinScaleOp_le (n m : ℕ) : ‖sinScaleOp n m‖ ≤ 1 :=
  diagScaleOp_norm_le n m _ zero_le_one _

/-- Pythagorean partition-of-unity identity `‖C_m x‖^2 + ‖S_m x‖^2 = ‖x‖^2`. -/
theorem norm_cosScaleOp_sq_add_sinScaleOp_sq (n m : ℕ)
    (x : EuclideanSpace ℂ (Fin (m + 1) × Fin n)) :
    ‖cosScaleOp n m x‖ ^ 2 + ‖sinScaleOp n m x‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [cosScaleOp_apply, sinScaleOp_apply, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, ← add_mul,
    Real.cos_sq_add_sin_sq, one_mul]

/-- Asymptotic commutator vanishing `‖[H_m(A), C_m]‖ → 0` and `‖[H_m(A), S_m]‖ → 0` as
`m → ∞`. -/
theorem tendsto_commutator_cosScaleOp_sinScaleOp {n : ℕ}
    (A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop,
      ‖blockFiniteSection A m ∘L cosScaleOp n m -
          cosScaleOp n m ∘L blockFiniteSection A m‖ ≤ ε ∧
      ‖blockFiniteSection A m ∘L sinScaleOp n m -
          sinScaleOp n m ∘L blockFiniteSection A m‖ ≤ ε := by
  let δ : ℝ := ε / (4 * ((n : ℝ) * n + 1))
  have hδ_pos : 0 < δ := by positivity
  have hex : ∀ p : Fin n × Fin n, ∃ c : ℤ →₀ ℂ,
      ‖(∑ k ∈ c.support, c k • AddCircle.fourier (T := 1) k) -
          continuousMatrixEntry A p.1 p.2‖ < δ :=
    fun p ↦ exists_trigPoly_close_entry (continuousMatrixEntry A p.1 p.2) hδ_pos
  choose coeff hcoeff using hex
  let cfun : Fin n → Fin n → ℤ →₀ ℂ := fun i j ↦ coeff (i, j)
  let P := trigPolySymbol cfun
  have hdiff_norm (m : ℕ) : ‖blockFiniteSection A m - blockFiniteSection P m‖ ≤ ε / 4 := by
    have heq : blockFiniteSection A m - blockFiniteSection P m = blockFiniteSection (A - P) m := by
      ext x : 1
      simp only [sub_apply, blockFiniteSection_apply, continuousBlockToeplitz_sub, map_sub]
    rw [heq]
    calc ‖blockFiniteSection (A - P) m‖
        ≤ ‖continuousBlockToeplitz (A - P)‖ := norm_blockFiniteSection_le (A - P) m
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, ‖continuousMatrixEntry (A - P) i j‖ :=
          norm_continuousBlockToeplitz_le (A - P)
      _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, δ := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          rw [continuousMatrixEntry_sub, norm_sub_rev]
          have hP : continuousMatrixEntry P i j =
              ∑ k ∈ (cfun i j).support, cfun i j k • AddCircle.fourier (T := 1) k := by
            simp [P, trigPolySymbol]
          rw [hP]
          exact (hcoeff (i, j)).le
      _ = ((n : ℝ) * n) * δ := by simp; ring
      _ ≤ ((n : ℝ) * n + 1) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ_pos.le
      _ = ε / 4 := by dsimp [δ]; field_simp
  let Bsum : ℝ := ∑ a : Fin n, ∑ b : Fin n,
    ∑ k ∈ (cfun a b).support, ‖cfun a b k‖ * (Real.pi / 2) * (k.natAbs : ℝ)
  obtain ⟨M, hM⟩ := exists_nat_gt (Bsum / (ε / 2))
  refine eventually_atTop.mpr ⟨max 1 M, fun m hm ↦ ?_⟩
  have hm_pos : 0 < m := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_left 1 M) hm)
  have hm_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hBsum_le : Bsum / (m : ℝ) ≤ ε / 2 := by
    have hdiv : Bsum / (ε / 2) < (m : ℝ) :=
      hM.trans_le (by exact_mod_cast le_trans (le_max_right 1 M) hm)
    exact (div_le_iff₀ hm_real).mpr (by
      have := (div_lt_iff₀ (show 0 < ε / 2 by positivity)).mp hdiv
      linarith)
  have hLipCos : ∀ r c : Fin (m + 1),
      |Real.cos (Real.pi * (r : ℝ) / (2 * (m : ℝ))) -
        Real.cos (Real.pi * (c : ℝ) / (2 * (m : ℝ)))| ≤
      (Real.pi / 2) * |(r : ℝ) - c| / (m : ℝ) := fun r c ↦ by
    have hl : |Real.cos (Real.pi * (r : ℝ) / (2 * (m : ℝ))) -
        Real.cos (Real.pi * (c : ℝ) / (2 * (m : ℝ)))| ≤
        |Real.pi * (r : ℝ) / (2 * (m : ℝ)) - Real.pi * (c : ℝ) / (2 * (m : ℝ))| := by
      calc |Real.cos (Real.pi * (r : ℝ) / (2 * (m : ℝ))) -
            Real.cos (Real.pi * (c : ℝ) / (2 * (m : ℝ)))|
          = dist (Real.cos (Real.pi * (r : ℝ) / (2 * (m : ℝ))))
              (Real.cos (Real.pi * (c : ℝ) / (2 * (m : ℝ)))) := (Real.dist_eq _ _).symm
        _ ≤ ((1 : NNReal) : ℝ) * dist (Real.pi * (r : ℝ) / (2 * (m : ℝ)))
              (Real.pi * (c : ℝ) / (2 * (m : ℝ))) :=
            Real.lipschitzWith_cos.dist_le_mul _ _
        _ = |Real.pi * (r : ℝ) / (2 * (m : ℝ)) - Real.pi * (c : ℝ) / (2 * (m : ℝ))| := by
            rw [NNReal.coe_one, one_mul, Real.dist_eq]
    have heq : Real.pi * (r : ℝ) / (2 * (m : ℝ)) - Real.pi * (c : ℝ) / (2 * (m : ℝ)) =
        (Real.pi / (2 * (m : ℝ))) * ((r : ℝ) - c) := by ring
    have hpos : 0 < Real.pi / (2 * (m : ℝ)) := div_pos Real.pi_pos (mul_pos two_pos hm_real)
    rw [heq, abs_mul, abs_of_pos hpos] at hl
    exact hl.trans_eq (by ring)
  have hLipSin : ∀ r c : Fin (m + 1),
      |Real.sin (Real.pi * (r : ℝ) / (2 * (m : ℝ))) -
        Real.sin (Real.pi * (c : ℝ) / (2 * (m : ℝ)))| ≤
      (Real.pi / 2) * |(r : ℝ) - c| / (m : ℝ) := fun r c ↦ by
    have hl : |Real.sin (Real.pi * (r : ℝ) / (2 * (m : ℝ))) -
        Real.sin (Real.pi * (c : ℝ) / (2 * (m : ℝ)))| ≤
        |Real.pi * (r : ℝ) / (2 * (m : ℝ)) - Real.pi * (c : ℝ) / (2 * (m : ℝ))| := by
      calc |Real.sin (Real.pi * (r : ℝ) / (2 * (m : ℝ))) -
            Real.sin (Real.pi * (c : ℝ) / (2 * (m : ℝ)))|
          = dist (Real.sin (Real.pi * (r : ℝ) / (2 * (m : ℝ))))
              (Real.sin (Real.pi * (c : ℝ) / (2 * (m : ℝ)))) := (Real.dist_eq _ _).symm
        _ ≤ ((1 : NNReal) : ℝ) * dist (Real.pi * (r : ℝ) / (2 * (m : ℝ)))
              (Real.pi * (c : ℝ) / (2 * (m : ℝ))) :=
            Real.lipschitzWith_sin.dist_le_mul _ _
        _ = |Real.pi * (r : ℝ) / (2 * (m : ℝ)) - Real.pi * (c : ℝ) / (2 * (m : ℝ))| := by
            rw [NNReal.coe_one, one_mul, Real.dist_eq]
    have heq : Real.pi * (r : ℝ) / (2 * (m : ℝ)) - Real.pi * (c : ℝ) / (2 * (m : ℝ)) =
        (Real.pi / (2 * (m : ℝ))) * ((r : ℝ) - c) := by ring
    have hpos : 0 < Real.pi / (2 * (m : ℝ)) := div_pos Real.pi_pos (mul_pos two_pos hm_real)
    rw [heq, abs_mul, abs_of_pos hpos] at hl
    exact hl.trans_eq (by ring)
  have hcomm_split (D : EuclideanSpace ℂ (Fin (m + 1) × Fin n) →L[ℂ]
      EuclideanSpace ℂ (Fin (m + 1) × Fin n)) (hD : ‖D‖ ≤ 1)
      (hP : ‖blockFiniteSection P m ∘L D - D ∘L blockFiniteSection P m‖ ≤ ε / 2) :
      ‖blockFiniteSection A m ∘L D - D ∘L blockFiniteSection A m‖ ≤ ε := by
    have hid : blockFiniteSection A m ∘L D - D ∘L blockFiniteSection A m =
        (blockFiniteSection A m - blockFiniteSection P m) ∘L D -
        D ∘L (blockFiniteSection A m - blockFiniteSection P m) +
        (blockFiniteSection P m ∘L D - D ∘L blockFiniteSection P m) := by
      ext x : 1; simp [ContinuousLinearMap.comp_apply]; abel
    rw [hid]
    have h1 := ((blockFiniteSection A m - blockFiniteSection P m).opNorm_comp_le D).trans
      (mul_le_mul (hdiff_norm m) hD (norm_nonneg D) (by positivity))
    have h2 := (D.opNorm_comp_le (blockFiniteSection A m - blockFiniteSection P m)).trans
      (mul_le_mul hD (hdiff_norm m) (norm_nonneg _) zero_le_one)
    calc ‖(blockFiniteSection A m - blockFiniteSection P m) ∘L D -
            D ∘L (blockFiniteSection A m - blockFiniteSection P m) +
            (blockFiniteSection P m ∘L D - D ∘L blockFiniteSection P m)‖
        ≤ ‖(blockFiniteSection A m - blockFiniteSection P m) ∘L D -
            D ∘L (blockFiniteSection A m - blockFiniteSection P m)‖ +
            ‖blockFiniteSection P m ∘L D - D ∘L blockFiniteSection P m‖ := norm_add_le _ _
      _ ≤ (‖(blockFiniteSection A m - blockFiniteSection P m) ∘L D‖ +
            ‖D ∘L (blockFiniteSection A m - blockFiniteSection P m)‖) + ε / 2 :=
            add_le_add (norm_sub_le _ _) hP
      _ ≤ ((ε / 4 * 1) + (1 * (ε / 4))) + ε / 2 := add_le_add (add_le_add h1 h2) le_rfl
      _ = ε := by ring
  have hPcos : ‖blockFiniteSection P m ∘L cosScaleOp n m -
      cosScaleOp n m ∘L blockFiniteSection P m‖ ≤ ε / 2 := by
    have hb := norm_commutator_trigPolySymbol_le hm_pos cfun
      (fun r ↦ Real.cos (Real.pi * (r : ℝ) / (2 * (m : ℝ)))) zero_le_one
      (fun _ ↦ Real.abs_cos_le_one _) (by positivity) hLipCos
    have heq : (∑ a : Fin n, ∑ b : Fin n,
        ∑ k ∈ (cfun a b).support, ‖cfun a b k‖ * (Real.pi / 2) * (k.natAbs : ℝ) / (m : ℝ)) =
        Bsum / (m : ℝ) := by
      simp_rw [← Finset.sum_div]; rfl
    exact hb.trans (heq ▸ hBsum_le)
  have hPsin : ‖blockFiniteSection P m ∘L sinScaleOp n m -
      sinScaleOp n m ∘L blockFiniteSection P m‖ ≤ ε / 2 := by
    have hb := norm_commutator_trigPolySymbol_le hm_pos cfun
      (fun r ↦ Real.sin (Real.pi * (r : ℝ) / (2 * (m : ℝ)))) zero_le_one
      (fun _ ↦ Real.abs_sin_le_one _) (by positivity) hLipSin
    have heq : (∑ a : Fin n, ∑ b : Fin n,
        ∑ k ∈ (cfun a b).support, ‖cfun a b k‖ * (Real.pi / 2) * (k.natAbs : ℝ) / (m : ℝ)) =
        Bsum / (m : ℝ) := by
      simp_rw [← Finset.sum_div]; rfl
    exact hb.trans (heq ▸ hBsum_le)
  exact ⟨hcomm_split (cosScaleOp n m) (norm_cosScaleOp_le n m) hPcos,
    hcomm_split (sinScaleOp n m) (norm_sinScaleOp_le n m) hPsin⟩

end CosineSinePartition

section EnergyAndCutoff

/-- Block Toeplitz semicommutator `T_{AB} - T_A T_B` on
`VecHardySpace (EuclideanSpace ℂ (Fin n))`. -/
def blockSemicommutator {n : ℕ}
    (A B : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)) :
    VecHardySpace (EuclideanSpace ℂ (Fin n)) →L[ℂ]
      VecHardySpace (EuclideanSpace ℂ (Fin n)) :=
  continuousBlockToeplitz (A * B) -
    continuousBlockToeplitz A ∘L continuousBlockToeplitz B

theorem blockSemicommutator_def {n : ℕ}
    (A B : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)) :
    blockSemicommutator A B =
      continuousBlockToeplitz (A * B) -
        continuousBlockToeplitz A ∘L continuousBlockToeplitz B := by
  rfl

/-- Every continuous-symbol block Toeplitz semicommutator `T_{AB} - T_A T_B` is compact. -/
theorem isCompactOperator_blockSemicommutator {n : ℕ}
    (A B : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)) :
    IsCompactOperator ⇑(blockSemicommutator A B) := by
  have heq : blockSemicommutator A B =
      -(continuousBlockToeplitz A ∘L continuousBlockToeplitz B -
        continuousBlockToeplitz (A * B)) := by
    ext x : 1; simp [blockSemicommutator]
  rw [heq]
  exact (isCompactOperator_continuousBlockToeplitz_comp_sub A B).neg

/-- Finite-section projections fix the embedded finite-section subspace. -/
theorem blockFiniteProjection_blockFiniteInclusion {n m : ℕ}
    (y : EuclideanSpace ℂ (Fin (m + 1) × Fin n)) :
    blockFiniteProjection n m (blockFiniteInclusion n m y) = blockFiniteInclusion n m y := by
  have hcomp := congrArg (fun T : VecHardySpace (EuclideanSpace ℂ (Fin n)) →L[ℂ]
      VecHardySpace (EuclideanSpace ℂ (Fin n)) ↦ T (blockFiniteInclusion n m y))
    (blockFiniteInclusion_comp_blockCoordinateCutoff n m)
  rw [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    blockCoordinateCutoff_blockFiniteInclusion] at hcomp
  exact hcomp.symm

/-- Reversing the first `m + 1` frequency blocks on an embedded finite-section vector preserves
its norm. -/
theorem norm_blockFiniteReflection_blockFiniteInclusion {n m : ℕ}
    (y : EuclideanSpace ℂ (Fin (m + 1) × Fin n)) :
    ‖blockFiniteReflection n m (blockFiniteInclusion n m y)‖ = ‖y‖ := by
  have hs : ‖blockFiniteReflection n m (blockFiniteInclusion n m y)‖ ^ 2 = ‖y‖ ^ 2 := by
    have hid : ⟪blockFiniteReflection n m (blockFiniteInclusion n m y),
          blockFiniteReflection n m (blockFiniteInclusion n m y)⟫_ℂ =
        ⟪blockFiniteInclusion n m y, blockFiniteInclusion n m y⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, adjoint_blockFiniteReflection,
        ← ContinuousLinearMap.comp_apply, blockFiniteReflection_comp_self,
        blockFiniteProjection_blockFiniteInclusion]
    simp only [inner_self_eq_norm_sq_to_K, (blockFiniteInclusion n m).norm_map] at hid
    exact_mod_cast hid
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hs

/-- Widom--Silbermann quadratic energy identity at the left boundary:
`‖T_A(ι_m y)‖^2 = ‖H_m(A) y‖^2 +`
`  Re ⟨W_m ι_m y, (T_{\widetilde{A}^*\widetilde{A}} - T_{\widetilde{A}^*} T_{\widetilde{A}})`
`    (W_m ι_m y)⟩`. -/
theorem norm_continuousBlockToeplitz_inclusion_sq {n m : ℕ}
    (A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ))
    (y : EuclideanSpace ℂ (Fin (m + 1) × Fin n)) :
    ‖continuousBlockToeplitz A (blockFiniteInclusion n m y)‖ ^ 2 =
      ‖blockFiniteSection A m y‖ ^ 2 +
        (⟪blockFiniteReflection n m (blockFiniteInclusion n m y),
          blockSemicommutator (star (reflectedSymbol A)) (reflectedSymbol A)
            (blockFiniteReflection n m (blockFiniteInclusion n m y))⟫_ℂ).re := by
  let f := blockFiniteInclusion n m y
  have hfP : blockFiniteProjection n m f = f := blockFiniteProjection_blockFiniteInclusion y
  have hws := congrArg (fun T : VecHardySpace (EuclideanSpace ℂ (Fin n)) →L[ℂ]
      VecHardySpace (EuclideanSpace ℂ (Fin n)) ↦ ⟪f, T f⟫_ℂ)
    (widom_silbermann_blockFiniteProjection (star A) A m)
  have hlhs1 : ⟪f, (blockFiniteProjection n m ∘L continuousBlockToeplitz (star A * A) ∘L
      blockFiniteProjection n m) f⟫_ℂ = ⟪f, continuousBlockToeplitz (star A * A) f⟫_ℂ := by
    simp only [ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.adjoint_inner_left (blockFiniteProjection n m),
      adjoint_blockFiniteProjection, hfP]
  have hlhs2 : ⟪f, ((blockFiniteProjection n m ∘L continuousBlockToeplitz (star A) ∘L
        blockFiniteProjection n m) ∘L
      (blockFiniteProjection n m ∘L continuousBlockToeplitz A ∘L
        blockFiniteProjection n m)) f⟫_ℂ =
      ((‖blockFiniteSection A m y‖ : ℂ) ^ 2) := by
    have hzero := congrArg (fun T : VecHardySpace (EuclideanSpace ℂ (Fin n)) →L[ℂ]
        VecHardySpace (EuclideanSpace ℂ (Fin n)) ↦ T f)
      (zeroExtended_blockFiniteSection_eq A m)
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, blockCoordinateCutoff_blockFiniteInclusion] at hzero
    have hzero' : blockFiniteProjection n m (continuousBlockToeplitz A f) =
        blockFiniteInclusion n m (blockFiniteSection A m y) := by
      calc blockFiniteProjection n m (continuousBlockToeplitz A f)
          = (blockFiniteProjection n m ∘L continuousBlockToeplitz A ∘L
              blockFiniteProjection n m) f := by
            simp only [ContinuousLinearMap.comp_apply, hfP]
        _ = blockFiniteInclusion n m (blockFiniteSection A m y) := hzero.symm
    calc ⟪f, ((blockFiniteProjection n m ∘L continuousBlockToeplitz (star A) ∘L
            blockFiniteProjection n m) ∘L
          (blockFiniteProjection n m ∘L continuousBlockToeplitz A ∘L
            blockFiniteProjection n m)) f⟫_ℂ
        = ⟪f, (continuousBlockToeplitz A).adjoint
            (blockFiniteProjection n m (continuousBlockToeplitz A f))⟫_ℂ := by
          simp only [ContinuousLinearMap.comp_apply,
            ← ContinuousLinearMap.adjoint_inner_left (blockFiniteProjection n m),
            adjoint_blockFiniteProjection, hfP, adjoint_continuousBlockToeplitz A]
          rw [← ContinuousLinearMap.comp_apply (blockFiniteProjection n m),
            blockFiniteProjection_comp_self]
      _ = ⟪continuousBlockToeplitz A f,
            blockFiniteProjection n m (blockFiniteInclusion n m (blockFiniteSection A m y))⟫_ℂ := by
          rw [hzero', ContinuousLinearMap.adjoint_inner_right,
            blockFiniteProjection_blockFiniteInclusion]
      _ = ⟪blockFiniteInclusion n m (blockFiniteSection A m y),
            blockFiniteInclusion n m (blockFiniteSection A m y)⟫_ℂ := by
          rw [← ContinuousLinearMap.adjoint_inner_left (blockFiniteProjection n m),
            adjoint_blockFiniteProjection, hzero']
      _ = ((‖blockFiniteSection A m y‖ : ℂ) ^ 2) := by
          rw [(blockFiniteInclusion n m).inner_map_map]
          exact inner_self_eq_norm_sq_to_K (𝕜 := ℂ) _
  have hrhs1 : ⟪f, (blockFiniteProjection n m ∘L
      (continuousBlockToeplitz (star A * A) -
        continuousBlockToeplitz (star A) ∘L continuousBlockToeplitz A) ∘L
      blockFiniteProjection n m) f⟫_ℂ =
      ⟪f, continuousBlockToeplitz (star A * A) f⟫_ℂ -
        ((‖continuousBlockToeplitz A f‖ : ℂ) ^ 2) := by
    simp only [ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.adjoint_inner_left (blockFiniteProjection n m),
      adjoint_blockFiniteProjection, hfP, sub_apply, inner_sub_right]
    congr 1
    rw [← adjoint_continuousBlockToeplitz A, ContinuousLinearMap.adjoint_inner_right]
    exact inner_self_eq_norm_sq_to_K (𝕜 := ℂ) _
  have hrhs2 : ⟪f, (blockFiniteReflection n m ∘L
      (continuousBlockToeplitz (reflectedSymbol (star A) * reflectedSymbol A) -
        continuousBlockToeplitz (reflectedSymbol (star A)) ∘L
          continuousBlockToeplitz (reflectedSymbol A)) ∘L
      blockFiniteReflection n m) f⟫_ℂ =
      ⟪blockFiniteReflection n m f,
        blockSemicommutator (star (reflectedSymbol A)) (reflectedSymbol A)
          (blockFiniteReflection n m f)⟫_ℂ := by
    simp only [ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.adjoint_inner_left (blockFiniteReflection n m),
      adjoint_blockFiniteReflection, blockSemicommutator, reflectedSymbol_star]
  simp only [sub_apply, add_apply, inner_sub_right, inner_add_right, hlhs1, hlhs2, hrhs1, hrhs2]
    at hws
  have hre := congrArg Complex.re hws
  simp only [Complex.sub_re, Complex.add_re, ← Complex.ofReal_pow, Complex.ofReal_re] at hre
  linarith

/-- Widom--Silbermann quadratic energy identity at the right boundary:
`‖T_{\widetilde{A}}(W_m ι_m y)‖^2 = ‖H_m(A) y‖^2 + Re ⟨ι_m y, (T_{A^* A} - T_{A^*} T_A)(ι_m y)⟩`. -/
theorem norm_reflected_continuousBlockToeplitz_reflection_sq {n m : ℕ}
    (A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ))
    (y : EuclideanSpace ℂ (Fin (m + 1) × Fin n)) :
    ‖continuousBlockToeplitz (reflectedSymbol A)
        (blockFiniteReflection n m (blockFiniteInclusion n m y))‖ ^ 2 =
      ‖blockFiniteSection A m y‖ ^ 2 +
        (⟪blockFiniteInclusion n m y,
          blockSemicommutator (star A) A (blockFiniteInclusion n m y)⟫_ℂ).re := by
  let f := blockFiniteInclusion n m y
  let y' := blockCoordinateCutoff n m (blockFiniteReflection n m f)
  have hf' : blockFiniteInclusion n m y' = blockFiniteReflection n m f := by
    have hcomp := congrArg (fun T : VecHardySpace (EuclideanSpace ℂ (Fin n)) →L[ℂ]
        VecHardySpace (EuclideanSpace ℂ (Fin n)) ↦ T (blockFiniteReflection n m f))
      (blockFiniteInclusion_comp_blockCoordinateCutoff n m)
    rw [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap] at hcomp
    rw [hcomp]
    exact DFunLike.congr_fun (blockFiniteProjection_comp_blockFiniteReflection n m) f
  have hW'eq : blockFiniteReflection n m (blockFiniteReflection n m f) = f := by
    rw [← ContinuousLinearMap.comp_apply, blockFiniteReflection_comp_self]
    exact blockFiniteProjection_blockFiniteInclusion y
  have hsec : ‖blockFiniteSection (reflectedSymbol A) m y'‖ = ‖blockFiniteSection A m y‖ := by
    have hid_fn (g : VecHardySpace (EuclideanSpace ℂ (Fin n))) :
        blockFiniteInclusion n m (blockCoordinateCutoff n m g) = blockFiniteProjection n m g :=
      DFunLike.congr_fun (blockFiniteInclusion_comp_blockCoordinateCutoff n m) g
    have hpW : blockFiniteProjection n m (blockFiniteReflection n m f) =
        blockFiniteReflection n m f :=
      DFunLike.congr_fun (blockFiniteProjection_comp_blockFiniteReflection n m) f
    have hWsec : blockFiniteInclusion n m (blockFiniteSection (reflectedSymbol A) m y') =
        blockFiniteReflection n m (blockFiniteInclusion n m (blockFiniteSection A m y)) := by
      calc blockFiniteInclusion n m (blockFiniteSection (reflectedSymbol A) m y')
          = blockFiniteInclusion n m (blockCoordinateCutoff n m
              (continuousBlockToeplitz (reflectedSymbol A) (blockFiniteInclusion n m y'))) := by
            rw [blockFiniteSection_apply]
        _ = blockFiniteProjection n m (continuousBlockToeplitz (reflectedSymbol A)
              (blockFiniteReflection n m f)) := by
            rw [hid_fn, hf']
        _ = (blockFiniteProjection n m ∘L continuousBlockToeplitz (reflectedSymbol A) ∘L
              blockFiniteProjection n m) (blockFiniteReflection n m f) := by
            simp only [ContinuousLinearMap.comp_apply, hpW]
        _ = (blockFiniteReflection n m ∘L continuousBlockToeplitz A ∘L
              blockFiniteReflection n m) (blockFiniteReflection n m f) := by
            rw [blockFiniteReflection_comp_toeplitz_comp_blockFiniteReflection]
        _ = blockFiniteReflection n m (continuousBlockToeplitz A f) := by
            simp only [ContinuousLinearMap.comp_apply, hW'eq]
        _ = blockFiniteReflection n m
              (blockFiniteProjection n m (continuousBlockToeplitz A f)) := by
            exact (DFunLike.congr_fun (blockFiniteReflection_comp_blockFiniteProjection n m)
              (continuousBlockToeplitz A f)).symm
        _ = blockFiniteReflection n m (blockFiniteInclusion n m (blockFiniteSection A m y)) := by
            rw [blockFiniteSection_apply, hid_fn]
    have hn1 : ‖blockFiniteSection (reflectedSymbol A) m y'‖ =
        ‖blockFiniteInclusion n m (blockFiniteSection (reflectedSymbol A) m y')‖ :=
      ((blockFiniteInclusion n m).norm_map _).symm
    have hn2 : ‖blockFiniteReflection n m (blockFiniteInclusion n m (blockFiniteSection A m y))‖ =
        ‖blockFiniteSection A m y‖ :=
      norm_blockFiniteReflection_blockFiniteInclusion (blockFiniteSection A m y)
    rw [hn1, hWsec, hn2]
  have hmain := norm_continuousBlockToeplitz_inclusion_sq (reflectedSymbol A) y'
  rw [hf', hsec, hW'eq] at hmain
  simpa only [reflectedSymbol_reflectedSymbol] using hmain

private lemma blockCoordinateCutoff_inclusion_apply {n k₀ m : ℕ} (hk : k₀ ≤ m)
    (y : EuclideanSpace ℂ (Fin (m + 1) × Fin n)) (p : Fin (k₀ + 1) × Fin n) :
    blockCoordinateCutoff n k₀ (blockFiniteInclusion n m y) p = y (⟨p.1.val, by omega⟩, p.2) := by
  rw [blockCoordinateCutoff_apply, blockFiniteInclusion_apply, map_sum,
    ← lp.evalCLM_apply (𝕜 := ℂ) (E := fun _ : Fin n ↦ HardySpace) (p := 2) p.2, map_sum,
    map_sum, ← lp.evalCLM_apply (𝕜 := ℂ) (E := fun _ : ℕ ↦ ℂ) (p := 2) (p.1 : ℕ), map_sum]
  simp only [map_smul, lp.evalCLM_apply, (vecHardyFinEquiv n).apply_symm_apply]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single ⟨p.1.val, by omega⟩]
  · rw [Finset.sum_eq_single p.2]
    · simp [lp.single_apply, hardyBasis.repr_self]
    · intro b _ hbp; simp [lp.single_apply, hbp]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro r _ hr
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    by_cases hbp : b = p.2
    · subst hbp
      have hrp : (p.1 : ℕ) ≠ (r : ℕ) := fun h ↦ hr (Fin.ext h.symm)
      simp [lp.single_apply, hardyBasis.repr_self, hrp.symm]
    · simp [lp.single_apply, hbp]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private lemma blockCoordinateCutoff_reflection_inclusion_apply {n k₀ m : ℕ} (hk : k₀ ≤ m)
    (y : EuclideanSpace ℂ (Fin (m + 1) × Fin n)) (p : Fin (k₀ + 1) × Fin n) :
    blockCoordinateCutoff n k₀ (blockFiniteReflection n m (blockFiniteInclusion n m y)) p =
      y (⟨m - p.1.val, by omega⟩, p.2) := by
  rw [blockCoordinateCutoff_apply, vecHardyFinEquiv_blockFiniteReflection,
    hardyBasis.repr_finiteReflection]
  have hp_lt : (p.1 : ℕ) < m + 1 := Nat.lt_of_lt_of_le p.1.isLt (Nat.succ_le_succ hk)
  simp only [hp_lt, ↓reduceIte]
  rw [blockFiniteInclusion_apply, map_sum,
    ← lp.evalCLM_apply (𝕜 := ℂ) (E := fun _ : Fin n ↦ HardySpace) (p := 2) p.2, map_sum,
    map_sum, ← lp.evalCLM_apply (𝕜 := ℂ) (E := fun _ : ℕ ↦ ℂ) (p := 2) (m - p.1.val), map_sum]
  simp only [map_smul, lp.evalCLM_apply, (vecHardyFinEquiv n).apply_symm_apply]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single ⟨m - p.1.val, by omega⟩]
  · rw [Finset.sum_eq_single p.2]
    · simp [lp.single_apply, hardyBasis.repr_self]
    · intro b _ hbp; simp [lp.single_apply, hbp]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro r _ hr
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    by_cases hbp : b = p.2
    · subst hbp
      have hrp : m - p.1.val ≠ (r : ℕ) := fun h ↦ hr (Fin.ext h.symm)
      simp [lp.single_apply, hardyBasis.repr_self, hrp.symm]
    · simp [lp.single_apply, hbp]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Left-boundary cutoff decay for the sine-localized component:
`‖P_{k₀}(ι_m(S_m x))‖ ≤ (π k₀ / (2 m)) ‖x‖`. -/
theorem norm_blockFiniteProjection_inclusion_sinScaleOp_le {n k₀ m : ℕ}
    (hk : k₀ ≤ m) (hm : 0 < m) (x : EuclideanSpace ℂ (Fin (m + 1) × Fin n)) :
    ‖blockFiniteProjection n k₀ (blockFiniteInclusion n m (sinScaleOp n m x))‖ ≤
      (Real.pi * (k₀ : ℝ) / (2 * (m : ℝ))) * ‖x‖ := by
  have hnorm_eq : ‖blockFiniteProjection n k₀ (blockFiniteInclusion n m (sinScaleOp n m x))‖ =
      ‖blockCoordinateCutoff n k₀ (blockFiniteInclusion n m (sinScaleOp n m x))‖ := by
    rw [← blockFiniteInclusion_comp_blockCoordinateCutoff n k₀, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, (blockFiniteInclusion n k₀).norm_map]
  rw [hnorm_eq]
  have _hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let C : ℝ := Real.pi * (k₀ : ℝ) / (2 * (m : ℝ))
  have hC_nn : 0 ≤ C := by positivity
  have hsq : ‖blockCoordinateCutoff n k₀ (blockFiniteInclusion n m (sinScaleOp n m x))‖ ^ 2 ≤
      (C * ‖x‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, Fintype.sum_prod_type]
    calc (∑ r : Fin (k₀ + 1), ∑ a : Fin n, ‖blockCoordinateCutoff n k₀
            (blockFiniteInclusion n m (sinScaleOp n m x)) (r, a)‖ ^ 2)
        = ∑ r : Fin (k₀ + 1), ∑ a : Fin n,
            ‖(Real.sin (Real.pi * (r : ℝ) / (2 * (m : ℝ))) : ℂ) *
              x (⟨r.val, by omega⟩, a)‖ ^ 2 := by
          refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
          rw [blockCoordinateCutoff_inclusion_apply hk, sinScaleOp_apply]
      _ ≤ ∑ r : Fin (k₀ + 1), ∑ a : Fin n, C ^ 2 * ‖x (⟨r.val, by omega⟩, a)‖ ^ 2 := by
          refine Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun a _ ↦ ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          have hsin : |Real.sin (Real.pi * (r : ℝ) / (2 * (m : ℝ)))| ≤ C := by
            refine Real.abs_sin_le_abs.trans ?_
            rw [abs_of_nonneg (by positivity)]
            have hrk : (r : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast Nat.le_of_lt_succ r.isLt
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrk Real.pi_pos.le)
              (by positivity)
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hsin 2
      _ = C ^ 2 * ∑ r : Fin (k₀ + 1), ∑ a : Fin n, ‖x (⟨r.val, by omega⟩, a)‖ ^ 2 := by
          simp_rw [← Finset.mul_sum]
      _ ≤ C ^ 2 * ‖x‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg C)
          rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
          let e : Fin (k₀ + 1) ↪ Fin (m + 1) :=
            ⟨fun r ↦ ⟨r.val, by omega⟩, fun r₁ r₂ h ↦ Fin.ext (Fin.mk.inj h)⟩
          exact (Finset.sum_le_sum_of_subset_of_nonneg (s := Finset.univ.map e)
            (Finset.subset_univ _)
            (fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans'
            (le_of_eq (by rw [Finset.sum_map]; rfl))
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hC_nn (norm_nonneg _)) two_ne_zero).mp
    hsq

/-- Reflected left-boundary cutoff decay for the cosine-localized component:
`‖P_{k₀}(W_m ι_m(C_m x))‖ ≤ (π k₀ / (2 m)) ‖x‖`. -/
theorem norm_blockFiniteProjection_reflection_cosScaleOp_le {n k₀ m : ℕ}
    (hk : k₀ ≤ m) (hm : 0 < m) (x : EuclideanSpace ℂ (Fin (m + 1) × Fin n)) :
    ‖blockFiniteProjection n k₀
        (blockFiniteReflection n m (blockFiniteInclusion n m (cosScaleOp n m x)))‖ ≤
      (Real.pi * (k₀ : ℝ) / (2 * (m : ℝ))) * ‖x‖ := by
  have hnorm_eq : ‖blockFiniteProjection n k₀
        (blockFiniteReflection n m (blockFiniteInclusion n m (cosScaleOp n m x)))‖ =
      ‖blockCoordinateCutoff n k₀
        (blockFiniteReflection n m (blockFiniteInclusion n m (cosScaleOp n m x)))‖ := by
    rw [← blockFiniteInclusion_comp_blockCoordinateCutoff n k₀, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, (blockFiniteInclusion n k₀).norm_map]
  rw [hnorm_eq]
  have _hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let C : ℝ := Real.pi * (k₀ : ℝ) / (2 * (m : ℝ))
  have hC_nn : 0 ≤ C := by positivity
  have hsq : ‖blockCoordinateCutoff n k₀
        (blockFiniteReflection n m (blockFiniteInclusion n m (cosScaleOp n m x)))‖ ^ 2 ≤
      (C * ‖x‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, Fintype.sum_prod_type]
    calc (∑ r : Fin (k₀ + 1), ∑ a : Fin n, ‖blockCoordinateCutoff n k₀
            (blockFiniteReflection n m (blockFiniteInclusion n m (cosScaleOp n m x))) (r, a)‖ ^ 2)
        = ∑ r : Fin (k₀ + 1), ∑ a : Fin n,
            ‖(Real.cos (Real.pi * ((m - r.val : ℕ) : ℝ) / (2 * (m : ℝ))) : ℂ) *
              x (⟨m - r.val, by omega⟩, a)‖ ^ 2 := by
          refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
          rw [blockCoordinateCutoff_reflection_inclusion_apply hk, cosScaleOp_apply]
      _ ≤ ∑ r : Fin (k₀ + 1), ∑ a : Fin n, C ^ 2 * ‖x (⟨m - r.val, by omega⟩, a)‖ ^ 2 := by
          refine Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun a _ ↦ ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          have hrm : r.val ≤ m := le_trans (Nat.le_of_lt_succ r.isLt) hk
          have hcos_eq : Real.cos (Real.pi * ((m - r.val : ℕ) : ℝ) / (2 * (m : ℝ))) =
              Real.sin (Real.pi * (r : ℝ) / (2 * (m : ℝ))) := by
            rw [Nat.cast_sub hrm]
            have harg : Real.pi * ((m : ℝ) - (r : ℝ)) / (2 * (m : ℝ)) =
                Real.pi / 2 - Real.pi * (r : ℝ) / (2 * (m : ℝ)) := by
              field_simp
            rw [harg, Real.cos_pi_div_two_sub]
          have hsin : |Real.cos (Real.pi * ((m - r.val : ℕ) : ℝ) / (2 * (m : ℝ)))| ≤ C := by
            rw [hcos_eq]
            refine Real.abs_sin_le_abs.trans ?_
            rw [abs_of_nonneg (by positivity)]
            have hrk : (r : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast Nat.le_of_lt_succ r.isLt
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrk Real.pi_pos.le)
              (by positivity)
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hsin 2
      _ = C ^ 2 * ∑ r : Fin (k₀ + 1), ∑ a : Fin n, ‖x (⟨m - r.val, by omega⟩, a)‖ ^ 2 := by
          simp_rw [← Finset.mul_sum]
      _ ≤ C ^ 2 * ‖x‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg C)
          rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
          let e : Fin (k₀ + 1) ↪ Fin (m + 1) :=
            ⟨fun r ↦ ⟨m - r.val, by omega⟩, fun r₁ r₂ h ↦ by
              have hv := Fin.mk.inj h
              have h1 : r₁.val ≤ m := le_trans (Nat.le_of_lt_succ r₁.isLt) hk
              have h2 : r₂.val ≤ m := le_trans (Nat.le_of_lt_succ r₂.isLt) hk
              exact Fin.ext (by omega)⟩
          exact (Finset.sum_le_sum_of_subset_of_nonneg (s := Finset.univ.map e)
            (Finset.subset_univ _)
            (fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans'
            (le_of_eq (by rw [Finset.sum_map]; rfl))
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hC_nn (norm_nonneg _)) two_ne_zero).mp
    hsq

/-- Finite-rank cutoff estimate for an arbitrary bounded operator `K`:
`|Re ⟨f, K f⟩| ≤ ‖P_{k₀} f‖ ‖K‖ ‖f‖ + ‖(I - P_{k₀}) K‖ ‖f‖^2`. -/
theorem inner_compact_bound_of_blockFiniteProjection {n : ℕ}
    (K : VecHardySpace (EuclideanSpace ℂ (Fin n)) →L[ℂ]
      VecHardySpace (EuclideanSpace ℂ (Fin n)))
    (k₀ : ℕ) (f : VecHardySpace (EuclideanSpace ℂ (Fin n))) :
    |(⟪f, K f⟫_ℂ).re| ≤
      ‖blockFiniteProjection n k₀ f‖ * ‖K‖ * ‖f‖ +
        ‖(ContinuousLinearMap.id ℂ _ - blockFiniteProjection n k₀) ∘L K‖ * ‖f‖ ^ 2 := by
  have hid : ⟪f, K f⟫_ℂ = ⟪blockFiniteProjection n k₀ f, K f⟫_ℂ +
      ⟪f, ((ContinuousLinearMap.id ℂ _ - blockFiniteProjection n k₀) ∘L K) f⟫_ℂ := by
    rw [ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply, inner_sub_right,
      ← ContinuousLinearMap.adjoint_inner_right, adjoint_blockFiniteProjection]
    ring
  calc |(⟪f, K f⟫_ℂ).re| ≤ ‖⟪f, K f⟫_ℂ‖ := Complex.abs_re_le_norm _
    _ ≤ ‖⟪blockFiniteProjection n k₀ f, K f⟫_ℂ‖ +
          ‖⟪f, ((ContinuousLinearMap.id ℂ _ - blockFiniteProjection n k₀) ∘L K) f⟫_ℂ‖ := by
        rw [hid]; exact norm_add_le _ _
    _ ≤ ‖blockFiniteProjection n k₀ f‖ * ‖K f‖ +
          ‖f‖ * ‖((ContinuousLinearMap.id ℂ _ - blockFiniteProjection n k₀) ∘L K) f‖ :=
        add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
    _ ≤ ‖blockFiniteProjection n k₀ f‖ * (‖K‖ * ‖f‖) +
          ‖f‖ * (‖(ContinuousLinearMap.id ℂ _ - blockFiniteProjection n k₀) ∘L K‖ * ‖f‖) :=
        add_le_add
          (mul_le_mul_of_nonneg_left (K.le_opNorm f) (norm_nonneg _))
          (mul_le_mul_of_nonneg_left (((ContinuousLinearMap.id ℂ _ -
            blockFiniteProjection n k₀) ∘L K).le_opNorm f) (norm_nonneg _))
    _ = ‖blockFiniteProjection n k₀ f‖ * ‖K‖ * ‖f‖ +
          ‖(ContinuousLinearMap.id ℂ _ - blockFiniteProjection n k₀) ∘L K‖ * ‖f‖ ^ 2 := by ring

end EnergyAndCutoff

end PaperLib.BlockToeplitz
end
end
