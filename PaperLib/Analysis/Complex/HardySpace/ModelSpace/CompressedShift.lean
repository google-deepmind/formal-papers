/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.HardySpace.ModelSpace.Basic

/-!
# Compressed Shifts, Backward-Shift Invariance, and Model Conjugation

This module establishes the backward-shift invariance of Hardy model spaces $K_\theta$,
the dual Beurling classification of $S^*$-invariant subspaces, the compressed shift
$S_\theta \coloneqq P_\theta S \iota_\theta$, the $H^\infty(\mathbb{T})$ functional calculus
$\varphi \mapsto \varphi(S_\theta)$, the antiunitary model conjugation
$C_\theta f \coloneqq \theta e_{-1} \bar{f}$, $C_{00}$ strong stability of $S_\theta$ and
$S_\theta^*$, and the rank-one defect identities.

## Main declarations

- `HardyModelSpace.compressedShift`: the compressed shift
  $S_\theta \coloneqq P_\theta S \iota_\theta$.
- `HardyModelSpace.compressedMultiplier`: compressed Toeplitz multiplication
  $\varphi(S_\theta) \coloneqq P_\theta T_\varphi \iota_\theta$.
- `HardyModelSpace.compressedMultiplierHom`: the $H^\infty(\mathbb{T})$ functional calculus
  homomorphism $\varphi \mapsto \varphi(S_\theta)$.
- `HardyModelSpace.modelConjugation`: the antiunitary involution $C_\theta$ on $K_\theta$.
- `HardyModelSpace.adjoint_hardyShift_mem_hardyModelSpace`,
  `HardyModelSpace.exists_isInnerMultiplier_hardyModelSpace_eq_of_adjoint_hardyShift_invariant`.
- `HardyModelSpace.coe_adjoint_compressedShift_apply`, `HardyModelSpace.compressedShift_pow`,
  `HardyModelSpace.tendsto_norm_adjoint_compressedShift_pow_apply`,
  `HardyModelSpace.tendsto_norm_compressedShift_pow_apply`.
- `HardyModelSpace.modelConjugation_compressedShift`,
  `HardyModelSpace.norm_compressedShift_apply_sq_add`,
  `HardyModelSpace.compressedShift_adjoint_compressedShift_apply`.

## References

* Rana Badreddine, *Traveling waves & finite gap potentials for the Calogero-Sutherland
  Derivative nonlinear Schr\"odinger equation*, arXiv:2307.01592 (2023) (source licensed under
  CC BY 4.0).
-/

public section
noncomputable section

open MeasureTheory Filter Metric
open scoped ENNReal InnerProductSpace ComplexConjugate Topology

namespace HardyModelSpace

open TauCeti

private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)

private abbrev L2T := Lp ℂ 2 μT

private abbrev LinfT := Lp ℂ ∞ μT

private lemma ae_star_mul_self_of_isInner {θ : LinfT} (hθ : IsInnerMultiplier θ) :
    (fun t ↦ starRingEnd ℂ (θ t) * θ t) =ᵐ[μT] fun _ ↦ (1 : ℂ) := by
  filter_upwards [hθ.ae_norm_eq_one] with t ht
  rw [Complex.conj_mul', ← Complex.ofReal_pow, ht, one_pow, Complex.ofReal_one]

private lemma diskFunction_hardyBasis_zero (w : ℂ) :
    (hardyBasis 0).diskFunction w = 1 := by
  simp [HardySpace.diskFunction_hardyBasis]

private lemma reproducingKernel_zero_eq_hardyBasis_zero :
    HardySpace.reproducingKernel ⟨0, Metric.mem_ball_self zero_lt_one⟩ = hardyBasis 0 := by
  apply hardyBasis.repr.injective
  ext n
  rw [HardySpace.hardyBasis_repr_reproducingKernel, map_zero, HilbertBasis.repr_self,
    lp.coeFn_single, Pi.single_apply]
  rcases n with _ | k <;> simp

private lemma toeplitz_mul_analytic {a b : LinfT} (hb : b ∈ hardyMultiplierAlgebra)
    (f : HardySpace) : toeplitz (a * b) f = toeplitz a (toeplitz b f) := by
  rw [← ContinuousLinearMap.comp_apply,
    toeplitz_comp_of_analytic a b ((mem_hardyMultiplierAlgebra_iff b).mp hb)]

private lemma commute_hardyShift_toeplitz {θ : LinfT} (hθ : θ ∈ hardyMultiplierAlgebra)
    (g : HardySpace) : hardyShift (toeplitz θ g) = toeplitz θ (hardyShift g) := by
  rw [hardyShift_def, ← toeplitz_mul_analytic hθ g, mul_comm,
    toeplitz_mul_analytic ((fourierLp_mem_hardyMultiplierAlgebra_iff 1).mpr zero_le_one) g]

private lemma norm_hardyShift_le_one : ‖hardyShift‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    rw [one_mul, norm_hardyShift_apply]

private lemma inner_hardyShift_map_map (f g : HardySpace) :
    ⟪hardyShift f, hardyShift g⟫_ℂ = ⟪f, g⟫_ℂ :=
  (LinearIsometry.mk hardyShift.toLinearMap norm_hardyShift_apply).inner_map_map f g

private lemma inner_hardyBasis_zero_hardyShift (f : HardySpace) :
    ⟪hardyBasis 0, hardyShift f⟫_ℂ = 0 := by
  rw [← HilbertBasis.repr_apply_apply, hardyBasis_repr, coe_hardyShift_apply,
    fourierCoeff_fourierLp_smul, Nat.cast_zero, zero_sub]
  exact (mem_hardySubmodule_iff (f : L2T)).mp f.property (-1) (by omega)

private lemma hardyBasis_repr_norm_sq_tsum (f : HardySpace) :
    ‖f‖ ^ 2 = ∑' n : ℕ, ‖hardyBasis.repr f n‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (hardyBasis.repr f)
  rw [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map] at h
  simpa only [Real.rpow_two] using h

private lemma summable_hardyBasis_repr_norm_sq (f : HardySpace) :
    Summable (fun n : ℕ ↦ ‖hardyBasis.repr f n‖ ^ 2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    (lp.memℓp (hardyBasis.repr f)).summable (by norm_num)

private lemma diskFunction_sub {x y : HardySpace} {w : ℂ} (hw : ‖w‖ < 1) :
    (x - y).diskFunction w = x.diskFunction w - y.diskFunction w := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ y, HardySpace.diskFunction_add _ _ hw,
    HardySpace.diskFunction_smul, neg_one_mul, sub_eq_add_neg]

/-! ### Backward Shift Invariance, Dual Beurling Theorem, Conjugation, and Compressed Shift -/

section CompressedShiftAndConjugation

/-- Coordinate action of the backward shift $S^*$: $(S^* f)^\wedge(n) = \widehat{f}(n + 1)$. -/
@[scoped simp]
theorem hardyBasis_repr_adjoint_hardyShift (f : HardySpace) (n : ℕ) :
    hardyBasis.repr (ContinuousLinearMap.adjoint hardyShift f) n = hardyBasis.repr f (n + 1) := by
  rw [HilbertBasis.repr_apply_apply, ContinuousLinearMap.adjoint_inner_right,
    hardyShift_hardyBasis]
  exact (HilbertBasis.repr_apply_apply hardyBasis f (n + 1)).symm

/-- $S^* e_0 = 0$. -/
@[scoped simp]
theorem adjoint_hardyShift_hardyBasis_zero :
    ContinuousLinearMap.adjoint hardyShift (hardyBasis 0) = 0 := by
  apply hardyBasis.repr.injective
  ext n
  simp [HilbertBasis.repr_self]

/-- $S^* e_{n+1} = e_n$. -/
@[scoped simp]
theorem adjoint_hardyShift_hardyBasis_succ (n : ℕ) :
    ContinuousLinearMap.adjoint hardyShift (hardyBasis (n + 1)) = hardyBasis n := by
  apply hardyBasis.repr.injective
  ext m
  simp only [hardyBasis_repr_adjoint_hardyShift, HilbertBasis.repr_self, lp.coeFn_single,
    Pi.single_apply]
  congr 1
  exact propext (by omega)

/-- Left-inverse identity $S^* S = I$. -/
@[scoped simp]
theorem adjoint_hardyShift_hardyShift (f : HardySpace) :
    ContinuousLinearMap.adjoint hardyShift (hardyShift f) = f := by
  apply hardyBasis.repr.injective
  ext n
  rw [HilbertBasis.repr_apply_apply, ContinuousLinearMap.adjoint_inner_right,
    inner_hardyShift_map_map]
  exact (HilbertBasis.repr_apply_apply hardyBasis f n).symm

/-- Decomposition $S(S^* f) = f - \widehat{f}(0) e_0$ in $H^2(\mathbb{T})$. -/
theorem hardyShift_adjoint_hardyShift (f : HardySpace) :
    hardyShift (ContinuousLinearMap.adjoint hardyShift f) =
      f - hardyBasis.repr f 0 • hardyBasis 0 := by
  apply hardyBasis.repr.injective
  ext n
  rcases n with _ | k
  · simp only [map_sub, map_smul, FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, HilbertBasis.repr_self, lp.coeFn_single, Pi.single_eq_same, mul_one]
    rw [HilbertBasis.repr_apply_apply, inner_hardyBasis_zero_hardyShift,
      HilbertBasis.repr_apply_apply, sub_self]
  · simp only [map_sub, map_smul, FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, HilbertBasis.repr_self, lp.coeFn_single, Pi.single_apply,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, mul_zero, sub_zero]
    rw [HilbertBasis.repr_apply_apply, ← hardyShift_hardyBasis k, inner_hardyShift_map_map,
      ← hardyBasis_repr_adjoint_hardyShift]
    exact (HilbertBasis.repr_apply_apply hardyBasis
      (ContinuousLinearMap.adjoint hardyShift f) k).symm

/-- Difference-quotient identity $w \cdot F_{S^* f}(w) = F_f(w) - F_f(0)$ for
$w \in \mathbb{D}$. -/
theorem mul_diskFunction_adjoint_hardyShift (f : HardySpace) {w : ℂ} (hw : ‖w‖ < 1) :
    w * (ContinuousLinearMap.adjoint hardyShift f).diskFunction w =
      f.diskFunction w - f.diskFunction 0 := by
  have hf0 : f.diskFunction 0 = hardyBasis.repr f 0 := by
    rw [← HardySpace.inner_reproducingKernel ⟨0, Metric.mem_ball_self zero_lt_one⟩ f,
      reproducingKernel_zero_eq_hardyBasis_zero]
    exact (HilbertBasis.repr_apply_apply hardyBasis f 0).symm
  calc w * (ContinuousLinearMap.adjoint hardyShift f).diskFunction w
      = (hardyShift (ContinuousLinearMap.adjoint hardyShift f)).diskFunction w :=
        (diskFunction_hardyShift _ hw).symm
    _ = (f - hardyBasis.repr f 0 • hardyBasis 0).diskFunction w := by
        rw [hardyShift_adjoint_hardyShift]
    _ = f.diskFunction w - hardyBasis.repr f 0 * (hardyBasis 0).diskFunction w := by
        rw [diskFunction_sub hw, HardySpace.diskFunction_smul]
    _ = f.diskFunction w - f.diskFunction 0 := by
        rw [diskFunction_hardyBasis_zero, mul_one, hf0]

/-- Strong stability of $S^*$: $\|(S^*)^n f\| \to 0$ as $n \to \infty$. -/
theorem tendsto_norm_adjoint_hardyShift_pow_apply (f : HardySpace) :
    Tendsto (fun n : ℕ ↦ ‖((ContinuousLinearMap.adjoint hardyShift) ^ n) f‖) atTop (𝓝 0) := by
  have hpow (n k : ℕ) :
      hardyBasis.repr (((ContinuousLinearMap.adjoint hardyShift) ^ n) f) k =
        hardyBasis.repr f (n + k) := by
    induction n generalizing k with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, hardyBasis_repr_adjoint_hardyShift, ih (k + 1),
        add_comm k 1, add_assoc]
  have hsq (n : ℕ) : ‖((ContinuousLinearMap.adjoint hardyShift) ^ n) f‖ ^ 2 =
      ∑' k : ℕ, ‖hardyBasis.repr f (n + k)‖ ^ 2 := by
    rw [hardyBasis_repr_norm_sq_tsum]
    exact tsum_congr fun k ↦ by rw [hpow n k]
  have hs := summable_hardyBasis_repr_norm_sq f
  have htail : Tendsto (fun n : ℕ ↦ ∑' k : ℕ, ‖hardyBasis.repr f (n + k)‖ ^ 2) atTop (𝓝 0) := by
    have heq (n : ℕ) : (∑' k : ℕ, ‖hardyBasis.repr f (n + k)‖ ^ 2) =
        (∑' k : ℕ, ‖hardyBasis.repr f k‖ ^ 2) -
          ∑ k ∈ Finset.range n, ‖hardyBasis.repr f k‖ ^ 2 := by
      have hsum := hs.sum_add_tsum_nat_add n
      have hcomm : (∑' k : ℕ, ‖hardyBasis.repr f (k + n)‖ ^ 2) =
          ∑' k : ℕ, ‖hardyBasis.repr f (n + k)‖ ^ 2 :=
        tsum_congr fun k ↦ by rw [add_comm]
      rw [hcomm] at hsum
      exact eq_sub_of_add_eq' hsum
    simp_rw [heq]
    have hsub := (tendsto_const_nhds (x := ∑' k : ℕ, ‖hardyBasis.repr f k‖ ^ 2)).sub
      hs.hasSum.tendsto_sum_nat
    rwa [sub_self] at hsub
  have hnorm_sq :
      Tendsto (fun n : ℕ ↦ ‖((ContinuousLinearMap.adjoint hardyShift) ^ n) f‖ ^ 2)
        atTop (𝓝 0) := htail.congr (fun n ↦ (hsq n).symm)
  simpa only [Real.sqrt_zero] using
    ((Real.continuous_sqrt.tendsto 0).comp hnorm_sq).congr fun n ↦
      Real.sqrt_sq (norm_nonneg _)

/-- For $\theta \in H^\infty(\mathbb{T})$, $K_\theta$ is invariant under the backward shift
$S^*$. -/
theorem adjoint_hardyShift_mem_hardyModelSpace
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : θ ∈ hardyMultiplierAlgebra)
    {f : HardySpace} (hf : f ∈ hardyModelSpace θ) :
    ContinuousLinearMap.adjoint hardyShift f ∈ hardyModelSpace θ := by
  rw [mem_hardyModelSpace_iff] at hf ⊢
  intro g
  rw [ContinuousLinearMap.adjoint_inner_right, commute_hardyShift_toeplitz hθ g, hf]

/-- **Dual Beurling theorem.** Every proper closed $S^*$-invariant subspace of $H^2(\mathbb{T})$
equals $K_\theta$ for an inner multiplier $\theta$. -/
theorem exists_isInnerMultiplier_hardyModelSpace_eq_of_adjoint_hardyShift_invariant
    (K : Submodule ℂ HardySpace) (hK_ne : K ≠ ⊤) (hK_closed : IsClosed (K : Set HardySpace))
    (hK_inv : ∀ f ∈ K, ContinuousLinearMap.adjoint hardyShift f ∈ K) :
    ∃ θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)),
      IsInnerMultiplier θ ∧ hardyModelSpace θ = K := by
  have : CompleteSpace K := hK_closed.completeSpace_coe
  have hM_ne : Kᗮ ≠ ⊥ := by
    intro hbot
    apply hK_ne
    rw [← Submodule.orthogonal_orthogonal K, hbot, Submodule.bot_orthogonal_eq_top]
  have hM_closed : IsClosed (Kᗮ : Set HardySpace) := Submodule.isClosed_orthogonal K
  have hM_inv : ∀ g ∈ Kᗮ, hardyShift g ∈ Kᗮ := by
    intro g hg
    rw [Submodule.mem_orthogonal] at hg ⊢
    intro f hf
    rw [← ContinuousLinearMap.adjoint_inner_left]
    exact hg _ (hK_inv f hf)
  obtain ⟨θ, hθ_in, hθ_eq⟩ :=
    exists_isInnerMultiplier_range_eq_of_hardyShift_invariant Kᗮ hM_ne hM_closed hM_inv
  refine ⟨θ, hθ_in, ?_⟩
  rw [hardyModelSpace_def, hθ_eq, Submodule.orthogonal_orthogonal K]

/-- The *compressed shift* $S_\theta \coloneqq P_\theta S \iota_\theta$ on $K_\theta$. -/
@[expose]
def compressedShift (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    hardyModelSpace θ →L[ℂ] hardyModelSpace θ :=
  (hardyModelSpace θ).orthogonalProjectionOnto ∘L hardyShift ∘L (hardyModelSpace θ).subtypeL

/-- Definitional formula for `HardyModelSpace.compressedShift`. -/
theorem compressedShift_def (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    compressedShift θ =
      (hardyModelSpace θ).orthogonalProjectionOnto ∘L hardyShift ∘L (hardyModelSpace θ).subtypeL :=
  (rfl)

/-- Applying the compressed shift $S_\theta$ projects $S(\iota_\theta f)$ onto $K_\theta$. -/
@[simp, grind =]
theorem compressedShift_apply (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (f : hardyModelSpace θ) :
    compressedShift θ f =
      (hardyModelSpace θ).orthogonalProjectionOnto (hardyShift (f : HardySpace)) := (rfl)

/-- Ambient Hardy value of $S_\theta f$. -/
theorem coe_compressedShift_apply (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (f : hardyModelSpace θ) :
    ((compressedShift θ f : hardyModelSpace θ) : HardySpace) =
      (hardyModelSpace θ).starProjection (hardyShift (f : HardySpace)) := (rfl)

/-- The compressed shift is a contraction: $\|S_\theta\| \le 1$. -/
theorem norm_compressedShift_le (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    ‖compressedShift θ‖ ≤ 1 := by
  calc ‖compressedShift θ‖
      ≤ ‖(hardyModelSpace θ).orthogonalProjectionOnto‖ *
          (‖hardyShift‖ * ‖(hardyModelSpace θ).subtypeL‖) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ 1 * (1 * 1) := by
        gcongr
        · exact (hardyModelSpace θ).orthogonalProjectionOnto_norm_le
        · exact norm_hardyShift_le_one
        · exact (hardyModelSpace θ).norm_subtypeL_le
    _ = 1 := by ring

/-- The *compressed multiplier* $\varphi(S_\theta) \coloneqq P_\theta T_\varphi \iota_\theta$. -/
@[expose]
def compressedMultiplier (θ φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    hardyModelSpace θ →L[ℂ] hardyModelSpace θ :=
  (hardyModelSpace θ).orthogonalProjectionOnto ∘L toeplitz φ ∘L (hardyModelSpace θ).subtypeL

/-- Definitional formula for `HardyModelSpace.compressedMultiplier`. -/
theorem compressedMultiplier_def (θ φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    compressedMultiplier θ φ =
      (hardyModelSpace θ).orthogonalProjectionOnto ∘L toeplitz φ ∘L (hardyModelSpace θ).subtypeL :=
  (rfl)

/-- Applying $\varphi(S_\theta)$ projects $T_\varphi(\iota_\theta f)$ onto $K_\theta$. -/
@[simp, grind =]
theorem compressedMultiplier_apply (θ φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (f : hardyModelSpace θ) :
    compressedMultiplier θ φ f =
      (hardyModelSpace θ).orthogonalProjectionOnto (toeplitz φ (f : HardySpace)) := (rfl)

/-- Operator norm bound $\|\varphi(S_\theta)\| \le \|\varphi\|_\infty$. -/
theorem norm_compressedMultiplier_le (θ φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    ‖compressedMultiplier θ φ‖ ≤ ‖φ‖ := by
  calc ‖compressedMultiplier θ φ‖
      ≤ ‖(hardyModelSpace θ).orthogonalProjectionOnto‖ *
          (‖toeplitz φ‖ * ‖(hardyModelSpace θ).subtypeL‖) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ 1 * (‖φ‖ * 1) := by
        gcongr
        · exact (hardyModelSpace θ).orthogonalProjectionOnto_norm_le
        · rw [norm_toeplitz]
        · exact (hardyModelSpace θ).norm_subtypeL_le
    _ = ‖φ‖ := by ring

/-- $e_1(S_\theta) = S_\theta$. -/
@[simp]
theorem compressedMultiplier_fourierLp_one (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    compressedMultiplier θ (AddCircle.fourierLp (T := 1) ∞ 1) = compressedShift θ :=
  ContinuousLinearMap.ext fun f ↦ by simp [hardyShift_def]

/-- Scalar symbols act by scalar multiplication under compression to $K_\theta$. -/
@[simp]
theorem compressedMultiplier_algebraMap (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (c : ℂ) :
    compressedMultiplier θ (algebraMap ℂ (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) c) =
      c • ContinuousLinearMap.id ℂ (hardyModelSpace θ) :=
  ContinuousLinearMap.ext fun f ↦ by simp

/-- $1(S_\theta) = I_{K_\theta}$. -/
@[simp]
theorem compressedMultiplier_one (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    compressedMultiplier θ 1 = ContinuousLinearMap.id ℂ (hardyModelSpace θ) := by
  have h1 : (1 : LinfT) = algebraMap ℂ LinfT 1 := (map_one (algebraMap ℂ LinfT)).symm
  rw [h1, compressedMultiplier_algebraMap, one_smul]

/-- $\theta(S_\theta) = 0$. -/
@[simp]
theorem compressedMultiplier_self (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    compressedMultiplier θ θ = 0 :=
  ContinuousLinearMap.ext fun f ↦ by
    simp only [compressedMultiplier_apply, zero_apply,
      Submodule.orthogonalProjectionOnto_eq_zero_iff]
    exact Submodule.le_orthogonal_orthogonal (toeplitz θ).range ⟨(f : HardySpace), rfl⟩

/-- If $\theta, \varphi \in H^\infty(\mathbb{T})$, then $K_\theta$ is
$T_{\bar{\varphi}}$-invariant. -/
theorem toeplitz_star_mem_hardyModelSpace
    {θ φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : θ ∈ hardyMultiplierAlgebra)
    (hφ : φ ∈ hardyMultiplierAlgebra) {f : HardySpace} (hf : f ∈ hardyModelSpace θ) :
    toeplitz (star φ) f ∈ hardyModelSpace θ := by
  rw [mem_hardyModelSpace_iff] at hf ⊢
  intro g
  rw [← adjoint_toeplitz, ContinuousLinearMap.adjoint_inner_right,
    ← toeplitz_mul_analytic hθ g, mul_comm φ θ, toeplitz_mul_analytic hφ g, hf]

/-- Multiplicativity of compressed multipliers for
$\theta, \varphi_1, \varphi_2 \in H^\infty(\mathbb{T})$. -/
theorem compressedMultiplier_mul
    {θ φ₁ φ₂ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : θ ∈ hardyMultiplierAlgebra)
    (hφ₁ : φ₁ ∈ hardyMultiplierAlgebra) (hφ₂ : φ₂ ∈ hardyMultiplierAlgebra) :
    compressedMultiplier θ (φ₁ * φ₂) =
      compressedMultiplier θ φ₁ * compressedMultiplier θ φ₂ := by
  refine ContinuousLinearMap.ext fun f ↦ ext_inner_right ℂ fun g ↦ ?_
  rw [mul_apply_eq_comp, compressedMultiplier_apply, compressedMultiplier_apply,
    compressedMultiplier_apply, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right, toeplitz_mul_analytic hφ₂]
  let g' : hardyModelSpace θ :=
    ⟨toeplitz (star φ₁) (g : HardySpace), toeplitz_star_mem_hardyModelSpace hθ hφ₁ g.property⟩
  have h1 : ⟪toeplitz φ₁ (toeplitz φ₂ (f : HardySpace)), (g : HardySpace)⟫_ℂ =
      ⟪toeplitz φ₂ (f : HardySpace), (g' : HardySpace)⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, adjoint_toeplitz]
  have h2 : ⟪toeplitz φ₁ ((hardyModelSpace θ).orthogonalProjectionOnto
        (toeplitz φ₂ (f : HardySpace)) : HardySpace), (g : HardySpace)⟫_ℂ =
      ⟪((hardyModelSpace θ).orthogonalProjectionOnto
        (toeplitz φ₂ (f : HardySpace)) : HardySpace), (g' : HardySpace)⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, adjoint_toeplitz]
  rw [h1, h2, ← Submodule.coe_inner]
  exact (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right g'
    (toeplitz φ₂ (f : HardySpace))).symm

/-- The $H^\infty(\mathbb{T})$ functional calculus homomorphism
$\varphi \mapsto \varphi(S_\theta)$. -/
@[expose]
def compressedMultiplierHom {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hθ : θ ∈ hardyMultiplierAlgebra) :
    hardyMultiplierAlgebra →ₐ[ℂ] (hardyModelSpace θ →L[ℂ] hardyModelSpace θ) where
  toFun φ := compressedMultiplier θ φ.val
  map_one' := compressedMultiplier_one θ
  map_mul' φ₁ φ₂ := compressedMultiplier_mul hθ φ₁.property φ₂.property
  map_zero' := ContinuousLinearMap.ext fun f ↦ by simp [compressedMultiplier_apply]
  map_add' φ₁ φ₂ := ContinuousLinearMap.ext fun f ↦ by simp [compressedMultiplier_apply]
  commutes' c := by
    change compressedMultiplier θ (algebraMap ℂ LinfT c) =
      algebraMap ℂ (hardyModelSpace θ →L[ℂ] hardyModelSpace θ) c
    rw [compressedMultiplier_algebraMap]
    rfl

/-- Applying `compressedMultiplierHom` gives `compressedMultiplier`. -/
@[simp, grind =]
theorem compressedMultiplierHom_apply
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : θ ∈ hardyMultiplierAlgebra)
    (φ : hardyMultiplierAlgebra) :
    compressedMultiplierHom hθ φ = compressedMultiplier θ φ.val := (rfl)

/-- The adjoint of $S_\theta$ compresses $S^*$. -/
theorem adjoint_compressedShift (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    ContinuousLinearMap.adjoint (compressedShift θ) =
      (hardyModelSpace θ).orthogonalProjectionOnto ∘L
        ContinuousLinearMap.adjoint hardyShift ∘L (hardyModelSpace θ).subtypeL := by
  rw [compressedShift_def, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    Submodule.adjoint_subtypeL, Submodule.adjoint_orthogonalProjectionOnto,
    ContinuousLinearMap.comp_assoc]

/-- For $\theta \in H^\infty(\mathbb{T})$, $S_\theta^*$ is the restriction of $S^*$ to
$K_\theta$. -/
theorem coe_adjoint_compressedShift_apply
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : θ ∈ hardyMultiplierAlgebra)
    (f : hardyModelSpace θ) :
    ((ContinuousLinearMap.adjoint (compressedShift θ) f : hardyModelSpace θ) : HardySpace) =
      ContinuousLinearMap.adjoint hardyShift (f : HardySpace) := by
  rw [adjoint_compressedShift, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply, Submodule.coe_orthogonalProjectionOnto_apply,
    Submodule.starProjection_eq_self_iff]
  exact adjoint_hardyShift_mem_hardyModelSpace hθ f.property

/-- Iterates of $S_\theta^*$ act as the restriction of $(S^*)^n$ to $K_\theta$. -/
theorem coe_adjoint_compressedShift_pow_apply
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : θ ∈ hardyMultiplierAlgebra)
    (n : ℕ) (f : hardyModelSpace θ) :
    (((ContinuousLinearMap.adjoint (compressedShift θ) ^ n) f : hardyModelSpace θ) :
        HardySpace) =
      ((ContinuousLinearMap.adjoint hardyShift) ^ n) (f : HardySpace) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, coe_adjoint_compressedShift_apply hθ, ih, pow_succ',
      mul_apply_eq_comp]

/-- Powers of $S_\theta$ compress $S^n$ for $\theta \in H^\infty(\mathbb{T})$. -/
theorem compressedShift_pow
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : θ ∈ hardyMultiplierAlgebra) (n : ℕ) :
    compressedShift θ ^ n = compressedMultiplier θ (AddCircle.fourierLp (T := 1) ∞ (n : ℤ)) := by
  have h1 : AddCircle.fourierLp (T := 1) ∞ (1 : ℤ) ∈ hardyMultiplierAlgebra :=
    (fourierLp_mem_hardyMultiplierAlgebra_iff 1).mpr zero_le_one
  have heq : compressedShift θ = compressedMultiplierHom hθ ⟨AddCircle.fourierLp (T :=
      1) ∞ 1, h1⟩ := by
    rw [compressedMultiplierHom_apply, compressedMultiplier_fourierLp_one]
  rw [heq, ← map_pow, compressedMultiplierHom_apply]
  congr 1
  induction n with
  | zero =>
    rw [pow_zero]
    apply Lp.ext
    filter_upwards [(Lp.coeFn_one : ((1 : LinfT) : UnitAddCircle → ℂ) =ᵐ[μT] 1),
      AddCircle.coeFn_fourierLp (T := 1) ∞ 0] with t h1' h0
    rw [Subalgebra.coe_one, h1', Nat.cast_zero, h0, AddCircle.fourier_zero, Pi.one_apply]
  | succ m ih =>
    rw [pow_succ, Subalgebra.coe_mul, ih]
    apply Lp.ext
    filter_upwards [Lp.coeFn_mul (AddCircle.fourierLp (T :=
        1) ∞ (m : ℤ)) (AddCircle.fourierLp (T := 1) ∞ 1),
      AddCircle.coeFn_fourierLp (T := 1) ∞ (m : ℤ), AddCircle.coeFn_fourierLp (T := 1) ∞ 1,
      AddCircle.coeFn_fourierLp (T := 1) ∞ ((m + 1 : ℕ) : ℤ)] with t hmul hm h1' hm1
    rw [hmul, Pi.mul_apply, hm, h1', hm1, ← AddCircle.fourier_add, Nat.cast_add, Nat.cast_one]

/-- Strong stability of $S_\theta^*$: $\|(S_\theta^*)^n f\| \to 0$ as $n \to \infty$. -/
theorem tendsto_norm_adjoint_compressedShift_pow_apply
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : θ ∈ hardyMultiplierAlgebra)
    (f : hardyModelSpace θ) :
    Tendsto (fun n : ℕ ↦ ‖(ContinuousLinearMap.adjoint (compressedShift θ) ^ n) f‖)
      atTop (𝓝 0) := by
  have hnorm (n : ℕ) :
      ‖(ContinuousLinearMap.adjoint (compressedShift θ) ^ n) f‖ =
        ‖((ContinuousLinearMap.adjoint hardyShift) ^ n) (f : HardySpace)‖ := by
    rw [← Submodule.norm_coe, coe_adjoint_compressedShift_pow_apply hθ]
  simp_rw [hnorm]
  exact tendsto_norm_adjoint_hardyShift_pow_apply (f : HardySpace)

private lemma coe_modelConj_raw_ae (θ : LinfT) (f : HardySpace) :
    ((θ • (AddCircle.fourierLp (T := 1) ∞ (-1) • star (f : L2T)) : L2T) : UnitAddCircle → ℂ) =ᵐ[μT]
      fun t ↦ θ t * AddCircle.fourier (T := 1) (-1) t * starRingEnd ℂ ((f : L2T) t) := by
  filter_upwards [Lp.coeFn_lpSMul (r := 2) θ (AddCircle.fourierLp (T := 1) ∞ (-1) • star (f : L2T)),
    Lp.coeFn_lpSMul (r := 2) (AddCircle.fourierLp (T := 1) ∞ (-1)) (star (f : L2T)),
    Lp.coeFn_star (f : L2T), AddCircle.coeFn_fourierLp (T := 1) ∞ (-1)] with t h1 h2 hs hm1
  rw [h1, Pi.smul_apply', h2, Pi.smul_apply', hs, hm1, Pi.star_apply, smul_eq_mul, smul_eq_mul,
    RCLike.star_def]
  ring

/-- For $f \in K_\theta$, $\theta e_{-1} \bar{f}$ lies in $H^2(\mathbb{T})$. -/
lemma coe_modelConjugation_raw_mem (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (f : hardyModelSpace θ) :
    (θ • (AddCircle.fourierLp (T := 1) ∞ (-1) •
        star ((f : HardySpace) : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))) :
        Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) ∈
      hardySubmodule := by
  set u : L2T := (star θ • ((f : HardySpace) : L2T) : L2T)
  have hu_orth : u ∈ hardySubmoduleᗮ :=
    (mem_hardyModelSpace_iff_star_smul_mem_orthogonal θ (f : HardySpace)).mp f.property
  have hraw : (θ • (AddCircle.fourierLp (T := 1) ∞ (-1) • star ((f : HardySpace) : L2T)) : L2T) =
      (AddCircle.fourierLp (T := 1) ∞ (-1) • star u : L2T) := by
    apply Lp.ext
    filter_upwards [coe_modelConj_raw_ae θ (f : HardySpace),
      Lp.coeFn_lpSMul (r := 2) (AddCircle.fourierLp (T := 1) ∞ (-1)) (star u),
      Lp.coeFn_star u, Lp.coeFn_lpSMul (r := 2) (star θ) ((f : HardySpace) : L2T),
      Lp.coeFn_star θ, AddCircle.coeFn_fourierLp (T := 1) ∞ (-1)] with t h1 h3 hsu hu hst hm1
    rw [h1, h3, Pi.smul_apply', hsu, Pi.star_apply, hu, Pi.smul_apply', hst, Pi.star_apply,
      hm1, smul_eq_mul, smul_eq_mul, RCLike.star_def, map_mul, Complex.conj_conj]
    ring
  rw [hraw, mem_hardySubmodule_iff]
  intro n hn
  rw [fourierCoeff_fourierLp_smul, Lp.fourierCoeff_star]
  have hk_nonneg : 0 ≤ -(n - (-1)) := by omega
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hk_nonneg
  rw [hk, (mem_hardySubmodule_orthogonal_iff u).mp hu_orth k, star_zero]

/-- For an inner multiplier $\theta$ and $f \in K_\theta$, $\theta e_{-1} \bar{f} \in K_\theta$. -/
lemma modelConjugation_raw_mem_hardyModelSpace
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ)
    (f : hardyModelSpace θ) :
    (⟨(θ • (AddCircle.fourierLp (T := 1) ∞ (-1) •
        star ((f : HardySpace) : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))) :
        Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))),
      coe_modelConjugation_raw_mem θ f⟩ : HardySpace) ∈ hardyModelSpace θ := by
  rw [mem_hardyModelSpace_iff_star_smul_mem_orthogonal, mem_hardySubmodule_orthogonal_iff]
  intro k
  have hae : (star θ • (θ • (AddCircle.fourierLp (T :=
      1) ∞ (-1) • star ((f : HardySpace) : L2T)) : L2T) :
        L2T) = (AddCircle.fourierLp (T := 1) ∞ (-1) • star ((f : HardySpace) : L2T) : L2T) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_lpSMul (r := 2) (star θ)
        (θ • (AddCircle.fourierLp (T := 1) ∞ (-1) • star ((f : HardySpace) : L2T))),
      Lp.coeFn_lpSMul (r := 2) θ (AddCircle.fourierLp (T :=
          1) ∞ (-1) • star ((f : HardySpace) : L2T)),
      Lp.coeFn_star θ, ae_star_mul_self_of_isInner hθ] with t h1 h2 hst h1t
    rw [h1, Pi.smul_apply', h2, Pi.smul_apply', hst, Pi.star_apply, smul_eq_mul, smul_eq_mul,
      RCLike.star_def, ← mul_assoc, h1t, one_mul]
  rw [hae, fourierCoeff_fourierLp_smul, Lp.fourierCoeff_star]
  have hf := (mem_hardySubmodule_iff ((f : HardySpace) : L2T)).mp (f : HardySpace).property
    (-(k - (-1))) (by omega)
  rw [hf, star_zero]

/-- For an inner multiplier $\theta$ and $f \in K_\theta$, $\|\theta e_{-1} \bar{f}\| = \|f\|$. -/
lemma norm_modelConjugation_raw
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ)
    (f : hardyModelSpace θ) :
    ‖(⟨(θ • (AddCircle.fourierLp (T := 1) ∞ (-1) •
        star ((f : HardySpace) : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))) :
        Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))),
      coe_modelConjugation_raw_mem θ f⟩ : HardySpace)‖ = ‖f‖ := by
  change ‖(θ • (AddCircle.fourierLp (T := 1) ∞ (-1) • star ((f : HardySpace) : L2T)) : L2T)‖ =
    ‖((f : HardySpace) : L2T)‖
  rw [← Lp.multiplicationOperator_apply,
    Lp.norm_multiplicationOperator_apply_of_ae_norm_eq_one hθ.ae_norm_eq_one,
    ← Lp.multiplicationOperator_apply,
    Lp.norm_multiplicationOperator_apply_of_ae_norm_eq_one (ae_norm_fourierLp_eq_one ∞ (-1))]
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← inner_self_eq_norm_sq (𝕜 := ℂ),
    ← inner_self_eq_norm_sq (𝕜 := ℂ), L2.inner_def, L2.inner_def]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_star ((f : HardySpace) : L2T)] with t ht
  rw [ht, Pi.star_apply, RCLike.inner_apply, RCLike.inner_apply, RCLike.star_def,
    Complex.conj_conj, mul_comm]

/-- The *model conjugation* $C_\theta f \coloneqq \theta e_{-1} \bar{f}$ on $K_\theta$ for an inner
multiplier $\theta$, bundled as a conjugate-linear isometry. -/
@[expose]
def modelConjugation (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (hθ : IsInnerMultiplier θ) :
    hardyModelSpace θ →ₛₗᵢ[starRingEnd ℂ] hardyModelSpace θ where
  toFun f := ⟨⟨(θ • (AddCircle.fourierLp (T := 1) ∞ (-1) •
      star ((f : HardySpace) : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))) :
        Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))),
    coe_modelConjugation_raw_mem θ f⟩, modelConjugation_raw_mem_hardyModelSpace hθ f⟩
  map_add' f g := by
    apply Subtype.ext; apply Subtype.ext; apply Lp.ext
    filter_upwards [coe_modelConj_raw_ae θ ((f + g : hardyModelSpace θ) : HardySpace),
      coe_modelConj_raw_ae θ (f : HardySpace), coe_modelConj_raw_ae θ (g : HardySpace),
      Lp.coeFn_add ((f : HardySpace) : L2T) ((g : HardySpace) : L2T),
      Lp.coeFn_add (θ • (AddCircle.fourierLp (T := 1) ∞ (-1) • star ((f : HardySpace) : L2T)) : L2T)
        (θ • (AddCircle.fourierLp (T := 1) ∞ (-1) • star ((g : HardySpace) : L2T)) : L2T)]
      with t hfg hf hg hadd1 hadd2
    have hsum : (((f + g : hardyModelSpace θ) : HardySpace) : L2T) =
        ((f : HardySpace) : L2T) + ((g : HardySpace) : L2T) := rfl
    change ((θ • (AddCircle.fourierLp (T := 1) ∞ (-1) •
        star (((f + g : hardyModelSpace θ) : HardySpace) : L2T)) : L2T) t) =
      ((θ • (AddCircle.fourierLp (T := 1) ∞ (-1) • star ((f : HardySpace) : L2T)) : L2T) +
        (θ • (AddCircle.fourierLp (T := 1) ∞ (-1) • star ((g : HardySpace) : L2T)) : L2T)) t
    rw [hfg, hadd2, Pi.add_apply, hf, hg, hsum, hadd1, Pi.add_apply, map_add]
    ring
  map_smul' c f := by
    apply Subtype.ext; apply Subtype.ext; apply Lp.ext
    filter_upwards [coe_modelConj_raw_ae θ ((c • f : hardyModelSpace θ) : HardySpace),
      coe_modelConj_raw_ae θ (f : HardySpace),
      Lp.coeFn_smul c ((f : HardySpace) : L2T),
      Lp.coeFn_smul (starRingEnd ℂ c)
        (θ • (AddCircle.fourierLp (T := 1) ∞ (-1) • star ((f : HardySpace) : L2T)) : L2T)]
      with t hcf hf hsm1 hsm2
    have hsm : (((c • f : hardyModelSpace θ) : HardySpace) : L2T) =
        c • ((f : HardySpace) : L2T) := rfl
    change ((θ • (AddCircle.fourierLp (T := 1) ∞ (-1) •
        star (((c • f : hardyModelSpace θ) : HardySpace) : L2T)) : L2T) t) =
      ((starRingEnd ℂ c •
        (θ • (AddCircle.fourierLp (T := 1) ∞ (-1) • star ((f : HardySpace) : L2T)) : L2T)) : L2T) t
    rw [hcf, hsm2, Pi.smul_apply, smul_eq_mul, hf, hsm, hsm1, Pi.smul_apply, smul_eq_mul, map_mul]
    ring
  norm_map' f := norm_modelConjugation_raw hθ f

/-- Ambient $L^2$ formula for `HardyModelSpace.modelConjugation`. -/
theorem coe_modelConjugation_apply
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ)
    (f : hardyModelSpace θ) :
    (((modelConjugation θ hθ f : hardyModelSpace θ) : HardySpace) :
        Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) =
      (θ • (AddCircle.fourierLp (T := 1) ∞ (-1) •
        star ((f : HardySpace) : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))) :
        Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) := rfl

/-- `HardyModelSpace.modelConjugation` is an involution: $C_\theta^2 = I$. -/
@[simp]
theorem modelConjugation_modelConjugation
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ)
    (f : hardyModelSpace θ) :
    modelConjugation θ hθ (modelConjugation θ hθ f) = f := by
  apply Subtype.ext; apply Subtype.ext; apply Lp.ext
  filter_upwards [coe_modelConj_raw_ae θ ((modelConjugation θ hθ f : hardyModelSpace θ) :
      HardySpace), coe_modelConj_raw_ae θ (f : HardySpace),
    ae_star_mul_self_of_isInner hθ] with t hcf hf hθ1
  rw [coe_modelConjugation_apply, hcf, coe_modelConjugation_apply, hf]
  simp only [map_mul, Complex.conj_conj]
  have hmul : θ t * starRingEnd ℂ (θ t) = 1 := by rw [mul_comm]; exact hθ1
  have hfe : AddCircle.fourier (T := 1) (-1) t * starRingEnd ℂ (AddCircle.fourier (T :=
      1) (-1) t) = 1 := by
    rw [mul_comm, Complex.conj_mul', ← Complex.ofReal_pow, AddCircle.fourier_apply, Circle.norm_coe,
      one_pow, Complex.ofReal_one]
  rw [show θ t * AddCircle.fourier (T := 1) (-1) t *
      (starRingEnd ℂ (θ t) * starRingEnd ℂ (AddCircle.fourier (T := 1) (-1) t) *
        ((f : HardySpace) : L2T) t) =
      (θ t * starRingEnd ℂ (θ t)) *
        (AddCircle.fourier (T := 1) (-1) t * starRingEnd ℂ (AddCircle.fourier (T := 1) (-1) t)) *
        ((f : HardySpace) : L2T) t by ring, hmul, hfe, one_mul, one_mul]

/-- Antiunitarity of $C_\theta$:
$\langle C_\theta f, C_\theta g \rangle = \langle g, f \rangle$. -/
theorem inner_modelConjugation
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ)
    (f g : hardyModelSpace θ) :
    ⟪modelConjugation θ hθ f, modelConjugation θ hθ g⟫_ℂ = ⟪g, f⟫_ℂ := by
  change ⟪(((modelConjugation θ hθ f : hardyModelSpace θ) : HardySpace) : L2T),
    (((modelConjugation θ hθ g : hardyModelSpace θ) : HardySpace) : L2T)⟫_ℂ =
    ⟪((g : HardySpace) : L2T), ((f : HardySpace) : L2T)⟫_ℂ
  simp_rw [coe_modelConjugation_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coe_modelConj_raw_ae θ (f : HardySpace),
    coe_modelConj_raw_ae θ (g : HardySpace), ae_star_mul_self_of_isInner hθ]
    with t hf hg hθ1
  rw [hf, hg]
  simp only [RCLike.inner_apply, map_mul, Complex.conj_conj]
  have hfe1 : starRingEnd ℂ (AddCircle.fourier (T := 1) (-1) t) * AddCircle.fourier (T :=
      1) (-1) t = 1 := by
    rw [Complex.conj_mul', ← Complex.ofReal_pow, AddCircle.fourier_apply, Circle.norm_coe, one_pow,
      Complex.ofReal_one]
  rw [show θ t * AddCircle.fourier (T := 1) (-1) t * starRingEnd ℂ (((g : HardySpace) : L2T) t) *
        (starRingEnd ℂ (θ t) * starRingEnd ℂ (AddCircle.fourier (T := 1) (-1) t) *
          ((f : HardySpace) : L2T) t) =
      (starRingEnd ℂ (θ t) * θ t) *
        (starRingEnd ℂ (AddCircle.fourier (T := 1) (-1) t) * AddCircle.fourier (T := 1) (-1) t) *
        (((f : HardySpace) : L2T) t * starRingEnd ℂ (((g : HardySpace) : L2T) t)) by ring,
    hθ1, hfe1, one_mul, one_mul]

/-- Intertwining identity $C_\theta S_\theta = S_\theta^* C_\theta$ for an inner multiplier
$\theta$. -/
theorem modelConjugation_compressedShift
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ)
    (f : hardyModelSpace θ) :
    modelConjugation θ hθ (compressedShift θ f) =
      ContinuousLinearMap.adjoint (compressedShift θ) (modelConjugation θ hθ f) := by
  refine ext_inner_left ℂ fun g ↦ ?_
  have hswap (x y : hardyModelSpace θ) :
      ⟪y, modelConjugation θ hθ x⟫_ℂ = ⟪x, modelConjugation θ hθ y⟫_ℂ := by
    conv_lhs => rw [← modelConjugation_modelConjugation hθ y]
    rw [inner_modelConjugation]
  rw [hswap]
  conv_rhs => rw [ContinuousLinearMap.adjoint_inner_right]
  have hinner (a b : hardyModelSpace θ) :
      ⟪compressedShift θ a, modelConjugation θ hθ b⟫_ℂ =
        ⟪hardyShift (a : HardySpace),
          ((modelConjugation θ hθ b : hardyModelSpace θ) : HardySpace)⟫_ℂ := by
    rw [compressedShift_apply, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
  rw [hinner f g, hinner g f]
  change ⟪((hardyShift (f : HardySpace) : HardySpace) : L2T),
      (((modelConjugation θ hθ g : hardyModelSpace θ) : HardySpace) : L2T)⟫_ℂ =
    ⟪((hardyShift (g : HardySpace) : HardySpace) : L2T),
      (((modelConjugation θ hθ f : hardyModelSpace θ) : HardySpace) : L2T)⟫_ℂ
  simp_rw [coe_hardyShift_apply, coe_modelConjugation_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_fourierLp_smul (T := 1) 1 ((f : HardySpace) : L2T),
    coeFn_fourierLp_smul (T := 1) 1 ((g : HardySpace) : L2T),
    coe_modelConj_raw_ae θ (f : HardySpace), coe_modelConj_raw_ae θ (g : HardySpace)]
    with t hsf hsg hcf hcg
  rw [hsf, hsg, hcf, hcg]
  simp only [RCLike.inner_apply, map_mul]
  ring

private lemma conj_pow_eq_pow_conj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (C : E → E) (S A : E →L[ℂ] E) (hCS : ∀ x, C (S x) = A (C x)) (n : ℕ) (f : E) :
    C ((S ^ n) f) = (A ^ n) (C f) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, hCS, ih, pow_succ', mul_apply_eq_comp]

/-- Conjugating $S_\theta^n$ gives $(S_\theta^*)^n$:
$C_\theta (S_\theta^n f) = (S_\theta^*)^n (C_\theta f)$. -/
theorem modelConjugation_compressedShift_pow
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ)
    (n : ℕ) (f : hardyModelSpace θ) :
    modelConjugation θ hθ ((compressedShift θ ^ n) f) =
      (ContinuousLinearMap.adjoint (compressedShift θ) ^ n) (modelConjugation θ hθ f) :=
  conj_pow_eq_pow_conj (modelConjugation θ hθ) (compressedShift θ)
    (ContinuousLinearMap.adjoint (compressedShift θ))
    (modelConjugation_compressedShift hθ) n f

/-- Strong stability of $S_\theta$: $\|S_\theta^n f\| \to 0$ as $n \to \infty$. -/
theorem tendsto_norm_compressedShift_pow_apply
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ)
    (f : hardyModelSpace θ) :
    Tendsto (fun n : ℕ ↦ ‖(compressedShift θ ^ n) f‖) atTop (𝓝 0) := by
  have hnorm (n : ℕ) : ‖(compressedShift θ ^ n) f‖ =
      ‖(ContinuousLinearMap.adjoint (compressedShift θ) ^ n) (modelConjugation θ hθ f)‖ := by
    rw [← (modelConjugation θ hθ).norm_map, modelConjugation_compressedShift_pow]
  simp_rw [hnorm]
  exact tendsto_norm_adjoint_compressedShift_pow_apply hθ.mem_hardyMultiplierAlgebra
    (modelConjugation θ hθ f)

/-- First rank-one defect identity:
$\|S_\theta f\|^2 + |\langle S^*(T_\theta e_0), f\rangle|^2 = \|f\|^2$. -/
theorem norm_compressedShift_apply_sq_add
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ)
    (f : hardyModelSpace θ) :
    ‖compressedShift θ f‖ ^ 2 +
        ‖⟪ContinuousLinearMap.adjoint hardyShift (toeplitz θ (hardyBasis 0)),
          (f : HardySpace)⟫_ℂ‖ ^ 2 = ‖f‖ ^ 2 := by
  have hproj : ((compressedShift θ f : hardyModelSpace θ) : HardySpace) =
      hardyShift (f : HardySpace) -
        toeplitz θ (toeplitz (star θ) (hardyShift (f : HardySpace))) := by
    rw [coe_compressedShift_apply, starProjection_hardyModelSpace_of_isInnerMultiplier hθ,
      sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply]
  have hTbar : toeplitz (star θ) (hardyShift (f : HardySpace)) =
      ⟪ContinuousLinearMap.adjoint hardyShift (toeplitz θ (hardyBasis 0)),
        (f : HardySpace)⟫_ℂ • hardyBasis 0 := by
    apply hardyBasis.repr.injective
    ext n
    rcases n with _ | k
    · rw [HilbertBasis.repr_apply_apply, ← adjoint_toeplitz,
        ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.adjoint_inner_left,
        map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        HilbertBasis.repr_self, lp.coeFn_single, Pi.single_eq_same, mul_one]
    · simp only [HilbertBasis.repr_apply_apply, map_smul, FunLike.coe_smul, Pi.smul_apply,
        smul_eq_mul, HilbertBasis.repr_self, lp.coeFn_single, Pi.single_apply,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, mul_zero]
      rw [← adjoint_toeplitz, ContinuousLinearMap.adjoint_inner_right,
        ← hardyShift_hardyBasis k, ← commute_hardyShift_toeplitz hθ.mem_hardyMultiplierAlgebra,
        inner_hardyShift_map_map, (mem_hardyModelSpace_iff.mp f.property) (hardyBasis k)]
  have hS : hardyShift (f : HardySpace) =
      ((compressedShift θ f : hardyModelSpace θ) : HardySpace) +
        ⟪ContinuousLinearMap.adjoint hardyShift (toeplitz θ (hardyBasis 0)),
          (f : HardySpace)⟫_ℂ • toeplitz θ (hardyBasis 0) := by
    rw [hproj, hTbar, map_smul]; abel
  have horth : ⟪((compressedShift θ f : hardyModelSpace θ) : HardySpace),
      ⟪ContinuousLinearMap.adjoint hardyShift (toeplitz θ (hardyBasis 0)),
        (f : HardySpace)⟫_ℂ • toeplitz θ (hardyBasis 0)⟫_ℂ = 0 := by
    rw [inner_smul_right,
      inner_eq_zero_symm.mpr ((mem_hardyModelSpace_iff.mp (compressedShift θ f).property)
        (hardyBasis 0)),
      mul_zero]
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  simp_rw [← sq] at hpyth
  rw [← hS, norm_hardyShift_apply, Submodule.norm_coe, Submodule.norm_coe, norm_smul,
    norm_toeplitz_apply_eq_of_isInnerMultiplier hθ (hardyBasis 0),
    hardyBasis.orthonormal.norm_eq_one, mul_one] at hpyth
  exact hpyth.symm

/-- Second rank-one defect identity:
$S_\theta S_\theta^* f = f - \langle k_0^\theta, f \rangle k_0^\theta$. -/
theorem compressedShift_adjoint_compressedShift_apply
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ)
    (f : hardyModelSpace θ) :
    compressedShift θ (ContinuousLinearMap.adjoint (compressedShift θ) f) =
      f - ⟪modelReproducingKernel θ ⟨0, Metric.mem_ball_self zero_lt_one⟩, f⟫_ℂ •
        modelReproducingKernel θ ⟨0, Metric.mem_ball_self zero_lt_one⟩ := by
  have hcoeff : hardyBasis.repr (f : HardySpace) 0 =
      ⟪modelReproducingKernel θ ⟨0, Metric.mem_ball_self zero_lt_one⟩, f⟫_ℂ := by
    rw [inner_modelReproducingKernel,
      ← HardySpace.inner_reproducingKernel ⟨0, Metric.mem_ball_self zero_lt_one⟩ (f : HardySpace),
      reproducingKernel_zero_eq_hardyBasis_zero]
    exact HilbertBasis.repr_apply_apply hardyBasis (f : HardySpace) 0
  apply Subtype.ext
  simp only [coe_compressedShift_apply, Submodule.coe_sub, Submodule.coe_smul]
  rw [coe_adjoint_compressedShift_apply hθ.mem_hardyMultiplierAlgebra,
    hardyShift_adjoint_hardyShift, map_sub, map_smul,
    Submodule.starProjection_mem_subspace_eq_self, ← reproducingKernel_zero_eq_hardyBasis_zero,
    ← coe_modelReproducingKernel_eq, hcoeff]

end CompressedShiftAndConjugation

end HardyModelSpace
