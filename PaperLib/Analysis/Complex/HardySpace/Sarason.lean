/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.HardySpace.Beurling
public import PaperLib.Analysis.OperatorDilation.MonotoneLimit

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Sarason's Generalized Interpolation Theorem and $H^\infty(\mathbb{D}) \to H^\infty(\mathbb{T})$

Develops arbitrary-inner model spaces $K_\theta = (\mathrm{ran}(T_\theta))^\perp \subseteq
H^2(\mathbb{T})$, the compressed backward shift $S^*|_{K_\theta}$, Sarason–Parrott contractive
one-step lifting, Sarason's commutant lifting / generalized interpolation theorem on $K_\theta$,
and the bounded holomorphic disk-to-multiplier correspondence
$H^\infty(\mathbb{D}) \to H^\infty(\mathbb{T})$ on `TauCeti.HardySpace`.

## Main declarations

- `TauCeti.innerModelSpace`, `TauCeti.innerModelSpace_def`,
  `TauCeti.adjoint_hardyShift_mem_innerModelSpace`, `TauCeti.innerBackwardShift`,
  `TauCeti.innerBackwardShift_def`, `TauCeti.coe_innerBackwardShift`: model spaces
  $K_\theta = (\mathrm{ran}(T_\theta))^\perp$ for $\theta \in L^\infty(\mathbb{T})$ and the
  compressed backward shift $S^*|_{K_\theta}$ for $\theta \in H^\infty(\mathbb{T})$.
- `TauCeti.innerModelSpace_le_of_mul`,
  `TauCeti.toeplitz_hardyBasis_zero_mem_innerModelSpace_mul`,
  `TauCeti.toeplitz_hardyBasis_zero_mem_innerModelSpace_orthogonal`,
  `TauCeti.eq_starProjection_add_inner_toeplitz_hardyBasis_zero`,
  `TauCeti.eq_inner_hardyBasis_zero_add_hardyShift_adjoint`,
  `TauCeti.norm_sq_eq_norm_inner_hardyBasis_zero_sq_add_norm_adjoint_hardyShift_sq`,
  `TauCeti.adjoint_hardyShift_mem_innerModelSpace_of_mul`: one-step orthogonal decompositions
  of $K_{e_1 \theta}$ and $H^2(\mathbb{T})$.
- `TauCeti.exists_oneStep_sarason_lift`: one-step contractive commutant lifting from $K_\theta$
  to $K_{e_1 \theta}$.
- `TauCeti.orthogonal_iSup_innerModelSpace_eq_bot`, `TauCeti.dense_iSup_innerModelSpace`,
  `TauCeti.sarason_interpolation`: density of $\bigvee_n K_{e_n \theta}$ and Sarason's
  Generalized Interpolation Theorem: every bounded operator $T$ on $K_\theta$ commuting with
  $S^*|_{K_\theta}$ lifts to $T_a^\dagger|_{K_\theta}$ for some $a \in H^\infty(\mathbb{T})$
  with $\|a\|_\infty = \|T\|$.
- `TauCeti.exists_hardyMultiplier_of_differentiableOn_ball`: every bounded holomorphic function
  $\varphi$ on $B(0, 1)$ arises as $F_{T_a e_0}$ for some $a \in H^\infty(\mathbb{T})$ with
  $\|a\|_\infty \le M$.
- `TauCeti.sarason_disk_interpolation`: disk-function form of Sarason's interpolation theorem for
  contractions commuting with $S^*|_{K_\theta}$.
- `TauCeti.sarason_interpolation_twoDim_witness`,
  `TauCeti.not_exists_toeplitz_eq_proj_witness`,
  `TauCeti.not_exists_hardyMultiplier_inv_one_sub_witness`: concrete 2D positive and sharpness
  witnesses.

## References

- D. Sarason, *Generalized interpolation in $H^\infty$*, Trans. Amer. Math. Soc. 127 (1967),
  179–203.
- N. K. Nikolski, *Operators, Functions, and Systems: An Easy Reading*, Vol. 1, AMS (2002).
* Tran Duc-Anh, *Une note sur l'article de S. Takahashi*, arXiv:1412.0027 (2014) (source
  licensed under CC0 1.0).
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set Submodule Topology
open scoped ENNReal InnerProductSpace NNReal

namespace TauCeti

/-! ### Private measure, Fourier, and operator helpers -/

private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)

private abbrev L2T := Lp ℂ 2 μT

private abbrev LinfT := Lp ℂ ∞ μT

private abbrev toC (t : UnitAddCircle) : ℂ := (AddCircle.toCircle t : ℂ)

private lemma cont_toC : Continuous toC := continuous_subtypeVal.comp AddCircle.continuous_toCircle

private def radialSeq (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 2)

private lemma radialSeq_pos (n : ℕ) : 0 < radialSeq n := by
  have hle : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  dsimp only [radialSeq]; linarith

private lemma radialSeq_lt_one (n : ℕ) : radialSeq n < 1 := sub_lt_self 1 (by positivity)

private lemma tendsto_radialSeq : Tendsto radialSeq atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr
      fun n ↦ by simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
  change Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 1)
  simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h1

private lemma tendsto_radialSeq_nhdsLT : Tendsto radialSeq atTop (𝓝[<] (1 : ℝ)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_radialSeq
    (Eventually.of_forall radialSeq_lt_one)

private lemma mul_circle_mem_ball {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (z : Circle) :
    (r : ℂ) * (z : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
  rwa [mem_ball_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_of_nonneg hr0.le]

private lemma fourierLp_zero_eq_one : AddCircle.fourierLp (T := 1) ∞ 0 = 1 := Lp.ext <| by
  filter_upwards [AddCircle.coeFn_fourierLp (T := 1) ∞ 0, Lp.coeFn_one (E := ℂ) (μ :=
      μT)] with t h0 h1
  rw [h0, h1, AddCircle.fourier_zero, Pi.one_apply]

private lemma fourierLp_add_eq_mul (m n : ℤ) :
    AddCircle.fourierLp (T := 1) ∞ (m + n) = AddCircle.fourierLp (T :=
        1) ∞ m * AddCircle.fourierLp (T := 1) ∞ n := Lp.ext <| by
  filter_upwards [AddCircle.coeFn_fourierLp (T := 1) ∞ (m + n),
    Lp.coeFn_mul (AddCircle.fourierLp (T := 1) ∞ m) (AddCircle.fourierLp (T := 1) ∞ n),
    AddCircle.coeFn_fourierLp (T := 1) ∞ m, AddCircle.coeFn_fourierLp (T :=
        1) ∞ n] with t hmn hmul hm hn
  rw [hmn, hmul, Pi.mul_apply, hm, hn, AddCircle.fourier_add]

private lemma toeplitz_mul_analytic {a b : LinfT} (hb : b ∈ hardyMultiplierAlgebra)
    (f : HardySpace) : toeplitz (a * b) f = toeplitz a (toeplitz b f) := by
  rw [← ContinuousLinearMap.comp_apply,
    toeplitz_comp_of_analytic a b ((mem_hardyMultiplierAlgebra_iff b).mp hb)]

private lemma coe_toeplitz_hardyBasis_zero_ae {a : LinfT} (ha : a ∈ hardyMultiplierAlgebra) :
    ((toeplitz a (hardyBasis 0) : HardySpace) : L2T) =ᵐ[μT] (a : UnitAddCircle → ℂ) := by
  rw [coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra ha]
  filter_upwards [Lp.multiplicationOperator_ae a ((hardyBasis 0 : HardySpace) : L2T),
    AddCircle.coeFn_fourierLp (T := 1) 2 0] with t ht h0
  rw [ht, coe_hardyBasis, AddCircle.coe_fourierBasis, Nat.cast_zero, h0, AddCircle.fourier_zero,
      smul_eq_mul, mul_one]

private lemma inner_toeplitz_apply_eq_of_isInner {θ : LinfT} (hθ : IsInnerMultiplier θ)
    (x y : HardySpace) : ⟪toeplitz θ x, toeplitz θ y⟫_ℂ = ⟪x, y⟫_ℂ :=
  (LinearMap.norm_map_iff_inner_map_map (toeplitz θ).toLinearMap).mp
    (norm_toeplitz_apply_eq_of_isInnerMultiplier hθ) x y

private lemma inner_hardyShift_apply_eq (x y : HardySpace) :
    ⟪hardyShift x, hardyShift y⟫_ℂ = ⟪x, y⟫_ℂ :=
  (LinearMap.norm_map_iff_inner_map_map hardyShift.toLinearMap).mp norm_hardyShift_apply x y

private lemma inner_hardyShift_hardyBasis_zero (x : HardySpace) :
    ⟪hardyBasis 0, hardyShift x⟫_ℂ = 0 := by
  rw [← HilbertBasis.repr_apply_apply, hardyShift_def, hardyBasis_repr_toeplitz_apply,
    fourierCoeff_fourierLp_smul]
  exact HardySpace.fourierCoeff_eq_zero x (by norm_num)

private lemma adjoint_hardyShift_hardyBasis_zero :
    ContinuousLinearMap.adjoint hardyShift (hardyBasis 0) = 0 := by
  apply hardyBasis.repr.injective; ext k
  rw [HilbertBasis.repr_apply_apply, ContinuousLinearMap.adjoint_inner_right,
    hardyShift_hardyBasis]
  change ⟪hardyBasis (k + 1), hardyBasis 0⟫_ℂ = hardyBasis.repr 0 k
  conv_rhs => rw [map_zero, FunLike.coe_zero, Pi.zero_apply]
  exact (orthonormal_iff_ite.mp hardyBasis.orthonormal (k + 1) 0).trans (ite_eq_right (by omega))

private lemma adjoint_hardyShift_hardyShift_apply (x : HardySpace) :
    ContinuousLinearMap.adjoint hardyShift (hardyShift x) = x :=
  congrArg (fun A : HardySpace →L[ℂ] HardySpace ↦ A x)
    ((ContinuousLinearMap.isometry_iff_adjoint_comp_self hardyShift).mp isometry_hardyShift)

private lemma norm_adjoint_hardyShift_eq_one :
    ‖ContinuousLinearMap.adjoint hardyShift‖ = 1 := by
  rw [LinearIsometryEquiv.norm_map, hardyShift_def, norm_toeplitz]
  exact (isInnerMultiplier_fourierLp_natCast 1).norm_eq_one

/-! ### Section 1: Model spaces, compressed backward shift, and orthogonal decompositions -/

section ModelSpaceAndShift

/-- The model space $K_\theta = (\mathrm{ran}(T_\theta))^\perp \subseteq H^2(\mathbb{T})$
associated to an essentially bounded symbol $\theta \in L^\infty(\mathbb{T})$. -/
def innerModelSpace (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    Submodule ℂ HardySpace :=
  (LinearMap.range (toeplitz θ).toLinearMap)ᗮ

/-- Definitional unfolding of `TauCeti.innerModelSpace`. -/
theorem innerModelSpace_def (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    innerModelSpace θ = (LinearMap.range (toeplitz θ).toLinearMap)ᗮ :=
  (rfl)

/-- Every model space `TauCeti.innerModelSpace θ` is a complete Hilbert subspace. -/
instance (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    CompleteSpace (innerModelSpace θ) :=
  (LinearMap.range (toeplitz θ).toLinearMap).isClosed_orthogonal.completeSpace_coe

/-- For $\theta \in H^\infty(\mathbb{T})$, the model space $K_\theta$ is invariant under the
unilateral backward shift $S^\dagger$. -/
theorem adjoint_hardyShift_mem_innerModelSpace
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : θ ∈ hardyMultiplierAlgebra)
    {f : HardySpace} (hf : f ∈ innerModelSpace θ) :
    ContinuousLinearMap.adjoint hardyShift f ∈ innerModelSpace θ := by
  rw [innerModelSpace_def, Submodule.mem_orthogonal] at hf ⊢
  rintro _ ⟨h, rfl⟩
  have hcomm := (commute_toeplitz_fourierLp_one_iff θ).mpr hθ
  have hS : hardyShift (toeplitz θ h) = toeplitz θ (hardyShift h) := by
    have heq := congrArg (fun A : HardySpace →L[ℂ] HardySpace ↦ A h) hcomm.eq
    simpa only [hardyShift_def, mul_apply_eq_comp, ContinuousLinearMap.comp_apply] using heq.symm
  rw [ContinuousLinearMap.adjoint_inner_right]
  change ⟪hardyShift (toeplitz θ h), f⟫_ℂ = 0
  rw [hS]
  exact hf _ ⟨hardyShift h, rfl⟩

/-- The compressed backward shift $S^\dagger|_{K_\theta} : K_\theta \to K_\theta$ on the model
space of an analytic multiplier $\theta \in H^\infty(\mathbb{T})$. -/
def innerBackwardShift (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (hθ : θ ∈ hardyMultiplierAlgebra) :
    innerModelSpace θ →L[ℂ] innerModelSpace θ :=
  ((ContinuousLinearMap.adjoint hardyShift).comp (innerModelSpace θ).subtypeL).codRestrict
    (innerModelSpace θ) fun x ↦ adjoint_hardyShift_mem_innerModelSpace hθ x.property

/-- Explicit formula for `TauCeti.innerBackwardShift`. -/
theorem innerBackwardShift_def (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (hθ : θ ∈ hardyMultiplierAlgebra) :
    innerBackwardShift θ hθ =
      ((ContinuousLinearMap.adjoint hardyShift).comp (innerModelSpace θ).subtypeL).codRestrict
        (innerModelSpace θ) fun x ↦ adjoint_hardyShift_mem_innerModelSpace hθ x.property :=
  (rfl)

/-- Coercing `TauCeti.innerBackwardShift θ hθ x` to `HardySpace` applies the backward shift. -/
@[simp]
theorem coe_innerBackwardShift (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (hθ : θ ∈ hardyMultiplierAlgebra) (x : innerModelSpace θ) :
    (innerBackwardShift θ hθ x : HardySpace) =
      ContinuousLinearMap.adjoint hardyShift (x : HardySpace) :=
  (rfl)

/-- Multiplying $\theta$ by an analytic multiplier $\varphi \in H^\infty(\mathbb{T})$ enlarges
the model space: $K_\theta \le K_{\varphi \theta}$. -/
theorem innerModelSpace_le_of_mul
    {θ φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hφ : φ ∈ hardyMultiplierAlgebra) :
    innerModelSpace θ ≤ innerModelSpace (φ * θ) := by
  rw [innerModelSpace_def, innerModelSpace_def]
  refine Submodule.orthogonal_le ?_
  rintro _ ⟨h, rfl⟩
  change toeplitz (φ * θ) h ∈ LinearMap.range (toeplitz θ).toLinearMap
  rw [mul_comm φ θ, toeplitz_mul_analytic hφ h]
  exact ⟨toeplitz φ h, rfl⟩

/-- The vector $T_\theta e_0$ lies in the one-step extended model space $K_{e_1 \theta}$ when
$\theta$ is an inner multiplier. -/
theorem toeplitz_hardyBasis_zero_mem_innerModelSpace_mul
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ) :
    toeplitz θ (hardyBasis 0) ∈ innerModelSpace (AddCircle.fourierLp (T := 1) ∞ 1 * θ) := by
  rw [innerModelSpace_def, Submodule.mem_orthogonal]
  rintro _ ⟨h, rfl⟩
  change ⟪toeplitz (AddCircle.fourierLp (T := 1) ∞ 1 * θ) h, toeplitz θ (hardyBasis 0)⟫_ℂ = 0
  rw [mul_comm, toeplitz_mul_analytic
      ((fourierLp_mem_hardyMultiplierAlgebra_iff 1).mpr zero_le_one),
    inner_toeplitz_apply_eq_of_isInner hθ, ← hardyShift_def]
  exact inner_eq_zero_symm.mp (inner_hardyShift_hardyBasis_zero h)

/-- The vector $T_\theta e_0$ is orthogonal to $K_\theta$. -/
theorem toeplitz_hardyBasis_zero_mem_innerModelSpace_orthogonal
    (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    toeplitz θ (hardyBasis 0) ∈ (innerModelSpace θ)ᗮ :=
  Submodule.le_orthogonal_orthogonal _ ⟨hardyBasis 0, rfl⟩

/-- One-step orthogonal decomposition of $K_{e_1 \theta}$: every $x \in K_{e_1 \theta}$ splits as
$P_{K_\theta} x + \langle T_\theta e_0, x \rangle T_\theta e_0$. -/
theorem eq_starProjection_add_inner_toeplitz_hardyBasis_zero
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ)
    {x : HardySpace} (hx : x ∈ innerModelSpace (AddCircle.fourierLp (T := 1) ∞ 1 * θ)) :
    x = (innerModelSpace θ).starProjection x +
      ⟪toeplitz θ (hardyBasis 0), x⟫_ℂ • toeplitz θ (hardyBasis 0) := by
  set u₀ : HardySpace := toeplitz θ (hardyBasis 0)
  set R : Submodule ℂ HardySpace := LinearMap.range (toeplitz θ).toLinearMap
  have hR_comp : CompleteSpace R :=
    (isClosed_range_toeplitz_of_isInnerMultiplier hθ).completeSpace_coe
  have hxsplit := (innerModelSpace θ).starProjection_add_starProjection_orthogonal x
  set w : HardySpace := (innerModelSpace θ)ᗮ.starProjection x
  have hw_eq : w = x - (innerModelSpace θ).starProjection x := by
    rw [eq_sub_iff_add_eq, add_comm]; exact hxsplit
  have hw_mem2 : w ∈ innerModelSpace (AddCircle.fourierLp (T := 1) ∞ 1 * θ) := by
    rw [hw_eq]
    exact Submodule.sub_mem _ hx (innerModelSpace_le_of_mul
      ((fourierLp_mem_hardyMultiplierAlgebra_iff 1).mpr zero_le_one)
      ((innerModelSpace θ).starProjection_apply_mem x))
  have hw_mem : w ∈ (innerModelSpace θ)ᗮ := (innerModelSpace θ)ᗮ.starProjection_apply_mem x
  have hw_R : w ∈ R := by
    rw [innerModelSpace_def, Submodule.orthogonal_orthogonal R] at hw_mem
    exact hw_mem
  obtain ⟨g, hg⟩ := hw_R
  change (toeplitz θ) g = w at hg
  have hg_succ (k : ℕ) : hardyBasis.repr g (k + 1) = 0 := by
    rw [HilbertBasis.repr_apply_apply, ← hardyShift_hardyBasis k,
      ← inner_toeplitz_apply_eq_of_isInner hθ, hg, hardyShift_def, ← toeplitz_mul_analytic
        ((fourierLp_mem_hardyMultiplierAlgebra_iff 1).mpr zero_le_one), mul_comm]
    exact (Submodule.mem_orthogonal _ _).mp hw_mem2 _ ⟨hardyBasis k, rfl⟩
  have hg_eq : g = hardyBasis.repr g 0 • hardyBasis 0 := by
    apply hardyBasis.repr.injective; ext k
    rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, HilbertBasis.repr_self,
      lp.single_apply]
    cases k with
    | zero => simp
    | succ k => simp [hg_succ k]
  have hw_smul : w = hardyBasis.repr g 0 • u₀ :=
    calc w = (toeplitz θ) g := hg.symm
      _ = (toeplitz θ) (hardyBasis.repr g 0 • hardyBasis 0) := congrArg (toeplitz θ) hg_eq
      _ = hardyBasis.repr g 0 • u₀ := map_smul _ _ _
  have hu₀_norm : ‖u₀‖ = 1 := by
    dsimp only [u₀]; rw [norm_toeplitz_apply_eq_of_isInnerMultiplier hθ, hardyBasis.orthonormal.1 0]
  have hc : ⟪u₀, x⟫_ℂ = hardyBasis.repr g 0 := by
    conv_lhs => rw [← hxsplit]
    have hperp : ⟪u₀, (innerModelSpace θ).starProjection x⟫_ℂ = 0 := inner_eq_zero_symm.mp <|
      (Submodule.mem_orthogonal _ _).mp (toeplitz_hardyBasis_zero_mem_innerModelSpace_orthogonal θ)
        _ ((innerModelSpace θ).starProjection_apply_mem x)
    rw [inner_add_right, hperp, zero_add, hw_smul, inner_smul_right, inner_self_eq_norm_sq_to_K,
      hu₀_norm]
    norm_num
  conv_lhs => rw [← hxsplit]
  rw [hw_smul, hc]

/-- Orthogonal decomposition of `TauCeti.HardySpace` into $\mathbb{C} e_0 \oplus S H^2$:
every $x \in H^2(\mathbb{T})$ equals $\langle e_0, x \rangle e_0 + S(S^\dagger x)$. -/
theorem eq_inner_hardyBasis_zero_add_hardyShift_adjoint (x : HardySpace) :
    x = ⟪hardyBasis 0, x⟫_ℂ • hardyBasis 0 +
      hardyShift (ContinuousLinearMap.adjoint hardyShift x) := by
  apply hardyBasis.repr.injective; ext k
  rw [map_add, map_smul, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  cases k with
  | zero =>
    have h0 : hardyBasis.repr (hardyShift (ContinuousLinearMap.adjoint hardyShift x)) 0 = 0 := by
      rw [HilbertBasis.repr_apply_apply]; exact inner_hardyShift_hardyBasis_zero _
    rw [h0, add_zero, HilbertBasis.repr_self, lp.single_apply, Pi.single_eq_same, mul_one,
      HilbertBasis.repr_apply_apply]
  | succ k =>
    have h0 : hardyBasis.repr (hardyBasis 0) (k + 1) = 0 := by
      rw [HilbertBasis.repr_self, lp.single_apply, Pi.single_eq_of_ne (Nat.succ_ne_zero k)]
    rw [h0, mul_zero, zero_add]
    conv_rhs =>
      rw [HilbertBasis.repr_apply_apply, ← hardyShift_hardyBasis k, inner_hardyShift_apply_eq,
        ContinuousLinearMap.adjoint_inner_right, hardyShift_hardyBasis,
        ← HilbertBasis.repr_apply_apply]

/-- Pythagorean norm identity on `TauCeti.HardySpace`:
$\|x\|^2 = |\langle e_0, x \rangle|^2 + \|S^\dagger x\|^2$. -/
theorem norm_sq_eq_norm_inner_hardyBasis_zero_sq_add_norm_adjoint_hardyShift_sq (x : HardySpace) :
    ‖x‖ ^ 2 = ‖⟪hardyBasis 0, x⟫_ℂ‖ ^ 2 + ‖ContinuousLinearMap.adjoint hardyShift x‖ ^ 2 := by
  conv_lhs => rw [eq_inner_hardyBasis_zero_add_hardyShift_adjoint x]
  have horth : ⟪⟪hardyBasis 0, x⟫_ℂ • hardyBasis 0,
      hardyShift (ContinuousLinearMap.adjoint hardyShift x)⟫_ℂ = 0 := by
    rw [inner_smul_left, inner_hardyShift_hardyBasis_zero, mul_zero]
  rw [norm_add_sq (𝕜 := ℂ), horth, RCLike.zero_re, mul_zero, add_zero, norm_smul,
    hardyBasis.orthonormal.1 0, mul_one, norm_hardyShift_apply]

/-- The backward shift maps the one-step enlarged model space $K_{e_1 \theta}$ into $K_\theta$
for any $\theta \in H^\infty(\mathbb{T})$. -/
theorem adjoint_hardyShift_mem_innerModelSpace_of_mul
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : θ ∈ hardyMultiplierAlgebra)
    {x : HardySpace} (hx : x ∈ innerModelSpace (AddCircle.fourierLp (T := 1) ∞ 1 * θ)) :
    ContinuousLinearMap.adjoint hardyShift x ∈ innerModelSpace θ := by
  rw [innerModelSpace_def, Submodule.mem_orthogonal]
  rintro _ ⟨h, rfl⟩
  rw [ContinuousLinearMap.adjoint_inner_right]
  change ⟪hardyShift (toeplitz θ h), x⟫_ℂ = 0
  rw [hardyShift_def, ← toeplitz_mul_analytic hθ h]
  exact (Submodule.mem_orthogonal _ _).mp hx _ ⟨h, rfl⟩

private lemma hardyBasis_zero_mem_innerModelSpace_mul
    {θ : LinfT} (hθ : θ ∈ hardyMultiplierAlgebra) :
    hardyBasis 0 ∈ innerModelSpace (AddCircle.fourierLp (T := 1) ∞ 1 * θ) := by
  rw [innerModelSpace_def, Submodule.mem_orthogonal]
  rintro _ ⟨h, rfl⟩
  change ⟪toeplitz (AddCircle.fourierLp (T := 1) ∞ 1 * θ) h, hardyBasis 0⟫_ℂ = 0
  rw [toeplitz_mul_analytic hθ, ← hardyShift_def]
  exact inner_eq_zero_symm.mp (inner_hardyShift_hardyBasis_zero _)

private lemma hardyShift_mem_innerModelSpace_mul {θ : LinfT} (hθ : θ ∈ hardyMultiplierAlgebra)
    {y : HardySpace} (hy : y ∈ innerModelSpace θ) :
    hardyShift y ∈ innerModelSpace (AddCircle.fourierLp (T := 1) ∞ 1 * θ) := by
  rw [innerModelSpace_def, Submodule.mem_orthogonal]
  rintro _ ⟨h, rfl⟩
  change ⟪toeplitz (AddCircle.fourierLp (T := 1) ∞ 1 * θ) h, hardyShift y⟫_ℂ = 0
  rw [toeplitz_mul_analytic hθ, ← hardyShift_def, inner_hardyShift_apply_eq]
  exact (Submodule.mem_orthogonal _ _).mp hy _ ⟨h, rfl⟩

end ModelSpaceAndShift

/-! ### Section 2: One-step Sarason–Parrott contractive lifting -/

section OneStepLifting

private def oneStepIncl (θ : LinfT) :
    innerModelSpace θ →L[ℂ] innerModelSpace (AddCircle.fourierLp (T := 1) ∞ 1 * θ) :=
  (innerModelSpace θ).subtypeL.codRestrict _ fun x ↦ innerModelSpace_le_of_mul
    ((fourierLp_mem_hardyMultiplierAlgebra_iff 1).mpr zero_le_one) x.property

private def oneStepProj (θ : LinfT) :
    innerModelSpace (AddCircle.fourierLp (T := 1) ∞ 1 * θ) →L[ℂ] innerModelSpace θ :=
  (innerModelSpace θ).orthogonalProjectionOnto ∘L
    (innerModelSpace (AddCircle.fourierLp (T := 1) ∞ 1 * θ)).subtypeL

private def oneStepBackward {θ : LinfT} (hθ : θ ∈ hardyMultiplierAlgebra) :
    innerModelSpace (AddCircle.fourierLp (T := 1) ∞ 1 * θ) →L[ℂ] innerModelSpace θ :=
  ((ContinuousLinearMap.adjoint hardyShift).comp
    (innerModelSpace (AddCircle.fourierLp (T := 1) ∞ 1 * θ)).subtypeL).codRestrict
      (innerModelSpace θ) fun f ↦ adjoint_hardyShift_mem_innerModelSpace_of_mul hθ f.property

private lemma oneStepProj_incl {θ : LinfT} (x : innerModelSpace θ) :
    oneStepProj θ (oneStepIncl θ x) = x := Subtype.ext <| by
  rw [oneStepProj, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
  exact Submodule.starProjection_eq_self_iff.mpr x.property

private lemma oneStepBackward_incl {θ : LinfT} (hθ : θ ∈ hardyMultiplierAlgebra)
    (x : innerModelSpace θ) :
    oneStepBackward hθ (oneStepIncl θ x) = innerBackwardShift θ hθ x :=
  Subtype.ext rfl

private lemma norm_oneStepBackward_le {θ : LinfT} (hθ : θ ∈ hardyMultiplierAlgebra) :
    ‖oneStepBackward hθ‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
  rw [one_mul, ← Submodule.norm_coe (oneStepBackward hθ f)]
  change ‖ContinuousLinearMap.adjoint hardyShift (f : HardySpace)‖ ≤ ‖f‖
  calc ‖ContinuousLinearMap.adjoint hardyShift (f : HardySpace)‖
      ≤ ‖ContinuousLinearMap.adjoint hardyShift‖ * ‖(f : HardySpace)‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ = ‖f‖ := by rw [norm_adjoint_hardyShift_eq_one, one_mul, Submodule.norm_coe]

private lemma exists_oneStep_defect_operator_and_functional
    {θ : LinfT} (hθ : IsInnerMultiplier θ)
    (T : innerModelSpace θ →L[ℂ] innerModelSpace θ) (hTnorm : ‖T‖ ≤ 1)
    (hTcomm : T ∘L innerBackwardShift θ hθ.mem_hardyMultiplierAlgebra =
      innerBackwardShift θ hθ.mem_hardyMultiplierAlgebra ∘L T) :
    ∃ (D : innerModelSpace (AddCircle.fourierLp (T := 1) ∞ 1 * θ) →L[ℂ]
          innerModelSpace (AddCircle.fourierLp (T := 1) ∞ 1 * θ))
      (ℓ : innerModelSpace (AddCircle.fourierLp (T := 1) ∞ 1 * θ) →L[ℂ] ℂ),
      ‖ℓ‖ ≤ 1 ∧
      (∀ f, ‖D f‖ ^ 2 =
        ‖f‖ ^ 2 - ‖(T ∘L oneStepBackward hθ.mem_hardyMultiplierAlgebra) f‖ ^ 2) ∧
      (∀ x : innerModelSpace θ,
        ℓ (D (oneStepIncl θ x)) = ⟪hardyBasis 0, (T x : HardySpace)⟫_ℂ) := by
  let M₁ := innerModelSpace θ
  let M₂ := innerModelSpace (AddCircle.fourierLp (T := 1) ∞ 1 * θ)
  let B : M₂ →L[ℂ] M₁ := T ∘L oneStepBackward hθ.mem_hardyMultiplierAlgebra
  have hB_norm : ‖B‖ ≤ 1 := calc
    ‖B‖ ≤ ‖T‖ * ‖oneStepBackward hθ.mem_hardyMultiplierAlgebra‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * 1 := mul_le_mul hTnorm (norm_oneStepBackward_le hθ.mem_hardyMultiplierAlgebra)
        (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1
  let Q : M₂ →L[ℂ] M₂ := 1 - ContinuousLinearMap.adjoint B ∘L B
  have hQ_nonneg : 0 ≤ Q := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
    refine ⟨IsSelfAdjoint.sub ContinuousLinearMap.isPositive_one.isSelfAdjoint
        (ContinuousLinearMap.isPositive_adjoint_comp_self B).isSelfAdjoint, fun f ↦ ?_⟩
    simp only [Q, ContinuousLinearMap.reApplyInnerSelf_apply, sub_apply, one_apply_eq_self,
      ContinuousLinearMap.comp_apply, inner_sub_left, ContinuousLinearMap.adjoint_inner_left,
      map_sub, inner_self_eq_norm_sq]
    have hBf : ‖B f‖ ≤ ‖f‖ := by simpa using (B.le_of_opNorm_le hB_norm f)
    nlinarith [norm_nonneg (B f), norm_nonneg f]
  let D : M₂ →L[ℂ] M₂ := ContinuousLinearMap.posSqrt Q
  have hD_sq (f : M₂) : ‖D f‖ ^ 2 = ‖f‖ ^ 2 - ‖B f‖ ^ 2 := by
    rw [ContinuousLinearMap.norm_posSqrt_apply_sq hQ_nonneg f]
    simp only [Q, sub_apply, one_apply_eq_self, ContinuousLinearMap.comp_apply, inner_sub_left,
      ContinuousLinearMap.adjoint_inner_left, map_sub, inner_self_eq_norm_sq]
  let L₁ : M₁ →L[ℂ] ℂ := (innerSL ℂ (hardyBasis 0)) ∘L M₁.subtypeL ∘L T
  have hL₁_le (x : M₁) : ‖L₁ x‖ ≤ 1 * ‖D (oneStepIncl θ x)‖ := by
    rw [one_mul]
    have hpyth := norm_sq_eq_norm_inner_hardyBasis_zero_sq_add_norm_adjoint_hardyShift_sq
      (T x : HardySpace)
    have hTx : ‖(T x : HardySpace)‖ ^ 2 ≤ ‖oneStepIncl θ x‖ ^ 2 := by
      have h1 : ‖T x‖ ≤ ‖x‖ := by simpa using T.le_of_opNorm_le hTnorm x
      rw [Submodule.norm_coe]; exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hadj : ContinuousLinearMap.adjoint hardyShift (T x : HardySpace) =
        (B (oneStepIncl θ x) : HardySpace) := by
      change (innerBackwardShift θ hθ.mem_hardyMultiplierAlgebra (T x) : HardySpace) = _
      rw [← ContinuousLinearMap.comp_apply, ← hTcomm, ContinuousLinearMap.comp_apply,
        ← oneStepBackward_incl hθ.mem_hardyMultiplierAlgebra x]
      rfl
    have hsq : ‖L₁ x‖ ^ 2 ≤ ‖D (oneStepIncl θ x)‖ ^ 2 := by
      rw [hD_sq (oneStepIncl θ x), ← Submodule.norm_coe (B (oneStepIncl θ x)), ← hadj]
      change ‖⟪hardyBasis 0, (T x : HardySpace)⟫_ℂ‖ ^ 2 ≤ _
      linarith
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  let W : Submodule ℂ M₂ :=
    (LinearMap.range (D ∘L oneStepIncl θ).toLinearMap).topologicalClosure
  have hW_comp : CompleteSpace W := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let D₁ : M₁ →ₗ[ℂ] W :=
    { toFun := fun x ↦ ⟨D (oneStepIncl θ x), Submodule.le_topologicalClosure _ ⟨x, rfl⟩⟩
      map_add' := fun x y ↦ Subtype.ext (by simp)
      map_smul' := fun c x ↦ Subtype.ext (by simp) }
  have hD₁_dense : DenseRange D₁ := Metric.dense_iff.mpr fun w r hr ↦ by
    have hw : w.val ∈ closure (LinearMap.range (D ∘L oneStepIncl θ).toLinearMap : Set M₂) :=
        w.property
    obtain ⟨_, ⟨x, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp hw r hr
    exact ⟨D₁ x, mem_ball_comm.mp hdist, x, rfl⟩
  let ℓ₀ : W →L[ℂ] ℂ := L₁.toLinearMap.extendOfNorm D₁
  refine ⟨D, ℓ₀ ∘L W.orthogonalProjectionOnto, ?_, hD_sq, fun x ↦ ?_⟩
  · calc ‖ℓ₀ ∘L W.orthogonalProjectionOnto‖
        ≤ ‖ℓ₀‖ * ‖W.orthogonalProjectionOnto‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * 1 := mul_le_mul (LinearMap.opNorm_extendOfNorm_le hD₁_dense zero_le_one hL₁_le)
          W.orthogonalProjectionOnto_norm_le (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  · have hmem : D (oneStepIncl θ x) ∈ W := Submodule.le_topologicalClosure _ ⟨x, rfl⟩
    change ℓ₀ (W.orthogonalProjectionOnto (D (oneStepIncl θ x))) = L₁ x
    rw [show W.orthogonalProjectionOnto (D (oneStepIncl θ x)) = D₁ x from Subtype.ext <| by
      simp [D₁, Submodule.coe_orthogonalProjectionOnto_apply,
        Submodule.starProjection_eq_self_iff.mpr hmem]]
    exact LinearMap.extendOfNorm_eq hD₁_dense ⟨1, hL₁_le⟩ x

private def oneStepAlpha (θ : LinfT) :
    innerModelSpace (AddCircle.fourierLp (T := 1) ∞ 1 * θ) →L[ℂ] ℂ :=
  (innerSL ℂ (toeplitz θ (hardyBasis 0))) ∘L
    (innerModelSpace (AddCircle.fourierLp (T := 1) ∞ 1 * θ)).subtypeL

private lemma oneStepAlpha_incl {θ : LinfT} (x : innerModelSpace θ) :
    oneStepAlpha θ (oneStepIncl θ x) = 0 := by
  change ⟪toeplitz θ (hardyBasis 0), (x : HardySpace)⟫_ℂ = 0
  exact inner_eq_zero_symm.mp <| (Submodule.mem_orthogonal _ _).mp
    (toeplitz_hardyBasis_zero_mem_innerModelSpace_orthogonal θ) _ x.property

private def oneStepLiftOp {θ : LinfT} (hθ : IsInnerMultiplier θ)
    (T : innerModelSpace θ →L[ℂ] innerModelSpace θ) (z : ℂ) :
    innerModelSpace (AddCircle.fourierLp (T := 1) ∞ 1 * θ) →L[ℂ]
      innerModelSpace (AddCircle.fourierLp (T := 1) ∞ 1 * θ) :=
  let u₀M₂ : innerModelSpace (AddCircle.fourierLp (T := 1) ∞ 1 * θ) :=
    ⟨toeplitz θ (hardyBasis 0), toeplitz_hardyBasis_zero_mem_innerModelSpace_mul hθ⟩
  let b₀ := T (oneStepBackward hθ.mem_hardyMultiplierAlgebra u₀M₂)
  let v₀ : HardySpace := z • hardyBasis 0 + hardyShift (b₀ : HardySpace)
  let hv₀ : v₀ ∈ innerModelSpace (AddCircle.fourierLp (T := 1) ∞ 1 * θ) :=
    (innerModelSpace (AddCircle.fourierLp (T := 1) ∞ 1 * θ)).add_mem
      ((innerModelSpace _).smul_mem z
        (hardyBasis_zero_mem_innerModelSpace_mul hθ.mem_hardyMultiplierAlgebra))
      (hardyShift_mem_innerModelSpace_mul hθ.mem_hardyMultiplierAlgebra b₀.property)
  oneStepIncl θ ∘L T ∘L oneStepProj θ + (oneStepAlpha θ).smulRight ⟨v₀, hv₀⟩

private lemma coe_oneStepLiftOp {θ : LinfT} (hθ : IsInnerMultiplier θ)
    (T : innerModelSpace θ →L[ℂ] innerModelSpace θ) (z : ℂ)
    (f : innerModelSpace (AddCircle.fourierLp (T := 1) ∞ 1 * θ)) :
    (oneStepLiftOp hθ T z f : HardySpace) =
      (T (oneStepProj θ f) : HardySpace) +
        oneStepAlpha θ f • (z • hardyBasis 0 +
          hardyShift ((T (oneStepBackward hθ.mem_hardyMultiplierAlgebra
            ⟨toeplitz θ (hardyBasis 0),
              toeplitz_hardyBasis_zero_mem_innerModelSpace_mul hθ⟩) : HardySpace))) :=
  rfl

private lemma oneStep_split {θ : LinfT} (hθ : IsInnerMultiplier θ)
    (f : innerModelSpace (AddCircle.fourierLp (T := 1) ∞ 1 * θ)) :
    f = oneStepIncl θ (oneStepProj θ f) + oneStepAlpha θ f •
      (⟨toeplitz θ (hardyBasis 0), toeplitz_hardyBasis_zero_mem_innerModelSpace_mul hθ⟩ :
        innerModelSpace (AddCircle.fourierLp (T := 1) ∞ 1 * θ)) := Subtype.ext <| by
  rw [Submodule.coe_add, Submodule.coe_smul]
  change (f : HardySpace) = ((innerModelSpace θ).orthogonalProjectionOnto f.val : HardySpace) +
    ⟪toeplitz θ (hardyBasis 0), (f : HardySpace)⟫_ℂ • toeplitz θ (hardyBasis 0)
  rw [Submodule.coe_orthogonalProjectionOnto_apply]
  exact eq_starProjection_add_inner_toeplitz_hardyBasis_zero hθ f.property

private lemma oneStepLiftOp_adjoint_hardyShift {θ : LinfT} (hθ : IsInnerMultiplier θ)
    (T : innerModelSpace θ →L[ℂ] innerModelSpace θ)
    (hTcomm : T ∘L innerBackwardShift θ hθ.mem_hardyMultiplierAlgebra =
      innerBackwardShift θ hθ.mem_hardyMultiplierAlgebra ∘L T)
    (z : ℂ) (f : innerModelSpace (AddCircle.fourierLp (T := 1) ∞ 1 * θ)) :
    ContinuousLinearMap.adjoint hardyShift (oneStepLiftOp hθ T z f : HardySpace) =
      (T (oneStepBackward hθ.mem_hardyMultiplierAlgebra f) : HardySpace) := by
  let u₀M₂ : innerModelSpace (AddCircle.fourierLp (T := 1) ∞ 1 * θ) :=
    ⟨toeplitz θ (hardyBasis 0), toeplitz_hardyBasis_zero_mem_innerModelSpace_mul hθ⟩
  let B := T ∘L oneStepBackward hθ.mem_hardyMultiplierAlgebra
  have hv₀_adj : ContinuousLinearMap.adjoint hardyShift
      (z • hardyBasis 0 + hardyShift (B u₀M₂ : HardySpace)) = (B u₀M₂ : HardySpace) := by
    simp only [map_add, map_smul, adjoint_hardyShift_hardyBasis_zero, smul_zero, zero_add,
      adjoint_hardyShift_hardyShift_apply]
  have hTp₁_adj : ContinuousLinearMap.adjoint hardyShift (T (oneStepProj θ f) : HardySpace) =
      (B (oneStepIncl θ (oneStepProj θ f)) : HardySpace) := by
    change (innerBackwardShift θ hθ.mem_hardyMultiplierAlgebra (T (oneStepProj θ f)) :
      HardySpace) = _
    rw [← ContinuousLinearMap.comp_apply, ← hTcomm, ContinuousLinearMap.comp_apply,
      ← oneStepBackward_incl hθ.mem_hardyMultiplierAlgebra (oneStepProj θ f)]
    rfl
  have hB_split : (B f : HardySpace) =
      (B (oneStepIncl θ (oneStepProj θ f)) : HardySpace) +
        oneStepAlpha θ f • (B u₀M₂ : HardySpace) := by
    conv_lhs => rw [oneStep_split hθ f]
    rw [map_add, map_smul, Submodule.coe_add, Submodule.coe_smul]
  rw [coe_oneStepLiftOp, map_add, map_smul]
  change ContinuousLinearMap.adjoint hardyShift (T (oneStepProj θ f) : HardySpace) +
    oneStepAlpha θ f • ContinuousLinearMap.adjoint hardyShift
      (z • hardyBasis 0 + hardyShift (B u₀M₂ : HardySpace)) = (B f : HardySpace)
  rw [hTp₁_adj, hv₀_adj, hB_split]

private lemma oneStepLiftOp_incl {θ : LinfT} (hθ : IsInnerMultiplier θ)
    (T : innerModelSpace θ →L[ℂ] innerModelSpace θ) (z : ℂ) (x : innerModelSpace θ) :
    (oneStepLiftOp hθ T z ⟨x.val, innerModelSpace_le_of_mul
      ((fourierLp_mem_hardyMultiplierAlgebra_iff 1).mpr zero_le_one) x.property⟩ : HardySpace) =
      (T x : HardySpace) := by
  change (oneStepLiftOp hθ T z (oneStepIncl θ x) : HardySpace) = (T x : HardySpace)
  rw [coe_oneStepLiftOp, oneStepProj_incl, oneStepAlpha_incl, zero_smul, add_zero]

private lemma oneStepLiftOp_comm {θ : LinfT} (hθ : IsInnerMultiplier θ)
    (T : innerModelSpace θ →L[ℂ] innerModelSpace θ)
    (hTcomm : T ∘L innerBackwardShift θ hθ.mem_hardyMultiplierAlgebra =
      innerBackwardShift θ hθ.mem_hardyMultiplierAlgebra ∘L T) (z : ℂ) :
    oneStepLiftOp hθ T z ∘L innerBackwardShift (AddCircle.fourierLp (T := 1) ∞ 1 * θ)
      ((isInnerMultiplier_fourierLp_natCast 1).mul hθ).mem_hardyMultiplierAlgebra =
      innerBackwardShift (AddCircle.fourierLp (T := 1) ∞ 1 * θ)
        ((isInnerMultiplier_fourierLp_natCast 1).mul hθ).mem_hardyMultiplierAlgebra ∘L
        oneStepLiftOp hθ T z := by
  refine ContinuousLinearMap.ext fun f ↦ Subtype.ext ?_
  have hS_eq : innerBackwardShift (AddCircle.fourierLp (T := 1) ∞ 1 * θ)
      ((isInnerMultiplier_fourierLp_natCast 1).mul hθ).mem_hardyMultiplierAlgebra f =
      oneStepIncl θ (oneStepBackward hθ.mem_hardyMultiplierAlgebra f) := Subtype.ext rfl
  change (oneStepLiftOp hθ T z (innerBackwardShift (AddCircle.fourierLp (T := 1) ∞ 1 * θ)
      ((isInnerMultiplier_fourierLp_natCast 1).mul hθ).mem_hardyMultiplierAlgebra f) :
      HardySpace) =
    (innerBackwardShift (AddCircle.fourierLp (T := 1) ∞ 1 * θ)
      ((isInnerMultiplier_fourierLp_natCast 1).mul hθ).mem_hardyMultiplierAlgebra
        (oneStepLiftOp hθ T z f) : HardySpace)
  rw [hS_eq, coe_oneStepLiftOp, oneStepProj_incl, oneStepAlpha_incl, zero_smul, add_zero,
    coe_innerBackwardShift, oneStepLiftOp_adjoint_hardyShift hθ T hTcomm z f]

private lemma exists_oneStep_sarason_lift_contraction
    {θ : LinfT} (hθ : IsInnerMultiplier θ)
    (T : innerModelSpace θ →L[ℂ] innerModelSpace θ) (hTnorm : ‖T‖ ≤ 1)
    (hTcomm : T ∘L innerBackwardShift θ hθ.mem_hardyMultiplierAlgebra =
      innerBackwardShift θ hθ.mem_hardyMultiplierAlgebra ∘L T) :
    ∃ T' : innerModelSpace (AddCircle.fourierLp (T := 1) ∞ 1 * θ) →L[ℂ]
        innerModelSpace (AddCircle.fourierLp (T := 1) ∞ 1 * θ),
      ‖T'‖ ≤ 1 ∧
      T' ∘L innerBackwardShift (AddCircle.fourierLp (T := 1) ∞ 1 * θ)
        ((isInnerMultiplier_fourierLp_natCast 1).mul hθ).mem_hardyMultiplierAlgebra =
        innerBackwardShift (AddCircle.fourierLp (T := 1) ∞ 1 * θ)
          ((isInnerMultiplier_fourierLp_natCast 1).mul hθ).mem_hardyMultiplierAlgebra ∘L T' ∧
      ∀ x : innerModelSpace θ,
        (T' ⟨x.val, innerModelSpace_le_of_mul
          ((fourierLp_mem_hardyMultiplierAlgebra_iff 1).mpr zero_le_one) x.property⟩ : HardySpace) =
          (T x : HardySpace) := by
  let u₀M₂ : innerModelSpace (AddCircle.fourierLp (T := 1) ∞ 1 * θ) :=
    ⟨toeplitz θ (hardyBasis 0), toeplitz_hardyBasis_zero_mem_innerModelSpace_mul hθ⟩
  obtain ⟨D, ℓ, hℓ_norm, hD_sq, hℓ_ext⟩ :=
    exists_oneStep_defect_operator_and_functional hθ T hTnorm hTcomm
  let z : ℂ := ℓ (D u₀M₂)
  refine ⟨oneStepLiftOp hθ T z, ?_, oneStepLiftOp_comm hθ T hTcomm z, oneStepLiftOp_incl hθ T z⟩
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
  rw [one_mul, ← Submodule.norm_coe (oneStepLiftOp hθ T z f), ← Submodule.norm_coe f]
  have hT'_inner : ⟪hardyBasis 0, (oneStepLiftOp hθ T z f : HardySpace)⟫_ℂ = ℓ (D f) := by
    let v₀ : HardySpace := z • hardyBasis 0 +
      hardyShift ((T (oneStepBackward hθ.mem_hardyMultiplierAlgebra u₀M₂) : HardySpace))
    have hv₀_in : ⟪hardyBasis 0, v₀⟫_ℂ = ℓ (D u₀M₂) := by
      simp only [v₀, inner_add_right, inner_smul_right,
        inner_self_eq_one_of_norm_eq_one (hardyBasis.orthonormal.1 0), mul_one,
        inner_hardyShift_hardyBasis_zero, add_zero, z]
    have hTp₁_in : ⟪hardyBasis 0, (T (oneStepProj θ f) : HardySpace)⟫_ℂ =
        ℓ (D (oneStepIncl θ (oneStepProj θ f))) :=
      (hℓ_ext (oneStepProj θ f)).symm
    have hℓ_split : ℓ (D f) =
        ℓ (D (oneStepIncl θ (oneStepProj θ f))) + oneStepAlpha θ f * ℓ (D u₀M₂) := by
      conv_lhs => rw [oneStep_split hθ f]
      rw [map_add, map_smul, map_add, map_smul, smul_eq_mul]
    rw [coe_oneStepLiftOp, inner_add_right, inner_smul_right]
    change ⟪hardyBasis 0, (T (oneStepProj θ f) : HardySpace)⟫_ℂ +
      oneStepAlpha θ f * ⟪hardyBasis 0, v₀⟫_ℂ = ℓ (D f)
    rw [hTp₁_in, hv₀_in, hℓ_split]
  have hsq : ‖(oneStepLiftOp hθ T z f : HardySpace)‖ ^ 2 ≤ ‖(f : HardySpace)‖ ^ 2 := by
    rw [norm_sq_eq_norm_inner_hardyBasis_zero_sq_add_norm_adjoint_hardyShift_sq, hT'_inner,
      oneStepLiftOp_adjoint_hardyShift hθ T hTcomm z f, Submodule.norm_coe, Submodule.norm_coe]
    have hℓDf : ‖ℓ (D f)‖ ≤ ‖D f‖ := by simpa using ℓ.le_of_opNorm_le hℓ_norm (D f)
    have hℓ_sq : ‖ℓ (D f)‖ ^ 2 ≤ ‖D f‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hℓDf 2
    rw [hD_sq f] at hℓ_sq
    have hbound : ‖ℓ (D f)‖ ^ 2 ≤
        ‖f‖ ^ 2 - ‖(T (oneStepBackward hθ.mem_hardyMultiplierAlgebra f))‖ ^ 2 := hℓ_sq
    linarith
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- **One-step Sarason–Parrott contractive lifting.** For any inner multiplier $\theta$, bound
$C \ge 0$, and operator $T$ on $K_\theta$ with $\|T\| \le C$ commuting with $S^\dagger|_{K_\theta}$,
there exists an extension $T'$ on $K_{e_1 \theta}$ with $\|T'\| \le C$ commuting with
$S^\dagger|_{K_{e_1 \theta}}$. -/
theorem exists_oneStep_sarason_lift
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ)
    {C : ℝ} (hC : 0 ≤ C)
    (T : innerModelSpace θ →L[ℂ] innerModelSpace θ) (hTnorm : ‖T‖ ≤ C)
    (hTcomm : T ∘L innerBackwardShift θ hθ.mem_hardyMultiplierAlgebra =
      innerBackwardShift θ hθ.mem_hardyMultiplierAlgebra ∘L T) :
    ∃ T' : innerModelSpace (AddCircle.fourierLp (T := 1) ∞ 1 * θ) →L[ℂ]
        innerModelSpace (AddCircle.fourierLp (T := 1) ∞ 1 * θ),
      ‖T'‖ ≤ C ∧
      T' ∘L innerBackwardShift (AddCircle.fourierLp (T := 1) ∞ 1 * θ)
        ((isInnerMultiplier_fourierLp_natCast 1).mul hθ).mem_hardyMultiplierAlgebra =
        innerBackwardShift (AddCircle.fourierLp (T := 1) ∞ 1 * θ)
          ((isInnerMultiplier_fourierLp_natCast 1).mul hθ).mem_hardyMultiplierAlgebra ∘L T' ∧
      ∀ x : innerModelSpace θ,
        (T' ⟨x.val, innerModelSpace_le_of_mul
          ((fourierLp_mem_hardyMultiplierAlgebra_iff 1).mpr zero_le_one) x.property⟩ : HardySpace) =
          (T x : HardySpace) := by
  rcases eq_or_lt_of_le hC with rfl | hCpos
  · have hT0 : T = 0 := norm_le_zero_iff.mp hTnorm
    refine ⟨0, by simp, by simp, fun x ↦ by simp [hT0]⟩
  · let T₀ : innerModelSpace θ →L[ℂ] innerModelSpace θ := (C⁻¹ : ℂ) • T
    have hT₀norm : ‖T₀‖ ≤ 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hC]
      calc C⁻¹ * ‖T‖ ≤ C⁻¹ * C := mul_le_mul_of_nonneg_left hTnorm (inv_nonneg.mpr hC)
        _ = 1 := inv_mul_cancel₀ hCpos.ne'
    have hT₀comm : T₀ ∘L innerBackwardShift θ hθ.mem_hardyMultiplierAlgebra =
        innerBackwardShift θ hθ.mem_hardyMultiplierAlgebra ∘L T₀ := by
      ext1 x
      simp only [T₀, ContinuousLinearMap.comp_apply, smul_apply, map_smul]
      exact congrArg (fun y ↦ (C⁻¹ : ℂ) • y) (DFunLike.congr_fun hTcomm x)
    obtain ⟨T₀', hT₀'norm, hT₀'comm, hT₀'ext⟩ :=
      exists_oneStep_sarason_lift_contraction hθ T₀ hT₀norm hT₀comm
    refine ⟨(C : ℂ) • T₀', ?_, ?_, fun x ↦ ?_⟩
    · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hC]
      calc C * ‖T₀'‖ ≤ C * 1 := mul_le_mul_of_nonneg_left hT₀'norm hC
        _ = C := mul_one C
    · ext1 x
      simp only [ContinuousLinearMap.comp_apply, smul_apply, map_smul]
      exact congrArg (fun y ↦ (C : ℂ) • y) (DFunLike.congr_fun hT₀'comm x)
    · rw [smul_apply, Submodule.coe_smul, hT₀'ext x]
      simp only [T₀, smul_apply, Submodule.coe_smul, smul_smul]
      rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, mul_inv_cancel₀ hCpos.ne',
        Complex.ofReal_one, one_smul]

end OneStepLifting

/-! ### Section 3: Inductive tower, dense union, and Sarason's theorem -/

section SarasonInterpolation

private def shiftMul (θ : LinfT) : ℕ → LinfT
  | 0 => θ
  | n + 1 => AddCircle.fourierLp (T := 1) ∞ 1 * shiftMul θ n

private lemma shiftMul_eq (θ : LinfT) (n : ℕ) :
    shiftMul θ n = AddCircle.fourierLp (T := 1) ∞ (n : ℤ) * θ := by
  induction n with
  | zero => simp [shiftMul, fourierLp_zero_eq_one]
  | succ n ih =>
    rw [shiftMul, ih, ← mul_assoc, ← fourierLp_add_eq_mul, Nat.cast_succ, add_comm]

private lemma isInnerMultiplier_shiftMul {θ : LinfT} (hθ : IsInnerMultiplier θ) (n : ℕ) :
    IsInnerMultiplier (shiftMul θ n) := by
  rw [shiftMul_eq]; exact (isInnerMultiplier_fourierLp_natCast n).mul hθ

private lemma innerModelSpace_shiftMul_mono (θ : LinfT) :
    Monotone fun n : ℕ ↦ innerModelSpace (shiftMul θ n) := by
  intro m n hmn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  dsimp only
  rw [shiftMul_eq, shiftMul_eq, Nat.cast_add, fourierLp_add_eq_mul,
    mul_comm (AddCircle.fourierLp (T := 1) ∞ (m : ℤ)) (AddCircle.fourierLp (T :=
        1) ∞ (k : ℤ)), mul_assoc,
    ← shiftMul_eq]
  exact innerModelSpace_le_of_mul ((fourierLp_mem_hardyMultiplierAlgebra_iff k).mpr
    (Int.natCast_nonneg k))

private structure SarasonLiftStep {θ : LinfT} (hθ : IsInnerMultiplier θ) (C : ℝ) (n : ℕ) where
  op : innerModelSpace (shiftMul θ n) →L[ℂ] innerModelSpace (shiftMul θ n)
  norm_le : ‖op‖ ≤ C
  comm : op ∘L innerBackwardShift (shiftMul θ n)
      (isInnerMultiplier_shiftMul hθ n).mem_hardyMultiplierAlgebra =
    innerBackwardShift (shiftMul θ n)
      (isInnerMultiplier_shiftMul hθ n).mem_hardyMultiplierAlgebra ∘L op

private noncomputable def buildLiftTower {θ : LinfT} (hθ : IsInnerMultiplier θ)
    (T : innerModelSpace θ →L[ℂ] innerModelSpace θ)
    (hcomm : T ∘L innerBackwardShift θ hθ.mem_hardyMultiplierAlgebra =
      innerBackwardShift θ hθ.mem_hardyMultiplierAlgebra ∘L T) :
    ∀ n : ℕ, SarasonLiftStep hθ ‖T‖ n
  | 0 => ⟨T, le_rfl, hcomm⟩
  | n + 1 =>
    let prev := buildLiftTower hθ T hcomm n
    let ex := exists_oneStep_sarason_lift (isInnerMultiplier_shiftMul hθ n)
      (norm_nonneg T) prev.op prev.norm_le prev.comm
    ⟨Classical.choose ex, (Classical.choose_spec ex).1, (Classical.choose_spec ex).2.1⟩

private lemma buildLiftTower_step {θ : LinfT} (hθ : IsInnerMultiplier θ)
    (T : innerModelSpace θ →L[ℂ] innerModelSpace θ)
    (hcomm : T ∘L innerBackwardShift θ hθ.mem_hardyMultiplierAlgebra =
      innerBackwardShift θ hθ.mem_hardyMultiplierAlgebra ∘L T)
    (n : ℕ) (x : innerModelSpace (shiftMul θ n)) :
    ((buildLiftTower hθ T hcomm (n + 1)).op
      ⟨x.val, innerModelSpace_shiftMul_mono θ (Nat.le_succ n) x.property⟩ : HardySpace) =
      ((buildLiftTower hθ T hcomm n).op x : HardySpace) := by
  let prev := buildLiftTower hθ T hcomm n
  let ex := exists_oneStep_sarason_lift (isInnerMultiplier_shiftMul hθ n)
    (norm_nonneg T) prev.op prev.norm_le prev.comm
  exact (Classical.choose_spec ex).2.2 x

private lemma buildLiftTower_mono {θ : LinfT} (hθ : IsInnerMultiplier θ)
    (T : innerModelSpace θ →L[ℂ] innerModelSpace θ)
    (hcomm : T ∘L innerBackwardShift θ hθ.mem_hardyMultiplierAlgebra =
      innerBackwardShift θ hθ.mem_hardyMultiplierAlgebra ∘L T)
    {m n : ℕ} (hmn : m ≤ n) (x : innerModelSpace (shiftMul θ m)) :
    ((buildLiftTower hθ T hcomm n).op
      ⟨x.val, innerModelSpace_shiftMul_mono θ hmn x.property⟩ : HardySpace) =
      ((buildLiftTower hθ T hcomm m).op x : HardySpace) := by
  induction hmn with
  | refl => rfl
  | step hmk ih =>
    have h1 := buildLiftTower_step hθ T hcomm _ ⟨x.val, innerModelSpace_shiftMul_mono θ hmk
        x.property⟩
    exact h1.trans ih

/-- For any inner multiplier $\theta$, the union $\bigvee_{n \ge 0} K_{e_n \theta}$ has trivial
orthogonal complement in `TauCeti.HardySpace`. -/
theorem orthogonal_iSup_innerModelSpace_eq_bot
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ) :
    (⨆ n : ℕ, innerModelSpace (AddCircle.fourierLp (T := 1) ∞ (n : ℤ) * θ))ᗮ = ⊥ := by
  rw [eq_bot_iff]; intro f hf; rw [Submodule.mem_bot]
  apply hardyBasis.repr.injective; ext k
  rw [map_zero, FunLike.coe_zero, Pi.zero_apply]
  have hmem_orth : f ∈ (innerModelSpace (AddCircle.fourierLp (T := 1) ∞ ((k + 1 : ℕ) : ℤ) * θ))ᗮ :=
    Submodule.orthogonal_le (le_iSup (fun n : ℕ ↦ innerModelSpace
      (AddCircle.fourierLp (T := 1) ∞ (n : ℤ) * θ)) (k + 1)) hf
  have hθk : IsInnerMultiplier (AddCircle.fourierLp (T := 1) ∞ ((k + 1 : ℕ) : ℤ) * θ) :=
    (isInnerMultiplier_fourierLp_natCast (k + 1)).mul hθ
  have hcomp : CompleteSpace
      (LinearMap.range (toeplitz (AddCircle.fourierLp (T :=
          1) ∞ ((k + 1 : ℕ) : ℤ) * θ)).toLinearMap) :=
    (isClosed_range_toeplitz_of_isInnerMultiplier hθk).completeSpace_coe
  rw [innerModelSpace_def, Submodule.orthogonal_orthogonal] at hmem_orth
  obtain ⟨g, hg⟩ := hmem_orth
  change toeplitz (AddCircle.fourierLp (T := 1) ∞ ((k + 1 : ℕ) : ℤ) * θ) g = f at hg
  rw [← hg, toeplitz_mul_analytic hθ.mem_hardyMultiplierAlgebra,
    hardyBasis_repr_toeplitz_apply, fourierCoeff_fourierLp_smul]
  exact HardySpace.fourierCoeff_eq_zero _ (by omega)

/-- For any inner multiplier $\theta$, the union $\bigvee_{n \ge 0} K_{e_n \theta}$ is dense in
`TauCeti.HardySpace`. -/
theorem dense_iSup_innerModelSpace
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ) :
    Dense ((⨆ n : ℕ, innerModelSpace (AddCircle.fourierLp (T := 1) ∞ (n : ℤ) * θ) :
      Submodule ℂ HardySpace) : Set HardySpace) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, eq_top_iff]
  intro x _
  set U : Submodule ℂ HardySpace := ⨆ n : ℕ, innerModelSpace (AddCircle.fourierLp (T :=
      1) ∞ (n : ℤ) * θ)
  have hC_comp : CompleteSpace U.topologicalClosure :=
    (Submodule.isClosed_topologicalClosure U).completeSpace_coe
  have hsplit := U.topologicalClosure.starProjection_add_starProjection_orthogonal x
  have horth : U.topologicalClosureᗮ.starProjection x = 0 := by
    rw [← Submodule.mem_bot ℂ, ← orthogonal_iSup_innerModelSpace_eq_bot hθ]
    exact Submodule.orthogonal_le (Submodule.le_topologicalClosure U)
      (U.topologicalClosureᗮ.starProjection_apply_mem x)
  rw [horth, add_zero] at hsplit
  exact hsplit ▸ U.topologicalClosure.starProjection_apply_mem x

/-- **Sarason's Generalized Interpolation Theorem.** Let $\theta$ be an inner multiplier and
$T : K_\theta \to K_\theta$ be a bounded linear operator commuting with the compressed backward
shift $S^\dagger|_{K_\theta}$. Then there exists an analytic multiplier
$a \in H^\infty(\mathbb{T})$ such that $\|a\|_\infty = \|T\|$ and
$T_a^\dagger x = T x$ for every $x \in K_\theta$. -/
theorem sarason_interpolation
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ)
    (T : innerModelSpace θ →L[ℂ] innerModelSpace θ)
    (hcomm : T ∘L innerBackwardShift θ hθ.mem_hardyMultiplierAlgebra =
      innerBackwardShift θ hθ.mem_hardyMultiplierAlgebra ∘L T) :
    ∃ a ∈ hardyMultiplierAlgebra, ‖a‖ = ‖T‖ ∧
      ∀ x : innerModelSpace θ,
        (ContinuousLinearMap.adjoint (toeplitz a)) (x : HardySpace) = (T x : HardySpace) := by
  let U : Submodule ℂ HardySpace := ⨆ n : ℕ, innerModelSpace (shiftMul θ n)
  have hU_eq : U = ⨆ n : ℕ, innerModelSpace (AddCircle.fourierLp (T := 1) ∞ (n : ℤ) * θ) := by
    simp only [U, shiftMul_eq]
  have hU_mem (x : U) : ∃ n : ℕ, x.val ∈ innerModelSpace (shiftMul θ n) :=
    (Submodule.mem_iSup_of_directed _ (innerModelSpace_shiftMul_mono θ).directed_le).mp x.property
  let val (x : U) : HardySpace :=
    ((buildLiftTower hθ T hcomm (Classical.choose (hU_mem x))).op
      ⟨x.val, Classical.choose_spec (hU_mem x)⟩ : HardySpace)
  have hval_eq (x : U) {n : ℕ} (hx : x.val ∈ innerModelSpace (shiftMul θ n)) :
      val x = ((buildLiftTower hθ T hcomm n).op ⟨x.val, hx⟩ : HardySpace) := by
    let n₀ := Classical.choose (hU_mem x)
    have h1 := buildLiftTower_mono hθ T hcomm (le_max_left n₀ n)
      ⟨x.val, Classical.choose_spec (hU_mem x)⟩
    have h2 := buildLiftTower_mono hθ T hcomm (le_max_right n₀ n) ⟨x.val, hx⟩
    exact h1.symm.trans h2
  let R₀ : U →ₗ[ℂ] HardySpace :=
    { toFun := val
      map_add' := fun x y ↦ by
        obtain ⟨n₁, hn₁⟩ := hU_mem x; obtain ⟨n₂, hn₂⟩ := hU_mem y
        let k := max n₁ n₂
        have hx : x.val ∈ innerModelSpace (shiftMul θ k) :=
          innerModelSpace_shiftMul_mono θ (le_max_left n₁ n₂) hn₁
        have hy : y.val ∈ innerModelSpace (shiftMul θ k) :=
          innerModelSpace_shiftMul_mono θ (le_max_right n₁ n₂) hn₂
        have hxy : (x + y).val ∈ innerModelSpace (shiftMul θ k) :=
          (innerModelSpace (shiftMul θ k)).add_mem hx hy
        rw [hval_eq (x + y) hxy, hval_eq x hx, hval_eq y hy]
        change ((buildLiftTower hθ T hcomm k).op (⟨x.val, hx⟩ + ⟨y.val, hy⟩) : HardySpace) = _
        rw [map_add, Submodule.coe_add]
      map_smul' := fun c x ↦ by
        obtain ⟨n, hn⟩ := hU_mem x
        have hcx : (c • x).val ∈ innerModelSpace (shiftMul θ n) :=
          (innerModelSpace (shiftMul θ n)).smul_mem c hn
        rw [hval_eq (c • x) hcx, hval_eq x hn]
        change ((buildLiftTower hθ T hcomm n).op (c • ⟨x.val, hn⟩) : HardySpace) = _
        rw [map_smul, Submodule.coe_smul, RingHom.id_apply] }
  have hU_dense : DenseRange U.subtype := by
    rw [denseRange_iff_closure_range]
    have hrange : Set.range U.subtype = (U : Set HardySpace) := by
      ext y; simp [Submodule.coe_subtype]
    rw [hrange]
    exact (hU_eq ▸ dense_iSup_innerModelSpace hθ).closure_eq
  have hR₀_bd (x : U) : ‖R₀ x‖ ≤ ‖T‖ * ‖U.subtype x‖ := by
    obtain ⟨n, hn⟩ := hU_mem x
    change ‖val x‖ ≤ ‖T‖ * ‖x.val‖
    rw [hval_eq x hn, Submodule.norm_coe]
    exact ((buildLiftTower hθ T hcomm n).op).le_of_opNorm_le
      (buildLiftTower hθ T hcomm n).norm_le ⟨x.val, hn⟩
  let R : HardySpace →L[ℂ] HardySpace := R₀.extendOfNorm U.subtype
  have hR_norm : ‖R‖ ≤ ‖T‖ := LinearMap.opNorm_extendOfNorm_le hU_dense (norm_nonneg T) hR₀_bd
  have hR_U (x : U) : R x.val = R₀ x := LinearMap.extendOfNorm_eq hU_dense ⟨‖T‖, hR₀_bd⟩ x
  have hR_ext (x : innerModelSpace θ) : R x.val = (T x : HardySpace) := by
    have hxU : x.val ∈ U := Submodule.mem_iSup_of_mem 0 x.property
    rw [hR_U ⟨x.val, hxU⟩]; exact hval_eq ⟨x.val, hxU⟩ (n := 0) x.property
  have hR_comm : R ∘L ContinuousLinearMap.adjoint hardyShift =
      ContinuousLinearMap.adjoint hardyShift ∘L R := ContinuousLinearMap.ext fun y ↦ by
    refine (hU_eq ▸ dense_iSup_innerModelSpace hθ).induction (fun u hu ↦ ?_)
      (isClosed_eq (R.continuous.comp (ContinuousLinearMap.adjoint hardyShift).continuous)
        ((ContinuousLinearMap.adjoint hardyShift).continuous.comp R.continuous)) y
    obtain ⟨n, hn⟩ := hU_mem ⟨u, hu⟩
    have hu_adj : ContinuousLinearMap.adjoint hardyShift u ∈ innerModelSpace (shiftMul θ n) :=
      adjoint_hardyShift_mem_innerModelSpace
        (isInnerMultiplier_shiftMul hθ n).mem_hardyMultiplierAlgebra hn
    have h1 : R (ContinuousLinearMap.adjoint hardyShift u) =
        ((buildLiftTower hθ T hcomm n).op ⟨ContinuousLinearMap.adjoint hardyShift u, hu_adj⟩ :
          HardySpace) := by
      rw [hR_U ⟨_, Submodule.mem_iSup_of_mem n hu_adj⟩]
      exact hval_eq ⟨_, Submodule.mem_iSup_of_mem n hu_adj⟩ hu_adj
    have h2 : R u = ((buildLiftTower hθ T hcomm n).op ⟨u, hn⟩ : HardySpace) := by
      rw [hR_U ⟨u, hu⟩]; exact hval_eq ⟨u, hu⟩ hn
    simp only [ContinuousLinearMap.comp_apply]
    rw [h1, h2]
    have hstep := DFunLike.congr_fun (buildLiftTower hθ T hcomm n).comm ⟨u, hn⟩
    simp only [ContinuousLinearMap.comp_apply] at hstep
    exact congrArg (fun v : innerModelSpace (shiftMul θ n) ↦ (v : HardySpace)) hstep
  have hR_adj_comm : Commute (ContinuousLinearMap.adjoint R)
      (toeplitz (AddCircle.fourierLp (T := 1) ∞ 1)) := by
    rw [← hardyShift_def]
    have hadj := congrArg ContinuousLinearMap.adjoint hR_comm
    simp only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint] at hadj
    exact hadj.symm
  obtain ⟨a, ha_eq, _⟩ :=
    (existsUnique_toeplitz_eq_iff_commute (ContinuousLinearMap.adjoint R)).mpr hR_adj_comm
  have ha_adj : ContinuousLinearMap.adjoint (toeplitz (a : LinfT)) = R := by
    rw [ha_eq, ContinuousLinearMap.adjoint_adjoint]
  refine ⟨a.val, a.property, ?_, fun x ↦ ?_⟩
  · refine le_antisymm ?_ ?_
    · rw [← norm_toeplitz a.val, ha_eq, LinearIsometryEquiv.norm_map]; exact hR_norm
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a.val) fun x ↦ ?_
      rw [← Submodule.norm_coe (T x), ← hR_ext x, ← ha_adj]
      calc ‖ContinuousLinearMap.adjoint (toeplitz a.val) (x : HardySpace)‖
          ≤ ‖ContinuousLinearMap.adjoint (toeplitz a.val)‖ * ‖(x : HardySpace)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ = ‖a.val‖ * ‖x‖ := by
            rw [LinearIsometryEquiv.norm_map, norm_toeplitz, Submodule.norm_coe]
  · rw [ha_adj, hR_ext x]

end SarasonInterpolation

/-! ### Section 4: Bounded holomorphic disk-to-multiplier correspondence -/

section DiskMultiplierCorrespondence

private lemma hasFPowerSeriesOnBall_cauchy_of_differentiableOn_ball
    {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1))
    (R : ℝ≥0) (hR0 : 0 < R) (hR1 : (R : ℝ) < 1) :
    HasFPowerSeriesOnBall φ (cauchyPowerSeries φ 0 (1 / 2 : ℝ≥0)) 0 R :=
  ((hφ.mono (closedBall_subset_ball (by norm_num))).hasFPowerSeriesOnBall
    (by norm_num)).exchange_radius
    ((hφ.mono (closedBall_subset_ball hR1)).hasFPowerSeriesOnBall hR0)

private lemma hasSum_cauchyPowerSeries_ball
    {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1))
    {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun k : ℕ ↦ (cauchyPowerSeries φ 0 (1 / 2 : ℝ≥0)).coeff k * w ^ k) (φ w) := by
  let R : ℝ≥0 := ⟨(‖w‖ + 1) / 2, by positivity⟩
  have hR0 : 0 < (R : ℝ) := by change 0 < (‖w‖ + 1) / 2; linarith [norm_nonneg w]
  simpa [FormalMultilinearSeries.apply_eq_pow_smul_coeff, mul_comm] using
    (hasFPowerSeriesOnBall_cauchy_of_differentiableOn_ball hφ R hR0
      (by change (‖w‖ + 1) / 2 < 1; linarith)).hasSum (by
        rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.coe_nnreal_eq]
        exact (ENNReal.ofReal_lt_ofReal_iff hR0).mpr (by change ‖w‖ < (‖w‖ + 1) / 2; linarith))

private lemma fourierCoeff_radial_cauchyPowerSeries
    {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1)) (n k : ℕ) :
    AddCircle.fourierCoeff (fun t : UnitAddCircle ↦ φ ((radialSeq n : ℂ) * toC t)) (k : ℤ) =
      (cauchyPowerSeries φ 0 (1 / 2 : ℝ≥0)).coeff k * (radialSeq n : ℂ) ^ k := by
  let p := cauchyPowerSeries φ 0 (1 / 2 : ℝ≥0)
  have hr0 : 0 < radialSeq n := radialSeq_pos n
  have hr1 : radialSeq n < 1 := radialSeq_lt_one n
  let R : ℝ≥0 := ⟨(radialSeq n + 1) / 2, by linarith⟩
  have hR := hasFPowerSeriesOnBall_cauchy_of_differentiableOn_ball hφ R
    (by change (0 : ℝ) < (radialSeq n + 1) / 2; linarith)
    (by change (radialSeq n + 1) / 2 < 1; linarith)
  have hR_lt : (⟨radialSeq n, hr0.le⟩ : ℝ≥0) < R := by
    change radialSeq n < (radialSeq n + 1) / 2; linarith
  have hsum : Summable (fun j : ℕ ↦ ‖p.coeff j‖ * (radialSeq n) ^ j) :=
    (p.summable_norm_mul_pow (lt_of_lt_of_le (ENNReal.coe_lt_coe.mpr hR_lt) hR.r_le))
      |>.of_nonneg_of_le (fun j ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr0.le j))
        fun j ↦ mul_le_mul_of_nonneg_right
          (((p j).le_opNorm (fun _ ↦ (1 : ℂ))).trans_eq (by simp)) (pow_nonneg hr0.le j)
  have hpt (t : UnitAddCircle) :
      AddCircle.fourier (T := 1) (-(k : ℤ)) t • φ ((radialSeq n : ℂ) * toC t) = ∑' j : ℕ,
        AddCircle.fourier (T := 1) (-(k : ℤ)) t •
          ((p.coeff j * (radialSeq n : ℂ) ^ j) * AddCircle.fourier (T := 1) (j : ℤ) t) := by
    rw [← (hasSum_cauchyPowerSeries_ball hφ
        (mem_ball_zero_iff.mp (mul_circle_mem_ball hr0 hr1 _))).tsum_eq,
      ← tsum_const_smul'' (f := fun j ↦ p.coeff j * ((radialSeq n : ℂ) * toC t) ^ j)]
    refine tsum_congr fun j ↦ ?_
    have hf : AddCircle.fourier (T := 1) (j : ℤ) t = toC t ^ j := by
      rw [AddCircle.fourier_apply, natCast_zsmul, AddCircle.toCircle_nsmul, Circle.coe_pow]
    rw [hf, mul_pow, mul_assoc]
  have hterm (j : ℕ) : ∫ t : UnitAddCircle, AddCircle.fourier (T := 1) (-(k : ℤ)) t •
      ((p.coeff j * (radialSeq n : ℂ) ^ j) * AddCircle.fourier (T := 1) (j : ℤ) t) ∂μT =
      (p.coeff j * (radialSeq n : ℂ) ^ j) *
        AddCircle.fourierCoeff (fun t : UnitAddCircle ↦ (AddCircle.fourier (T :=
            1) (j : ℤ) t : ℂ)) (k : ℤ) := by
    rw [AddCircle.fourierCoeff, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp only [smul_eq_mul]; ring)
  rw [AddCircle.fourierCoeff]; simp_rw [hpt]
  rw [integral_tsum (f := fun j t ↦ AddCircle.fourier (T := 1) (-(k : ℤ)) t •
      ((p.coeff j * (radialSeq n : ℂ) ^ j) * AddCircle.fourier (T := 1) (j : ℤ) t))
    (fun j ↦ ((AddCircle.fourier (-(k : ℤ))).continuous.smul
      (continuous_const.mul (AddCircle.fourier (j : ℤ)).continuous)).aestronglyMeasurable)]
  · rw [tsum_eq_single k fun j hj ↦ by
      rw [hterm j, congrFun (AddCircle.fourierCoeff_fourier (T := 1) (j : ℤ)) (k : ℤ),
        Pi.single_apply, ite_eq_right (by omega), mul_zero]]
    rw [hterm k, congrFun (AddCircle.fourierCoeff_fourier (T := 1) (k : ℤ)) (k : ℤ),
      Pi.single_eq_same, mul_one]
  · have hlt : (∑' j : ℕ, ∫⁻ t : UnitAddCircle, ‖AddCircle.fourier (T := 1) (-(k : ℤ)) t •
        ((p.coeff j * (radialSeq n : ℂ) ^ j) * AddCircle.fourier (T := 1) (j : ℤ) t)‖ₑ ∂μT) =
        ENNReal.ofReal (∑' j : ℕ, ‖p.coeff j‖ * radialSeq n ^ j) := by
      rw [ENNReal.ofReal_tsum_of_nonneg
        (fun j ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr0.le j)) hsum]
      refine tsum_congr fun j ↦ ?_
      simp_rw [← ofReal_norm, smul_eq_mul, norm_mul, norm_pow, AddCircle.fourier_apply,
        Circle.norm_coe, one_mul, mul_one, Complex.norm_of_nonneg hr0.le, lintegral_const,
        measure_univ, mul_one]
    rw [hlt]; exact ENNReal.ofReal_ne_top

/-- **Bounded holomorphic disk-to-multiplier correspondence.** Every holomorphic function
$\varphi$ on $B(0, 1)$ bounded in modulus by $M \ge 0$ is the disk function $F_{T_a e_0}$ of an
analytic multiplier $a \in H^\infty(\mathbb{T})$ with $\|a\|_\infty \le M$. -/
theorem exists_hardyMultiplier_of_differentiableOn_ball
    {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1))
    {M : ℝ} (hM : 0 ≤ M) (hbd : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖φ z‖ ≤ M) :
    ∃ a ∈ hardyMultiplierAlgebra, ‖a‖ ≤ M ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, (toeplitz a (hardyBasis 0)).diskFunction z = φ z := by
  let p := cauchyPowerSeries φ 0 (1 / 2 : ℝ≥0)
  let Fr (n : ℕ) (t : UnitAddCircle) : ℂ := φ ((radialSeq n : ℂ) * toC t)
  have hfc_n := fourierCoeff_radial_cauchyPowerSeries hφ
  have hp_hasSum {w : ℂ} (hw : ‖w‖ < 1) := hasSum_cauchyPowerSeries_ball hφ hw
  let gn (n : ℕ) : C(UnitAddCircle, ℂ) :=
    ⟨Fr n, hφ.continuousOn.comp_continuous (continuous_const.mul cont_toC) fun _ ↦
      mul_circle_mem_ball (radialSeq_pos n) (radialSeq_lt_one n) _⟩
  have hgn_sq (n : ℕ) : ‖ContinuousMap.toLp 2 μT ℂ (gn n)‖ ^ 2 ≤ M ^ 2 := by
    let g := ContinuousMap.toLp 2 μT ℂ (gn n)
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    calc ∫ t : UnitAddCircle, ‖g t‖ ^ 2 ∂μT
        ≤ ∫ _ : UnitAddCircle, M ^ 2 ∂μT := by
          refine integral_mono_ae (Lp.memLp g).norm.integrable_sq (integrable_const _) ?_
          filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μT (gn n)] with t ht
          rw [ht]
          exact pow_le_pow_left₀ (norm_nonneg _)
            (hbd _ (mul_circle_mem_ball (radialSeq_pos n) (radialSeq_lt_one n) _)) 2
      _ = M ^ 2 := by simp [μT]
  have hsum_n (N n : ℕ) :
      ∑ k ∈ Finset.range N, ‖p.coeff k‖ ^ 2 * (radialSeq n) ^ (2 * k) ≤ M ^ 2 := by
    let fseq := (AddCircle.fourierBasis (T := 1)).repr (ContinuousMap.toLp 2 μT ℂ (gn n))
    have hhas := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) fseq
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hhas
    have hfin : ∑ m ∈ (Finset.range N).image Int.ofNat, ‖fseq m‖ ^ 2 ≤ ‖fseq‖ ^ 2 :=
      sum_le_hasSum _ (fun _ _ ↦ sq_nonneg _) hhas
    rw [LinearIsometryEquiv.norm_map, Finset.sum_image (fun _ _ _ _ h ↦ Int.ofNat.inj h)] at hfin
    refine le_trans ?_ (hfin.trans (hgn_sq n))
    refine Finset.sum_le_sum fun k _ ↦ le_of_eq ?_
    have hk : fseq (k : ℤ) = p.coeff k * (radialSeq n : ℂ) ^ k := by
      dsimp only [fseq]
      rw [AddCircle.fourierBasis_repr,
        AddCircle.fourierCoeff_congr_ae (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μT (gn n))]
      exact hfc_n n k
    rw [Int.ofNat_eq_natCast, hk, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (radialSeq_pos n), mul_pow, ← pow_mul, mul_comm k 2]
  have hsum_N (N : ℕ) : ∑ k ∈ Finset.range N, ‖p.coeff k‖ ^ 2 ≤ M ^ 2 := by
    have hlim : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range N,
        ‖p.coeff k‖ ^ 2 * (radialSeq n) ^ (2 * k)) atTop
        (𝓝 (∑ k ∈ Finset.range N, ‖p.coeff k‖ ^ 2)) := by
      induction N with
      | zero => simp
      | succ N ih =>
        simp_rw [Finset.sum_range_succ]
        simpa using ih.add (tendsto_const_nhds.mul (tendsto_radialSeq.pow (2 * N)))
    exact le_of_tendsto hlim (Eventually.of_forall (hsum_n N))
  have hp_summable : Summable fun k : ℕ ↦ ‖p.coeff k‖ ^ 2 :=
    summable_of_sum_range_le (fun _ ↦ sq_nonneg _) hsum_N
  have hp_mem : Memℓp (fun k : ℕ ↦ p.coeff k) 2 :=
    memℓp_gen (by simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hp_summable)
  let f : HardySpace := hardyBasis.repr.symm ⟨fun k ↦ p.coeff k, hp_mem⟩
  have hf_disk {w : ℂ} (hw : ‖w‖ < 1) : f.diskFunction w = φ w := by
    rw [HardySpace.diskFunction_def, ← (hp_hasSum hw).tsum_eq]
    refine tsum_congr fun k ↦ ?_
    rw [← hardyBasis_repr, show hardyBasis.repr f k = p.coeff k by simp [f]]
  have hf_tend : Tendsto (fun n : ℕ ↦ eLpNorm (fun t : UnitAddCircle ↦
      Fr n t - (f : L2T) t) 2 μT) atTop (𝓝 0) := by
    have h1 := f.tendsto_eLpNorm_diskFunction_sub.comp tendsto_radialSeq_nhdsLT
    refine h1.congr fun n ↦ eLpNorm_congr_ae (Eventually.of_forall fun t ↦ ?_)
    simp only [Fr, hf_disk (mem_ball_zero_iff.mp
      (mul_circle_mem_ball (radialSeq_pos n) (radialSeq_lt_one n) (AddCircle.toCircle t)))]
  obtain ⟨ns, _, hae_lim⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero hf_tend).exists_seq_tendsto_ae
  have hae_le : ∀ᵐ t ∂μT, ‖(f : L2T) t‖ ≤ M := by
    filter_upwards [hae_lim] with t ht
    exact le_of_tendsto ht.norm (Eventually.of_forall fun k ↦
      hbd _ (mul_circle_mem_ball (radialSeq_pos (ns k)) (radialSeq_lt_one (ns k)) _))
  have hmem_top : MemLp (f : L2T) ∞ μT :=
    memLp_top_of_bound (Lp.aestronglyMeasurable _) M hae_le
  let a : LinfT := hmem_top.toLp (f : L2T)
  have ha_alg : a ∈ hardyMultiplierAlgebra := by
    rw [mem_hardyMultiplierAlgebra_iff]; intro m hm
    rw [AddCircle.fourierCoeff_congr_ae hmem_top.coeFn_toLp]; exact
        HardySpace.fourierCoeff_eq_zero f hm
  have ha_norm : ‖a‖ ≤ M := by
    have ha_enorm : ‖a‖ₑ ≤ ENNReal.ofReal M := by
      rw [Lp.eNorm_def, eLpNorm_congr_ae hmem_top.coeFn_toLp]
      exact (eLpNorm_le_of_ae_bound (p := ∞) (Lp.aestronglyMeasurable _) hae_le).trans_eq
        (by simp)
    calc ‖a‖ = ENNReal.toReal ‖a‖ₑ := rfl
      _ ≤ ENNReal.toReal (ENNReal.ofReal M) := ENNReal.toReal_mono ENNReal.ofReal_ne_top ha_enorm
      _ = M := ENNReal.toReal_ofReal hM
  have ha_toeplitz : toeplitz a (hardyBasis 0) = f := Subtype.ext <| Lp.ext <| by
    filter_upwards [coe_toeplitz_hardyBasis_zero_ae ha_alg, hmem_top.coeFn_toLp] with t h1 h2
    exact h1.trans h2
  refine ⟨a, ha_alg, ha_norm, fun z hz ↦ ?_⟩
  rw [ha_toeplitz, hf_disk (mem_ball_zero_iff.mp hz)]

/-- **Sarason's Interpolation Theorem (disk-function form).** Every contraction
$T : K_\theta \to K_\theta$ commuting with $S^\dagger|_{K_\theta}$ is realized by a bounded
holomorphic self-map $\varphi : \mathbb{D} \to \overline{\mathbb{D}}$ whose boundary multiplier
$a \in H^\infty(\mathbb{T})$ satisfies $\|a\|_\infty \le 1$, $F_{T_a e_0} = \varphi$ on
$B(0, 1)$, and $T_a^\dagger x = T x$ on $K_\theta$. -/
theorem sarason_disk_interpolation
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ)
    (T : innerModelSpace θ →L[ℂ] innerModelSpace θ) (hTnorm : ‖T‖ ≤ 1)
    (hcomm : T ∘L innerBackwardShift θ hθ.mem_hardyMultiplierAlgebra =
      innerBackwardShift θ hθ.mem_hardyMultiplierAlgebra ∘L T) :
    ∃ (φ : ℂ → ℂ) (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))),
      a ∈ hardyMultiplierAlgebra ∧
      DifferentiableOn ℂ φ (Metric.ball 0 1) ∧
      Set.MapsTo φ (Metric.ball 0 1) (Metric.closedBall 0 1) ∧
      ‖a‖ ≤ 1 ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, (toeplitz a (hardyBasis 0)).diskFunction z = φ z) ∧
      (∀ x : innerModelSpace θ,
        (ContinuousLinearMap.adjoint (toeplitz a)) (x : HardySpace) = (T x : HardySpace)) := by
  obtain ⟨a, ha_alg, ha_norm, ha_ext⟩ := sarason_interpolation hθ T hcomm
  let φ : ℂ → ℂ := (toeplitz a (hardyBasis 0)).diskFunction
  refine ⟨φ, a, ha_alg, (toeplitz a (hardyBasis 0)).differentiableOn_diskFunction, fun z hz ↦ ?_,
    ha_norm.trans_le hTnorm, fun _ _ ↦ rfl, ha_ext⟩
  rw [mem_closedBall_zero_iff]
  exact (norm_diskFunction_toeplitz_hardyBasis_zero_le ha_alg hz).trans (ha_norm.trans_le hTnorm)

end DiskMultiplierCorrespondence

/-! ### Section 5: Concrete nontrivial witnesses -/

section Witnesses

private lemma hardyBasis_lt_mem_innerModelSpace_fourierLp (n k : ℕ) (hk : k < n) :
    hardyBasis k ∈ innerModelSpace (AddCircle.fourierLp (T := 1) ∞ (n : ℤ)) := by
  rw [innerModelSpace_def, Submodule.mem_orthogonal]
  rintro _ ⟨h, rfl⟩
  change ⟪toeplitz (AddCircle.fourierLp (T := 1) ∞ (n : ℤ)) h, hardyBasis k⟫_ℂ = 0
  rw [inner_eq_zero_symm, ← HilbertBasis.repr_apply_apply, hardyBasis_repr_toeplitz_apply,
    fourierCoeff_fourierLp_smul]
  exact HardySpace.fourierCoeff_eq_zero h (by omega)

/-- Positive nontrivial witness: on the two-dimensional model space $K_{e_2}$ (containing the
orthonormal vectors $e_0, e_1$), the contraction $T = \frac{1}{2}(I + S^\dagger|_{K_{e_2}})$
commutes with $S^\dagger|_{K_{e_2}}$ and lifts via `TauCeti.sarason_disk_interpolation` to an
analytic multiplier $a \in H^\infty(\mathbb{T})$ and a bounded holomorphic self-map
$\varphi : B(0, 1) \to \overline{B(0, 1)}$. -/
theorem sarason_interpolation_twoDim_witness :
    let θ := AddCircle.fourierLp (T := 1) ∞ 2
    let hθ := isInnerMultiplier_fourierLp_natCast 2
    ∃ (e₀ e₁ : innerModelSpace θ) (T : innerModelSpace θ →L[ℂ] innerModelSpace θ)
      (φ : ℂ → ℂ) (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))),
      ⟪e₀, e₁⟫_ℂ = 0 ∧ ‖e₀‖ = 1 ∧ ‖e₁‖ = 1 ∧ ‖T‖ ≤ 1 ∧
      T ∘L innerBackwardShift θ hθ.mem_hardyMultiplierAlgebra =
        innerBackwardShift θ hθ.mem_hardyMultiplierAlgebra ∘L T ∧
      a ∈ hardyMultiplierAlgebra ∧
      DifferentiableOn ℂ φ (Metric.ball 0 1) ∧
      Set.MapsTo φ (Metric.ball 0 1) (Metric.closedBall 0 1) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, (toeplitz a (hardyBasis 0)).diskFunction z = φ z) ∧
      (∀ x : innerModelSpace θ,
        (ContinuousLinearMap.adjoint (toeplitz a)) (x : HardySpace) = (T x : HardySpace)) := by
  intro θ hθ
  let Sθ := innerBackwardShift θ hθ.mem_hardyMultiplierAlgebra
  let e₀ : innerModelSpace θ :=
    ⟨hardyBasis 0, hardyBasis_lt_mem_innerModelSpace_fourierLp 2 0 (by omega)⟩
  let e₁ : innerModelSpace θ :=
    ⟨hardyBasis 1, hardyBasis_lt_mem_innerModelSpace_fourierLp 2 1 (by omega)⟩
  let T : innerModelSpace θ →L[ℂ] innerModelSpace θ := (1 / 2 : ℂ) • 1 + (1 / 2 : ℂ) • Sθ
  have hSθ_norm : ‖Sθ‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul, ← Submodule.norm_coe (Sθ x), coe_innerBackwardShift, ← Submodule.norm_coe x]
    calc ‖ContinuousLinearMap.adjoint hardyShift (x : HardySpace)‖
        ≤ ‖ContinuousLinearMap.adjoint hardyShift‖ * ‖(x : HardySpace)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖(x : HardySpace)‖ := by rw [norm_adjoint_hardyShift_eq_one, one_mul]
  have hT_norm : ‖T‖ ≤ 1 := by
    have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    calc ‖T‖ ≤ ‖(1 / 2 : ℂ) • (1 : innerModelSpace θ →L[ℂ] innerModelSpace θ)‖ +
          ‖(1 / 2 : ℂ) • Sθ‖ := norm_add_le _ _
      _ = ‖(1 / 2 : ℂ)‖ * ‖(1 : innerModelSpace θ →L[ℂ] innerModelSpace θ)‖ +
          ‖(1 / 2 : ℂ)‖ * ‖Sθ‖ := by rw [norm_smul, norm_smul]
      _ ≤ (1 / 2) * 1 + (1 / 2) * 1 := by
          rw [hhalf]; gcongr; exact ContinuousLinearMap.norm_id_le
      _ = 1 := by norm_num
  have hT_comm : T ∘L Sθ = Sθ ∘L T := ContinuousLinearMap.ext fun x ↦ by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    simp only [T, add_apply, smul_apply, one_apply_eq_self, map_add, map_smul]
  obtain ⟨φ, a, ha_alg, hφ_diff, hφ_maps, _, ha_disk, ha_ext⟩ :=
    sarason_disk_interpolation hθ T hT_norm hT_comm
  refine ⟨e₀, e₁, T, φ, a, ?_, ?_, ?_, hT_norm, hT_comm, ha_alg, hφ_diff, hφ_maps, ha_disk, ha_ext⟩
  · change ⟪hardyBasis 0, hardyBasis 1⟫_ℂ = 0
    exact (orthonormal_iff_ite.mp hardyBasis.orthonormal 0 1).trans (ite_eq_right (by omega))
  · change ‖hardyBasis 0‖ = 1; exact hardyBasis.orthonormal.1 0
  · change ‖hardyBasis 1‖ = 1; exact hardyBasis.orthonormal.1 1

/-- Negative sharpness witness for the commutation hypothesis in `TauCeti.sarason_interpolation`:
on $K_{e_2}$, the rank-one orthogonal projection $P_0(x) = \langle e_0, x \rangle e_0$ has norm
$1$, fails to commute with $S^\dagger|_{K_{e_2}}$, and cannot agree with $T_a^\dagger|_{K_{e_2}}$
for any essentially bounded symbol $a \in L^\infty(\mathbb{T})$. -/
theorem not_exists_toeplitz_eq_proj_witness :
    let θ := AddCircle.fourierLp (T := 1) ∞ 2
    let hθ := isInnerMultiplier_fourierLp_natCast 2
    ∃ P₀ : innerModelSpace θ →L[ℂ] innerModelSpace θ,
      ‖P₀‖ ≤ 1 ∧ P₀ ≠ 0 ∧
      P₀ ∘L innerBackwardShift θ hθ.mem_hardyMultiplierAlgebra ≠
        innerBackwardShift θ hθ.mem_hardyMultiplierAlgebra ∘L P₀ ∧
      ¬ ∃ a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)),
          ∀ x : innerModelSpace θ,
            (ContinuousLinearMap.adjoint (toeplitz a)) (x : HardySpace) = (P₀ x : HardySpace) := by
  intro θ hθ
  let e₀ : innerModelSpace θ :=
    ⟨hardyBasis 0, hardyBasis_lt_mem_innerModelSpace_fourierLp 2 0 (by omega)⟩
  let e₁ : innerModelSpace θ :=
    ⟨hardyBasis 1, hardyBasis_lt_mem_innerModelSpace_fourierLp 2 1 (by omega)⟩
  let P₀ : innerModelSpace θ →L[ℂ] innerModelSpace θ := (innerSL ℂ e₀).smulRight e₀
  have he₀_norm : ‖e₀‖ = 1 := by
    change ‖hardyBasis 0‖ = 1; exact hardyBasis.orthonormal.1 0
  have he₁_norm : ‖e₁‖ = 1 := by
    change ‖hardyBasis 1‖ = 1; exact hardyBasis.orthonormal.1 1
  have he₀₁ : ⟪e₀, e₁⟫_ℂ = 0 := by
    change ⟪hardyBasis 0, hardyBasis 1⟫_ℂ = 0
    exact (orthonormal_iff_ite.mp hardyBasis.orthonormal 0 1).trans (ite_eq_right (by omega))
  have hP₀_norm : ‖P₀‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, norm_smul, he₀_norm,
      mul_one]
    exact (norm_inner_le_norm e₀ x).trans (by rw [he₀_norm, one_mul])
  have hP₀_e₀ : P₀ e₀ = e₀ := by simp [P₀, inner_self_eq_norm_sq_to_K, he₀_norm]
  have hP₀_e₁ : P₀ e₁ = 0 := by simp [P₀, he₀₁]
  have hP₀_ne : P₀ ≠ 0 := fun h0 ↦ by
    have heq := congrArg (fun f : innerModelSpace θ →L[ℂ] innerModelSpace θ ↦ ‖f e₀‖) h0
    simp only [hP₀_e₀, zero_apply, norm_zero, he₀_norm] at heq
    exact one_ne_zero heq
  have hS_e₁ : innerBackwardShift θ hθ.mem_hardyMultiplierAlgebra e₁ = e₀ := Subtype.ext <| by
    rw [coe_innerBackwardShift]
    apply hardyBasis.repr.injective; ext k
    rw [HilbertBasis.repr_apply_apply, ContinuousLinearMap.adjoint_inner_right,
      hardyShift_hardyBasis]
    change ⟪hardyBasis (k + 1), hardyBasis 1⟫_ℂ = hardyBasis.repr (hardyBasis 0) k
    rw [HilbertBasis.repr_self, lp.single_apply]
    exact (orthonormal_iff_ite.mp hardyBasis.orthonormal (k + 1) 1).trans (by
      by_cases hk : k = 0 <;> simp [hk])
  have hnot_comm : P₀ ∘L innerBackwardShift θ hθ.mem_hardyMultiplierAlgebra ≠
      innerBackwardShift θ hθ.mem_hardyMultiplierAlgebra ∘L P₀ := fun hcomm ↦ by
    have heq := DFunLike.congr_fun hcomm e₁
    simp only [ContinuousLinearMap.comp_apply, hS_e₁, hP₀_e₀, hP₀_e₁, map_zero] at heq
    have hnorm : ‖e₀‖ = 0 := by rw [heq, norm_zero]
    linarith [he₀_norm]
  refine ⟨P₀, hP₀_norm, hP₀_ne, hnot_comm, fun ⟨a, ha⟩ ↦ ?_⟩
  have h00 : ⟪(e₀ : HardySpace), (ContinuousLinearMap.adjoint (toeplitz a)) (e₀ : HardySpace)⟫_ℂ =
      starRingEnd ℂ (AddCircle.fourierCoeff a 0) := by
    rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm]
    change starRingEnd ℂ ⟪hardyBasis 0, toeplitz a (hardyBasis 0)⟫_ℂ = _
    rw [inner_hardyBasis_toeplitz_hardyBasis, Nat.cast_zero, sub_zero]
  have h11 : ⟪(e₁ : HardySpace), (ContinuousLinearMap.adjoint (toeplitz a)) (e₁ : HardySpace)⟫_ℂ =
      starRingEnd ℂ (AddCircle.fourierCoeff a 0) := by
    rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm]
    change starRingEnd ℂ ⟪hardyBasis 1, toeplitz a (hardyBasis 1)⟫_ℂ = _
    rw [inner_hardyBasis_toeplitz_hardyBasis, Nat.cast_one, sub_self]
  rw [ha e₀, hP₀_e₀] at h00
  rw [ha e₁, hP₀_e₁] at h11
  have h00' : ⟪(e₀ : HardySpace), (e₀ : HardySpace)⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, Submodule.norm_coe, he₀_norm]; norm_num
  have h11' : ⟪(e₁ : HardySpace), (0 : HardySpace)⟫_ℂ = 0 := inner_zero_right _
  rw [h00'] at h00
  rw [Submodule.coe_zero, h11'] at h11
  exact one_ne_zero (h00.trans h11.symm)

/-- Negative sharpness witness for the uniform boundedness hypothesis in
`TauCeti.exists_hardyMultiplier_of_differentiableOn_ball`: the function
$z \mapsto (1 - z)^{-1}$ is holomorphic on $B(0, 1)$ yet comes from no
$a \in H^\infty(\mathbb{T})$. -/
theorem not_exists_hardyMultiplier_inv_one_sub_witness :
    DifferentiableOn ℂ (fun z : ℂ ↦ (1 - z)⁻¹) (Metric.ball 0 1) ∧
      ¬ ∃ a ∈ hardyMultiplierAlgebra,
          ∀ z ∈ Metric.ball (0 : ℂ) 1, (toeplitz a (hardyBasis 0)).diskFunction z = (1 - z)⁻¹ := by
  refine ⟨(((differentiableOn_const (1 : ℂ)).sub differentiableOn_id).inv fun z hz h0 ↦ by
    rw [Pi.sub_apply, id_eq, sub_eq_zero] at h0
    rw [← h0, mem_ball_zero_iff, norm_one] at hz
    exact lt_irrefl 1 hz), ?_⟩
  rintro ⟨a, ha_alg, ha_eq⟩
  let r : ℝ := 1 - (‖a‖ + 2)⁻¹
  have hr_pos : 0 < r := by
    have h1 : (‖a‖ + 2)⁻¹ ≤ (2 : ℝ)⁻¹ :=
      inv_anti₀ (by norm_num) (by linarith [norm_nonneg a])
    dsimp only [r]; linarith
  have hr_lt : r < 1 := sub_lt_self 1 (inv_pos.mpr (by linarith [norm_nonneg a]))
  have hr_mem : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]; exact hr_lt
  have hbd := norm_diskFunction_toeplitz_hardyBasis_zero_le ha_alg hr_mem
  rw [ha_eq (r : ℂ) hr_mem, norm_inv, show (1 - (r : ℂ)) = (((‖a‖ + 2)⁻¹ : ℝ) : ℂ) by
    dsimp only [r]; push_cast; ring, Complex.norm_real, Real.norm_of_nonneg
    (inv_nonneg.mpr (by linarith [norm_nonneg a])), inv_inv] at hbd
  linarith

end Witnesses

end TauCeti
