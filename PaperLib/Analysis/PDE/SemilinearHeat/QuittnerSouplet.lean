/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Quittner--Souplet Integral Bernstein Inequality

This module proves the Quittner--Souplet / Bidaut-Véron--Raoux second-order integral identity
and inequality for positive $C^2$ functions on open domains in finite-dimensional real inner
product spaces against compactly supported nonnegative $C^2$ cutoffs.

## Main declarations

* `InnerProductSpace.quittnerSouplet_integral_le`: the integral Bernstein inequality for
  `0 < v ∈ C²(Ω)` and `0 ≤ φ ∈ C_c²(Ω)`, holding for all real parameters `a, k : ℝ`.
* `InnerProductSpace.quittnerSouplet_setIntegral_le`: set-integral form over `Ω`.

## References

* Wenguo Liang, Zhengce Zhang, *A priori estimates and Liouville-type theorems for the
  semilinear parabolic equations involving the nonlinear gradient source*, arXiv:2408.02893
  (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped ContDiff Laplacian Gradient InnerProductSpace Topology

namespace InnerProductSpace

section Helpers

private lemma grad_apply_eq_fderiv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {x v : E} :
    ⟪∇ f x, v⟫_ℝ = fderiv ℝ f x v := by
  simp [gradient]

private lemma apply_grad_eq_fderiv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {x v : E} :
    ⟪v, ∇ f x⟫_ℝ = fderiv ℝ f x v := by
  rw [real_inner_comm, grad_apply_eq_fderiv]

private lemma hasCompactSupport_grad_of {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {g : E → ℝ} (hg : HasCompactSupport g) : HasCompactSupport (∇ g) := by
  refine hg.mono' fun x hx ↦ ?_
  by_contra hnot
  exact hx (by simp [gradient, fderiv_of_notMem_tsupport ℝ hnot])

private lemma hasCompactSupport_inner_grad_right {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → E} {g : E → ℝ} (hg : HasCompactSupport g) :
    HasCompactSupport (fun x ↦ ⟪f x, ∇ g x⟫_ℝ) := by
  refine hg.mono' fun x hx ↦ ?_
  by_contra hnot
  have h0 : fderiv ℝ g x = 0 := fderiv_of_notMem_tsupport ℝ hnot
  exact hx (by simp [gradient, h0])

private lemma norm_sq_grad_eq_sum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (f : E → ℝ) (x : E) :
    ‖∇ f x‖ ^ 2 = ∑ i, (fderiv ℝ f x (b i)) ^ 2 := by
  rw [← b.sum_sq_norm_inner_right (∇ f x)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [apply_grad_eq_fderiv, Real.norm_eq_abs, sq_abs]

private lemma inner_grad_eq_sum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (f g : E → ℝ) (x : E) :
    ⟪∇ f x, ∇ g x⟫_ℝ = ∑ i, fderiv ℝ f x (b i) * fderiv ℝ g x (b i) := by
  rw [← b.sum_inner_mul_inner (∇ f x) (∇ g x)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [grad_apply_eq_fderiv, apply_grad_eq_fderiv]

private lemma norm_sq_fderiv_grad_eq_sum {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) {v : E → ℝ} {x : E} (hv : ContDiffAt ℝ 2 v x) :
    ∑ i, ‖fderiv ℝ (∇ v) x (b i)‖ ^ 2 =
      ∑ i, ∑ j, (fderiv ℝ (fun y ↦ fderiv ℝ v y (b j)) x (b i)) ^ 2 := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← b.sum_sq_norm_inner_right (fderiv ℝ (∇ v) x (b i))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hgrad : DifferentiableAt ℝ (∇ v) x := by
    have hfd : ContDiffAt ℝ 1 (fderiv ℝ v) x := hv.fderiv_right (by norm_num)
    exact ((toDual ℝ E).symm.contDiff.contDiffAt.comp x hfd).differentiableAt one_ne_zero
  have hinner : fderiv ℝ (fun y ↦ ⟪b j, ∇ v y⟫_ℝ) x (b i) =
      ⟪b j, fderiv ℝ (∇ v) x (b i)⟫_ℝ := by
    have hd : HasFDerivAt (fun y ↦ ⟪b j, ∇ v y⟫_ℝ)
        ((innerSL ℝ (b j)).comp (fderiv ℝ (∇ v) x)) x :=
      (innerSL ℝ (b j)).hasFDerivAt.comp x hgrad.hasFDerivAt
    simpa using congrArg (· (b i)) hd.fderiv
  have hfun : (fun y ↦ ⟪b j, ∇ v y⟫_ℝ) = (fun y ↦ fderiv ℝ v y (b j)) := by
    ext y; exact apply_grad_eq_fderiv
  rw [← hinner, hfun, Real.norm_eq_abs, sq_abs]

private lemma inner_grad_laplacian_grad_eq_inner_grad_laplacian
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {v : E → ℝ} {x : E} (hv : ContDiff ℝ 3 v) :
    ⟪∇ v x, Δ (∇ v) x⟫_ℝ = ⟪∇ v x, ∇ (Δ v) x⟫_ℝ := by
  let b := stdOrthonormalBasis ℝ E
  have hgrad3 : ContDiff ℝ 2 (∇ v) :=
    (toDual ℝ E).symm.contDiff.comp (hv.fderiv_right (m := 2) (by norm_num))
  have hv2 : ContDiff ℝ 2 v := hv.of_le (by norm_num)
  have hsymm1 : ∀ y i j,
      fderiv ℝ (fun z ↦ fderiv ℝ v z (b i)) y (b j) =
        fderiv ℝ (fun z ↦ fderiv ℝ v z (b j)) y (b i) := by
    intro y i j
    have hv' : DifferentiableAt ℝ (fderiv ℝ v) y :=
      (hv2.fderiv_right (by norm_num)).differentiable one_ne_zero y
    rw [fderiv_clm_apply hv' (differentiableAt_const (b i)),
      fderiv_clm_apply hv' (differentiableAt_const (b j))]
    simp only [fderiv_fun_const, ContinuousLinearMap.comp_zero, zero_add,
      ContinuousLinearMap.flip_apply]
    exact ((hv2.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq (b i) (b j)).symm
  have hcoord : ∀ i, ⟪Δ (∇ v) x, b i⟫_ℝ = fderiv ℝ (Δ v) x (b i) := by
    intro i
    have hΔg : Δ (∇ v) x =
        ∑ j, fderiv ℝ (fun y ↦ fderiv ℝ (∇ v) y (b j)) x (b j) :=
      TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b
        ((hgrad3.fderiv_right (by norm_num)).differentiable one_ne_zero x)
    rw [hΔg, sum_inner]
    have hΔsum : Δ v =
        fun y ↦ ∑ j, fderiv ℝ (fun z ↦ fderiv ℝ v z (b j)) y (b j) := by
      ext y
      exact TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b
        ((hv2.fderiv_right (by norm_num)).differentiable one_ne_zero y)
    have hterm : ∀ j, ContDiff ℝ 1 (fun z ↦ fderiv ℝ (fun y ↦ fderiv ℝ v y (b j)) z (b j)) := by
      intro j
      have hv1 : ContDiff ℝ 2 (fun z ↦ fderiv ℝ v z (b j)) :=
        (hv.fderiv_right (by norm_num)).clm_apply contDiff_const
      exact (hv1.fderiv_right (by norm_num)).clm_apply contDiff_const
    rw [hΔsum, fderiv_fun_sum fun j _ ↦ (hterm j).differentiable one_ne_zero x, sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hf_inner : ∀ y,
        ⟪b i, fderiv ℝ (∇ v) y (b j)⟫_ℝ = fderiv ℝ (fun z ↦ fderiv ℝ v z (b i)) y (b j) := by
      intro y
      have hdy : DifferentiableAt ℝ (∇ v) y := hgrad3.differentiable (by norm_num) y
      have h' : HasFDerivAt (fun z ↦ ⟪b i, ∇ v z⟫_ℝ)
          ((innerSL ℝ (b i)).comp (fderiv ℝ (∇ v) y)) y :=
        (innerSL ℝ (b i)).hasFDerivAt.comp y hdy.hasFDerivAt
      have hfun : (fun z ↦ ⟪b i, ∇ v z⟫_ℝ) = fun z ↦ fderiv ℝ v z (b i) := by
        ext z; exact apply_grad_eq_fderiv
      have hval := congrArg (· (b j)) h'.fderiv
      rw [hfun] at hval
      simpa using hval.symm
    have hder : HasFDerivAt (fun y ↦ ⟪b i, fderiv ℝ (∇ v) y (b j)⟫_ℝ)
        ((innerSL ℝ (b i)).comp (fderiv ℝ (fun y ↦ fderiv ℝ (∇ v) y (b j)) x)) x :=
      (innerSL ℝ (b i)).hasFDerivAt.comp x
        (((hgrad3.fderiv_right (by norm_num)).clm_apply contDiff_const).differentiable
          one_ne_zero x).hasFDerivAt
    have hlhs : ⟪fderiv ℝ (fun y ↦ fderiv ℝ (∇ v) y (b j)) x (b j), b i⟫_ℝ =
        fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ v z (b i)) y (b j)) x (b j) := by
      have h1 := congrArg (· (b j)) hder.fderiv
      have hfun2 : (fun y ↦ ⟪b i, fderiv ℝ (∇ v) y (b j)⟫_ℝ) =
          fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ v z (b i)) y (b j) :=
        funext hf_inner
      rw [hfun2] at h1
      rw [real_inner_comm]
      simpa using h1.symm
    rw [hlhs]
    have hfun3 : (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ v z (b i)) y (b j)) =
        fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ v z (b j)) y (b i) :=
      funext fun y ↦ hsymm1 y i j
    rw [hfun3]
    set g : E → ℝ := fun z ↦ fderiv ℝ v z (b j)
    have hg2 : ContDiff ℝ 2 g := (hv.fderiv_right (by norm_num)).clm_apply contDiff_const
    have hg' : DifferentiableAt ℝ (fderiv ℝ g) x :=
      (hg2.fderiv_right (by norm_num)).differentiable one_ne_zero x
    rw [fderiv_clm_apply hg' (differentiableAt_const (b i)),
      fderiv_clm_apply hg' (differentiableAt_const (b j))]
    simp only [fderiv_fun_const, ContinuousLinearMap.comp_zero, zero_add,
      ContinuousLinearMap.flip_apply]
    exact ((hg2.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq (b i) (b j)).symm
  rw [← b.sum_inner_mul_inner (∇ v x) (Δ (∇ v) x),
    ← b.sum_inner_mul_inner (∇ v x) (∇ (Δ v) x)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_comm (Δ (∇ v) x) (b i), hcoord i, apply_grad_eq_fderiv]

private lemma sum_sq_fderiv_div_le_sum_sum_sq
    {ι : Type*} [Fintype ι] [Nonempty ι] (H : ι → ι → ℝ) :
    (∑ i, H i i) ^ 2 / (Fintype.card ι : ℝ) ≤ ∑ i, ∑ j, (H i j) ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
    (fun _ ↦ (1 : ℝ)) (fun i ↦ H i i)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hcs
  have hle : ∑ i, (H i i) ^ 2 ≤ ∑ i, ∑ j, (H i j) ^ 2 :=
    Finset.sum_le_sum fun i _ ↦
      Finset.single_le_sum (fun j _ ↦ sq_nonneg (H i j)) (Finset.mem_univ i)
  have hc : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rw [div_le_iff₀ hc, mul_comm]
  exact hcs.trans (mul_le_mul_of_nonneg_left hle hc.le)

private lemma contDiffAt_rpow_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E → ℝ} {x : E} {n : WithTop ℕ∞} (hv : ContDiffAt ℝ n v x) (hvx : 0 < v x) (r : ℝ) :
    ContDiffAt ℝ n (fun y ↦ v y ^ r) x :=
  (Real.contDiffAt_rpow_const_of_ne (p := r) hvx.ne').comp x hv

private lemma fderiv_rpow_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E → ℝ} {x : E} (hv : DifferentiableAt ℝ v x) (hvx : 0 < v x) (r : ℝ) :
    fderiv ℝ (fun y ↦ v y ^ r) x = (r * v x ^ (r - 1)) • fderiv ℝ v x :=
  ((Real.hasDerivAt_rpow_const (Or.inl hvx.ne')).comp_hasFDerivAt x hv.hasFDerivAt).fderiv

private lemma grad_rpow_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {v : E → ℝ} {x : E} (hv : DifferentiableAt ℝ v x) (hvx : 0 < v x)
    (r : ℝ) :
    ∇ (fun y ↦ v y ^ r) x = (r * v x ^ (r - 1)) • ∇ v x := by
  apply ext_inner_right ℝ
  intro w
  rw [inner_smul_left, grad_apply_eq_fderiv, grad_apply_eq_fderiv, fderiv_rpow_pos hv hvx r]
  simp [smul_eq_mul]

private lemma laplacian_rpow_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {v : E → ℝ} {x : E} (hv : ContDiffAt ℝ 2 v x) (hvx : 0 < v x)
    (r : ℝ) :
    Δ (fun y ↦ v y ^ r) x =
      r * (r - 1) * v x ^ (r - 2) * ‖∇ v x‖ ^ 2 + r * v x ^ (r - 1) * Δ v x := by
  have h1 : ContDiffAt ℝ 2 (fun t : ℝ ↦ t ^ r) (v x) :=
    Real.contDiffAt_rpow_const_of_ne (p := r) hvx.ne'
  have hcomp := ContDiffAt.laplacian_comp h1 hv
  have hd1 : deriv (fun t : ℝ ↦ t ^ r) (v x) = r * v x ^ (r - 1) :=
    (Real.hasDerivAt_rpow_const (Or.inl hvx.ne')).deriv
  have hd2_ev : deriv (fun t : ℝ ↦ t ^ r) =ᶠ[𝓝 (v x)] fun t : ℝ ↦ r * t ^ (r - 1) := by
    filter_upwards [isOpen_Ioi.mem_nhds hvx] with t ht
    exact (Real.hasDerivAt_rpow_const (Or.inl (Set.mem_Ioi.mp ht).ne')).deriv
  have hd2 : deriv (deriv (fun t : ℝ ↦ t ^ r)) (v x) = r * (r - 1) * v x ^ (r - 2) := by
    rw [hd2_ev.deriv_eq]
    have hmul : HasDerivAt (fun t : ℝ ↦ r * t ^ (r - 1))
        (r * ((r - 1) * v x ^ (r - 1 - 1))) (v x) :=
      (Real.hasDerivAt_rpow_const (Or.inl hvx.ne')).const_mul r
    have heq : r - 1 - 1 = r - 2 := by ring
    rw [heq] at hmul
    simpa [mul_assoc] using hmul.deriv
  rw [hd1, hd2] at hcomp
  exact hcomp

private lemma integral_mul_laplacian_eq_integral_laplacian_mul
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {f g : E → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g) :
    ∫ x, g x * Δ f x ∂μ = ∫ x, f x * Δ g x ∂μ := by
  have hzero : ∫ x, Δ (fun y ↦ f y * g y) x ∂μ = 0 :=
    TauCeti.integral_laplacian_eq_zero_of_hasCompactSupport (hf.mul hg) hgc.mul_left
  have hexp : ∀ x, Δ (fun y ↦ f y * g y) x =
      f x * Δ g x + 2 * ⟪∇ f x, ∇ g x⟫_ℝ + g x * Δ f x := fun x ↦
    hf.contDiffAt.laplacian_fun_mul hg.contDiffAt
  have h1 : Integrable (fun x ↦ f x * Δ g x) μ :=
    (hf.continuous.mul hg.continuous_laplacian).integrable_of_hasCompactSupport
      hgc.laplacian.mul_left
  have hgradf : Continuous (∇ f) :=
    ((toDual ℝ E).symm.contDiff.comp (hf.fderiv_right (m := 1) (by norm_num))).continuous
  have hgradg : Continuous (∇ g) :=
    ((toDual ℝ E).symm.contDiff.comp (hg.fderiv_right (m := 1) (by norm_num))).continuous
  have h2 : Integrable (fun x ↦ 2 * ⟪∇ f x, ∇ g x⟫_ℝ) μ :=
    (continuous_const.mul (hgradf.inner hgradg)).integrable_of_hasCompactSupport
      (hasCompactSupport_inner_grad_right hgc).mul_left
  have h12 : Integrable (fun x ↦ f x * Δ g x + 2 * ⟪∇ f x, ∇ g x⟫_ℝ) μ := h1.add h2
  have h3 : Integrable (fun x ↦ g x * Δ f x) μ :=
    (hg.continuous.mul hf.continuous_laplacian).integrable_of_hasCompactSupport hgc.mul_right
  have hzero' : ∫ x, (f x * Δ g x + 2 * ⟪∇ f x, ∇ g x⟫_ℝ + g x * Δ f x) ∂μ = 0 := by
    rwa [← integral_congr_ae (.of_forall hexp)]
  rw [integral_add h12 h3, integral_add h1 h2, integral_const_mul] at hzero'
  have hibp : ∫ x, ⟪∇ f x, ∇ g x⟫_ℝ ∂μ = -∫ x, g x * Δ f x ∂μ :=
    TauCeti.integral_inner_gradient_eq_neg_integral_mul_laplacian
      (fun _ _ ↦ hf.contDiffAt) (hg.of_le (by norm_num)) hgc
  rw [hibp] at hzero'
  set I1 := ∫ x, f x * Δ g x ∂μ
  set I2 := ∫ x, g x * Δ f x ∂μ
  linarith

private lemma laplacian_congr_nhds_local {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f g : E → ℝ} {x : E} (h : f =ᶠ[𝓝 x] g) :
    Δ f x = Δ g x := by
  have hf1 : fderiv ℝ f =ᶠ[𝓝 x] fderiv ℝ g :=
    h.eventually_nhds.mono fun y hy ↦ Filter.EventuallyEq.fderiv_eq hy
  have hf2 : fderiv ℝ (fderiv ℝ f) x = fderiv ℝ (fderiv ℝ g) x := hf1.fderiv_eq
  rw [TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL, hf2]

end Helpers

section GlobalC3

private lemma quittnerSouplet_pointwise
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hN : 0 < Module.finrank ℝ E)
    {φ v : E → ℝ} (hφ0 : ∀ x, 0 ≤ φ x) (hv : ContDiff ℝ 3 v) (hvpos : ∀ x, 0 < v x)
    (a k : ℝ) (x : E) :
    let b := stdOrthonormalBasis ℝ E
    0 ≤ φ x * v x ^ a *
      (∑ i, ‖fderiv ℝ (∇ v) x (b i)‖ ^ 2 +
        k * v x ^ (-1 : ℝ) * ⟪∇ (fun y ↦ ‖∇ v y‖ ^ 2) x, ∇ v x⟫_ℝ +
        k ^ 2 * v x ^ (-2 : ℝ) * ‖∇ v x‖ ^ 4 -
        ((Δ v x) ^ 2 + 2 * k * v x ^ (-1 : ℝ) * ‖∇ v x‖ ^ 2 * Δ v x +
          k ^ 2 * v x ^ (-2 : ℝ) * ‖∇ v x‖ ^ 4) / (Module.finrank ℝ E : ℝ)) := by
  intro b
  have : Nonempty (Fin (Module.finrank ℝ E)) := ⟨⟨0, hN⟩⟩
  have hv2 : ContDiff ℝ 2 v := hv.of_le (by norm_num)
  let H : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ := fun i j ↦
    fderiv ℝ (fun y ↦ fderiv ℝ v y (b j)) x (b i) +
      k * v x ^ (-1 : ℝ) * fderiv ℝ v x (b i) * fderiv ℝ v x (b j)
  have htr : ∑ i, H i i = Δ v x + k * v x ^ (-1 : ℝ) * ‖∇ v x‖ ^ 2 := by
    simp only [H, Finset.sum_add_distrib]
    have hΔx : Δ v x = ∑ i, fderiv ℝ (fun y ↦ fderiv ℝ v y (b i)) x (b i) :=
      TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b
        ((hv2.fderiv_right (by norm_num)).differentiable one_ne_zero x)
    rw [← hΔx, norm_sq_grad_eq_sum b v x, Finset.mul_sum]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
    ring
  have hFrob : ∑ i, ∑ j, (H i j) ^ 2 =
      ∑ i, ‖fderiv ℝ (∇ v) x (b i)‖ ^ 2 +
        k * v x ^ (-1 : ℝ) * ⟪∇ (fun y ↦ ‖∇ v y‖ ^ 2) x, ∇ v x⟫_ℝ +
        k ^ 2 * v x ^ (-2 : ℝ) * ‖∇ v x‖ ^ 4 := by
    rw [norm_sq_fderiv_grad_eq_sum b hv2.contDiffAt]
    have hgrad_norm : ∀ i, fderiv ℝ (fun y ↦ ‖∇ v y‖ ^ 2) x (b i) =
        2 * ∑ j, fderiv ℝ v x (b j) * fderiv ℝ (fun y ↦ fderiv ℝ v y (b j)) x (b i) := by
      intro i
      have hsum_fn : (fun y ↦ ‖∇ v y‖ ^ 2) = fun y ↦ ∑ j, (fderiv ℝ v y (b j)) ^ 2 := by
        ext y; exact norm_sq_grad_eq_sum b v y
      rw [hsum_fn]
      have hd : ∀ j ∈ Finset.univ,
          DifferentiableAt ℝ (fun y ↦ (fderiv ℝ v y (b j)) ^ 2) x := fun j _ ↦
        ((hv2.fderiv_right (by norm_num)).clm_apply contDiff_const).differentiable
          one_ne_zero x |>.pow 2
      rw [fderiv_fun_sum hd, sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hdj : DifferentiableAt ℝ (fun y ↦ fderiv ℝ v y (b j)) x :=
        ((hv2.fderiv_right (by norm_num)).clm_apply contDiff_const).differentiable one_ne_zero x
      have hsq : HasFDerivAt (fun y ↦ (fderiv ℝ v y (b j)) ^ 2)
          ((2 * fderiv ℝ v x (b j)) • fderiv ℝ (fun y ↦ fderiv ℝ v y (b j)) x) x := by
        simpa [two_mul, add_mul, mul_add] using hdj.hasFDerivAt.pow 2
      simp only [hsq.fderiv, smul_apply, smul_eq_mul, mul_assoc]
    have hinner_norm : ⟪∇ (fun y ↦ ‖∇ v y‖ ^ 2) x, ∇ v x⟫_ℝ =
        2 * ∑ i, ∑ j, fderiv ℝ (fun y ↦ fderiv ℝ v y (b j)) x (b i) *
          fderiv ℝ v x (b i) * fderiv ℝ v x (b j) := by
      rw [inner_grad_eq_sum b]
      simp_rw [hgrad_norm]
      simp_rw [mul_assoc, ← Finset.mul_sum]
      refine congrArg (2 * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hpow4 : ‖∇ v x‖ ^ 4 =
        ∑ i, ∑ j, (fderiv ℝ v x (b i)) ^ 2 * (fderiv ℝ v x (b j)) ^ 2 := by
      have h4 : ‖∇ v x‖ ^ 4 = (‖∇ v x‖ ^ 2) ^ 2 := by ring
      rw [h4, norm_sq_grad_eq_sum b v x, sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
    have hneg2 : v x ^ (-2 : ℝ) = (v x ^ (-1 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast (v x ^ (-1 : ℝ)) 2, ← Real.rpow_mul (hvpos x).le]
      norm_num
    rw [hinner_norm, hpow4, hneg2, Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [H]
    ring
  have htrsq : (∑ i, H i i) ^ 2 =
      (Δ v x) ^ 2 + 2 * k * v x ^ (-1 : ℝ) * ‖∇ v x‖ ^ 2 * Δ v x +
        k ^ 2 * v x ^ (-2 : ℝ) * ‖∇ v x‖ ^ 4 := by
    have hneg2 : v x ^ (-2 : ℝ) = (v x ^ (-1 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast (v x ^ (-1 : ℝ)) 2, ← Real.rpow_mul (hvpos x).le]
      norm_num
    rw [htr, hneg2]
    ring
  have hcs := sum_sq_fderiv_div_le_sum_sum_sq H
  rw [hFrob, htrsq, Fintype.card_fin] at hcs
  exact mul_nonneg (mul_nonneg (hφ0 x) (Real.rpow_nonneg (hvpos x).le a)) (sub_nonneg.mpr hcs)

private lemma quittnerSouplet_ibp1
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {φ v : E → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
    (hv : ContDiff ℝ 3 v) (hvpos : ∀ x, 0 < v x) (a : ℝ) :
    ∫ x, φ x * v x ^ a * ((1 / 2 : ℝ) * Δ (fun y ↦ ‖∇ v y‖ ^ 2) x) ∂μ =
      (1 / 2 : ℝ) * ∫ x, v x ^ a * ‖∇ v x‖ ^ 2 * Δ φ x ∂μ +
        a * ∫ x, v x ^ (a - 1) * ‖∇ v x‖ ^ 2 * ⟪∇ v x, ∇ φ x⟫_ℝ ∂μ +
        (a * (a - 1) / 2) * ∫ x, φ x * v x ^ (a - 2) * ‖∇ v x‖ ^ 4 ∂μ +
        (a / 2) * ∫ x, φ x * v x ^ (a - 1) * ‖∇ v x‖ ^ 2 * Δ v x ∂μ := by
  have hv2 : ContDiff ℝ 2 v := hv.of_le (by norm_num)
  have hv1 : ContDiff ℝ 1 v := hv.of_le (by norm_num)
  have hgrad_c2 : ContDiff ℝ 2 (∇ v) :=
    (toDual ℝ E).symm.contDiff.comp (hv.fderiv_right (m := 2) (by norm_num))
  have hnorm_c2 : ContDiff ℝ 2 (fun x ↦ ‖∇ v x‖ ^ 2) := hgrad_c2.norm_sq ℝ
  have hpow_c2 : ∀ r : ℝ, ContDiff ℝ 2 (fun x ↦ v x ^ r) := fun r ↦
    contDiff_iff_contDiffAt.mpr fun x ↦ contDiffAt_rpow_pos hv2.contDiffAt (hvpos x) r
  have hφva_c2 : ContDiff ℝ 2 (fun x ↦ φ x * v x ^ a) := hφ.mul (hpow_c2 a)
  have hswap : ∫ x, (φ x * v x ^ a) * Δ (fun y ↦ ‖∇ v y‖ ^ 2) x ∂μ =
      ∫ x, ‖∇ v x‖ ^ 2 * Δ (fun y ↦ φ y * v y ^ a) x ∂μ :=
    integral_mul_laplacian_eq_integral_laplacian_mul hnorm_c2 hφva_c2 hφc.mul_right
  have hexp : ∀ x, ‖∇ v x‖ ^ 2 * Δ (fun y ↦ φ y * v y ^ a) x =
      v x ^ a * ‖∇ v x‖ ^ 2 * Δ φ x +
        2 * a * (v x ^ (a - 1) * ‖∇ v x‖ ^ 2 * ⟪∇ v x, ∇ φ x⟫_ℝ) +
        a * (a - 1) * (φ x * v x ^ (a - 2) * ‖∇ v x‖ ^ 4) +
        a * (φ x * v x ^ (a - 1) * ‖∇ v x‖ ^ 2 * Δ v x) := by
    intro x
    have hL := hφ.contDiffAt.laplacian_fun_mul ((hpow_c2 a).contDiffAt (x := x))
    rw [grad_rpow_pos (hv1.differentiable one_ne_zero x) (hvpos x) a,
      laplacian_rpow_pos hv2.contDiffAt (hvpos x) a, inner_smul_right] at hL
    have h1 : v x ^ a * ‖∇ v x‖ ^ 2 * Δ φ x +
        2 * a * (v x ^ (a - 1) * ‖∇ v x‖ ^ 2 * ⟪∇ v x, ∇ φ x⟫_ℝ) +
        a * (a - 1) * (φ x * v x ^ (a - 2) * ‖∇ v x‖ ^ 4) +
        a * (φ x * v x ^ (a - 1) * ‖∇ v x‖ ^ 2 * Δ v x) =
        ‖∇ v x‖ ^ 2 * (φ x * (a * (a - 1) * v x ^ (a - 2) * ‖∇ v x‖ ^ 2 +
          a * v x ^ (a - 1) * Δ v x) +
          2 * (a * v x ^ (a - 1) * ⟪∇ φ x, ∇ v x⟫_ℝ) + v x ^ a * Δ φ x) := by
      rw [real_inner_comm (∇ φ x) (∇ v x)]
      have h4 : ‖∇ v x‖ ^ 4 = (‖∇ v x‖ ^ 2) ^ 2 := by ring
      rw [h4]; ring
    rw [hL, h1]
  have hmul_half : (fun x ↦ φ x * v x ^ a * ((1 / 2 : ℝ) * Δ (fun y ↦ ‖∇ v y‖ ^ 2) x)) =
      fun x ↦ (1 / 2 : ℝ) * ((φ x * v x ^ a) * Δ (fun y ↦ ‖∇ v y‖ ^ 2) x) := by
    ext x; ring
  have hnorm_c0 : Continuous (fun x ↦ ‖∇ v x‖ ^ 2) := hnorm_c2.continuous
  have hgrad_c0 : Continuous (∇ v) := hgrad_c2.continuous
  have hgradφ_c0 : Continuous (∇ φ) :=
    ((toDual ℝ E).symm.contDiff.comp (hφ.fderiv_right (m := 1) (by norm_num))).continuous
  have hi1 : Integrable (fun x ↦ v x ^ a * ‖∇ v x‖ ^ 2 * Δ φ x) μ :=
    (((hpow_c2 a).continuous.mul hnorm_c0).mul
      hφ.continuous_laplacian).integrable_of_hasCompactSupport hφc.laplacian.mul_left
  have hi2 : Integrable
      (fun x ↦ 2 * a * (v x ^ (a - 1) * ‖∇ v x‖ ^ 2 * ⟪∇ v x, ∇ φ x⟫_ℝ)) μ :=
    (continuous_const.mul
      (((hpow_c2 (a - 1)).continuous.mul hnorm_c0).mul
        (hgrad_c0.inner hgradφ_c0))).integrable_of_hasCompactSupport
      ((hasCompactSupport_inner_grad_right hφc).mul_left.mul_left)
  have hi3 : Integrable (fun x ↦ a * (a - 1) * (φ x * v x ^ (a - 2) * ‖∇ v x‖ ^ 4)) μ := by
    have h := ((continuous_const (y := a * (a - 1))).mul
      (hφ.continuous.mul ((hpow_c2 (a - 2)).continuous.mul
        (hnorm_c0.pow 2)))).integrable_of_hasCompactSupport (μ := μ) (hφc.mul_right.mul_left)
    refine h.congr (.of_forall fun x ↦ ?_)
    have h4 : ‖∇ v x‖ ^ 4 = (‖∇ v x‖ ^ 2) ^ 2 := by ring
    simp [h4, mul_assoc]
  have hi4 : Integrable (fun x ↦ a * (φ x * v x ^ (a - 1) * ‖∇ v x‖ ^ 2 * Δ v x)) μ := by
    have h := ((continuous_const (y := a)).mul
      (hφ.continuous.mul (((hpow_c2 (a - 1)).continuous.mul hnorm_c0).mul
        hv2.continuous_laplacian))).integrable_of_hasCompactSupport (μ := μ)
      (hφc.mul_right.mul_left)
    exact h.congr (.of_forall fun x ↦ by simp [mul_assoc])
  have hi12 : Integrable (fun x ↦ v x ^ a * ‖∇ v x‖ ^ 2 * Δ φ x +
      2 * a * (v x ^ (a - 1) * ‖∇ v x‖ ^ 2 * ⟪∇ v x, ∇ φ x⟫_ℝ)) μ := hi1.add hi2
  have hi123 : Integrable (fun x ↦ v x ^ a * ‖∇ v x‖ ^ 2 * Δ φ x +
      2 * a * (v x ^ (a - 1) * ‖∇ v x‖ ^ 2 * ⟪∇ v x, ∇ φ x⟫_ℝ) +
      a * (a - 1) * (φ x * v x ^ (a - 2) * ‖∇ v x‖ ^ 4)) μ := hi12.add hi3
  rw [hmul_half, integral_const_mul, hswap]
  simp_rw [hexp]
  rw [integral_add hi123 hi4, integral_add hi12 hi3, integral_add hi1 hi2,
    integral_const_mul, integral_const_mul, integral_const_mul]
  ring

private lemma quittnerSouplet_ibp2
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {φ v : E → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
    (hv : ContDiff ℝ 3 v) (hvpos : ∀ x, 0 < v x) (a : ℝ) :
    ∫ x, -(φ x * v x ^ a * ⟪∇ v x, ∇ (Δ v) x⟫_ℝ) ∂μ =
      ∫ x, φ x * v x ^ a * (Δ v x) ^ 2 ∂μ +
        ∫ x, v x ^ a * Δ v x * ⟪∇ v x, ∇ φ x⟫_ℝ ∂μ +
        a * ∫ x, φ x * v x ^ (a - 1) * ‖∇ v x‖ ^ 2 * Δ v x ∂μ := by
  let b := stdOrthonormalBasis ℝ E
  have hv2 : ContDiff ℝ 2 v := hv.of_le (by norm_num)
  have hv1 : ContDiff ℝ 1 v := hv.of_le (by norm_num)
  have hφ_c1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hΔv_c1 : ContDiff ℝ 1 (Δ v) := hv.laplacian (by norm_num)
  have hpow_c1 : ∀ r : ℝ, ContDiff ℝ 1 (fun x ↦ v x ^ r) := fun r ↦
    contDiff_iff_contDiffAt.mpr fun x ↦ contDiffAt_rpow_pos hv1.contDiffAt (hvpos x) r
  have hsum_zero : ∑ i, ∫ x,
      fderiv ℝ (fun y ↦ φ y * v y ^ a * Δ v y * fderiv ℝ v y (b i)) x (b i) ∂μ = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hcd : ContDiff ℝ 1 (fun y ↦ φ y * v y ^ a * Δ v y * fderiv ℝ v y (b i)) :=
      ((hφ_c1.mul (hpow_c1 a)).mul hΔv_c1).mul
        ((hv2.fderiv_right (by norm_num)).clm_apply contDiff_const)
    have hcp : HasCompactSupport (fun y ↦ φ y * v y ^ a * Δ v y * fderiv ℝ v y (b i)) :=
      ((hφc.mul_right).mul_right).mul_right
    exact TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport hcd hcp (b i)
  have hderiv_i : ∀ i x,
      fderiv ℝ (fun y ↦ φ y * v y ^ a * Δ v y * fderiv ℝ v y (b i)) x (b i) =
        fderiv ℝ φ x (b i) * v x ^ a * Δ v x * fderiv ℝ v x (b i) +
          φ x * (a * v x ^ (a - 1) * fderiv ℝ v x (b i)) * Δ v x * fderiv ℝ v x (b i) +
          φ x * v x ^ a * fderiv ℝ (Δ v) x (b i) * fderiv ℝ v x (b i) +
          φ x * v x ^ a * Δ v x * fderiv ℝ (fun y ↦ fderiv ℝ v y (b i)) x (b i) := by
    intro i x
    have hd1 : HasFDerivAt φ (fderiv ℝ φ x) x := (hφ_c1.differentiable one_ne_zero x).hasFDerivAt
    have hd2 : HasFDerivAt (fun y ↦ v y ^ a) ((a * v x ^ (a - 1)) • fderiv ℝ v x) x := by
      rw [← fderiv_rpow_pos (hv1.differentiable one_ne_zero x) (hvpos x) a]
      exact ((hpow_c1 a).differentiable one_ne_zero x).hasFDerivAt
    have hd3 : HasFDerivAt (Δ v) (fderiv ℝ (Δ v) x) x :=
      (hΔv_c1.differentiable one_ne_zero x).hasFDerivAt
    have hd4 : HasFDerivAt (fun y ↦ fderiv ℝ v y (b i))
        (fderiv ℝ (fun y ↦ fderiv ℝ v y (b i)) x) x :=
      (((hv2.fderiv_right (by norm_num)).clm_apply contDiff_const).differentiable
        one_ne_zero x).hasFDerivAt
    have hval := congrArg (· (b i)) (((hd1.fun_mul hd2).fun_mul hd3).fun_mul hd4).fderiv
    simp only [add_apply, smul_apply, smul_eq_mul] at hval
    rw [hval]; ring
  have hint_i : ∀ i, Integrable
      (fun x ↦ fderiv ℝ (fun y ↦ φ y * v y ^ a * Δ v y * fderiv ℝ v y (b i)) x (b i)) μ := by
    intro i
    have hcd : ContDiff ℝ 1 (fun y ↦ φ y * v y ^ a * Δ v y * fderiv ℝ v y (b i)) :=
      ((hφ_c1.mul (hpow_c1 a)).mul hΔv_c1).mul
        ((hv2.fderiv_right (by norm_num)).clm_apply contDiff_const)
    have hcp : HasCompactSupport (fun y ↦ φ y * v y ^ a * Δ v y * fderiv ℝ v y (b i)) :=
      ((hφc.mul_right).mul_right).mul_right
    exact TauCeti.integrable_fderiv_apply_of_hasCompactSupport hcd hcp (b i)
  rw [← integral_finsetSum _ fun i _ ↦ hint_i i] at hsum_zero
  have hsum_pt : (fun x ↦ ∑ i,
      fderiv ℝ (fun y ↦ φ y * v y ^ a * Δ v y * fderiv ℝ v y (b i)) x (b i)) =
      fun x ↦ φ x * v x ^ a * (Δ v x) ^ 2 +
        v x ^ a * Δ v x * ⟪∇ v x, ∇ φ x⟫_ℝ +
        a * (φ x * v x ^ (a - 1) * ‖∇ v x‖ ^ 2 * Δ v x) +
        φ x * v x ^ a * ⟪∇ v x, ∇ (Δ v) x⟫_ℝ := by
    ext x
    simp_rw [hderiv_i]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hs1 : ∑ i, fderiv ℝ φ x (b i) * v x ^ a * Δ v x * fderiv ℝ v x (b i) =
        v x ^ a * Δ v x * ⟪∇ v x, ∇ φ x⟫_ℝ := by
      rw [inner_grad_eq_sum b, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hs2 : ∑ i, φ x * (a * v x ^ (a - 1) * fderiv ℝ v x (b i)) * Δ v x * fderiv ℝ v x (b i) =
        a * (φ x * v x ^ (a - 1) * ‖∇ v x‖ ^ 2 * Δ v x) := by
      calc ∑ i, φ x * (a * v x ^ (a - 1) * fderiv ℝ v x (b i)) * Δ v x * fderiv ℝ v x (b i)
          = a * (φ x * v x ^ (a - 1) * (∑ i, (fderiv ℝ v x (b i)) ^ 2) * Δ v x) := by
            rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ = a * (φ x * v x ^ (a - 1) * ‖∇ v x‖ ^ 2 * Δ v x) := by
            rw [norm_sq_grad_eq_sum b v x]
    have hs3 : ∑ i, φ x * v x ^ a * fderiv ℝ (Δ v) x (b i) * fderiv ℝ v x (b i) =
        φ x * v x ^ a * ⟪∇ v x, ∇ (Δ v) x⟫_ℝ := by
      rw [inner_grad_eq_sum b, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hs4 : ∑ i, φ x * v x ^ a * Δ v x * fderiv ℝ (fun y ↦ fderiv ℝ v y (b i)) x (b i) =
        φ x * v x ^ a * (Δ v x) ^ 2 := by
      have hΔx : Δ v x = ∑ i, fderiv ℝ (fun y ↦ fderiv ℝ v y (b i)) x (b i) :=
        TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b
          ((hv2.fderiv_right (by norm_num)).differentiable one_ne_zero x)
      rw [← Finset.mul_sum, ← hΔx]; ring
    rw [hs1, hs2, hs3, hs4]; ring
  have hgrad_c0 : Continuous (∇ v) :=
    ((toDual ℝ E).symm.contDiff.comp (hv2.fderiv_right (m := 1) (by norm_num))).continuous
  have hnorm_c0 : Continuous (fun x ↦ ‖∇ v x‖ ^ 2) := hgrad_c0.norm.pow 2
  have hgradφ_c0 : Continuous (∇ φ) :=
    ((toDual ℝ E).symm.contDiff.comp (hφ.fderiv_right (m := 1) (by norm_num))).continuous
  have hgradΔv_c0 : Continuous (∇ (Δ v)) :=
    (toDual ℝ E).symm.continuous.comp (hΔv_c1.continuous_fderiv one_ne_zero)
  have hk1 : Integrable (fun x ↦ φ x * v x ^ a * (Δ v x) ^ 2) μ :=
    ((hφ.continuous.mul (hpow_c1 a).continuous).mul
      (hΔv_c1.continuous.pow 2)).integrable_of_hasCompactSupport (hφc.mul_right.mul_right)
  have hk2 : Integrable (fun x ↦ v x ^ a * Δ v x * ⟪∇ v x, ∇ φ x⟫_ℝ) μ :=
    (((hpow_c1 a).continuous.mul hΔv_c1.continuous).mul
      (hgrad_c0.inner hgradφ_c0)).integrable_of_hasCompactSupport
      (hasCompactSupport_inner_grad_right hφc).mul_left
  have hk3 : Integrable (fun x ↦ a * (φ x * v x ^ (a - 1) * ‖∇ v x‖ ^ 2 * Δ v x)) μ :=
    (continuous_const.mul
      (((hφ.continuous.mul (hpow_c1 (a - 1)).continuous).mul hnorm_c0).mul
        hΔv_c1.continuous)).integrable_of_hasCompactSupport
      (((hφc.mul_right.mul_right).mul_right).mul_left)
  have hk4 : Integrable (fun x ↦ φ x * v x ^ a * ⟪∇ v x, ∇ (Δ v) x⟫_ℝ) μ :=
    ((hφ.continuous.mul (hpow_c1 a).continuous).mul
      (hgrad_c0.inner hgradΔv_c0)).integrable_of_hasCompactSupport (hφc.mul_right.mul_right)
  have hk12 : Integrable
      (fun x ↦ φ x * v x ^ a * (Δ v x) ^ 2 + v x ^ a * Δ v x * ⟪∇ v x, ∇ φ x⟫_ℝ) μ :=
    hk1.add hk2
  have hk123 : Integrable
      (fun x ↦ φ x * v x ^ a * (Δ v x) ^ 2 + v x ^ a * Δ v x * ⟪∇ v x, ∇ φ x⟫_ℝ +
        a * (φ x * v x ^ (a - 1) * ‖∇ v x‖ ^ 2 * Δ v x)) μ :=
    hk12.add hk3
  rw [hsum_pt] at hsum_zero
  rw [integral_add hk123 hk4, integral_add hk12 hk3, integral_add hk1 hk2,
    integral_const_mul] at hsum_zero
  rw [integral_neg]
  set T1 := ∫ x, φ x * v x ^ a * (Δ v x) ^ 2 ∂μ
  set T2 := ∫ x, v x ^ a * Δ v x * ⟪∇ v x, ∇ φ x⟫_ℝ ∂μ
  set T3 := ∫ x, φ x * v x ^ (a - 1) * ‖∇ v x‖ ^ 2 * Δ v x ∂μ
  set T4 := ∫ x, φ x * v x ^ a * ⟪∇ v x, ∇ (Δ v) x⟫_ℝ ∂μ
  linarith

private lemma quittnerSouplet_ibp3
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {φ v : E → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
    (hv : ContDiff ℝ 3 v) (hvpos : ∀ x, 0 < v x) (a k : ℝ) :
    ∫ x, φ x * v x ^ a * (k * v x ^ (-1 : ℝ) * ⟪∇ (fun y ↦ ‖∇ v y‖ ^ 2) x, ∇ v x⟫_ℝ) ∂μ =
      -k * ∫ x, v x ^ (a - 1) * ‖∇ v x‖ ^ 2 * ⟪∇ v x, ∇ φ x⟫_ℝ ∂μ -
        k * (a - 1) * ∫ x, φ x * v x ^ (a - 2) * ‖∇ v x‖ ^ 4 ∂μ -
        k * ∫ x, φ x * v x ^ (a - 1) * ‖∇ v x‖ ^ 2 * Δ v x ∂μ := by
  let b := stdOrthonormalBasis ℝ E
  have hv2 : ContDiff ℝ 2 v := hv.of_le (by norm_num)
  have hv1 : ContDiff ℝ 1 v := hv.of_le (by norm_num)
  have hφ_c1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hgrad_c2 : ContDiff ℝ 2 (∇ v) :=
    (toDual ℝ E).symm.contDiff.comp (hv.fderiv_right (m := 2) (by norm_num))
  have hnorm_c2 : ContDiff ℝ 2 (fun x ↦ ‖∇ v x‖ ^ 2) := hgrad_c2.norm_sq ℝ
  have hpow_c1 : ∀ r : ℝ, ContDiff ℝ 1 (fun x ↦ v x ^ r) := fun r ↦
    contDiff_iff_contDiffAt.mpr fun x ↦ contDiffAt_rpow_pos hv1.contDiffAt (hvpos x) r
  have hsum_zero : ∑ i, ∫ x,
      fderiv ℝ (fun y ↦ φ y * v y ^ (a - 1) * ‖∇ v y‖ ^ 2 * fderiv ℝ v y (b i)) x (b i) ∂μ = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hcd : ContDiff ℝ 1 (fun y ↦ φ y * v y ^ (a - 1) * ‖∇ v y‖ ^ 2 * fderiv ℝ v y (b i)) :=
      ((hφ_c1.mul (hpow_c1 (a - 1))).mul (hnorm_c2.of_le (by norm_num))).mul
        ((hv2.fderiv_right (by norm_num)).clm_apply contDiff_const)
    have hcp : HasCompactSupport (fun y ↦ φ y * v y ^ (a - 1) * ‖∇ v y‖ ^ 2 * fderiv ℝ v y (b i)) :=
      ((hφc.mul_right).mul_right).mul_right
    exact TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport hcd hcp (b i)
  have hderiv_i : ∀ i x,
      fderiv ℝ (fun y ↦ φ y * v y ^ (a - 1) * ‖∇ v y‖ ^ 2 * fderiv ℝ v y (b i)) x (b i) =
        fderiv ℝ φ x (b i) * v x ^ (a - 1) * ‖∇ v x‖ ^ 2 * fderiv ℝ v x (b i) +
          φ x * ((a - 1) * v x ^ (a - 2) * fderiv ℝ v x (b i)) * ‖∇ v x‖ ^ 2 *
            fderiv ℝ v x (b i) +
          φ x * v x ^ (a - 1) * fderiv ℝ (fun y ↦ ‖∇ v y‖ ^ 2) x (b i) *
            fderiv ℝ v x (b i) +
          φ x * v x ^ (a - 1) * ‖∇ v x‖ ^ 2 *
            fderiv ℝ (fun y ↦ fderiv ℝ v y (b i)) x (b i) := by
    intro i x
    have hd1 : HasFDerivAt φ (fderiv ℝ φ x) x := (hφ_c1.differentiable one_ne_zero x).hasFDerivAt
    have hd2 : HasFDerivAt (fun y ↦ v y ^ (a - 1))
        (((a - 1) * v x ^ (a - 2)) • fderiv ℝ v x) x := by
      have hsub : a - 1 - 1 = a - 2 := by ring
      rw [← hsub, ← fderiv_rpow_pos (hv1.differentiable one_ne_zero x) (hvpos x) (a - 1)]
      exact ((hpow_c1 (a - 1)).differentiable one_ne_zero x).hasFDerivAt
    have hd3 : HasFDerivAt (fun y ↦ ‖∇ v y‖ ^ 2)
        (fderiv ℝ (fun y ↦ ‖∇ v y‖ ^ 2) x) x :=
      ((hnorm_c2.of_le (by norm_num)).differentiable one_ne_zero x).hasFDerivAt
    have hd4 : HasFDerivAt (fun y ↦ fderiv ℝ v y (b i))
        (fderiv ℝ (fun y ↦ fderiv ℝ v y (b i)) x) x :=
      (((hv2.fderiv_right (by norm_num)).clm_apply contDiff_const).differentiable
        one_ne_zero x).hasFDerivAt
    have hval := congrArg (· (b i)) (((hd1.fun_mul hd2).fun_mul hd3).fun_mul hd4).fderiv
    simp only [add_apply, smul_apply, smul_eq_mul] at hval
    rw [hval]; ring
  have hint_i : ∀ i, Integrable
      (fun x ↦ fderiv ℝ (fun y ↦ φ y * v y ^ (a - 1) * ‖∇ v y‖ ^ 2 * fderiv ℝ v y (b i))
        x (b i)) μ := by
    intro i
    have hcd : ContDiff ℝ 1 (fun y ↦ φ y * v y ^ (a - 1) * ‖∇ v y‖ ^ 2 * fderiv ℝ v y (b i)) :=
      ((hφ_c1.mul (hpow_c1 (a - 1))).mul (hnorm_c2.of_le (by norm_num))).mul
        ((hv2.fderiv_right (by norm_num)).clm_apply contDiff_const)
    have hcp : HasCompactSupport (fun y ↦ φ y * v y ^ (a - 1) * ‖∇ v y‖ ^ 2 * fderiv ℝ v y (b i)) :=
      ((hφc.mul_right).mul_right).mul_right
    exact TauCeti.integrable_fderiv_apply_of_hasCompactSupport hcd hcp (b i)
  rw [← integral_finsetSum _ fun i _ ↦ hint_i i] at hsum_zero
  have hsum_pt : (fun x ↦ ∑ i,
      fderiv ℝ (fun y ↦ φ y * v y ^ (a - 1) * ‖∇ v y‖ ^ 2 * fderiv ℝ v y (b i)) x (b i)) =
      fun x ↦ φ x * v x ^ (a - 1) * ‖∇ v x‖ ^ 2 * Δ v x +
        v x ^ (a - 1) * ‖∇ v x‖ ^ 2 * ⟪∇ v x, ∇ φ x⟫_ℝ +
        (a - 1) * (φ x * v x ^ (a - 2) * ‖∇ v x‖ ^ 4) +
        φ x * v x ^ (a - 1) * ⟪∇ (fun y ↦ ‖∇ v y‖ ^ 2) x, ∇ v x⟫_ℝ := by
    ext x
    simp_rw [hderiv_i]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hs1 : ∑ i, fderiv ℝ φ x (b i) * v x ^ (a - 1) * ‖∇ v x‖ ^ 2 * fderiv ℝ v x (b i) =
        v x ^ (a - 1) * ‖∇ v x‖ ^ 2 * ⟪∇ v x, ∇ φ x⟫_ℝ := by
      rw [inner_grad_eq_sum b, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hs2 : ∑ i, φ x * ((a - 1) * v x ^ (a - 2) * fderiv ℝ v x (b i)) * ‖∇ v x‖ ^ 2 *
          fderiv ℝ v x (b i) =
        (a - 1) * (φ x * v x ^ (a - 2) * ‖∇ v x‖ ^ 4) := by
      have hsq' := norm_sq_grad_eq_sum b v x
      calc ∑ i, φ x * ((a - 1) * v x ^ (a - 2) * fderiv ℝ v x (b i)) * ‖∇ v x‖ ^ 2 *
            fderiv ℝ v x (b i)
          = (a - 1) * (φ x * v x ^ (a - 2) * ‖∇ v x‖ ^ 2 *
              ∑ i, (fderiv ℝ v x (b i)) ^ 2) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ = (a - 1) * (φ x * v x ^ (a - 2) * ‖∇ v x‖ ^ 4) := by
            rw [← hsq']; ring
    have hs3 : ∑ i, φ x * v x ^ (a - 1) * fderiv ℝ (fun y ↦ ‖∇ v y‖ ^ 2) x (b i) *
          fderiv ℝ v x (b i) =
        φ x * v x ^ (a - 1) * ⟪∇ (fun y ↦ ‖∇ v y‖ ^ 2) x, ∇ v x⟫_ℝ := by
      rw [inner_grad_eq_sum b, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hs4 : ∑ i, φ x * v x ^ (a - 1) * ‖∇ v x‖ ^ 2 *
          fderiv ℝ (fun y ↦ fderiv ℝ v y (b i)) x (b i) =
        φ x * v x ^ (a - 1) * ‖∇ v x‖ ^ 2 * Δ v x := by
      have hΔx : Δ v x = ∑ i, fderiv ℝ (fun y ↦ fderiv ℝ v y (b i)) x (b i) :=
        TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b
          ((hv2.fderiv_right (by norm_num)).differentiable one_ne_zero x)
      rw [← Finset.mul_sum, ← hΔx]
    rw [hs1, hs2, hs3, hs4]; ring
  have hgrad_c0 : Continuous (∇ v) := hgrad_c2.continuous
  have hnorm_c0 : Continuous (fun x ↦ ‖∇ v x‖ ^ 2) := hnorm_c2.continuous
  have hΔv_c0 : Continuous (Δ v) := (hv.laplacian (m := 0) (by norm_num)).continuous
  have hgradφ_c0 : Continuous (∇ φ) :=
    ((toDual ℝ E).symm.contDiff.comp (hφ.fderiv_right (m := 1) (by norm_num))).continuous
  have hgradnorm_c0 : Continuous (∇ (fun x ↦ ‖∇ v x‖ ^ 2)) :=
    ((toDual ℝ E).symm.contDiff.comp (hnorm_c2.fderiv_right (m := 1) (by norm_num))).continuous
  have hj1 : Integrable (fun x ↦ φ x * v x ^ (a - 1) * ‖∇ v x‖ ^ 2 * Δ v x) μ :=
    (((hφ.continuous.mul (hpow_c1 (a - 1)).continuous).mul hnorm_c0).mul
      hΔv_c0).integrable_of_hasCompactSupport ((hφc.mul_right.mul_right).mul_right)
  have hj2 : Integrable (fun x ↦ v x ^ (a - 1) * ‖∇ v x‖ ^ 2 * ⟪∇ v x, ∇ φ x⟫_ℝ) μ :=
    (((hpow_c1 (a - 1)).continuous.mul hnorm_c0).mul
      (hgrad_c0.inner hgradφ_c0)).integrable_of_hasCompactSupport
      (hasCompactSupport_inner_grad_right hφc).mul_left
  have hj3 : Integrable (fun x ↦ (a - 1) * (φ x * v x ^ (a - 2) * ‖∇ v x‖ ^ 4)) μ := by
    have h := ((continuous_const (y := a - 1)).mul
      (hφ.continuous.mul ((hpow_c1 (a - 2)).continuous.mul
        (hnorm_c0.pow 2)))).integrable_of_hasCompactSupport (μ := μ) (hφc.mul_right.mul_left)
    refine h.congr (.of_forall fun x ↦ ?_)
    have h4 : ‖∇ v x‖ ^ 4 = (‖∇ v x‖ ^ 2) ^ 2 := by ring
    simp [h4, mul_assoc]
  have hj4 : Integrable
      (fun x ↦ φ x * v x ^ (a - 1) * ⟪∇ (fun y ↦ ‖∇ v y‖ ^ 2) x, ∇ v x⟫_ℝ) μ :=
    ((hφ.continuous.mul (hpow_c1 (a - 1)).continuous).mul
      (hgradnorm_c0.inner hgrad_c0)).integrable_of_hasCompactSupport (hφc.mul_right.mul_right)
  have hj12 : Integrable (fun x ↦ φ x * v x ^ (a - 1) * ‖∇ v x‖ ^ 2 * Δ v x +
      v x ^ (a - 1) * ‖∇ v x‖ ^ 2 * ⟪∇ v x, ∇ φ x⟫_ℝ) μ := hj1.add hj2
  have hj123 : Integrable (fun x ↦ φ x * v x ^ (a - 1) * ‖∇ v x‖ ^ 2 * Δ v x +
      v x ^ (a - 1) * ‖∇ v x‖ ^ 2 * ⟪∇ v x, ∇ φ x⟫_ℝ +
      (a - 1) * (φ x * v x ^ (a - 2) * ‖∇ v x‖ ^ 4)) μ := hj12.add hj3
  rw [hsum_pt] at hsum_zero
  rw [integral_add hj123 hj4, integral_add hj12 hj3, integral_add hj1 hj2,
    integral_const_mul] at hsum_zero
  have hmul_k : (fun x ↦ φ x * v x ^ a *
        (k * v x ^ (-1 : ℝ) * ⟪∇ (fun y ↦ ‖∇ v y‖ ^ 2) x, ∇ v x⟫_ℝ)) =
      fun x ↦ k * (φ x * v x ^ (a - 1) * ⟪∇ (fun y ↦ ‖∇ v y‖ ^ 2) x, ∇ v x⟫_ℝ) := by
    ext x
    have hpow : v x ^ a * v x ^ (-1 : ℝ) = v x ^ (a - 1) := by
      rw [← Real.rpow_add (hvpos x)]; ring_nf
    calc φ x * v x ^ a * (k * v x ^ (-1 : ℝ) * ⟪∇ (fun y ↦ ‖∇ v y‖ ^ 2) x, ∇ v x⟫_ℝ)
        = k * (φ x * (v x ^ a * v x ^ (-1 : ℝ)) * ⟪∇ (fun y ↦ ‖∇ v y‖ ^ 2) x, ∇ v x⟫_ℝ) := by
          ring
      _ = k * (φ x * v x ^ (a - 1) * ⟪∇ (fun y ↦ ‖∇ v y‖ ^ 2) x, ∇ v x⟫_ℝ) := by rw [hpow]
  rw [hmul_k, integral_const_mul]
  set T1 := ∫ x, φ x * v x ^ (a - 1) * ‖∇ v x‖ ^ 2 * Δ v x ∂μ
  set T2 := ∫ x, v x ^ (a - 1) * ‖∇ v x‖ ^ 2 * ⟪∇ v x, ∇ φ x⟫_ℝ ∂μ
  set T3 := ∫ x, φ x * v x ^ (a - 2) * ‖∇ v x‖ ^ 4 ∂μ
  set T4 := ∫ x, φ x * v x ^ (a - 1) * ⟪∇ (fun y ↦ ‖∇ v y‖ ^ 2) x, ∇ v x⟫_ℝ ∂μ
  have hmul_zero : k * (T1 + T2 + (a - 1) * T3 + T4) = 0 := by rw [hsum_zero, mul_zero]
  linarith

private lemma quittnerSouplet_integral_le_global_c3
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure]
    (hN : 0 < Module.finrank ℝ E)
    {φ v : E → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
    (hφ0 : ∀ x, 0 ≤ φ x) (hv : ContDiff ℝ 3 v) (hvpos : ∀ x, 0 < v x) (a k : ℝ) :
    ((-(Module.finrank ℝ E - 1 : ℝ) / Module.finrank ℝ E * k ^ 2 +
          (a - 1) * k - a * (a - 1) / 2) *
        ∫ x, φ x * v x ^ (a - 2) * ‖∇ v x‖ ^ 4 ∂μ +
      ((Module.finrank ℝ E + 2 : ℝ) / Module.finrank ℝ E * k - 3 / 2 * a) *
        ∫ x, φ x * v x ^ (a - 1) * ‖∇ v x‖ ^ 2 * Δ v x ∂μ +
      (-(Module.finrank ℝ E - 1 : ℝ) / Module.finrank ℝ E) *
        ∫ x, φ x * v x ^ a * (Δ v x) ^ 2 ∂μ) ≤
      (1 / 2 : ℝ) * ∫ x, v x ^ a * ‖∇ v x‖ ^ 2 * Δ φ x ∂μ +
        ∫ x, v x ^ a * Δ v x * ⟪∇ v x, ∇ φ x⟫_ℝ ∂μ +
        (a - k) * ∫ x, v x ^ (a - 1) * ‖∇ v x‖ ^ 2 * ⟪∇ v x, ∇ φ x⟫_ℝ ∂μ := by
  let b := stdOrthonormalBasis ℝ E
  have hv2 : ContDiff ℝ 2 v := hv.of_le (by norm_num)
  have hv1 : ContDiff ℝ 1 v := hv.of_le (by norm_num)
  have hgrad_c2 : ContDiff ℝ 2 (∇ v) :=
    (toDual ℝ E).symm.contDiff.comp (hv.fderiv_right (m := 2) (by norm_num))
  have hnorm_c2 : ContDiff ℝ 2 (fun x ↦ ‖∇ v x‖ ^ 2) := hgrad_c2.norm_sq ℝ
  have hΔv_c1 : ContDiff ℝ 1 (Δ v) := hv.laplacian (by norm_num)
  have hpow_c1 : ∀ r : ℝ, ContDiff ℝ 1 (fun x ↦ v x ^ r) := fun r ↦
    contDiff_iff_contDiffAt.mpr fun x ↦ contDiffAt_rpow_pos hv1.contDiffAt (hvpos x) r
  have hgrad_c0 : Continuous (∇ v) := hgrad_c2.continuous
  have hnorm_c0 : Continuous (fun x ↦ ‖∇ v x‖ ^ 2) := hnorm_c2.continuous
  have hgradΔv_c0 : Continuous (∇ (Δ v)) :=
    (toDual ℝ E).symm.continuous.comp (hΔv_c1.continuous_fderiv one_ne_zero)
  have hgradnorm_c0 : Continuous (∇ (fun x ↦ ‖∇ v x‖ ^ 2)) :=
    ((toDual ℝ E).symm.contDiff.comp (hnorm_c2.fderiv_right (m := 1) (by norm_num))).continuous
  have hboch : ∀ x,
      ∑ i, ‖fderiv ℝ (∇ v) x (b i)‖ ^ 2 =
        (1 / 2 : ℝ) * Δ (fun y ↦ ‖∇ v y‖ ^ 2) x - ⟪∇ v x, ∇ (Δ v) x⟫_ℝ := fun x ↦ by
    have hL := ContDiffAt.laplacian_norm_sq (x := x) hgrad_c2.contDiffAt b
    rw [inner_grad_laplacian_grad_eq_inner_grad_laplacian hv] at hL
    linarith
  set N : ℝ := (Module.finrank ℝ E : ℝ)
  have hNne : N ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hpt_rewrite : ∀ x,
      φ x * v x ^ a *
        (∑ i, ‖fderiv ℝ (∇ v) x (b i)‖ ^ 2 +
          k * v x ^ (-1 : ℝ) * ⟪∇ (fun y ↦ ‖∇ v y‖ ^ 2) x, ∇ v x⟫_ℝ +
          k ^ 2 * v x ^ (-2 : ℝ) * ‖∇ v x‖ ^ 4 -
          ((Δ v x) ^ 2 + 2 * k * v x ^ (-1 : ℝ) * ‖∇ v x‖ ^ 2 * Δ v x +
            k ^ 2 * v x ^ (-2 : ℝ) * ‖∇ v x‖ ^ 4) / N) =
      φ x * v x ^ a * ((1 / 2 : ℝ) * Δ (fun y ↦ ‖∇ v y‖ ^ 2) x) +
        (-(φ x * v x ^ a * ⟪∇ v x, ∇ (Δ v) x⟫_ℝ)) +
        φ x * v x ^ a * (k * v x ^ (-1 : ℝ) * ⟪∇ (fun y ↦ ‖∇ v y‖ ^ 2) x, ∇ v x⟫_ℝ) +
        ((N - 1) / N * k ^ 2) * (φ x * v x ^ (a - 2) * ‖∇ v x‖ ^ 4) +
        (-(2 * k / N)) * (φ x * v x ^ (a - 1) * ‖∇ v x‖ ^ 2 * Δ v x) +
        (-1 / N) * (φ x * v x ^ a * (Δ v x) ^ 2) := by
    intro x
    rw [hboch x]
    have hp1 : v x ^ a * v x ^ (-1 : ℝ) = v x ^ (a - 1) := by
      rw [← Real.rpow_add (hvpos x)]; ring_nf
    have hp2 : v x ^ a * v x ^ (-2 : ℝ) = v x ^ (a - 2) := by
      rw [← Real.rpow_add (hvpos x)]; ring_nf
    calc φ x * v x ^ a *
          ((1 / 2 : ℝ) * Δ (fun y ↦ ‖∇ v y‖ ^ 2) x - ⟪∇ v x, ∇ (Δ v) x⟫_ℝ +
            k * v x ^ (-1 : ℝ) * ⟪∇ (fun y ↦ ‖∇ v y‖ ^ 2) x, ∇ v x⟫_ℝ +
            k ^ 2 * v x ^ (-2 : ℝ) * ‖∇ v x‖ ^ 4 -
            ((Δ v x) ^ 2 + 2 * k * v x ^ (-1 : ℝ) * ‖∇ v x‖ ^ 2 * Δ v x +
              k ^ 2 * v x ^ (-2 : ℝ) * ‖∇ v x‖ ^ 4) / N)
        = φ x * v x ^ a * ((1 / 2 : ℝ) * Δ (fun y ↦ ‖∇ v y‖ ^ 2) x) +
            (-(φ x * v x ^ a * ⟪∇ v x, ∇ (Δ v) x⟫_ℝ)) +
            φ x * v x ^ a * (k * v x ^ (-1 : ℝ) * ⟪∇ (fun y ↦ ‖∇ v y‖ ^ 2) x, ∇ v x⟫_ℝ) +
            ((N - 1) / N * k ^ 2) * (φ x * (v x ^ a * v x ^ (-2 : ℝ)) * ‖∇ v x‖ ^ 4) +
            (-(2 * k / N)) * (φ x * (v x ^ a * v x ^ (-1 : ℝ)) * ‖∇ v x‖ ^ 2 * Δ v x) +
            (-1 / N) * (φ x * v x ^ a * (Δ v x) ^ 2) := by
              field_simp [hNne]; ring
      _ = _ := by rw [hp1, hp2]
  have hm1 : Integrable
      (fun x ↦ φ x * v x ^ a * ((1 / 2 : ℝ) * Δ (fun y ↦ ‖∇ v y‖ ^ 2) x)) μ := by
    have h := ((continuous_const (y := (1 / 2 : ℝ))).mul
      ((hφ.continuous.mul (hpow_c1 a).continuous).mul
        hnorm_c2.continuous_laplacian)).integrable_of_hasCompactSupport (μ := μ)
      (hφc.mul_right.mul_right.mul_left)
    exact h.congr (.of_forall fun x ↦ by simp only [Pi.mul_apply]; ring)
  have hm2 : Integrable (fun x ↦ -(φ x * v x ^ a * ⟪∇ v x, ∇ (Δ v) x⟫_ℝ)) μ :=
    ((hφ.continuous.mul (hpow_c1 a).continuous).mul
      (hgrad_c0.inner hgradΔv_c0)).integrable_of_hasCompactSupport
      (hφc.mul_right.mul_right) |>.neg
  have hm3 : Integrable
      (fun x ↦ φ x * v x ^ a *
        (k * v x ^ (-1 : ℝ) * ⟪∇ (fun y ↦ ‖∇ v y‖ ^ 2) x, ∇ v x⟫_ℝ)) μ := by
    have h := ((continuous_const (y := k)).mul
      ((hφ.continuous.mul (hpow_c1 (a - 1)).continuous).mul
        (hgradnorm_c0.inner hgrad_c0))).integrable_of_hasCompactSupport (μ := μ)
      (hφc.mul_right.mul_right.mul_left)
    refine h.congr (.of_forall fun x ↦ ?_)
    have hp : v x ^ a * v x ^ (-1 : ℝ) = v x ^ (a - 1) := by
      rw [← Real.rpow_add (hvpos x)]; ring_nf
    calc k * (φ x * v x ^ (a - 1) * ⟪∇ (fun y ↦ ‖∇ v y‖ ^ 2) x, ∇ v x⟫_ℝ)
        = k * (φ x * (v x ^ a * v x ^ (-1 : ℝ)) * ⟪∇ (fun y ↦ ‖∇ v y‖ ^ 2) x, ∇ v x⟫_ℝ) := by
          rw [hp]
      _ = _ := by ring
  have hm4 : Integrable
      (fun x ↦ ((N - 1) / N * k ^ 2) * (φ x * v x ^ (a - 2) * ‖∇ v x‖ ^ 4)) μ := by
    have h := ((continuous_const (y := (N - 1) / N * k ^ 2)).mul
      (hφ.continuous.mul ((hpow_c1 (a - 2)).continuous.mul
        (hnorm_c0.pow 2)))).integrable_of_hasCompactSupport (μ := μ) (hφc.mul_right.mul_left)
    refine h.congr (.of_forall fun x ↦ ?_)
    have h4 : ‖∇ v x‖ ^ 4 = (‖∇ v x‖ ^ 2) ^ 2 := by ring
    simp [h4, mul_assoc]
  have hm5 : Integrable
      (fun x ↦ (-(2 * k / N)) * (φ x * v x ^ (a - 1) * ‖∇ v x‖ ^ 2 * Δ v x)) μ := by
    have h := ((continuous_const (y := -(2 * k / N))).mul
      (((hφ.continuous.mul (hpow_c1 (a - 1)).continuous).mul hnorm_c0).mul
        hΔv_c1.continuous)).integrable_of_hasCompactSupport (μ := μ)
      (((hφc.mul_right.mul_right).mul_right).mul_left)
    exact h.congr (.of_forall fun x ↦ by simp [mul_assoc])
  have hm6 : Integrable (fun x ↦ (-1 / N) * (φ x * v x ^ a * (Δ v x) ^ 2)) μ := by
    have h := ((continuous_const (y := -1 / N)).mul
      ((hφ.continuous.mul (hpow_c1 a).continuous).mul
        (hΔv_c1.continuous.pow 2))).integrable_of_hasCompactSupport (μ := μ)
      (hφc.mul_right.mul_right.mul_left)
    exact h.congr (.of_forall fun x ↦ by simp [mul_assoc])
  have hm12 : Integrable
      (fun x ↦ φ x * v x ^ a * ((1 / 2 : ℝ) * Δ (fun y ↦ ‖∇ v y‖ ^ 2) x) +
        -(φ x * v x ^ a * ⟪∇ v x, ∇ (Δ v) x⟫_ℝ)) μ := hm1.add hm2
  have hm123 : Integrable
      (fun x ↦ φ x * v x ^ a * ((1 / 2 : ℝ) * Δ (fun y ↦ ‖∇ v y‖ ^ 2) x) +
        -(φ x * v x ^ a * ⟪∇ v x, ∇ (Δ v) x⟫_ℝ) +
        φ x * v x ^ a * (k * v x ^ (-1 : ℝ) * ⟪∇ (fun y ↦ ‖∇ v y‖ ^ 2) x, ∇ v x⟫_ℝ)) μ :=
    hm12.add hm3
  have hm1234 : Integrable
      (fun x ↦ φ x * v x ^ a * ((1 / 2 : ℝ) * Δ (fun y ↦ ‖∇ v y‖ ^ 2) x) +
        -(φ x * v x ^ a * ⟪∇ v x, ∇ (Δ v) x⟫_ℝ) +
        φ x * v x ^ a * (k * v x ^ (-1 : ℝ) * ⟪∇ (fun y ↦ ‖∇ v y‖ ^ 2) x, ∇ v x⟫_ℝ) +
        ((N - 1) / N * k ^ 2) * (φ x * v x ^ (a - 2) * ‖∇ v x‖ ^ 4)) μ := hm123.add hm4
  have hm12345 : Integrable
      (fun x ↦ φ x * v x ^ a * ((1 / 2 : ℝ) * Δ (fun y ↦ ‖∇ v y‖ ^ 2) x) +
        -(φ x * v x ^ a * ⟪∇ v x, ∇ (Δ v) x⟫_ℝ) +
        φ x * v x ^ a * (k * v x ^ (-1 : ℝ) * ⟪∇ (fun y ↦ ‖∇ v y‖ ^ 2) x, ∇ v x⟫_ℝ) +
        ((N - 1) / N * k ^ 2) * (φ x * v x ^ (a - 2) * ‖∇ v x‖ ^ 4) +
        (-(2 * k / N)) * (φ x * v x ^ (a - 1) * ‖∇ v x‖ ^ 2 * Δ v x)) μ := hm1234.add hm5
  have hint_nonneg : 0 ≤ ∫ x,
      φ x * v x ^ a *
        (∑ i, ‖fderiv ℝ (∇ v) x (b i)‖ ^ 2 +
          k * v x ^ (-1 : ℝ) * ⟪∇ (fun y ↦ ‖∇ v y‖ ^ 2) x, ∇ v x⟫_ℝ +
          k ^ 2 * v x ^ (-2 : ℝ) * ‖∇ v x‖ ^ 4 -
          ((Δ v x) ^ 2 + 2 * k * v x ^ (-1 : ℝ) * ‖∇ v x‖ ^ 2 * Δ v x +
            k ^ 2 * v x ^ (-2 : ℝ) * ‖∇ v x‖ ^ 4) / N) ∂μ :=
    integral_nonneg (quittnerSouplet_pointwise hN hφ0 hv hvpos a k)
  simp_rw [hpt_rewrite] at hint_nonneg
  rw [integral_add hm12345 hm6, integral_add hm1234 hm5, integral_add hm123 hm4,
    integral_add hm12 hm3, integral_add hm1 hm2,
    integral_const_mul, integral_const_mul, integral_const_mul,
    quittnerSouplet_ibp1 hφ hφc hv hvpos a,
    quittnerSouplet_ibp2 hφ hφc hv hvpos a,
    quittnerSouplet_ibp3 hφ hφc hv hvpos a k] at hint_nonneg
  set Ia := ∫ x, φ x * v x ^ (a - 2) * ‖∇ v x‖ ^ 4 ∂μ
  set Ja := ∫ x, φ x * v x ^ (a - 1) * ‖∇ v x‖ ^ 2 * Δ v x ∂μ
  set Ka := ∫ x, φ x * v x ^ a * (Δ v x) ^ 2 ∂μ
  set R1 := ∫ x, v x ^ a * ‖∇ v x‖ ^ 2 * Δ φ x ∂μ
  set R2 := ∫ x, v x ^ a * Δ v x * ⟪∇ v x, ∇ φ x⟫_ℝ ∂μ
  set R3 := ∫ x, v x ^ (a - 1) * ‖∇ v x‖ ^ 2 * ⟪∇ v x, ∇ φ x⟫_ℝ ∂μ
  have hcomb :
      -((-(N - 1) / N * k ^ 2 + (a - 1) * k - a * (a - 1) / 2) * Ia +
        ((N + 2) / N * k - 3 / 2 * a) * Ja + (-(N - 1) / N) * Ka) +
        ((1 / 2 : ℝ) * R1 + R2 + (a - k) * R3) =
      ((1 / 2 : ℝ) * R1 + a * R3 + a * (a - 1) / 2 * Ia + a / 2 * Ja) +
        (Ka + R2 + a * Ja) + (-k * R3 - k * (a - 1) * Ia - k * Ja) +
        (N - 1) / N * k ^ 2 * Ia + -(2 * k / N) * Ja + -1 / N * Ka := by
    field_simp [hNne]; ring
  linarith

end GlobalC3

section Main

private lemma grad_eq_sum_iteratedFDeriv_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (f : E → ℝ) (x : E) :
    ∇ f x = ∑ i, iteratedFDeriv ℝ 1 f x ![stdOrthonormalBasis ℝ E i] •
      stdOrthonormalBasis ℝ E i := by
  let b := stdOrthonormalBasis ℝ E
  rw [← b.sum_repr' (∇ f x)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : fderiv ℝ f x (b i) = iteratedFDeriv ℝ 1 f x ![b i] := by
    rw [iteratedFDeriv_one_apply]; rfl
  rw [real_inner_comm, grad_apply_eq_fderiv, h1]

private lemma laplacian_eq_sum_iteratedFDeriv_two {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (f : E → ℝ) (x : E) :
    Δ f x = ∑ i,
      iteratedFDeriv ℝ 2 f x ![stdOrthonormalBasis ℝ E i, stdOrthonormalBasis ℝ E i] := by
  rw [TauCeti.laplacian_eq_traceL_iteratedFDeriv]
  simp

private lemma tendsto_finset_sum_univ {ι G : Type*} [Fintype ι] [AddCommMonoid G]
    [TopologicalSpace G] [ContinuousAdd G] {f : ℕ → ι → G} {g : ι → G}
    (hf : ∀ i, Tendsto (fun n ↦ f n i) atTop (𝓝 (g i))) :
    Tendsto (fun n ↦ ∑ i, f n i) atTop (𝓝 (∑ i, g i)) := by
  classical
  have h : ∀ s : Finset ι, Tendsto (fun n ↦ ∑ i ∈ s, f n i) atTop (𝓝 (∑ i ∈ s, g i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact tendsto_const_nhds
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a).add ih
  exact h Finset.univ

/-- **Quittner--Souplet / Bidaut-Véron--Raoux Integral Bernstein Inequality.**
For an open set `Ω ⊆ E` in a finite-dimensional real inner product space of positive dimension,
a nonnegative compactly supported `C²` test function `φ` with `tsupport φ ⊆ Ω`, and a strictly
positive `C²` function `v` on `Ω`, for all real `a, k : ℝ`,
$$\alpha I_a + \beta J_a + \gamma K_a \le \frac{1}{2} \int v^a |\nabla v|^2 \Delta \varphi
  + \int v^a \Delta v \langle \nabla v, \nabla \varphi \rangle
  + (a - k) \int v^{a - 1} |\nabla v|^2 \langle \nabla v, \nabla \varphi \rangle.$$ -/
theorem quittnerSouplet_integral_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure]
    (hN : 0 < Module.finrank ℝ E)
    {Ω : Set E} (hΩ : IsOpen Ω)
    {φ v : E → ℝ} (hφ : ContDiff ℝ 2 φ) (hφ_cpt : HasCompactSupport φ)
    (hφ_supp : tsupport φ ⊆ Ω) (hφ_nonneg : ∀ x, 0 ≤ φ x)
    (hv : ContDiffOn ℝ 2 v Ω) (hv_pos : ∀ x ∈ Ω, 0 < v x)
    (a k : ℝ) :
    ((-(Module.finrank ℝ E - 1 : ℝ) / Module.finrank ℝ E * k ^ 2 +
          (a - 1) * k - a * (a - 1) / 2) *
        ∫ x, φ x * v x ^ (a - 2) * ‖∇ v x‖ ^ 4 ∂μ +
      ((Module.finrank ℝ E + 2 : ℝ) / Module.finrank ℝ E * k - 3 / 2 * a) *
        ∫ x, φ x * v x ^ (a - 1) * ‖∇ v x‖ ^ 2 * Δ v x ∂μ +
      (-(Module.finrank ℝ E - 1 : ℝ) / Module.finrank ℝ E) *
        ∫ x, φ x * v x ^ a * (Δ v x) ^ 2 ∂μ) ≤
      (1 / 2 : ℝ) * ∫ x, v x ^ a * ‖∇ v x‖ ^ 2 * Δ φ x ∂μ +
        ∫ x, v x ^ a * Δ v x * ⟪∇ v x, ∇ φ x⟫_ℝ ∂μ +
        (a - k) * ∫ x, v x ^ (a - 1) * ‖∇ v x‖ ^ 2 * ⟪∇ v x, ∇ φ x⟫_ℝ ∂μ := by
  -- Extend `v` smoothly and positively from a neighborhood of `tsupport φ` to all of `E`.
  obtain ⟨ψ, hψ_cd, hψ_rng, hψ_one, hψ_cpt, hψ_supp⟩ :=
    hφ_cpt.isCompact.exists_contDiff_cutoff hΩ hφ_supp
  set vExt : E → ℝ := fun x ↦ ψ x * v x + (1 - ψ x)
  have hvExt_c2 : ContDiff ℝ 2 vExt := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ Ω
    · have hψx : ContDiffAt ℝ 2 ψ x := (hψ_cd.of_le (by norm_num)).contDiffAt
      have hvx : ContDiffAt ℝ 2 v x := hv.contDiffAt (hΩ.mem_nhds hx)
      exact (hψx.mul hvx).add (contDiffAt_const.sub hψx)
    · have hnot : x ∉ tsupport ψ := fun h ↦ hx (hψ_supp h)
      have hev : vExt =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hnot] with y hy
        simp [vExt, hy]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hvExt_pos : ∀ x, 0 < vExt x := by
    intro x
    by_cases hx : x ∈ Ω
    · obtain ⟨h0, h1⟩ := hψ_rng ⟨x, rfl⟩
      rcases eq_or_lt_of_le h0 with hψ0 | hψ0
      · simp [vExt, ← hψ0]
      · exact add_pos_of_pos_of_nonneg (mul_pos hψ0 (hv_pos x hx)) (sub_nonneg.mpr h1)
    · have hnot : x ∉ tsupport ψ := fun h ↦ hx (hψ_supp h)
      have hψ0 : ψ x = 0 := image_eq_zero_of_notMem_tsupport hnot
      simp [vExt, hψ0]
  have hvExt_one : ∀ x ∉ tsupport ψ, vExt x = 1 := fun x hx ↦ by
    simp [vExt, image_eq_zero_of_notMem_tsupport hx]
  -- Global positive lower bound `c₀` and upper bound `M₀` for `vExt`.
  obtain ⟨c₀, hc₀, M₀, hMc⟩ : ∃ c₀ > 0, ∃ M₀ : ℝ, ∀ x, vExt x ∈ Icc c₀ M₀ := by
    by_cases hne : (tsupport ψ).Nonempty
    · obtain ⟨xmin, -, hxmin⟩ :=
        hψ_cpt.isCompact.exists_isMinOn hne hvExt_c2.continuous.continuousOn
      obtain ⟨xmax, -, hxmax⟩ :=
        hψ_cpt.isCompact.exists_isMaxOn hne hvExt_c2.continuous.continuousOn
      refine ⟨min (vExt xmin) 1, lt_min (hvExt_pos xmin) one_pos, max (vExt xmax) 1, fun x ↦ ?_⟩
      by_cases hx : x ∈ tsupport ψ
      · exact ⟨(min_le_left _ _).trans (hxmin hx), (hxmax hx).trans (le_max_left _ _)⟩
      · simp [hvExt_one x hx]
    · refine ⟨1, one_pos, 1, fun x ↦ ?_⟩
      have hx : x ∉ tsupport ψ := by rw [Set.not_nonempty_iff_eq_empty.mp hne]; simp
      simp [hvExt_one x hx]
  -- Smooth `w := vExt - 1` has compact support, so `vₙ := 1 + ρₙ ⋆ w` is `C^∞` in `[c₀, M₀]`.
  set w : E → ℝ := vExt - fun _ ↦ (1 : ℝ)
  have hw_c2 : ContDiff ℝ 2 w := hvExt_c2.sub contDiff_const
  have hw_cpt : HasCompactSupport w := by
    refine hψ_cpt.mono' fun x hx ↦ ?_
    by_contra hnot
    exact hx (by simp [w, hvExt_one x hnot])
  let ρ : ℕ → ContDiffBump (0 : E) := ContDiffBump.shrinking one_pos
  let vN : ℕ → E → ℝ := fun n x ↦
    1 + convolution ((ρ n).normed μ) w (ContinuousLinearMap.lsmul ℝ ℝ) μ x
  have hvN_conv_cd : ∀ n, ContDiff ℝ (⊤ : ℕ∞)
      (convolution ((ρ n).normed μ) w (ContinuousLinearMap.lsmul ℝ ℝ) μ) := fun n ↦
    (ρ n).hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      ((ρ n).contDiff_normed (n := (⊤ : ℕ∞))) hw_c2.continuous.locallyIntegrable
  have hvN_c3 : ∀ n, ContDiff ℝ 3 (vN n) := fun n ↦
    contDiff_const.add ((hvN_conv_cd n).of_le (by norm_num))
  have hvN_bounds : ∀ n x, vN n x ∈ Icc c₀ M₀ := fun n x ↦ by
    have hm := ContDiffBump.normed_convolution_mem_Icc (μ := μ) (a := c₀ - 1) (b := M₀ - 1) (ρ n)
      hw_c2.continuous.locallyIntegrable
      (.of_forall fun y ↦ ⟨sub_le_sub_right (hMc y).1 1, sub_le_sub_right (hMc y).2 1⟩) x
    exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
  have hvN_pos : ∀ n x, 0 < vN n x := fun n x ↦ lt_of_lt_of_le hc₀ (hvN_bounds n x).1
  -- Convergence of `vₙ`, `∇ vₙ`, `Δ vₙ` and uniform bounds on `E`.
  have hρ_lim : Tendsto (fun n ↦ (ρ n).rOut) atTop (𝓝 0) :=
    ContDiffBump.tendsto_rOut_shrinking one_pos
  have hvN_tend : ∀ x, Tendsto (fun n ↦ vN n x) atTop (𝓝 (vExt x)) := by
    intro x
    have hu := ContDiffBump.tendstoUniformly_normed_convolution (μ := μ) hρ_lim
      (hw_cpt.uniformContinuous_of_continuous hw_c2.continuous)
    simpa [vN, w] using (hu.tendsto_at x).const_add 1
  have hifd_eq : ∀ (n : ℕ) {j : ℕ} (hj : (j : ℕ∞) ≤ (2 : ℕ∞)) (hj0 : j ≠ 0),
      iteratedFDeriv ℝ j (vN n) =
        convolution ((ρ n).normed μ) (iteratedFDeriv ℝ j vExt)
          (ContinuousLinearMap.lsmul ℝ ℝ) μ := by
    intro n j hj hj0
    have h1 : iteratedFDeriv ℝ j (vN n) =
        iteratedFDeriv ℝ j
          (convolution ((ρ n).normed μ) w (ContinuousLinearMap.lsmul ℝ ℝ) μ) := by
      ext x m
      have hj' : (j : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := by exact_mod_cast le_top
      have hcd : ContDiff ℝ j
          (convolution ((ρ n).normed μ) w (ContinuousLinearMap.lsmul ℝ ℝ) μ) :=
        (hvN_conv_cd n).of_le hj'
      have hfn : vN n =
          (fun _ ↦ (1 : ℝ)) +
            convolution ((ρ n).normed μ) w (ContinuousLinearMap.lsmul ℝ ℝ) μ := rfl
      rw [hfn, iteratedFDeriv_add contDiff_const hcd, iteratedFDeriv_const_of_ne hj0]
      simp
    have hj2 : (j : WithTop ℕ∞) ≤ (2 : WithTop ℕ∞) := by exact_mod_cast hj
    have h2 : iteratedFDeriv ℝ j w = iteratedFDeriv ℝ j vExt := by
      ext x m
      have hfn : w = vExt - (fun _ ↦ (1 : ℝ)) := rfl
      rw [hfn, iteratedFDeriv_sub (hvExt_c2.of_le hj2) contDiff_const,
        iteratedFDeriv_const_of_ne hj0]
      simp
    rw [h1, ContDiffBump.iteratedFDeriv_normed_convolution hw_c2 (ρ n) hj2, h2]
  have hifd_cpt : ∀ (j : ℕ) (hj0 : j ≠ 0), HasCompactSupport (iteratedFDeriv ℝ j vExt) := by
    intro j hj0
    refine hψ_cpt.mono' fun x hx ↦ ?_
    by_contra hnot
    have hev : vExt =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hnot] with y hy
      simp [vExt, hy]
    exact hx (by rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds]; simp [iteratedFDeriv_const_of_ne hj0])
  have hifd_tend : ∀ {j : ℕ} (hj : j ≤ 2) (hj0 : j ≠ 0) (x : E),
      Tendsto (fun n ↦ iteratedFDeriv ℝ j (vN n) x) atTop (𝓝 (iteratedFDeriv ℝ j vExt x)) := by
    intro j hj hj0 x
    have hj' : (j : ℕ∞) ≤ (2 : ℕ∞) := by norm_cast
    simp_rw [hifd_eq _ hj' hj0]
    have hcont : Continuous (iteratedFDeriv ℝ j vExt) :=
      hvExt_c2.continuous_iteratedFDeriv (by norm_cast)
    have huc : UniformContinuous (iteratedFDeriv ℝ j vExt) :=
      (hifd_cpt j hj0).uniformContinuous_of_continuous hcont
    exact (ContDiffBump.tendstoUniformly_normed_convolution (μ := μ) hρ_lim huc).tendsto_at x
  have hifd_bound : ∀ {j : ℕ} (hj : j ≤ 2) (hj0 : j ≠ 0),
      ∃ C : ℝ, ∀ n x, ‖iteratedFDeriv ℝ j (vN n) x‖ ≤ C := by
    intro j hj hj0
    have hcont : Continuous (iteratedFDeriv ℝ j vExt) :=
      hvExt_c2.continuous_iteratedFDeriv (by norm_cast)
    obtain ⟨C, hC⟩ := (hifd_cpt j hj0).exists_bound_of_continuous hcont
    refine ⟨C, fun n x ↦ ?_⟩
    have hj' : (j : ℕ∞) ≤ (2 : ℕ∞) := by norm_cast
    rw [hifd_eq n hj' hj0]
    exact ContDiffBump.norm_normed_convolution_le (ρ n) (Eventually.of_forall hC) x
  obtain ⟨C1, hC1⟩ := hifd_bound (j := 1) (by decide) one_ne_zero
  obtain ⟨C2, hC2⟩ := hifd_bound (j := 2) le_rfl (by decide)
  have hgrad_tend : ∀ x, Tendsto (fun n ↦ ∇ (vN n) x) atTop (𝓝 (∇ vExt x)) := by
    intro x
    simp_rw [grad_eq_sum_iteratedFDeriv_one]
    refine tendsto_finset_sum_univ fun i ↦ ?_
    have hlim := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ E) ℝ
      ![stdOrthonormalBasis ℝ E i]).continuous.tendsto _).comp
      (hifd_tend (j := 1) (by decide) one_ne_zero x)
    exact hlim.smul_const _
  have hgrad_bound : ∃ G1 : ℝ, 0 ≤ G1 ∧ ∀ n x, ‖∇ (vN n) x‖ ≤ G1 := by
    let b := stdOrthonormalBasis ℝ E
    refine ⟨(Module.finrank ℝ E : ℝ) * max C1 0, mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _),
      fun n x ↦ ?_⟩
    rw [grad_eq_sum_iteratedFDeriv_one]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i : Fin (Module.finrank ℝ E),
          ‖iteratedFDeriv ℝ 1 (vN n) x ![b i] • b i‖
        = ∑ i : Fin (Module.finrank ℝ E), |iteratedFDeriv ℝ 1 (vN n) x ![b i]| := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [norm_smul, b.norm_eq_one, mul_one, Real.norm_eq_abs]
      _ ≤ ∑ _i : Fin (Module.finrank ℝ E), max C1 0 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hle : |iteratedFDeriv ℝ 1 (vN n) x ![b i]| ≤
              ‖iteratedFDeriv ℝ 1 (vN n) x‖ * ∏ _k : Fin 1, ‖(![b i] : Fin 1 → E) _k‖ := by
            rw [← Real.norm_eq_abs]
            exact ContinuousMultilinearMap.le_opNorm _ _
          have hprod : (∏ _k : Fin 1, ‖(![b i] : Fin 1 → E) _k‖) = 1 := by simp [b.norm_eq_one]
          rw [hprod, mul_one] at hle
          exact hle.trans ((hC1 n x).trans (le_max_left _ _))
      _ = (Module.finrank ℝ E : ℝ) * max C1 0 := by simp
  obtain ⟨G1, hG1_nonneg, hG1⟩ := hgrad_bound
  have hΔ_tend : ∀ x, Tendsto (fun n ↦ Δ (vN n) x) atTop (𝓝 (Δ vExt x)) := by
    intro x
    simp_rw [laplacian_eq_sum_iteratedFDeriv_two]
    refine tendsto_finset_sum_univ fun i ↦ ?_
    exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ
      ![stdOrthonormalBasis ℝ E i, stdOrthonormalBasis ℝ E i]).continuous.tendsto _).comp
      (hifd_tend (j := 2) le_rfl (by decide) x)
  have hΔ_bound : ∃ G2 : ℝ, 0 ≤ G2 ∧ ∀ n x, |Δ (vN n) x| ≤ G2 := by
    let b := stdOrthonormalBasis ℝ E
    refine ⟨(Module.finrank ℝ E : ℝ) * max C2 0, mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _),
      fun n x ↦ ?_⟩
    rw [laplacian_eq_sum_iteratedFDeriv_two]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i : Fin (Module.finrank ℝ E), |iteratedFDeriv ℝ 2 (vN n) x ![b i, b i]|
        ≤ ∑ _i : Fin (Module.finrank ℝ E), max C2 0 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hle : |iteratedFDeriv ℝ 2 (vN n) x ![b i, b i]| ≤
              ‖iteratedFDeriv ℝ 2 (vN n) x‖ * ∏ k : Fin 2, ‖(![b i, b i] : Fin 2 → E) k‖ := by
            rw [← Real.norm_eq_abs]
            exact ContinuousMultilinearMap.le_opNorm _ _
          have hprod : (∏ k : Fin 2, ‖(![b i, b i] : Fin 2 → E) k‖) = 1 := by
            simp [Fin.prod_univ_two, b.norm_eq_one]
          rw [hprod, mul_one] at hle
          exact hle.trans ((hC2 n x).trans (le_max_left _ _))
      _ = (Module.finrank ℝ E : ℝ) * max C2 0 := by simp
  obtain ⟨G2, hG2_nonneg, hG2⟩ := hΔ_bound
  -- Compact-support bounds for φ, ‖∇φ‖, |Δφ| on `K := tsupport φ`.
  have hgradφ_cont : Continuous (∇ φ) :=
    ((toDual ℝ E).symm.contDiff.comp (hφ.fderiv_right (m := 1) (by norm_num))).continuous
  have hgradφ_cpt : HasCompactSupport (∇ φ) := hasCompactSupport_grad_of hφ_cpt
  obtain ⟨B0, hB0⟩ := hφ_cpt.exists_bound_of_continuous hφ.continuous
  obtain ⟨B1, hB1⟩ := hgradφ_cpt.exists_bound_of_continuous hgradφ_cont
  obtain ⟨B2, hB2⟩ := hφ_cpt.laplacian.exists_bound_of_continuous hφ.continuous_laplacian
  set B : ℝ := max (max B0 B1) (max B2 0)
  have hB0' : ∀ x, |φ x| ≤ B := fun x ↦ (hB0 x).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hB1' : ∀ x, ‖∇ φ x‖ ≤ B := fun x ↦ (hB1 x).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hB2' : ∀ x, |Δ φ x| ≤ B := fun x ↦ (hB2 x).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hB_nn : 0 ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  -- Uniform rpow bound on `[c₀, M₀]`.
  have hrpow_bound : ∀ r : ℝ, ∃ Cr : ℝ, 0 ≤ Cr ∧ ∀ n x, |vN n x ^ r| ≤ Cr := fun r ↦ by
    refine ⟨max (c₀ ^ r) (M₀ ^ r), le_max_of_le_left (Real.rpow_nonneg hc₀.le r), fun n x ↦ ?_⟩
    rw [abs_of_pos (Real.rpow_pos_of_pos (hvN_pos n x) r)]
    rcases le_total 0 r with hr | hr
    · exact (Real.rpow_le_rpow (hvN_pos n x).le (hvN_bounds n x).2 hr).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_nonpos hc₀ (hvN_bounds n x).1 hr).trans (le_max_left _ _)
  obtain ⟨Ca, hCa_nn, hCa⟩ := hrpow_bound a
  obtain ⟨Ca1, hCa1_nn, hCa1⟩ := hrpow_bound (a - 1)
  obtain ⟨Ca2, hCa2_nn, hCa2⟩ := hrpow_bound (a - 2)
  have hK_int : Integrable (fun x ↦ (tsupport φ).indicator (fun _ ↦ (1 : ℝ)) x) μ :=
    (integrableOn_const (hs := hφ_cpt.isCompact.measure_lt_top.ne)).integrable_indicator
      hφ_cpt.isCompact.measurableSet
  -- Agreement of `vExt`, `∇ vExt`, `Δ vExt` with `v`, `∇ v`, `Δ v` on `tsupport φ`.
  have hv_on : ∀ x ∈ tsupport φ, vExt =ᶠ[𝓝 x] v := fun x hx ↦ by
    filter_upwards [mem_interior_iff_mem_nhds.mp (hψ_one hx)] with y hy
    have hψ1 : ψ y = 1 := hy
    simp [vExt, hψ1]
  have hval_on : ∀ x ∈ tsupport φ, vExt x = v x := fun x hx ↦ (hv_on x hx).eq_of_nhds
  have hgrad_on : ∀ x ∈ tsupport φ, ∇ vExt x = ∇ v x := fun x hx ↦ by
    simp [gradient, (hv_on x hx).fderiv_eq]
  have hΔ_on : ∀ x ∈ tsupport φ, Δ vExt x = Δ v x := fun x hx ↦
    laplacian_congr_nhds_local (hv_on x hx)
  -- Helper for DCT on any integrand supported in `tsupport φ`.
  have tendsto_int_tsupport :
      ∀ {F : ℕ → E → ℝ} {f fExt : E → ℝ} {Cbd : ℝ},
        (∀ n, Continuous (F n)) →
        0 ≤ Cbd →
        (∀ n x, x ∈ tsupport φ → |F n x| ≤ Cbd) →
        (∀ n x, x ∉ tsupport φ → F n x = 0) →
        (∀ x, x ∉ tsupport φ → f x = 0) →
        (∀ x, Tendsto (fun n ↦ F n x) atTop (𝓝 (fExt x))) →
        (∀ x ∈ tsupport φ, fExt x = f x) →
        Tendsto (fun n ↦ ∫ x, F n x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
    intro F f fExt Cbd hF_cont hCbd hF_bd hF_out hf_out hF_tend hf_eq
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ Cbd * (tsupport φ).indicator (fun _ ↦ 1) x)
      (fun n ↦ (hF_cont n).aestronglyMeasurable) (hK_int.const_mul Cbd)
      (fun n ↦ .of_forall fun x ↦ ?_) (.of_forall fun x ↦ ?_)
    · by_cases hx : x ∈ tsupport φ
      · simp [Set.indicator_of_mem hx, hF_bd n x hx]
      · simp [Set.indicator_of_notMem hx, hF_out n x hx]
    · by_cases hx : x ∈ tsupport φ
      · simpa [hf_eq x hx] using hF_tend x
      · simp [hF_out _ x hx, hf_out x hx]
  -- Continuity of `vN n ^ r` for DCT measurability.
  have hvN_rpow_cont : ∀ n (r : ℝ), Continuous (fun x ↦ vN n x ^ r) := fun n r ↦
    (hvN_c3 n).continuous.rpow (continuous_const (y := r)) fun x ↦ Or.inl (hvN_pos n x).ne'
  have hvN_grad_cont : ∀ n, Continuous (∇ (vN n)) := fun n ↦
    ((toDual ℝ E).symm.contDiff.comp ((hvN_c3 n).fderiv_right (m := 1) (by norm_num))).continuous
  have hvN_Δ_cont : ∀ n, Continuous (Δ (vN n)) := fun n ↦
    ((hvN_c3 n).of_le (by norm_num)).continuous_laplacian
  -- Pass each of the 6 integrals `n → ∞`.
  have t1 : Tendsto (fun n ↦ ∫ x, φ x * vN n x ^ (a - 2) * ‖∇ (vN n) x‖ ^ 4 ∂μ)
      atTop (𝓝 (∫ x, φ x * v x ^ (a - 2) * ‖∇ v x‖ ^ 4 ∂μ)) := by
    refine tendsto_int_tsupport
      (fExt := fun x ↦ φ x * vExt x ^ (a - 2) * ‖∇ vExt x‖ ^ 4)
      (Cbd := B * Ca2 * G1 ^ 4)
      (fun n ↦ (hφ.continuous.mul (hvN_rpow_cont n _)).mul ((hvN_grad_cont n).norm.pow 4))
      (by positivity)
      (fun n x _ ↦ ?_) (fun n x hx ↦ ?_) (fun x hx ↦ ?_) (fun x ↦ ?_) (fun x hx ↦ ?_)
    · calc |φ x * vN n x ^ (a - 2) * ‖∇ (vN n) x‖ ^ 4|
          = |φ x| * |vN n x ^ (a - 2)| * ‖∇ (vN n) x‖ ^ 4 := by
            rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (norm_nonneg _) 4)]
        _ ≤ B * Ca2 * G1 ^ 4 := by
            gcongr
            · exact hB0' x
            · exact hCa2 n x
            · exact hG1 n x
    · simp [image_eq_zero_of_notMem_tsupport hx]
    · simp [image_eq_zero_of_notMem_tsupport hx]
    · exact ((tendsto_const_nhds.mul
        ((hvN_tend x).rpow tendsto_const_nhds (Or.inl (hvExt_pos x).ne'))).mul
        (((hgrad_tend x).norm).pow 4))
    · simp [hval_on x hx, hgrad_on x hx]
  have t2 : Tendsto (fun n ↦ ∫ x, φ x * vN n x ^ (a - 1) * ‖∇ (vN n) x‖ ^ 2 * Δ (vN n) x ∂μ)
      atTop (𝓝 (∫ x, φ x * v x ^ (a - 1) * ‖∇ v x‖ ^ 2 * Δ v x ∂μ)) := by
    refine tendsto_int_tsupport
      (fExt := fun x ↦ φ x * vExt x ^ (a - 1) * ‖∇ vExt x‖ ^ 2 * Δ vExt x)
      (Cbd := B * Ca1 * G1 ^ 2 * G2)
      (fun n ↦ ((hφ.continuous.mul (hvN_rpow_cont n _)).mul ((hvN_grad_cont n).norm.pow 2)).mul
        (hvN_Δ_cont n))
      (by positivity)
      (fun n x _ ↦ ?_) (fun n x hx ↦ ?_) (fun x hx ↦ ?_) (fun x ↦ ?_) (fun x hx ↦ ?_)
    · calc |φ x * vN n x ^ (a - 1) * ‖∇ (vN n) x‖ ^ 2 * Δ (vN n) x|
          = |φ x| * |vN n x ^ (a - 1)| * ‖∇ (vN n) x‖ ^ 2 * |Δ (vN n) x| := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖∇ (vN n) x‖)]
        _ ≤ B * Ca1 * G1 ^ 2 * G2 := by
            gcongr
            · exact hB0' x
            · exact hCa1 n x
            · exact hG1 n x
            · exact hG2 n x
    · simp [image_eq_zero_of_notMem_tsupport hx]
    · simp [image_eq_zero_of_notMem_tsupport hx]
    · exact (((tendsto_const_nhds.mul
        ((hvN_tend x).rpow tendsto_const_nhds (Or.inl (hvExt_pos x).ne'))).mul
        (((hgrad_tend x).norm).pow 2)).mul (hΔ_tend x))
    · simp [hval_on x hx, hgrad_on x hx, hΔ_on x hx]
  have t3 : Tendsto (fun n ↦ ∫ x, φ x * vN n x ^ a * (Δ (vN n) x) ^ 2 ∂μ)
      atTop (𝓝 (∫ x, φ x * v x ^ a * (Δ v x) ^ 2 ∂μ)) := by
    refine tendsto_int_tsupport
      (fExt := fun x ↦ φ x * vExt x ^ a * (Δ vExt x) ^ 2)
      (Cbd := B * Ca * G2 ^ 2)
      (fun n ↦ (hφ.continuous.mul (hvN_rpow_cont n _)).mul ((hvN_Δ_cont n).pow 2))
      (by positivity)
      (fun n x _ ↦ ?_) (fun n x hx ↦ ?_) (fun x hx ↦ ?_) (fun x ↦ ?_) (fun x hx ↦ ?_)
    · calc |φ x * vN n x ^ a * (Δ (vN n) x) ^ 2|
          = |φ x| * |vN n x ^ a| * |Δ (vN n) x| ^ 2 := by
            rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (Δ (vN n) x)), sq_abs]
        _ ≤ B * Ca * G2 ^ 2 := by
            gcongr
            · exact hB0' x
            · exact hCa n x
            · exact hG2 n x
    · simp [image_eq_zero_of_notMem_tsupport hx]
    · simp [image_eq_zero_of_notMem_tsupport hx]
    · exact ((tendsto_const_nhds.mul
        ((hvN_tend x).rpow tendsto_const_nhds (Or.inl (hvExt_pos x).ne'))).mul
        ((hΔ_tend x).pow 2))
    · simp [hval_on x hx, hΔ_on x hx]
  have t4 : Tendsto (fun n ↦ ∫ x, vN n x ^ a * ‖∇ (vN n) x‖ ^ 2 * Δ φ x ∂μ)
      atTop (𝓝 (∫ x, v x ^ a * ‖∇ v x‖ ^ 2 * Δ φ x ∂μ)) := by
    refine tendsto_int_tsupport
      (fExt := fun x ↦ vExt x ^ a * ‖∇ vExt x‖ ^ 2 * Δ φ x)
      (Cbd := Ca * G1 ^ 2 * B)
      (fun n ↦ ((hvN_rpow_cont n _).mul ((hvN_grad_cont n).norm.pow 2)).mul hφ.continuous_laplacian)
      (by positivity)
      (fun n x _ ↦ ?_) (fun n x hx ↦ ?_) (fun x hx ↦ ?_) (fun x ↦ ?_) (fun x hx ↦ ?_)
    · calc |vN n x ^ a * ‖∇ (vN n) x‖ ^ 2 * Δ φ x|
          = |vN n x ^ a| * ‖∇ (vN n) x‖ ^ 2 * |Δ φ x| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖∇ (vN n) x‖)]
        _ ≤ Ca * G1 ^ 2 * B := by
            gcongr
            · exact hCa n x
            · exact hG1 n x
            · exact hB2' x
    · have hΔ0 : Δ φ x = 0 := image_eq_zero_of_notMem_tsupport
        fun h ↦ hx (TauCeti.tsupport_laplacian_subset φ h)
      simp [hΔ0]
    · have hΔ0 : Δ φ x = 0 := image_eq_zero_of_notMem_tsupport
        fun h ↦ hx (TauCeti.tsupport_laplacian_subset φ h)
      simp [hΔ0]
    · exact (((hvN_tend x).rpow tendsto_const_nhds (Or.inl (hvExt_pos x).ne')).mul
        (((hgrad_tend x).norm).pow 2)).mul tendsto_const_nhds
    · simp [hval_on x hx, hgrad_on x hx]
  have t5 : Tendsto (fun n ↦ ∫ x, vN n x ^ a * Δ (vN n) x * ⟪∇ (vN n) x, ∇ φ x⟫_ℝ ∂μ)
      atTop (𝓝 (∫ x, v x ^ a * Δ v x * ⟪∇ v x, ∇ φ x⟫_ℝ ∂μ)) := by
    refine tendsto_int_tsupport
      (fExt := fun x ↦ vExt x ^ a * Δ vExt x * ⟪∇ vExt x, ∇ φ x⟫_ℝ)
      (Cbd := Ca * G2 * (G1 * B))
      (fun n ↦ ((hvN_rpow_cont n _).mul (hvN_Δ_cont n)).mul ((hvN_grad_cont n).inner hgradφ_cont))
      (by positivity)
      (fun n x _ ↦ ?_) (fun n x hx ↦ ?_) (fun x hx ↦ ?_) (fun x ↦ ?_) (fun x hx ↦ ?_)
    · have hcs : |⟪∇ (vN n) x, ∇ φ x⟫_ℝ| ≤ G1 * B :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul (hG1 n x) (hB1' x) (norm_nonneg _) hG1_nonneg)
      calc |vN n x ^ a * Δ (vN n) x * ⟪∇ (vN n) x, ∇ φ x⟫_ℝ|
          = |vN n x ^ a| * |Δ (vN n) x| * |⟪∇ (vN n) x, ∇ φ x⟫_ℝ| := by simp [abs_mul]
        _ ≤ Ca * G2 * (G1 * B) := by
            gcongr
            · exact hCa n x
            · exact hG2 n x
    · have h0 : fderiv ℝ φ x = 0 := fderiv_of_notMem_tsupport ℝ hx
      simp [gradient, h0]
    · have h0 : fderiv ℝ φ x = 0 := fderiv_of_notMem_tsupport ℝ hx
      simp [gradient, h0]
    · exact (((hvN_tend x).rpow tendsto_const_nhds (Or.inl (hvExt_pos x).ne')).mul (hΔ_tend x)).mul
        ((hgrad_tend x).inner tendsto_const_nhds)
    · simp [hval_on x hx, hgrad_on x hx, hΔ_on x hx]
  have t6 : Tendsto (fun n ↦
      ∫ x, vN n x ^ (a - 1) * ‖∇ (vN n) x‖ ^ 2 * ⟪∇ (vN n) x, ∇ φ x⟫_ℝ ∂μ)
      atTop (𝓝 (∫ x, v x ^ (a - 1) * ‖∇ v x‖ ^ 2 * ⟪∇ v x, ∇ φ x⟫_ℝ ∂μ)) := by
    refine tendsto_int_tsupport
      (fExt := fun x ↦ vExt x ^ (a - 1) * ‖∇ vExt x‖ ^ 2 * ⟪∇ vExt x, ∇ φ x⟫_ℝ)
      (Cbd := Ca1 * G1 ^ 2 * (G1 * B))
      (fun n ↦ ((hvN_rpow_cont n _).mul ((hvN_grad_cont n).norm.pow 2)).mul
        ((hvN_grad_cont n).inner hgradφ_cont))
      (by positivity)
      (fun n x _ ↦ ?_) (fun n x hx ↦ ?_) (fun x hx ↦ ?_) (fun x ↦ ?_) (fun x hx ↦ ?_)
    · have hcs : |⟪∇ (vN n) x, ∇ φ x⟫_ℝ| ≤ G1 * B :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul (hG1 n x) (hB1' x) (norm_nonneg _) hG1_nonneg)
      calc |vN n x ^ (a - 1) * ‖∇ (vN n) x‖ ^ 2 * ⟪∇ (vN n) x, ∇ φ x⟫_ℝ|
          = |vN n x ^ (a - 1)| * ‖∇ (vN n) x‖ ^ 2 * |⟪∇ (vN n) x, ∇ φ x⟫_ℝ| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖∇ (vN n) x‖)]
        _ ≤ Ca1 * G1 ^ 2 * (G1 * B) := by
            gcongr
            · exact hCa1 n x
            · exact hG1 n x
    · have h0 : fderiv ℝ φ x = 0 := fderiv_of_notMem_tsupport ℝ hx
      simp [gradient, h0]
    · have h0 : fderiv ℝ φ x = 0 := fderiv_of_notMem_tsupport ℝ hx
      simp [gradient, h0]
    · exact (((hvN_tend x).rpow tendsto_const_nhds (Or.inl (hvExt_pos x).ne')).mul
        (((hgrad_tend x).norm).pow 2)).mul ((hgrad_tend x).inner tendsto_const_nhds)
    · simp [hval_on x hx, hgrad_on x hx]
  have hL : Tendsto (fun n ↦
      (-(Module.finrank ℝ E - 1 : ℝ) / Module.finrank ℝ E * k ^ 2 +
            (a - 1) * k - a * (a - 1) / 2) *
          ∫ x, φ x * vN n x ^ (a - 2) * ‖∇ (vN n) x‖ ^ 4 ∂μ +
        ((Module.finrank ℝ E + 2 : ℝ) / Module.finrank ℝ E * k - 3 / 2 * a) *
          ∫ x, φ x * vN n x ^ (a - 1) * ‖∇ (vN n) x‖ ^ 2 * Δ (vN n) x ∂μ +
        (-(Module.finrank ℝ E - 1 : ℝ) / Module.finrank ℝ E) *
          ∫ x, φ x * vN n x ^ a * (Δ (vN n) x) ^ 2 ∂μ)
      atTop (𝓝 (
        (-(Module.finrank ℝ E - 1 : ℝ) / Module.finrank ℝ E * k ^ 2 +
            (a - 1) * k - a * (a - 1) / 2) *
          ∫ x, φ x * v x ^ (a - 2) * ‖∇ v x‖ ^ 4 ∂μ +
        ((Module.finrank ℝ E + 2 : ℝ) / Module.finrank ℝ E * k - 3 / 2 * a) *
          ∫ x, φ x * v x ^ (a - 1) * ‖∇ v x‖ ^ 2 * Δ v x ∂μ +
        (-(Module.finrank ℝ E - 1 : ℝ) / Module.finrank ℝ E) *
          ∫ x, φ x * v x ^ a * (Δ v x) ^ 2 ∂μ)) :=
    ((t1.const_mul _).add (t2.const_mul _)).add (t3.const_mul _)
  have hR : Tendsto (fun n ↦
      (1 / 2 : ℝ) * ∫ x, vN n x ^ a * ‖∇ (vN n) x‖ ^ 2 * Δ φ x ∂μ +
        ∫ x, vN n x ^ a * Δ (vN n) x * ⟪∇ (vN n) x, ∇ φ x⟫_ℝ ∂μ +
        (a - k) * ∫ x, vN n x ^ (a - 1) * ‖∇ (vN n) x‖ ^ 2 * ⟪∇ (vN n) x, ∇ φ x⟫_ℝ ∂μ)
      atTop (𝓝 (
        (1 / 2 : ℝ) * ∫ x, v x ^ a * ‖∇ v x‖ ^ 2 * Δ φ x ∂μ +
          ∫ x, v x ^ a * Δ v x * ⟪∇ v x, ∇ φ x⟫_ℝ ∂μ +
          (a - k) * ∫ x, v x ^ (a - 1) * ‖∇ v x‖ ^ 2 * ⟪∇ v x, ∇ φ x⟫_ℝ ∂μ)) :=
    ((t4.const_mul _).add t5).add (t6.const_mul _)
  exact le_of_tendsto_of_tendsto hL hR
    (.of_forall fun n ↦ quittnerSouplet_integral_le_global_c3 hN hφ hφ_cpt hφ_nonneg
      (hvN_c3 n) (hvN_pos n) a k)

/-- Set-integral version of `quittnerSouplet_integral_le` over the domain `Ω`. -/
theorem quittnerSouplet_setIntegral_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure]
    (hN : 0 < Module.finrank ℝ E)
    {Ω : Set E} (hΩ : IsOpen Ω)
    {φ v : E → ℝ} (hφ : ContDiff ℝ 2 φ) (hφ_cpt : HasCompactSupport φ)
    (hφ_supp : tsupport φ ⊆ Ω) (hφ_nonneg : ∀ x, 0 ≤ φ x)
    (hv : ContDiffOn ℝ 2 v Ω) (hv_pos : ∀ x ∈ Ω, 0 < v x)
    (a k : ℝ) :
    ((-(Module.finrank ℝ E - 1 : ℝ) / Module.finrank ℝ E * k ^ 2 +
          (a - 1) * k - a * (a - 1) / 2) *
        ∫ x in Ω, φ x * v x ^ (a - 2) * ‖∇ v x‖ ^ 4 ∂μ +
      ((Module.finrank ℝ E + 2 : ℝ) / Module.finrank ℝ E * k - 3 / 2 * a) *
        ∫ x in Ω, φ x * v x ^ (a - 1) * ‖∇ v x‖ ^ 2 * Δ v x ∂μ +
      (-(Module.finrank ℝ E - 1 : ℝ) / Module.finrank ℝ E) *
        ∫ x in Ω, φ x * v x ^ a * (Δ v x) ^ 2 ∂μ) ≤
      (1 / 2 : ℝ) * ∫ x in Ω, v x ^ a * ‖∇ v x‖ ^ 2 * Δ φ x ∂μ +
        ∫ x in Ω, v x ^ a * Δ v x * ⟪∇ v x, ∇ φ x⟫_ℝ ∂μ +
        (a - k) * ∫ x in Ω, v x ^ (a - 1) * ‖∇ v x‖ ^ 2 * ⟪∇ v x, ∇ φ x⟫_ℝ ∂μ := by
  have h1 : ∀ {g : E → ℝ}, (∀ x ∉ Ω, φ x = 0 → g x = 0) →
      ∫ x in Ω, g x ∂μ = ∫ x, g x ∂μ := fun hg ↦
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
      hg x hx (image_eq_zero_of_notMem_tsupport fun h ↦ hx (hφ_supp h))
  have hs1 : ∫ x in Ω, φ x * v x ^ (a - 2) * ‖∇ v x‖ ^ 4 ∂μ =
      ∫ x, φ x * v x ^ (a - 2) * ‖∇ v x‖ ^ 4 ∂μ := h1 fun x _ h0 ↦ by simp [h0]
  have hs2 : ∫ x in Ω, φ x * v x ^ (a - 1) * ‖∇ v x‖ ^ 2 * Δ v x ∂μ =
      ∫ x, φ x * v x ^ (a - 1) * ‖∇ v x‖ ^ 2 * Δ v x ∂μ := h1 fun x _ h0 ↦ by simp [h0]
  have hs3 : ∫ x in Ω, φ x * v x ^ a * (Δ v x) ^ 2 ∂μ =
      ∫ x, φ x * v x ^ a * (Δ v x) ^ 2 ∂μ := h1 fun x _ h0 ↦ by simp [h0]
  have hs4 : ∫ x in Ω, v x ^ a * ‖∇ v x‖ ^ 2 * Δ φ x ∂μ =
      ∫ x, v x ^ a * ‖∇ v x‖ ^ 2 * Δ φ x ∂μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      have h0 : Δ φ x = 0 := image_eq_zero_of_notMem_tsupport
        fun h ↦ hx (hφ_supp (TauCeti.tsupport_laplacian_subset φ h))
      simp [h0]
  have hs5 : ∫ x in Ω, v x ^ a * Δ v x * ⟪∇ v x, ∇ φ x⟫_ℝ ∂μ =
      ∫ x, v x ^ a * Δ v x * ⟪∇ v x, ∇ φ x⟫_ℝ ∂μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      have h0 : fderiv ℝ φ x = 0 := fderiv_of_notMem_tsupport ℝ fun h ↦ hx (hφ_supp h)
      simp [gradient, h0]
  have hs6 : ∫ x in Ω, v x ^ (a - 1) * ‖∇ v x‖ ^ 2 * ⟪∇ v x, ∇ φ x⟫_ℝ ∂μ =
      ∫ x, v x ^ (a - 1) * ‖∇ v x‖ ^ 2 * ⟪∇ v x, ∇ φ x⟫_ℝ ∂μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      have h0 : fderiv ℝ φ x = 0 := fderiv_of_notMem_tsupport ℝ fun h ↦ hx (hφ_supp h)
      simp [gradient, h0]
  rw [hs1, hs2, hs3, hs4, hs5, hs6]
  exact quittnerSouplet_integral_le hN hΩ hφ hφ_cpt hφ_supp hφ_nonneg hv hv_pos a k

end Main

end InnerProductSpace
