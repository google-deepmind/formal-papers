/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.BallSchauderEstimate
public import TauCeti.Analysis.Normed.Operator.MethodOfContinuity

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.RingTheory.MvPolynomial.Basic
import TauCeti.Analysis.Normed.Operator.Basic
import TauCeti.Analysis.PDE.MaximumPrinciple.NonDivergence.Basic

/-!
# Linear Elliptic Dirichlet Solver on the Unit Ball

This module proves the Schauder existence and isomorphism theorem for second-order uniformly
elliptic linear Dirichlet problems on the unit ball `B₁ ⊆ ℝ^{n+1}` (`0 < α < 1`):

1. **Polynomial Laplacian surjectivity**: on the finite-dimensional space of real polynomials of
   total degree `≤ d`, the linear map `q ↦ Δ((‖x‖² - 1) q)` is injective by the non-divergence
   maximum principle (`eqOn_of_sum_mul_fderiv_fderiv_add_fderiv_sub_mul_eq_of_eqOn_frontier`) and
   polynomial identity on a sub-cube (`MvPolynomial.funext_set`), hence surjective.
2. **Landau polynomial approximation in `C^{0,α}(\overline{B₁})`**: every
   `f ∈ HolderSpace α (closedBall 0 1) ℝ` is the pointwise limit on `closedBall 0 1` of a
   uniformly `C^{0,α}`-bounded sequence of polynomials `P_m` built by convolving a compactly
   supported Lipschitz-cutoff extension of `f` with the Landau kernel `(1 - ‖z‖² / 16)^m`.
3. **Laplacian surjectivity and linear elliptic isomorphism**: combining (1), (2), the global
   `C^{2,α}` a priori estimate `exists_ballSchauder_zeroOrder_apriori`, and Arzelà–Ascoli
   compactness (`BallC2ZeroHolderSpace.exists_subseq_tendsto_of_norm_le`) yields surjectivity of
   `ballLaplacianZeroOpCLM`. The method of continuity
   (`ContinuousLinearMap.surjective_iff_of_forall_norm_le_lineMap`) together with
   `exists_ballSchauder_lineMap_apriori` then proves that every uniformly elliptic
   `ballEllipticZeroOpCLM hα1.le a b c` with `c ≤ 0` is a continuous linear isomorphism
   `BallC2ZeroHolderSpace α n ≃L[ℝ] HolderSpace α (closedBall 0 1) ℝ`, yielding unique solvability
   of both homogeneous and inhomogeneous Dirichlet problems on `B₁`.

## Main declarations

* `TauCeti.PDE.BallC2HolderSpace.ofContDiff`, `TauCeti.PDE.BallC2ZeroHolderSpace.ofContDiff`:
  embed globally `C³` functions on `ℝ^{n+1}` into `BallC2HolderSpace α n` and
  `BallC2ZeroHolderSpace α n`.
* `TauCeti.PDE.ballLaplacianZeroOpCLM_surjective`: surjectivity of `Δ` on
  `BallC2ZeroHolderSpace α n`.
* `TauCeti.PDE.ballEllipticZeroOpCLM_isInvertible`, `TauCeti.PDE.ballEllipticZeroOpEquiv`:
  continuous linear isomorphism for uniformly elliptic `L u = ∑ aᵢⱼ ∂ᵢ∂ⱼu + ∑ bᵢ ∂ᵢu + c u`
  with `c ≤ 0`.
* `TauCeti.PDE.existsUnique_ballElliptic_dirichlet`: unique `C^{2,α}(\overline{B₁})` solution
  to the inhomogeneous Dirichlet problem `L u = f` in `B₁`, `u = φ` on `∂B₁`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace TauCeti.PDE

/-! ### Section 1: Embedding Smooth Functions into `BallC2HolderSpace` -/

section SmoothEmbedding

variable {n : ℕ} {α : ℝ≥0}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

private theorem holderOnWith_of_contDiff_closedBall {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {g : E → Y} (hg : ContDiff ℝ 1 g) (hα1 : α ≤ 1) :
    ∃ K : ℝ≥0, HolderOnWith K α g (closedBall (0 : E) 1) := by
  have hcont : ContinuousOn (fun x => ‖_root_.fderiv ℝ g x‖) (closedBall (0 : E) 1) :=
    (hg.continuous_fderiv one_ne_zero).norm.continuousOn
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn hcont
  set C : ℝ := max M 0
  have hC0 : 0 ≤ C := le_max_right M 0
  have hbound : ∀ x ∈ closedBall (0 : E) 1, ‖_root_.fderiv ℝ g x‖ ≤ C := fun x hx => by
    have h1 := hM x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h1
    exact h1.trans (le_max_left M 0)
  have hlip : ∀ x ∈ closedBall (0 : E) 1, ∀ y ∈ closedBall (0 : E) 1,
      ‖g x - g y‖ ≤ C * ‖x - y‖ := fun x hx y hy => by
    let γ : ℝ → E := fun t => y + t • (x - y)
    have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ closedBall (0 : E) 1 := fun t ht => by
      have hconv := convex_closedBall (0 : E) (1 : ℝ)
      have hEq : γ t = (1 - t) • y + t • x := by simp only [γ]; module
      rw [hEq]
      exact hconv hy hx (by linarith [ht.2]) ht.1 (by ring)
    have hγ_diff : ∀ t : ℝ, HasDerivAt (g ∘ γ) (_root_.fderiv ℝ g (γ t) (x - y)) t := fun t => by
      have h1 : HasDerivAt γ (x - y) t := by
        have hsm := (hasDerivAt_id t).smul_const (x - y)
        rw [one_smul] at hsm
        exact hsm.const_add y
      exact (hg.differentiable one_ne_zero (γ t)).hasFDerivAt.comp_hasDerivAt t h1
    have hnorm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g ∘ γ)
      (f' := fun t => _root_.fderiv ℝ g (γ t) (x - y)) (C := C * ‖x - y‖)
      (fun t _ => (hγ_diff t).hasDerivWithinAt)
      (fun t ht => ((_root_.fderiv ℝ g (γ t)).le_opNorm (x - y)).trans
        (mul_le_mul_of_nonneg_right (hbound (γ t) (hγ_mem t ht)) (norm_nonneg _)))
      (convex_Icc 0 1) (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
    simpa [γ] using hnorm
  refine ⟨(2 * C).toNNReal, fun x hx y hy => ?_⟩
  have hxy2 : ‖x - y‖ ≤ 2 :=
    (norm_sub_le x y).trans
      (by linarith [mem_closedBall_zero_iff.1 hx, mem_closedBall_zero_iff.1 hy])
  have hrpow : ‖x - y‖ ≤ 2 * ‖x - y‖ ^ (α : ℝ) := by
    by_cases h0 : ‖x - y‖ = 0
    · rw [h0]; positivity
    · have hpos : 0 < ‖x - y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have hdiv_pos : 0 < ‖x - y‖ / 2 := by positivity
      have hdiv_le : ‖x - y‖ / 2 ≤ 1 := by linarith
      have h1 : (‖x - y‖ / 2) ^ (1 : ℝ) ≤ (‖x - y‖ / 2) ^ (α : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hdiv_pos hdiv_le (NNReal.coe_le_one.2 hα1)
      rw [Real.rpow_one] at h1
      have h2 : (‖x - y‖ / 2) ^ (α : ℝ) ≤ ‖x - y‖ ^ (α : ℝ) :=
        Real.rpow_le_rpow hdiv_pos.le (by linarith) α.coe_nonneg
      linarith
  have hle : ‖g x - g y‖ ≤ 2 * C * ‖x - y‖ ^ (α : ℝ) :=
    (hlip x hx y hy).trans ((mul_le_mul_of_nonneg_left hrpow hC0).trans (by ring_nf; rfl))
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) α.coe_nonneg,
    ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (by linarith),
    ← ENNReal.ofReal_mul (by linarith)]
  exact ENNReal.ofReal_le_ofReal hle

/-- Embed a globally `C³` function `u : E → ℝ` into `BallC2HolderSpace α n` (for `α ≤ 1`). -/
def BallC2HolderSpace.ofContDiff {u : E → ℝ} (hu : ContDiff ℝ 3 u) (hα1 : α ≤ 1) :
    BallC2HolderSpace α n := by
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  have hDu1 : ContDiff ℝ 1 (_root_.fderiv ℝ u) := by
    have h := hu.fderiv_right (m := 2) (by norm_num)
    exact h.of_le (by norm_num)
  have hD2u1 : ContDiff ℝ 1 (_root_.fderiv ℝ (_root_.fderiv ℝ u)) :=
    (hu.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) le_rfl
  let hK := holderOnWith_of_contDiff_closedBall hD2u1 hα1
  exact BallC2HolderSpace.mkOfData (α := α) (n := n) (K := hK.choose)
    hu.continuous.continuousOn hDu1.continuous.continuousOn hD2u1.continuous.continuousOn
    hK.choose_spec
    (fun x _ => (hu2.differentiable (by norm_num) x).hasFDerivAt)
    (fun x _ => (hDu1.differentiable one_ne_zero x).hasFDerivAt)

@[simp] theorem BallC2HolderSpace.ofContDiff_apply {u : E → ℝ} (hu : ContDiff ℝ 3 u)
    (hα1 : α ≤ 1) (x : closedBall (0 : E) 1) :
    BallC2HolderSpace.ofContDiff (α := α) hu hα1 x = u x := by
  unfold BallC2HolderSpace.ofContDiff
  exact BallC2HolderSpace.mkOfData_apply ..

@[simp] theorem BallC2HolderSpace.ofContDiff_fderivBCF {u : E → ℝ} (hu : ContDiff ℝ 3 u)
    (hα1 : α ≤ 1) (x : closedBall (0 : E) 1) :
    (BallC2HolderSpace.ofContDiff (α := α) hu hα1).fderivBCF x = _root_.fderiv ℝ u x := by
  unfold BallC2HolderSpace.ofContDiff
  exact BallC2HolderSpace.mkOfData_fderivBCF ..

@[simp] theorem BallC2HolderSpace.ofContDiff_secondFDeriv {u : E → ℝ} (hu : ContDiff ℝ 3 u)
    (hα1 : α ≤ 1) (x : closedBall (0 : E) 1) :
    (BallC2HolderSpace.ofContDiff (α := α) hu hα1).secondFDeriv x =
      _root_.fderiv ℝ (_root_.fderiv ℝ u) x := by
  unfold BallC2HolderSpace.ofContDiff
  exact BallC2HolderSpace.mkOfData_secondFDeriv ..

/-- Embed a globally `C³` function vanishing on `sphere 0 1` into `BallC2ZeroHolderSpace α n`. -/
def BallC2ZeroHolderSpace.ofContDiff {u : E → ℝ} (hu : ContDiff ℝ 3 u) (hα1 : α ≤ 1)
    (hbdry : ∀ x : E, ‖x‖ = 1 → u x = 0) : BallC2ZeroHolderSpace α n :=
  ⟨BallC2HolderSpace.ofContDiff hu hα1, fun x hx => by
    rw [BallC2HolderSpace.ofContDiff_apply]; exact hbdry x hx⟩

@[simp] theorem BallC2ZeroHolderSpace.ofContDiff_toBallC2 {u : E → ℝ} (hu : ContDiff ℝ 3 u)
    (hα1 : α ≤ 1) (hbdry : ∀ x : E, ‖x‖ = 1 → u x = 0) :
    (BallC2ZeroHolderSpace.ofContDiff (α := α) hu hα1 hbdry).toBallC2 =
      BallC2HolderSpace.ofContDiff hu hα1 := by
  unfold BallC2ZeroHolderSpace.ofContDiff; rfl

end SmoothEmbedding

/-! ### Section 2: Polynomial Laplacian Surjectivity on the Unit Ball -/

section PolynomialLaplacian

variable {n : ℕ} {α : ℝ≥0}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

private def polyEval (p : MvPolynomial (Fin (n + 1)) ℝ) (x : E) : ℝ :=
  MvPolynomial.eval (fun i => x i) p

private theorem polyEval_C (a : ℝ) (x : E) : polyEval (MvPolynomial.C a) x = a := by
  simp [polyEval]

private theorem polyEval_X (i : Fin (n + 1)) (x : E) : polyEval (MvPolynomial.X i) x = x i := by
  simp [polyEval]

private theorem polyEval_add (p q : MvPolynomial (Fin (n + 1)) ℝ) (x : E) :
    polyEval (p + q) x = polyEval p x + polyEval q x := by
  simp [polyEval]

private theorem polyEval_sub (p q : MvPolynomial (Fin (n + 1)) ℝ) (x : E) :
    polyEval (p - q) x = polyEval p x - polyEval q x := by
  simp [polyEval]

private theorem polyEval_mul (p q : MvPolynomial (Fin (n + 1)) ℝ) (x : E) :
    polyEval (p * q) x = polyEval p x * polyEval q x := by
  simp [polyEval]

private theorem polyEval_sum {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin (n + 1)) ℝ) (x : E) :
    polyEval (∑ k ∈ s, f k) x = ∑ k ∈ s, polyEval (f k) x := by
  simp [polyEval]

private theorem polyEval_prod {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin (n + 1)) ℝ) (x : E) :
    polyEval (∏ k ∈ s, f k) x = ∏ k ∈ s, polyEval (f k) x := by
  simp [polyEval]

private theorem contDiff_polyEval (p : MvPolynomial (Fin (n + 1)) ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (polyEval p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
      have h : polyEval (MvPolynomial.C a) = fun _ : E => a := funext (polyEval_C a)
      rw [h]; exact contDiff_const
  | add p q hp hq =>
      simpa only [show polyEval (p + q) = fun x => polyEval p x + polyEval q x from
        funext (polyEval_add p q)] using hp.add hq
  | mul_X p i hp =>
      have hXi : ContDiff ℝ (⊤ : ℕ∞) (fun x : E => x i) :=
        (EuclideanSpace.proj (𝕜 := ℝ) i : E →L[ℝ] ℝ).contDiff
      simpa only [show polyEval (p * MvPolynomial.X i) = fun x => polyEval p x * x i from
        funext fun x => by rw [polyEval_mul, polyEval_X]] using hp.mul hXi

private theorem hasFDerivAt_polyEval (p : MvPolynomial (Fin (n + 1)) ℝ) (x : E) :
    HasFDerivAt (polyEval p)
      (∑ i : Fin (n + 1),
        polyEval (MvPolynomial.pderiv i p) x • (EuclideanSpace.proj (𝕜 := ℝ) i : E →L[ℝ] ℝ)) x := by
  induction p using MvPolynomial.induction_on with
  | C a =>
      have h0 : (∑ i : Fin (n + 1), polyEval (MvPolynomial.pderiv i (MvPolynomial.C a)) x •
          (EuclideanSpace.proj (𝕜 := ℝ) i : E →L[ℝ] ℝ)) = 0 := by simp [polyEval]
      rw [h0]
      simpa [show polyEval (MvPolynomial.C a) = fun _ => a from funext (polyEval_C a)] using
        hasFDerivAt_const a x
  | add p q hp hq =>
      have hsum : (∑ i : Fin (n + 1), polyEval (MvPolynomial.pderiv i (p + q)) x •
          (EuclideanSpace.proj (𝕜 := ℝ) i : E →L[ℝ] ℝ)) =
          (∑ i, polyEval (MvPolynomial.pderiv i p) x •
            (EuclideanSpace.proj (𝕜 := ℝ) i : E →L[ℝ] ℝ)) +
          (∑ i, polyEval (MvPolynomial.pderiv i q) x •
            (EuclideanSpace.proj (𝕜 := ℝ) i : E →L[ℝ] ℝ)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_add, polyEval_add, add_smul]
      rw [hsum]
      have hfun : polyEval (p + q) = polyEval p + polyEval q := funext (polyEval_add p q)
      rw [hfun]
      exact hp.add hq
  | mul_X p j hp =>
      have hXj : HasFDerivAt (fun y : E => y j) (EuclideanSpace.proj (𝕜 := ℝ) j : E →L[ℝ] ℝ) x :=
        (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt
      have hmul := hp.mul hXj
      have hfun : polyEval (p * MvPolynomial.X j) = fun y => polyEval p y * y j :=
        funext fun y => by rw [polyEval_mul, polyEval_X]
      rw [hfun]
      convert hmul using 1
      ext v
      have hproj : ∀ i : Fin (n + 1), (EuclideanSpace.proj (𝕜 := ℝ) i : E →L[ℝ] ℝ) v = v i :=
        fun _ => rfl
      simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
        hproj, smul_eq_mul, FunLike.coe_add, Pi.add_apply, MvPolynomial.pderiv_mul,
        polyEval_add, polyEval_mul, polyEval_X]
      have hkr : ∑ i : Fin (n + 1),
          (polyEval (MvPolynomial.pderiv i p) x * x j +
            polyEval p x * polyEval (MvPolynomial.pderiv i (MvPolynomial.X j)) x) * v i =
          (∑ i, polyEval (MvPolynomial.pderiv i p) x * v i) * x j + polyEval p x * v j := by
        simp_rw [add_mul, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
        · rw [Finset.sum_eq_single j]
          · simp [polyEval]
          · intro i _ hij; simp [MvPolynomial.pderiv_X_of_ne (Ne.symm hij), polyEval]
          · intro hj; exact absurd (Finset.mem_univ j) hj
      rw [hkr]; ring

private theorem fderiv_polyEval_single (p : MvPolynomial (Fin (n + 1)) ℝ) (x : E)
    (i : Fin (n + 1)) :
    _root_.fderiv ℝ (polyEval p) x (EuclideanSpace.single i 1) =
      polyEval (MvPolynomial.pderiv i p) x := by
  rw [(hasFDerivAt_polyEval p x).fderiv]
  have hproj : ∀ j : Fin (n + 1),
      (EuclideanSpace.proj (𝕜 := ℝ) j : E →L[ℝ] ℝ) (EuclideanSpace.single i 1) =
        (EuclideanSpace.single i (1 : ℝ) : E) j := fun _ => rfl
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    hproj, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private theorem fderiv_fderiv_polyEval_single (p : MvPolynomial (Fin (n + 1)) ℝ) (x : E)
    (i j : Fin (n + 1)) :
    _root_.fderiv ℝ (_root_.fderiv ℝ (polyEval p)) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      polyEval (MvPolynomial.pderiv i (MvPolynomial.pderiv j p)) x := by
  have h1 : HasFDerivAt (fun y => _root_.fderiv ℝ (polyEval p) y (EuclideanSpace.single j 1))
      ((_root_.fderiv ℝ (_root_.fderiv ℝ (polyEval p)) x).flip (EuclideanSpace.single j 1)) x := by
    have hD1 : ContDiff ℝ (⊤ : ℕ∞) (_root_.fderiv ℝ (polyEval p)) :=
      (contDiff_polyEval p).fderiv_right (by simp)
    exact ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).hasFDerivAt.comp x
      (hD1.differentiable (by simp) x).hasFDerivAt)
  have hfun : (fun y => _root_.fderiv ℝ (polyEval p) y (EuclideanSpace.single j 1)) =
      polyEval (MvPolynomial.pderiv j p) :=
    funext fun y => fderiv_polyEval_single p y j
  rw [hfun] at h1
  have hEq := h1.fderiv
  have h2 := congrArg (fun L : E →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) hEq
  rw [fderiv_polyEval_single (MvPolynomial.pderiv j p) x i] at h2
  simpa only [ContinuousLinearMap.flip_apply] using h2.symm

private def ballQuad (n : ℕ) : MvPolynomial (Fin (n + 1)) ℝ :=
  (∑ i : Fin (n + 1), (MvPolynomial.X i) ^ 2) - 1

private theorem polyEval_ballQuad (x : E) : polyEval (ballQuad n) x = ‖x‖ ^ 2 - 1 := by
  rw [ballQuad, polyEval_sub, polyEval_sum, EuclideanSpace.norm_sq_eq]
  simp only [polyEval, map_pow, MvPolynomial.eval_X, map_one, Real.norm_eq_abs, sq_abs]

private def polyLap (p : MvPolynomial (Fin (n + 1)) ℝ) : MvPolynomial (Fin (n + 1)) ℝ :=
  ∑ i : Fin (n + 1), MvPolynomial.pderiv i (MvPolynomial.pderiv i p)

private theorem polyLap_add (p q : MvPolynomial (Fin (n + 1)) ℝ) :
    polyLap (p + q) = polyLap p + polyLap q := by
  simp only [polyLap, map_add, Finset.sum_add_distrib]

private theorem polyLap_smul (c : ℝ) (p : MvPolynomial (Fin (n + 1)) ℝ) :
    polyLap (c • p) = c • polyLap p := by
  simp only [polyLap, MvPolynomial.smul_eq_C_mul, MvPolynomial.pderiv_C_mul, Finset.mul_sum]

private theorem totalDegree_pderiv_le_sub (i : Fin (n + 1)) (p : MvPolynomial (Fin (n + 1)) ℝ) :
    (MvPolynomial.pderiv i p).totalDegree ≤ p.totalDegree - 1 := by
  rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
  intro m hm
  have hne : (MvPolynomial.pderiv i p).coeff m ≠ 0 := MvPolynomial.mem_support_iff.1 hm
  rw [MvPolynomial.coeff_pderiv] at hne
  have hm' : m + Finsupp.single i 1 ∈ p.support :=
    MvPolynomial.mem_support_iff.2 (left_ne_zero_of_mul hne)
  have hle : (m + Finsupp.single i 1).sum (fun _ e => e) ≤ p.totalDegree :=
    Finset.le_sup (f := fun s : Fin (n + 1) →₀ ℕ => s.sum fun _ e => e) hm'
  have hsum : (m + Finsupp.single i 1).sum (fun _ e => e) = m.sum (fun _ e => e) + 1 := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl]
  omega

private theorem totalDegree_ballQuad_le : (ballQuad n).totalDegree ≤ 2 := by
  rw [ballQuad, sub_eq_add_neg]
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by simp))
  rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
  intro m hm
  have hmem : m ∈ (Finset.univ : Finset (Fin (n + 1))).biUnion
      fun i => ((MvPolynomial.X i : MvPolynomial (Fin (n + 1)) ℝ) ^ 2).support :=
    MvPolynomial.support_sum hm
  rcases Finset.mem_biUnion.1 hmem with ⟨i, _, hmi⟩
  have hle : m.sum (fun _ e => e) ≤
      ((MvPolynomial.X i : MvPolynomial (Fin (n + 1)) ℝ) ^ 2).totalDegree :=
    Finset.le_sup (f := fun s : Fin (n + 1) →₀ ℕ => s.sum fun _ e => e) hmi
  exact hle.trans (by simp [MvPolynomial.totalDegree_X_pow])

private theorem totalDegree_polyLap_mul_ballQuad_le {d : ℕ}
    {q : MvPolynomial (Fin (n + 1)) ℝ} (hq : q.totalDegree ≤ d) :
    (polyLap (ballQuad n * q)).totalDegree ≤ d := by
  have hbq : (ballQuad n * q).totalDegree ≤ d + 2 :=
    (MvPolynomial.totalDegree_mul _ _).trans (by have := totalDegree_ballQuad_le (n := n); omega)
  rw [polyLap, MvPolynomial.totalDegree, Finset.sup_le_iff]
  intro m hm
  have hmem : m ∈ (Finset.univ : Finset (Fin (n + 1))).biUnion
      fun i => (MvPolynomial.pderiv i (MvPolynomial.pderiv i (ballQuad n * q))).support :=
    MvPolynomial.support_sum hm
  rcases Finset.mem_biUnion.1 hmem with ⟨i, _, hmi⟩
  have h1 : m.sum (fun _ e => e) ≤
      (MvPolynomial.pderiv i (MvPolynomial.pderiv i (ballQuad n * q))).totalDegree :=
    Finset.le_sup (f := fun s : Fin (n + 1) →₀ ℕ => s.sum fun _ e => e) hmi
  have h2 := totalDegree_pderiv_le_sub i (MvPolynomial.pderiv i (ballQuad n * q))
  have h3 := totalDegree_pderiv_le_sub i (ballQuad n * q)
  omega

private def polyLapBallQuadLM (n d : ℕ) :
    MvPolynomial.restrictTotalDegree (Fin (n + 1)) ℝ d →ₗ[ℝ]
      MvPolynomial.restrictTotalDegree (Fin (n + 1)) ℝ d where
  toFun q := ⟨polyLap (ballQuad n * q.val),
    (MvPolynomial.mem_restrictTotalDegree _ _ _).2
      (totalDegree_polyLap_mul_ballQuad_le
          ((MvPolynomial.mem_restrictTotalDegree _ _ _).1 q.property))⟩
  map_add' q₁ q₂ := Subtype.ext (by simp only [Submodule.coe_add, mul_add, polyLap_add])
  map_smul' c q := Subtype.ext (by simp only [SetLike.val_smul, mul_smul_comm, polyLap_smul]; rfl)

private theorem polyLapBallQuadLM_injective (d : ℕ) :
    Function.Injective (polyLapBallQuadLM n d) := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  have hlap : polyLap (ballQuad n * q.val) = 0 := congrArg Subtype.val hq
  let u : E → ℝ := polyEval (ballQuad n * q.val)
  have hu_cd : ContDiff ℝ (⊤ : ℕ∞) u := contDiff_polyEval (ballQuad n * q.val)
  have hu_zero : Set.EqOn u 0 (closedBall (0 : E) 1) := by
    refine eqOn_of_sum_mul_fderiv_fderiv_add_fderiv_sub_mul_eq_of_eqOn_frontier
      (isCompact_closedBall (0 : E) 1) (a := fun _ => (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ))
      (b := fun _ => 0) (c := fun _ => 0) (lam := 1) (β := 0) zero_lt_one
      (fun _ _ ξ => by
        rw [one_mul, Matrix.toQuadraticForm'_apply, Matrix.one_mulVec, EuclideanSpace.norm_sq_eq]
        simp [dotProduct, sq])
      (fun _ _ => by simp) (fun _ _ => le_rfl)
      hu_cd.continuous.continuousOn continuousOn_const
      (fun x _ => (hu_cd.of_le (by simp)).contDiffAt)
      (fun _ _ => contDiffAt_const)
      (fun x _ => by
        have hdiag : ∀ (v : E → ℝ) (i : Fin (n + 1)),
            (∑ j : Fin (n + 1), (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i j *
              _root_.fderiv ℝ (_root_.fderiv ℝ v) x
                (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) =
            _root_.fderiv ℝ (_root_.fderiv ℝ v) x
              (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := fun v i => by
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [Matrix.one_apply_ne (Ne.symm hji)]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        have hzero : ∀ i : Fin (n + 1),
            _root_.fderiv ℝ (_root_.fderiv ℝ (0 : E → ℝ)) x
              (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) = 0 := fun i => by
          have hf0 : _root_.fderiv ℝ (0 : E → ℝ) = 0 := by
            funext y; exact fderiv_const_apply (0 : ℝ)
          rw [hf0]
          have hf0' : _root_.fderiv ℝ (0 : E → E →L[ℝ] ℝ) x = 0 :=
            fderiv_const_apply (0 : E →L[ℝ] ℝ)
          rw [hf0']; rfl
        simp only [hdiag, hzero, map_zero, zero_mul, sub_zero, add_zero, Finset.sum_const_zero]
        have hsum : (∑ i : Fin (n + 1), _root_.fderiv ℝ (_root_.fderiv ℝ u) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) =
            polyEval (polyLap (ballQuad n * q.val)) x := by
          simp only [u, polyLap, polyEval_sum, fderiv_fderiv_polyEval_single]
        rw [hsum, hlap]; simp [polyEval])
      (fun x hx => by
        rw [frontier_closedBall (0 : E) one_ne_zero, mem_sphere_zero_iff_norm] at hx
        simp only [u, polyEval_mul, polyEval_ballQuad, hx, one_pow, sub_self, zero_mul,
          Pi.zero_apply])
  have hq_ball : ∀ x ∈ ball (0 : E) 1, polyEval q.val x = 0 := fun x hx => by
    have h0 : polyEval (ballQuad n * q.val) x = 0 := hu_zero (ball_subset_closedBall hx)
    rw [polyEval_mul, polyEval_ballQuad] at h0
    have hne : ‖x‖ ^ 2 - 1 ≠ 0 := by
      have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.1 hx
      nlinarith [norm_nonneg x]
    exact (mul_eq_zero.1 h0).resolve_left hne
  set c : ℝ := 1 / ((n : ℝ) + 2)
  have hc_pos : 0 < c := by positivity
  have hq_zero : q.val = 0 := by
    refine MvPolynomial.funext_set (fun _ => Ioo (-c) c)
      (fun _ => Set.Ioo_infinite (by linarith)) fun v hv => ?_
    have hx_mem : (WithLp.toLp 2 v : E) ∈ ball (0 : E) 1 := by
      rw [mem_ball_zero_iff]
      have hsq : ‖(WithLp.toLp 2 v : E)‖ ^ 2 < 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hterm : ∀ i : Fin (n + 1), ‖v i‖ ^ 2 ≤ c ^ 2 := fun i => by
          have hi : v i ∈ Ioo (-c) c := hv i (Set.mem_univ i)
          rw [Real.norm_eq_abs, sq_abs]
          nlinarith [hi.1, hi.2]
        calc ∑ i : Fin (n + 1), ‖v i‖ ^ 2 ≤ ∑ _i : Fin (n + 1), c ^ 2 :=
              Finset.sum_le_sum fun i _ => hterm i
          _ = ((n : ℝ) + 1) * c ^ 2 := by simp
          _ < 1 := by
              have hden : (0 : ℝ) < ((n : ℝ) + 2) ^ 2 := by positivity
              have hlt : (n : ℝ) + 1 < ((n : ℝ) + 2) ^ 2 := by
                nlinarith [Nat.cast_nonneg (α := ℝ) n]
              calc ((n : ℝ) + 1) * c ^ 2 = ((n : ℝ) + 1) / ((n : ℝ) + 2) ^ 2 := by
                    simp only [c, div_pow, one_pow]; ring
                _ < 1 := (div_lt_one hden).2 hlt
      nlinarith [norm_nonneg (WithLp.toLp 2 v : E)]
    simpa [polyEval] using hq_ball (WithLp.toLp 2 v) hx_mem
  exact Subtype.ext hq_zero

private theorem exists_poly_laplacian_eq (hα1 : α ≤ 1) (p : MvPolynomial (Fin (n + 1)) ℝ) :
    ∃ u : BallC2ZeroHolderSpace α n,
      ∀ x : closedBall (0 : E) 1, ballLaplacianZeroOpCLM hα1 u x = polyEval p x := by
  have hsurj :=
    LinearMap.surjective_of_injective (polyLapBallQuadLM_injective (n := n) p.totalDegree)
  obtain ⟨q, hq⟩ := hsurj ⟨p, (MvPolynomial.mem_restrictTotalDegree _ _ _).2 le_rfl⟩
  have hlap : polyLap (ballQuad n * q.val) = p := congrArg Subtype.val hq
  let f : E → ℝ := polyEval (ballQuad n * q.val)
  have hf_cd : ContDiff ℝ 3 f := (contDiff_polyEval _).of_le (by simp)
  have hf_bdry : ∀ x : E, ‖x‖ = 1 → f x = 0 := fun x hx => by
    simp only [f, polyEval_mul, polyEval_ballQuad, hx, one_pow, sub_self, zero_mul]
  refine ⟨BallC2ZeroHolderSpace.ofContDiff hf_cd hα1 hf_bdry, fun x => ?_⟩
  rw [ballLaplacianZeroOpCLM_apply, BallC2ZeroHolderSpace.ofContDiff_toBallC2]
  simp only [BallC2HolderSpace.ofContDiff_secondFDeriv, f, fderiv_fderiv_polyEval_single]
  rw [← polyEval_sum, ← polyLap, hlap]

end PolynomialLaplacian

/-! ### Section 3: Landau Polynomial Kernel Approximation in `C^{0,α}(\overline{B₁})` -/

section LandauKernel

variable {n : ℕ} {α : ℝ≥0}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

private def landauCutoff (y : E) : ℝ := max 0 (min 1 (3 - ‖y‖))

private theorem landauCutoff_nonneg (y : E) : 0 ≤ landauCutoff y := le_max_left _ _

private theorem landauCutoff_le_one (y : E) : landauCutoff y ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private theorem landauCutoff_eq_one {y : E} (hy : ‖y‖ ≤ 2) : landauCutoff y = 1 := by
  unfold landauCutoff
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

private theorem landauCutoff_eq_zero {y : E} (hy : 3 ≤ ‖y‖) : landauCutoff y = 0 := by
  unfold landauCutoff
  rw [min_eq_right (by linarith), max_eq_left (by linarith)]

private theorem continuous_landauCutoff : Continuous (landauCutoff (n := n)) :=
  continuous_const.max (continuous_const.min (continuous_const.sub continuous_norm))

private theorem abs_landauCutoff_sub_le (x y : E) :
    |landauCutoff x - landauCutoff y| ≤ ‖x - y‖ := by
  have h1 : ∀ a b : ℝ, |min 1 a - min 1 b| ≤ |a - b| := fun a b => by
    rcases le_total 1 a with ha | ha <;> rcases le_total 1 b with hb | hb <;>
      simp [ha, hb, abs_le] <;>
      constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]
  have h2 : ∀ a b : ℝ, |max 0 a - max 0 b| ≤ |a - b| := fun a b => by
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb <;>
      simp [ha, hb, abs_le] <;>
      constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]
  calc |landauCutoff x - landauCutoff y|
      ≤ |min 1 (3 - ‖x‖) - min 1 (3 - ‖y‖)| := h2 _ _
    _ ≤ |(3 - ‖x‖) - (3 - ‖y‖)| := h1 _ _
    _ = |‖y‖ - ‖x‖| := by ring_nf
    _ = |‖x‖ - ‖y‖| := abs_sub_comm _ _
    _ ≤ ‖x - y‖ := abs_norm_sub_norm_le x y

private theorem abs_landauCutoff_sub_le_rpow (hα1 : α ≤ 1) (x y : E) :
    |landauCutoff x - landauCutoff y| ≤ ‖x - y‖ ^ (α : ℝ) := by
  by_cases h1 : ‖x - y‖ ≤ 1
  · refine (abs_landauCutoff_sub_le x y).trans ?_
    have hr := Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg (x - y)) h1 α.coe_nonneg
      (show (α : ℝ) ≤ (1 : ℝ) by exact_mod_cast hα1)
    rwa [Real.rpow_one] at hr
  · have hge : 1 ≤ ‖x - y‖ := (not_le.1 h1).le
    have hdiff : |landauCutoff x - landauCutoff y| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [landauCutoff_nonneg x, landauCutoff_le_one x,
        landauCutoff_nonneg y, landauCutoff_le_one y]
    exact hdiff.trans (Real.one_le_rpow hge α.coe_nonneg)

private def landauExt (f : HolderSpace α (closedBall (0 : E) 1) ℝ) (y : E) : ℝ :=
  landauCutoff y * f (projClosedBall y)

private theorem continuous_landauExt (f : HolderSpace α (closedBall (0 : E) 1) ℝ) :
    Continuous (landauExt f) :=
  continuous_landauCutoff.mul (f.continuous.comp continuous_projClosedBall)

private theorem landauExt_of_mem (f : HolderSpace α (closedBall (0 : E) 1) ℝ)
    {x : E} (hx : x ∈ closedBall (0 : E) 1) :
    landauExt f x = f ⟨x, hx⟩ := by
  unfold landauExt
  rw [landauCutoff_eq_one ((mem_closedBall_zero_iff.1 hx).trans (by norm_num)), one_mul]
  congr 1
  exact Subtype.ext (projClosedBallVal_of_mem hx)

private theorem abs_landauExt_le (f : HolderSpace α (closedBall (0 : E) 1) ℝ) (y : E) :
    |landauExt f y| ≤ ‖f‖ := by
  unfold landauExt
  rw [abs_mul, abs_of_nonneg (landauCutoff_nonneg y)]
  have hf : |f (projClosedBall y)| ≤ ‖f‖ := by
    rw [← HolderSpace.toBoundedContinuousFunction_apply, ← Real.norm_eq_abs]
    exact (f.toBoundedContinuousFunction.norm_coe_le_norm _).trans
      (HolderSpace.norm_toBoundedContinuousFunction_le f)
  calc landauCutoff y * |f (projClosedBall y)| ≤ 1 * ‖f‖ :=
        mul_le_mul (landauCutoff_le_one y) hf (abs_nonneg _) zero_le_one
    _ = ‖f‖ := one_mul _

private theorem abs_landauExt_sub_le (hα1 : α ≤ 1)
    (f : HolderSpace α (closedBall (0 : E) 1) ℝ) (x y : E) :
    |landauExt f x - landauExt f y| ≤ 2 * ‖f‖ * ‖x - y‖ ^ (α : ℝ) := by
  have hsplit : landauExt f x - landauExt f y =
      (landauCutoff x - landauCutoff y) * f (projClosedBall x) +
      landauCutoff y * (f (projClosedBall x) - f (projClosedBall y)) := by
    unfold landauExt; ring
  rw [hsplit]
  have hfx : |f (projClosedBall x)| ≤ ‖f‖ := by
    rw [← HolderSpace.toBoundedContinuousFunction_apply, ← Real.norm_eq_abs]
    exact (f.toBoundedContinuousFunction.norm_coe_le_norm _).trans
      (HolderSpace.norm_toBoundedContinuousFunction_le f)
  have hfxy : |f (projClosedBall x) - f (projClosedBall y)| ≤ ‖f‖ * ‖x - y‖ ^ (α : ℝ) := by
    have h1 := f.holderWith_nnnorm.dist_le (projClosedBall x) (projClosedBall y)
    rw [Real.dist_eq, coe_nnNorm] at h1
    have hp := projClosedBall_lipschitz.dist_le_mul x y
    rw [NNReal.coe_one, one_mul, dist_eq_norm] at hp
    exact h1.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow dist_nonneg hp α.coe_nonneg) (norm_nonneg f))
  have hA : |(landauCutoff x - landauCutoff y) * f (projClosedBall x)| ≤
      ‖f‖ * ‖x - y‖ ^ (α : ℝ) := by
    rw [abs_mul, mul_comm ‖f‖]
    exact mul_le_mul (abs_landauCutoff_sub_le_rpow hα1 x y) hfx (abs_nonneg _)
      (Real.rpow_nonneg (norm_nonneg _) _)
  have hB : |landauCutoff y * (f (projClosedBall x) - f (projClosedBall y))| ≤
      ‖f‖ * ‖x - y‖ ^ (α : ℝ) := by
    rw [abs_mul, abs_of_nonneg (landauCutoff_nonneg y)]
    calc landauCutoff y * |f (projClosedBall x) - f (projClosedBall y)|
        ≤ 1 * (‖f‖ * ‖x - y‖ ^ (α : ℝ)) :=
          mul_le_mul (landauCutoff_le_one y) hfxy (abs_nonneg _) zero_le_one
      _ = ‖f‖ * ‖x - y‖ ^ (α : ℝ) := one_mul _
  exact (abs_add_le _ _).trans (by linarith)

private def landauKer (m : ℕ) (z : E) : ℝ := (1 - ‖z‖ ^ 2 / 16) ^ m

private theorem continuous_landauKer (m : ℕ) : Continuous (landauKer (n := n) m) :=
  ((continuous_const.sub ((continuous_norm.pow 2).div_const 16))).pow m

private theorem landauKer_nonneg (m : ℕ) {z : E} (hz : z ∈ closedBall (0 : E) 4) :
    0 ≤ landauKer m z := by
  unfold landauKer
  have hz4 : ‖z‖ ≤ 4 := mem_closedBall_zero_iff.1 hz
  exact pow_nonneg (by nlinarith [norm_nonneg z]) m

private def landauNorm (n m : ℕ) : ℝ :=
  ∫ z in closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 4, landauKer (n := n) m z

private theorem landauNorm_ge_of_ball (m : ℕ) {r : ℝ} (hr0 : 0 < r) (hr4 : r ≤ 4) :
    (1 - r ^ 2 / 16) ^ m * (volume (closedBall (0 : E) r)).toReal ≤ landauNorm n m := by
  have hsub : closedBall (0 : E) r ⊆ closedBall (0 : E) 4 := closedBall_subset_closedBall hr4
  have hint4 : IntegrableOn (landauKer (n := n) m) (closedBall (0 : E) 4) volume :=
    (continuous_landauKer m).continuousOn.integrableOn_compact (isCompact_closedBall 0 4)
  have hintr : IntegrableOn (landauKer (n := n) m) (closedBall (0 : E) r) volume :=
    hint4.mono_set hsub
  have hconst_int : IntegrableOn (fun _ : E => (1 - r ^ 2 / 16) ^ m)
      (closedBall (0 : E) r) volume :=
    integrableOn_const (measure_closedBall_lt_top.ne)
  have h1 : (1 - r ^ 2 / 16) ^ m * (volume (closedBall (0 : E) r)).toReal =
      ∫ _z in closedBall (0 : E) r, (1 - r ^ 2 / 16) ^ m := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
  have h2 : ∫ _z in closedBall (0 : E) r, (1 - r ^ 2 / 16) ^ m ≤
      ∫ z in closedBall (0 : E) r, landauKer m z := by
    refine setIntegral_mono_on hconst_int hintr measurableSet_closedBall fun z hz => ?_
    have hzr : ‖z‖ ≤ r := mem_closedBall_zero_iff.1 hz
    exact pow_le_pow_left₀ (by nlinarith) (by nlinarith [norm_nonneg z]) m
  have h3 : ∫ z in closedBall (0 : E) r, landauKer m z ≤
      ∫ z in closedBall (0 : E) 4, landauKer m z :=
    setIntegral_mono_set hint4
      ((ae_restrict_iff' measurableSet_closedBall).2 (Eventually.of_forall fun z hz =>
        landauKer_nonneg m hz))
      (Eventually.of_forall hsub)
  exact (h1.trans_le h2).trans h3

private theorem landauNorm_pos (n m : ℕ) : 0 < landauNorm n m := by
  have hge := landauNorm_ge_of_ball (n := n) m (r := 2) two_pos (by norm_num)
  have hvol : 0 < (volume (closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 2)).toReal :=
    ENNReal.toReal_pos
      (measure_closedBall_pos volume (0 : EuclideanSpace ℝ (Fin (n + 1))) two_pos).ne'
      measure_closedBall_lt_top.ne
  have hpow : (0 : ℝ) < (1 - (2 : ℝ) ^ 2 / 16) ^ m := by positivity
  exact (mul_pos hpow hvol).trans_le hge

private def landauPolyVal (f : HolderSpace α (closedBall (0 : E) 1) ℝ) (m : ℕ) (x : E) : ℝ :=
  (landauNorm n m)⁻¹ * ∫ y in closedBall (0 : E) 3, landauKer m (x - y) * landauExt f y

private theorem landauPolyVal_eq_shift (f : HolderSpace α (closedBall (0 : E) 1) ℝ) (m : ℕ)
    {x : E} (hx : x ∈ closedBall (0 : E) 1) :
    landauPolyVal f m x =
      (landauNorm n m)⁻¹ * ∫ z in closedBall (0 : E) 4, landauKer m z * landauExt f (x + z) := by
  unfold landauPolyVal
  congr 1
  have hsub : closedBall (0 : E) 3 ⊆ closedBall x 4 := fun y hy => by
    rw [mem_closedBall, dist_eq_norm]
    have h1 : ‖y‖ ≤ 3 := mem_closedBall_zero_iff.1 hy
    have h2 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.1 hx
    exact (norm_sub_le y x).trans (by linarith)
  have hEq1 : ∫ y in closedBall (0 : E) 3, landauKer m (x - y) * landauExt f y =
      ∫ y in closedBall x 4, landauKer m (x - y) * landauExt f y :=
    (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_closedBall hsub fun y hy => by
      have hy3 : 3 < ‖y‖ := by
        by_contra h
        exact hy.2 (mem_closedBall_zero_iff.2 (not_lt.1 h))
      simp [landauExt, landauCutoff_eq_zero hy3.le]).symm
  rw [hEq1, ← integral_indicator measurableSet_closedBall,
    ← integral_indicator measurableSet_closedBall,
    ← integral_add_left_eq_self (μ := volume)
      (fun y => (closedBall x 4).indicator (fun w => landauKer m (x - w) * landauExt f w) y) x]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ closedBall (0 : E) 4
  · have hxz : x + z ∈ closedBall x 4 := by
      simpa [mem_closedBall, dist_eq_norm] using mem_closedBall_zero_iff.1 hz
    dsimp only
    rw [Set.indicator_of_mem hxz, Set.indicator_of_mem hz]
    simp [landauKer]
  · have hxz : x + z ∉ closedBall x 4 := by
      simpa [mem_closedBall, dist_eq_norm] using mt mem_closedBall_zero_iff.2 hz
    dsimp only
    rw [Set.indicator_of_notMem hxz, Set.indicator_of_notMem hz]

private theorem exists_mvPoly_landauPolyVal (f : HolderSpace α (closedBall (0 : E) 1) ℝ) (m : ℕ) :
    ∃ p : MvPolynomial (Fin (n + 1)) ℝ, ∀ x : E, landauPolyVal f m x = polyEval p x := by
  let ι := Option (Fin (n + 1) ⊕ Fin (n + 1))
  let c₁ : ι → E → ℝ := fun a y => match a with
    | none => 1 - ‖y‖ ^ 2 / 16
    | some (Sum.inl i) => y i / 8
    | some (Sum.inr _) => -(16⁻¹ : ℝ)
  let q₁ : ι → MvPolynomial (Fin (n + 1)) ℝ := fun a => match a with
    | none => 1
    | some (Sum.inl i) => MvPolynomial.X i
    | some (Sum.inr i) => (MvPolynomial.X i) ^ 2
  have hc₁_cont : ∀ a : ι, Continuous (c₁ a) := fun a => by
    cases a with
    | none => exact continuous_const.sub ((continuous_norm.pow 2).div_const 16)
    | some s => cases s with
      | inl i => exact (EuclideanSpace.proj i).continuous.div_const 8
      | inr _ => exact continuous_const
  have hker1 : ∀ x y : E, 1 - ‖x - y‖ ^ 2 / 16 = ∑ a : ι, c₁ a y * polyEval (q₁ a) x := by
    intro x y
    rw [Fintype.sum_option, Fintype.sum_sum_type]
    have hnorm : ‖x - y‖ ^ 2 = ∑ i : Fin (n + 1), (x i - y i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Real.norm_eq_abs, sq_abs]
    have hynorm : ‖y‖ ^ 2 = ∑ i : Fin (n + 1), (y i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Real.norm_eq_abs, sq_abs]
    simp only [c₁, q₁, polyEval, map_one, MvPolynomial.eval_X, map_pow, mul_one, hnorm, hynorm]
    rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
    have hEq : ∑ i : Fin (n + 1), (y i / 8 * x i + -(16⁻¹ : ℝ) * x i ^ 2) =
        ∑ i : Fin (n + 1), ((y i) ^ 2 / 16 - (x i - y i) ^ 2 / 16) :=
      Finset.sum_congr rfl fun i _ => by ring
    rw [hEq, Finset.sum_sub_distrib]
    ring
  have hkerm : ∀ x y : E, landauKer m (x - y) =
      ∑ τ : Fin m → ι, (∏ k : Fin m, c₁ (τ k) y) * polyEval (∏ k : Fin m, q₁ (τ k)) x := by
    intro x y
    rw [landauKer, hker1 x y, Fintype.sum_pow]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Finset.prod_mul_distrib, polyEval_prod]
  let coeffFn : (Fin m → ι) → ℝ := fun τ =>
    (landauNorm n m)⁻¹ * ∫ y in closedBall (0 : E) 3, (∏ k : Fin m, c₁ (τ k) y) * landauExt f y
  refine ⟨∑ τ : Fin m → ι, MvPolynomial.C (coeffFn τ) * ∏ k : Fin m, q₁ (τ k), fun x => ?_⟩
  rw [landauPolyVal, polyEval_sum]
  have hfun : (fun y => landauKer m (x - y) * landauExt f y) =
      fun y => ∑ τ : Fin m → ι,
        ((∏ k : Fin m, c₁ (τ k) y) * landauExt f y) * polyEval (∏ k : Fin m, q₁ (τ k)) x :=
    funext fun y => by
      rw [hkerm x y, Finset.sum_mul]
      refine Finset.sum_congr rfl fun τ _ => by ring
  rw [hfun, integral_finsetSum]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [integral_mul_const, polyEval_mul, polyEval_C]
    simp only [coeffFn]; ring
  · intro τ _
    have hcont : Continuous fun y =>
        ((∏ k : Fin m, c₁ (τ k) y) * landauExt f y) * polyEval (∏ k : Fin m, q₁ (τ k)) x :=
      ((continuous_finsetProd _ fun k _ => hc₁_cont (τ k)).mul (continuous_landauExt f)).mul
        continuous_const
    exact hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 3)

private theorem landauPolyVal_holder_bound (hα1 : α ≤ 1)
    (f : HolderSpace α (closedBall (0 : E) 1) ℝ) (m : ℕ) :
    (∀ x ∈ closedBall (0 : E) 1, |landauPolyVal f m x| ≤ ‖f‖) ∧
    (∀ x₁ ∈ closedBall (0 : E) 1, ∀ x₂ ∈ closedBall (0 : E) 1,
      |landauPolyVal f m x₁ - landauPolyVal f m x₂| ≤ 2 * ‖f‖ * ‖x₁ - x₂‖ ^ (α : ℝ)) := by
  have hIm_pos : 0 < landauNorm n m := landauNorm_pos n m
  have hintK : IntegrableOn (landauKer (n := n) m) (closedBall (0 : E) 4) volume :=
    (continuous_landauKer m).continuousOn.integrableOn_compact (isCompact_closedBall 0 4)
  refine ⟨fun x hx => ?_, fun x₁ hx₁ x₂ hx₂ => ?_⟩
  · rw [landauPolyVal_eq_shift f m hx, abs_mul, abs_of_pos (inv_pos.2 hIm_pos)]
    have h1 : |∫ z in closedBall (0 : E) 4, landauKer m z * landauExt f (x + z)| ≤
        ∫ z in closedBall (0 : E) 4, landauKer m z * ‖f‖ := by
      refine (abs_integral_le_integral_abs).trans ?_
      refine setIntegral_mono_on ?_ (hintK.mul_const ‖f‖) measurableSet_closedBall fun z hz => ?_
      · have hcont : Continuous (fun z : E => |landauKer (n := n) m z * landauExt f (x + z)|) :=
          ((continuous_landauKer (n := n) m).mul
            ((continuous_landauExt f).comp (continuous_const.add continuous_id))).abs
        exact hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 4)
      · rw [abs_mul, abs_of_nonneg (landauKer_nonneg m hz)]
        exact mul_le_mul_of_nonneg_left (abs_landauExt_le f (x + z)) (landauKer_nonneg m hz)
    rw [integral_mul_const] at h1
    calc (landauNorm n m)⁻¹ * |∫ z in closedBall (0 : E) 4, landauKer m z * landauExt f (x + z)|
        ≤ (landauNorm n m)⁻¹ * (landauNorm n m * ‖f‖) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hIm_pos.le)
      _ = ‖f‖ := by rw [← mul_assoc, inv_mul_cancel₀ hIm_pos.ne', one_mul]
  · rw [landauPolyVal_eq_shift f m hx₁, landauPolyVal_eq_shift f m hx₂, ← mul_sub]
    have hint1 : IntegrableOn (fun z => landauKer m z * landauExt f (x₁ + z))
        (closedBall (0 : E) 4) volume := by
      have hcont : Continuous (fun z : E => landauKer (n := n) m z * landauExt f (x₁ + z)) :=
        (continuous_landauKer (n := n) m).mul
          ((continuous_landauExt f).comp (continuous_const.add continuous_id))
      exact hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 4)
    have hint2 : IntegrableOn (fun z => landauKer m z * landauExt f (x₂ + z))
        (closedBall (0 : E) 4) volume := by
      have hcont : Continuous (fun z : E => landauKer (n := n) m z * landauExt f (x₂ + z)) :=
        (continuous_landauKer (n := n) m).mul
          ((continuous_landauExt f).comp (continuous_const.add continuous_id))
      exact hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 4)
    rw [← integral_sub hint1 hint2, abs_mul, abs_of_pos (inv_pos.2 hIm_pos)]
    have hsub_eq : (fun z => landauKer m z * landauExt f (x₁ + z) -
        landauKer m z * landauExt f (x₂ + z)) =
        fun z => landauKer m z * (landauExt f (x₁ + z) - landauExt f (x₂ + z)) :=
      funext fun z => by ring
    rw [hsub_eq]
    have h1 : |∫ z in closedBall (0 : E) 4,
        landauKer m z * (landauExt f (x₁ + z) - landauExt f (x₂ + z))| ≤
        ∫ z in closedBall (0 : E) 4, landauKer m z * (2 * ‖f‖ * ‖x₁ - x₂‖ ^ (α : ℝ)) := by
      refine (abs_integral_le_integral_abs).trans ?_
      refine setIntegral_mono_on ?_ (hintK.mul_const _) measurableSet_closedBall fun z hz => ?_
      · exact ((hint1.sub hint2).congr_fun
          (fun z _ => by simp only [Pi.sub_apply]; ring) measurableSet_closedBall).abs
      · rw [abs_mul, abs_of_nonneg (landauKer_nonneg m hz)]
        have hd := abs_landauExt_sub_le hα1 f (x₁ + z) (x₂ + z)
        rw [add_sub_add_right_eq_sub] at hd
        exact mul_le_mul_of_nonneg_left hd (landauKer_nonneg m hz)
    rw [integral_mul_const] at h1
    calc (landauNorm n m)⁻¹ * |∫ z in closedBall (0 : E) 4,
          landauKer m z * (landauExt f (x₁ + z) - landauExt f (x₂ + z))|
        ≤ (landauNorm n m)⁻¹ * (landauNorm n m * (2 * ‖f‖ * ‖x₁ - x₂‖ ^ (α : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hIm_pos.le)
      _ = 2 * ‖f‖ * ‖x₁ - x₂‖ ^ (α : ℝ) := by
          rw [← mul_assoc, inv_mul_cancel₀ hIm_pos.ne', one_mul]

private theorem tendsto_landauPolyVal (hα : 0 < α) (hα1 : α ≤ 1)
    (f : HolderSpace α (closedBall (0 : E) 1) ℝ) (x : closedBall (0 : E) 1) :
    Tendsto (fun m => landauPolyVal f m x) atTop (𝓝 (f x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_cases hf0 : ‖f‖ = 0
  · refine ⟨0, fun m _ => ?_⟩
    have hzero : f = 0 := norm_eq_zero.1 hf0
    have hval : |landauPolyVal f m x| ≤ 0 := by
      simpa [hf0] using (landauPolyVal_holder_bound hα1 f m).1 x.val x.property
    have hfx0 : f x = 0 := by rw [hzero, HolderSpace.zero_apply]
    rw [Real.dist_eq, hfx0, sub_zero]
    exact hval.trans_lt hε
  have hf_pos : 0 < ‖f‖ := lt_of_le_of_ne (norm_nonneg f) (Ne.symm hf0)
  set δ : ℝ := min (1 / 2) ((ε / (4 * ‖f‖)) ^ (α : ℝ)⁻¹)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_pow : 2 * ‖f‖ * δ ^ (α : ℝ) ≤ ε / 2 := by
    have h1 : δ ^ (α : ℝ) ≤ ε / (4 * ‖f‖) :=
      (Real.rpow_le_rpow hδ_pos.le (min_le_right _ _) α.coe_nonneg).trans_eq <| by
        rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ (by exact_mod_cast hα.ne'),
          Real.rpow_one]
    calc 2 * ‖f‖ * δ ^ (α : ℝ) ≤ 2 * ‖f‖ * (ε / (4 * ‖f‖)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ε / 2 := by field_simp; ring
  set r : ℝ := (1 - δ ^ 2 / 16) / (1 - (δ / 2) ^ 2 / 16)
  have hden_pos : 0 < 1 - (δ / 2) ^ 2 / 16 := by nlinarith
  have hnum_pos : 0 < 1 - δ ^ 2 / 16 := by nlinarith
  have hr_nn : 0 ≤ r := div_nonneg hnum_pos.le hden_pos.le
  have hr_lt1 : r < 1 := (div_lt_one hden_pos).2 (by nlinarith)
  set V4 : ℝ := (volume (closedBall (0 : E) 4)).toReal
  set Vδ : ℝ := (volume (closedBall (0 : E) (δ / 2))).toReal
  have hVδ_pos : 0 < Vδ :=
    ENNReal.toReal_pos (measure_closedBall_pos volume (0 : E) (half_pos hδ_pos)).ne'
      measure_closedBall_lt_top.ne
  have hV4_nn : 0 ≤ V4 := ENNReal.toReal_nonneg
  set Ctail : ℝ := 2 * ‖f‖ * V4 / Vδ
  have htail_lim : Tendsto (fun m => Ctail * r ^ m) atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt1).const_mul Ctail
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 htail_lim) (ε / 2) (half_pos hε)
  refine ⟨N, fun m hm => ?_⟩
  rw [Real.dist_eq, landauPolyVal_eq_shift f m x.property]
  have hIm_pos : 0 < landauNorm n m := landauNorm_pos n m
  have hintK : IntegrableOn (landauKer (n := n) m) (closedBall (0 : E) 4) volume :=
    (continuous_landauKer m).continuousOn.integrableOn_compact (isCompact_closedBall 0 4)
  have hintG : IntegrableOn (fun z => landauKer m z * landauExt f (x.val + z))
      (closedBall (0 : E) 4) volume := by
    have hcont : Continuous (fun z : E => landauKer (n := n) m z * landauExt f (x.val + z)) :=
      (continuous_landauKer (n := n) m).mul
        ((continuous_landauExt f).comp (continuous_const.add continuous_id))
    exact hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 4)
  have hfx_eq : f x = (landauNorm n m)⁻¹ * ∫ z in closedBall (0 : E) 4, landauKer m z * f x := by
    rw [integral_mul_const, ← landauNorm, ← mul_assoc, inv_mul_cancel₀ hIm_pos.ne', one_mul]
  have hdiff_eq :
      (landauNorm n m)⁻¹ * (∫ z in closedBall (0 : E) 4, landauKer m z * landauExt f (x.val + z)) -
        f x =
      (landauNorm n m)⁻¹ *
        ∫ z in closedBall (0 : E) 4, landauKer m z * (landauExt f (x.val + z) - f x) := by
    conv_lhs => rw [hfx_eq]
    rw [← mul_sub, ← integral_sub hintG (hintK.mul_const (f x))]
    congr 1; refine setIntegral_congr_fun measurableSet_closedBall fun z _ => by ring
  rw [hdiff_eq, abs_mul, abs_of_pos (inv_pos.2 hIm_pos)]
  let S₁ : Set E := closedBall (0 : E) δ
  let S₂ : Set E := closedBall (0 : E) 4 \ closedBall (0 : E) δ
  have hS1_sub : S₁ ⊆ closedBall (0 : E) 4 := closedBall_subset_closedBall (by linarith)
  have hS_union : S₁ ∪ S₂ = closedBall (0 : E) 4 := Set.union_sdiff_cancel hS1_sub
  have hS_disj : Disjoint S₁ S₂ := disjoint_sdiff_self_right
  have hS2_meas : MeasurableSet S₂ := measurableSet_closedBall.diff measurableSet_closedBall
  have hintAbs : IntegrableOn (fun z => |landauKer m z * (landauExt f (x.val + z) - f x)|)
      (closedBall (0 : E) 4) volume :=
    ((hintG.sub (hintK.mul_const (f x))).congr_fun
      (fun z _ => by simp only [Pi.sub_apply]; ring) measurableSet_closedBall).abs
  have hsplit_int : ∫ z in closedBall (0 : E) 4,
        |landauKer m z * (landauExt f (x.val + z) - f x)| =
      (∫ z in S₁, |landauKer m z * (landauExt f (x.val + z) - f x)|) +
      (∫ z in S₂, |landauKer m z * (landauExt f (x.val + z) - f x)|) := by
    rw [← hS_union, setIntegral_union hS_disj hS2_meas
      (hintAbs.mono_set hS1_sub) (hintAbs.mono_set Set.sdiff_subset)]
  have hpart1 : ∫ z in S₁, |landauKer m z * (landauExt f (x.val + z) - f x)| ≤
      landauNorm n m * (ε / 2) := by
    calc ∫ z in S₁, |landauKer m z * (landauExt f (x.val + z) - f x)|
        ≤ ∫ z in S₁, landauKer m z * (ε / 2) := by
          refine setIntegral_mono_on (hintAbs.mono_set hS1_sub)
            ((hintK.mono_set hS1_sub).mul_const (ε / 2)) measurableSet_closedBall fun z hz => ?_
          have hz4 : z ∈ closedBall (0 : E) 4 := hS1_sub hz
          rw [abs_mul, abs_of_nonneg (landauKer_nonneg m hz4)]
          have hd : |landauExt f (x.val + z) - f x| ≤ ε / 2 := by
            rw [← landauExt_of_mem f x.property]
            have h1 := abs_landauExt_sub_le hα1 f (x.val + z) x.val
            rw [add_sub_cancel_left] at h1
            have hzδ : ‖z‖ ≤ δ := mem_closedBall_zero_iff.1 hz
            exact h1.trans ((mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (norm_nonneg z) hzδ α.coe_nonneg) (by positivity)).trans hδ_pow)
          exact mul_le_mul_of_nonneg_left hd (landauKer_nonneg m hz4)
      _ ≤ ∫ z in closedBall (0 : E) 4, landauKer m z * (ε / 2) :=
          setIntegral_mono_set (hintK.mul_const (ε / 2))
            ((ae_restrict_iff' measurableSet_closedBall).2 (Eventually.of_forall fun z hz =>
              mul_nonneg (landauKer_nonneg m hz) (half_pos hε).le))
            (Eventually.of_forall hS1_sub)
      _ = landauNorm n m * (ε / 2) := integral_mul_const _ _
  have hpart2 : ∫ z in S₂, |landauKer m z * (landauExt f (x.val + z) - f x)| ≤
      (1 - δ ^ 2 / 16) ^ m * (2 * ‖f‖) * V4 := by
    have hconst_int : IntegrableOn (fun _ : E => (1 - δ ^ 2 / 16) ^ m * (2 * ‖f‖)) S₂ volume :=
      integrableOn_const ((measure_mono Set.sdiff_subset).trans_lt measure_closedBall_lt_top).ne
    calc ∫ z in S₂, |landauKer m z * (landauExt f (x.val + z) - f x)|
        ≤ ∫ _z in S₂, (1 - δ ^ 2 / 16) ^ m * (2 * ‖f‖) := by
          refine setIntegral_mono_on (hintAbs.mono_set Set.sdiff_subset) hconst_int hS2_meas
            fun z hz => ?_
          rw [abs_mul, abs_of_nonneg (landauKer_nonneg m hz.1)]
          have hz_gt : δ < ‖z‖ := not_le.1 fun hle => hz.2 (mem_closedBall_zero_iff.2 hle)
          have hker_le : landauKer m z ≤ (1 - δ ^ 2 / 16) ^ m :=
            pow_le_pow_left₀ (by have := mem_closedBall_zero_iff.1 hz.1; nlinarith [norm_nonneg z])
              (by nlinarith) m
          have hdiff_le : |landauExt f (x.val + z) - f x| ≤ 2 * ‖f‖ := by
            rw [← landauExt_of_mem f x.property]
            exact (abs_sub_le (landauExt f (x.val + z)) 0 (landauExt f x.val)).trans (by
              rw [sub_zero, zero_sub, abs_neg]
              linarith [abs_landauExt_le f (x.val + z), abs_landauExt_le f x.val])
          exact mul_le_mul hker_le hdiff_le (abs_nonneg _) (pow_nonneg hnum_pos.le m)
      _ = (volume S₂).toReal * ((1 - δ ^ 2 / 16) ^ m * (2 * ‖f‖)) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real]
      _ ≤ V4 * ((1 - δ ^ 2 / 16) ^ m * (2 * ‖f‖)) :=
          mul_le_mul_of_nonneg_right
            (ENNReal.toReal_mono measure_closedBall_lt_top.ne (measure_mono Set.sdiff_subset))
            (by positivity)
      _ = (1 - δ ^ 2 / 16) ^ m * (2 * ‖f‖) * V4 := by ring
  have hIm_lb : (1 - (δ / 2) ^ 2 / 16) ^ m * Vδ ≤ landauNorm n m :=
    landauNorm_ge_of_ball m (half_pos hδ_pos) (by linarith)
  have hratio : (landauNorm n m)⁻¹ * ((1 - δ ^ 2 / 16) ^ m * (2 * ‖f‖) * V4) ≤ Ctail * r ^ m := by
    have h1 : (landauNorm n m)⁻¹ ≤ ((1 - (δ / 2) ^ 2 / 16) ^ m * Vδ)⁻¹ :=
      inv_anti₀ (mul_pos (pow_pos hden_pos m) hVδ_pos) hIm_lb
    calc (landauNorm n m)⁻¹ * ((1 - δ ^ 2 / 16) ^ m * (2 * ‖f‖) * V4)
        ≤ ((1 - (δ / 2) ^ 2 / 16) ^ m * Vδ)⁻¹ * ((1 - δ ^ 2 / 16) ^ m * (2 * ‖f‖) * V4) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = Ctail * r ^ m := by
          simp only [Ctail, r, div_pow]
          field_simp [(pow_pos hden_pos m).ne', hVδ_pos.ne']
  have htail_lt : Ctail * r ^ m < ε / 2 := by
    have h := hN m hm
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (by positivity) (pow_nonneg hr_nn m))] at h
    exact h
  calc (landauNorm n m)⁻¹ *
        |∫ z in closedBall (0 : E) 4, landauKer m z * (landauExt f (x.val + z) - f x)|
      ≤ (landauNorm n m)⁻¹ *
          ∫ z in closedBall (0 : E) 4, |landauKer m z * (landauExt f (x.val + z) - f x)| :=
        mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (inv_nonneg.2 hIm_pos.le)
    _ ≤ (landauNorm n m)⁻¹ * (landauNorm n m * (ε / 2) + (1 - δ ^ 2 / 16) ^ m * (2 * ‖f‖) * V4) :=
        mul_le_mul_of_nonneg_left (by rw [hsplit_int]; exact add_le_add hpart1 hpart2)
          (inv_nonneg.2 hIm_pos.le)
    _ = ε / 2 + (landauNorm n m)⁻¹ * ((1 - δ ^ 2 / 16) ^ m * (2 * ‖f‖) * V4) := by
        rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hIm_pos.ne', one_mul]
    _ < ε / 2 + ε / 2 := by linarith [hratio, htail_lt]
    _ = ε := add_halves ε

end LandauKernel

/-! ### Section 4: Laplacian Surjectivity and Linear Elliptic Dirichlet Isomorphism -/

section DirichletSolver

variable {n : ℕ} {α : ℝ≥0}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-- **Surjectivity of the Laplacian on the unit ball.** For `0 < α < 1`,
`ballLaplacianZeroOpCLM hα1.le : BallC2ZeroHolderSpace α n →L[ℝ] HolderSpace α (closedBall 0 1) ℝ`
is surjective. -/
theorem ballLaplacianZeroOpCLM_surjective (hα : 0 < α) (hα1 : α < 1) :
    Function.Surjective (ballLaplacianZeroOpCLM (n := n) (α := α) hα1.le) := by
  intro f
  have hpol : ∀ m : ℕ, ∃ u : BallC2ZeroHolderSpace α n,
      ∀ x : closedBall (0 : E) 1,
        ballLaplacianZeroOpCLM hα1.le u x = landauPolyVal f m x := fun m => by
    obtain ⟨p, hp⟩ := exists_mvPoly_landauPolyVal f m
    obtain ⟨u, hu⟩ := exists_poly_laplacian_eq (n := n) (α := α) hα1.le p
    exact ⟨u, fun x => (hu x).trans (hp x).symm⟩
  choose u hu using hpol
  obtain ⟨C, hC, hap⟩ := exists_ballSchauder_zeroOrder_apriori (n := n) (α := α) hα hα1
    zero_lt_one zero_lt_one
  have hΔ_bd : ∀ m : ℕ, ‖ballLaplacianZeroOpCLM hα1.le (u m)‖ ≤ 3 * ‖f‖ := fun m => by
    obtain ⟨hsup, hhol⟩ := landauPolyVal_holder_bound hα1.le f m
    have hH : HolderWith (2 * ‖f‖).toNNReal α
        (ballLaplacianZeroOpCLM hα1.le (u m) : closedBall (0 : E) 1 → ℝ) := fun x y => by
      rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg,
        ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.dist_eq, hu m x, hu m y, Subtype.dist_eq, dist_eq_norm]
      exact hhol x.val x.property y.val y.property
    refine (HolderSpace.norm_le_of_norm_le_of_holderWith (M := ‖f‖) (norm_nonneg f)
      (fun x => by rw [Real.norm_eq_abs, hu m x]; exact hsup x.val x.property) hH).trans ?_
    rw [Real.coe_toNNReal _ (by positivity)]
    linarith
  have hu_bd : ∀ m : ℕ, ‖u m‖ ≤ C * (3 * ‖f‖) := fun m => by
    have hId : ∀ (x : closedBall (0 : E) 1) (ξ : E),
        (1 : ℝ) * ‖ξ‖ ^ 2 ≤
          (Matrix.of fun i j : Fin (n + 1) =>
            (if i = j then (1 : HolderSpace α (closedBall (0 : E) 1) ℝ) else 0) x).toQuadraticForm'
              ξ := fun x ξ => by
      rw [one_mul, Matrix.toQuadraticForm'_apply, EuclideanSpace.norm_sq_eq]
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Real.norm_eq_abs, sq_abs]
      refine le_of_eq (Finset.sum_congr rfl fun i _ => ?_).symm
      rw [Finset.sum_eq_single i]
      · simp [sq]
      · intro j _ hji; simp [Ne.symm hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have h0_le : ‖(0 : HolderSpace α (closedBall (0 : E) 1) ℝ)‖ ≤ 1 :=
      norm_zero.trans_le zero_le_one
    have hap_m := hap hId
      (fun i j => by by_cases hij : i = j <;> simp [hij])
      (fun _ => h0_le) h0_le (fun _ => by simp) (u m)
    have hLapEq :
        ballEllipticZeroOpCLM hα1.le
          (fun i j => if i = j then (1 : HolderSpace α (closedBall (0 : E) 1) ℝ) else 0)
          (fun _ => 0) 0 (u m) = ballLaplacianZeroOpCLM hα1.le (u m) := by
      refine HolderSpace.ext fun x => ?_
      rw [ballEllipticZeroOpCLM_apply, ballLaplacianZeroOpCLM_apply]
      have hdiag : ∀ i : Fin (n + 1),
          (∑ j : Fin (n + 1),
            (if i = j then (1 : HolderSpace α (closedBall (0 : E) 1) ℝ) else 0) x *
              (u m).toBallC2.secondFDeriv x
                (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) =
          (u m).toBallC2.secondFDeriv x
            (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := fun i => by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [Ne.symm hji]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      simp [hdiag]
    rw [hLapEq] at hap_m
    exact hap_m.trans (mul_le_mul_of_nonneg_left (hΔ_bd m) hC)
  obtain ⟨φ, uLim, hφ_mono, _, _, _, hD2_lim⟩ :=
    BallC2ZeroHolderSpace.exists_subseq_tendsto_of_norm_le hα hu_bd
  refine ⟨uLim, HolderSpace.ext fun x => ?_⟩
  have hlim1 : Tendsto (fun k => ballLaplacianZeroOpCLM hα1.le (u (φ k)) x) atTop
      (𝓝 (ballLaplacianZeroOpCLM hα1.le uLim x)) := by
    simp_rw [ballLaplacianZeroOpCLM_apply]
    have hpt : Tendsto (fun k => (u (φ k)).toBallC2.secondFDeriv x) atTop
        (𝓝 (uLim.toBallC2.secondFDeriv x)) := by
      simpa only [HolderSpace.toBoundedContinuousFunction_apply] using
        (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1 hD2_lim).tendsto_at x
    refine tendsto_finsetSum _ fun i _ => ?_
    have hev : Continuous fun L : E →L[ℝ] E →L[ℝ] ℝ =>
        L (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) :=
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).comp
        (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (EuclideanSpace.single i 1))).continuous
    exact (hev.tendsto _).comp hpt
  have hlim2 : Tendsto (fun k => ballLaplacianZeroOpCLM hα1.le (u (φ k)) x) atTop (𝓝 (f x)) := by
    simp_rw [hu]
    exact (tendsto_landauPolyVal hα hα1.le f x).comp hφ_mono.tendsto_atTop
  exact tendsto_nhds_unique hlim1 hlim2

/-- **Invertibility of uniformly elliptic Dirichlet operators on the unit ball.**
For `0 < α < 1`, if `a, b, c ∈ C^{0,α}(\overline{B₁})` satisfy uniform ellipticity `lam > 0`
and `c ≤ 0`, then `ballEllipticZeroOpCLM hα1.le a b c` is invertible. -/
theorem ballEllipticZeroOpCLM_isInvertible (hα : 0 < α) (hα1 : α < 1)
    {a : Fin (n + 1) → Fin (n + 1) → HolderSpace α (closedBall (0 : E) 1) ℝ}
    {b : Fin (n + 1) → HolderSpace α (closedBall (0 : E) 1) ℝ}
    {c : HolderSpace α (closedBall (0 : E) 1) ℝ} {lam : ℝ} (hlam : 0 < lam)
    (ha_ell : ∀ (x : closedBall (0 : E) 1) (ξ : E),
      lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j => a i j x).toQuadraticForm' ξ)
    (hc_nonpos : ∀ x, c x ≤ 0) :
    (ballEllipticZeroOpCLM hα1.le a b c).IsInvertible := by
  set M : ℝ := 1 + (∑ i, ∑ j, ‖a i j‖) + (∑ i, ‖b i‖) + ‖c‖
  have hM_pos : 0 < M := by
    have h1 : 0 ≤ ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ‖a i j‖ :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _
    have h2 : 0 ≤ ∑ i : Fin (n + 1), ‖b i‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
    linarith [norm_nonneg c]
  have ha_bd : ∀ i j, ‖a i j‖ ≤ M := fun i j => by
    have h1 : ‖a i j‖ ≤ ∑ r : Fin (n + 1), ∑ s : Fin (n + 1), ‖a r s‖ :=
      (Finset.single_le_sum (fun s _ => norm_nonneg (a i s)) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (fun r _ => Finset.sum_nonneg fun s _ => norm_nonneg (a r s))
          (Finset.mem_univ i))
    have h2 : 0 ≤ ∑ r : Fin (n + 1), ‖b r‖ := Finset.sum_nonneg fun r _ => norm_nonneg _
    linarith [norm_nonneg c]
  have hb_bd : ∀ i, ‖b i‖ ≤ M := fun i => by
    have h1 : 0 ≤ ∑ r : Fin (n + 1), ∑ s : Fin (n + 1), ‖a r s‖ :=
      Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun s _ => norm_nonneg _
    have h2 : ‖b i‖ ≤ ∑ r : Fin (n + 1), ‖b r‖ :=
      Finset.single_le_sum (fun r _ => norm_nonneg (b r)) (Finset.mem_univ i)
    linarith [norm_nonneg c]
  have hc_bd : ‖c‖ ≤ M := by
    have h1 : 0 ≤ ∑ r : Fin (n + 1), ∑ s : Fin (n + 1), ‖a r s‖ :=
      Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun s _ => norm_nonneg _
    have h2 : 0 ≤ ∑ r : Fin (n + 1), ‖b r‖ := Finset.sum_nonneg fun r _ => norm_nonneg _
    linarith
  obtain ⟨C, _, hline⟩ := exists_ballSchauder_lineMap_apriori (n := n) hα hα1 hlam hM_pos
    ha_ell ha_bd hb_bd hc_bd hc_nonpos
  have hsurj : Function.Surjective (ballEllipticZeroOpCLM hα1.le a b c) :=
    (ContinuousLinearMap.surjective_iff_of_forall_norm_le_lineMap hline).1
      (ballLaplacianZeroOpCLM_surjective hα hα1)
  have h1 : ∀ u : BallC2ZeroHolderSpace α n, ‖u‖ ≤ C * ‖ballEllipticZeroOpCLM hα1.le a b c u‖ :=
    fun u => by simpa using hline 1 (right_mem_Icc.2 zero_le_one) u
  exact ContinuousLinearMap.isInvertible_of_surjective_of_forall_norm_le hsurj h1

/-- **Schauder continuous linear isomorphism on the unit ball.** -/
def ballEllipticZeroOpEquiv (hα : 0 < α) (hα1 : α < 1)
    (a : Fin (n + 1) → Fin (n + 1) → HolderSpace α (closedBall (0 : E) 1) ℝ)
    (b : Fin (n + 1) → HolderSpace α (closedBall (0 : E) 1) ℝ)
    (c : HolderSpace α (closedBall (0 : E) 1) ℝ) {lam : ℝ} (hlam : 0 < lam)
    (ha_ell : ∀ (x : closedBall (0 : E) 1) (ξ : E),
      lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j => a i j x).toQuadraticForm' ξ)
    (hc_nonpos : ∀ x, c x ≤ 0) :
    BallC2ZeroHolderSpace α n ≃L[ℝ] HolderSpace α (closedBall (0 : E) 1) ℝ :=
  (ballEllipticZeroOpCLM_isInvertible hα hα1 (b := b) hlam ha_ell hc_nonpos).choose

theorem ballEllipticZeroOpEquiv_apply (hα : 0 < α) (hα1 : α < 1)
    (a : Fin (n + 1) → Fin (n + 1) → HolderSpace α (closedBall (0 : E) 1) ℝ)
    (b : Fin (n + 1) → HolderSpace α (closedBall (0 : E) 1) ℝ)
    (c : HolderSpace α (closedBall (0 : E) 1) ℝ) {lam : ℝ} (hlam : 0 < lam)
    (ha_ell : ∀ (x : closedBall (0 : E) 1) (ξ : E),
      lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j => a i j x).toQuadraticForm' ξ)
    (hc_nonpos : ∀ x, c x ≤ 0) (u : BallC2ZeroHolderSpace α n) :
    ballEllipticZeroOpEquiv hα hα1 a b c hlam ha_ell hc_nonpos u =
      ballEllipticZeroOpCLM hα1.le a b c u := by
  have h := (ballEllipticZeroOpCLM_isInvertible hα hα1 (b := b) hlam ha_ell hc_nonpos).choose_spec
  exact congrArg (fun L => L u) h

/-- **Unique solvability of the inhomogeneous `C^{2,α}(\overline{B₁})` Dirichlet problem.**
For any `φ ∈ BallC2HolderSpace α n` and `f ∈ HolderSpace α (closedBall 0 1) ℝ`, there exists a
unique `u ∈ BallC2HolderSpace α n` with `L u = f` on `closedBall 0 1` and `u = φ` on
`sphere 0 1`. -/
theorem existsUnique_ballElliptic_dirichlet (hα : 0 < α) (hα1 : α < 1)
    {a : Fin (n + 1) → Fin (n + 1) → HolderSpace α (closedBall (0 : E) 1) ℝ}
    {b : Fin (n + 1) → HolderSpace α (closedBall (0 : E) 1) ℝ}
    {c : HolderSpace α (closedBall (0 : E) 1) ℝ} {lam : ℝ} (hlam : 0 < lam)
    (ha_ell : ∀ (x : closedBall (0 : E) 1) (ξ : E),
      lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j => a i j x).toQuadraticForm' ξ)
    (hc_nonpos : ∀ x, c x ≤ 0)
    (φ : BallC2HolderSpace α n) (f : HolderSpace α (closedBall (0 : E) 1) ℝ) :
    ∃! u : BallC2HolderSpace α n,
      ballEllipticOpCLM hα1.le a b c u = f ∧
      ∀ x : closedBall (0 : E) 1, ‖(x : E)‖ = 1 → u x = φ x := by
  let e := ballEllipticZeroOpEquiv hα hα1 a b c hlam ha_ell hc_nonpos
  let v : BallC2ZeroHolderSpace α n := e.symm (f - ballEllipticOpCLM hα1.le a b c φ)
  have hv_eq :
      ballEllipticOpCLM hα1.le a b c v.toBallC2 = f - ballEllipticOpCLM hα1.le a b c φ := by
    have h1 : ballEllipticZeroOpCLM hα1.le a b c v = f - ballEllipticOpCLM hα1.le a b c φ := by
      rw [← ballEllipticZeroOpEquiv_apply hα hα1 a b c hlam ha_ell hc_nonpos]
      exact e.apply_symm_apply _
    exact HolderSpace.ext fun x => by
      have h2 := congrArg (fun g => g x) h1
      rw [ballEllipticZeroOpCLM_apply, ← ballEllipticOpCLM_apply] at h2
      exact h2
  refine ⟨v.toBallC2 + φ, ⟨?_, ?_⟩, ?_⟩
  · rw [map_add, hv_eq, sub_add_cancel]
  · intro x hx
    rw [BallC2HolderSpace.add_apply, v.eq_zero_of_norm_eq_one x hx, zero_add]
  · intro u ⟨hu_pde, hu_bdry⟩
    let w : BallC2ZeroHolderSpace α n :=
      ⟨u - φ, fun x hx => by rw [BallC2HolderSpace.sub_apply, hu_bdry x hx, sub_self]⟩
    have hw_eq : e w = e v := by
      rw [ballEllipticZeroOpEquiv_apply, ballEllipticZeroOpEquiv_apply]
      refine HolderSpace.ext fun x => ?_
      rw [ballEllipticZeroOpCLM_apply, ballEllipticZeroOpCLM_apply,
        ← ballEllipticOpCLM_apply, ← ballEllipticOpCLM_apply]
      change ballEllipticOpCLM hα1.le a b c (u - φ) x =
        ballEllipticOpCLM hα1.le a b c v.toBallC2 x
      rw [map_sub, hu_pde, hv_eq]
    have hwv : w = v := e.injective hw_eq
    have hsub : u - φ = v.toBallC2 := congrArg BallC2ZeroHolderSpace.toBallC2 hwv
    exact eq_add_of_sub_eq hsub

end DirichletSolver

end TauCeti.PDE
