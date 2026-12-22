/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.HeatKernel.DomainSemigroup

import PaperLib.Geometry.Riemannian.HeatKernel.LocalEllipticEstimate
import PaperLib.Geometry.Riemannian.HeatKernel.SmoothMonotoneLimit
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear

/-!
# Spectral Dirichlet Heat Kernel on Precompact Riemannian Domains

Constructs `p_Ω(x, y, t) = ∑_k e^{-λ_k t} φ_k(x) φ_k(y)` on a nonempty precompact open domain `Ω`
via a smooth Dirichlet eigenbasis, proves domain-independent chart `C^j` derivative bounds,
establishes joint `C^∞` regularity and `∂_t p_Ω = Δ_x p_Ω`, and identifies `P_t^Ω` as the
integral operator with kernel `p_Ω` (including `C^∞(Ω)` regularity and iterated Laplacians).
All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.RiemannianGeometry.domainHeatKernel`: the spectral Dirichlet heat kernel `p_Ω(x, y, t)`
  on a nonempty precompact open domain `Ω`, extended by zero outside `(Ω × Ω) × (0, ∞)`.

## Main results

- `PaperLib.RiemannianGeometry.domainHeatKernel_eq_zero_of_not_mem`,
  `PaperLib.RiemannianGeometry.domainHeatKernel_symm`,
  `PaperLib.RiemannianGeometry.domainHeatKernel_diag_nonneg`: vanishing outside the space-time
  cylinder, spatial symmetry, and diagonal nonnegativity.
- `PaperLib.RiemannianGeometry.exists_chart_iteratedFDeriv_bound_domainHeatKernel`: uniform
  domain-independent local chart `C^j` derivative bounds.
- `PaperLib.RiemannianGeometry.contMDiffOn_domainHeatKernel`,
  `PaperLib.RiemannianGeometry.deriv_domainHeatKernel_eq_laplaceBeltrami`: joint `C^∞` smoothness
  on `(Ω × Ω) × (0, ∞)` and the pointwise heat equation `∂_t p_Ω = Δ_x p_Ω`.
- `PaperLib.RiemannianGeometry.memLp_domainHeatKernel_right`,
  `PaperLib.RiemannianGeometry.integrableOn_domainHeatKernel_mul`,
  `PaperLib.RiemannianGeometry.contMDiffOn_integral_domainHeatKernel_mul`,
  `PaperLib.RiemannianGeometry.continuousOn_integral_domainHeatKernel_mul`: integrability and
  smoothness of the heat kernel integral operator against `L²(Ω)` data.
- `PaperLib.RiemannianGeometry.dirichletHeatSemigroup_ae_eq_integral_domainHeatKernel`,
  `PaperLib.RiemannianGeometry.exists_eigenbasis_domainHeatKernel`: integral representation of the
  Dirichlet heat semigroup and eigenbasis representation of iterated Laplacians.

## References

- J. Dodziuk, *Maximum principle for parabolic inequalities and the heat flow on open manifolds*,
  Indiana Univ. Math. J. 32 (1983), 703–716.
- A. Grigor'yan, *Heat Kernel and Analysis on Manifolds*, AMS/IP Studies in Advanced Mathematics
  47, Amer. Math. Soc., 2009.
* Luis J. Alias, Josue Melendez, Matias Navarro, Didier A. Solis, *Codimension two spacelike
  submanifolds into null hypersurfaces of generalized Robertson-Walker spacetimes*,
  arXiv:2508.13852 (2025) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Bundle FiberBundle Filter Matrix MeasureTheory Metric Module Riemannian.Tensor Set
  TauCeti TauCeti.Manifold TauCeti.PDE TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace Manifold NNReal RealInnerProductSpace
  Topology

namespace PaperLib.RiemannianGeometry

/-! ### Section 1: Elementary Calculus, Cauchy–Schwarz, and Chart-Limit Helpers -/

section CalcHelpers

private lemma sum_mul_le_sqrt_mul_sqrt {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    ∑ i ∈ s, a i * b i ≤ Real.sqrt (∑ i ∈ s, a i ^ 2) * Real.sqrt (∑ i ∈ s, b i ^ 2) := by
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact Real.le_sqrt_of_sq_le (Finset.sum_mul_sq_le_sq_mul_sq s a b)

private lemma sum_weighted_exp_cs_bound {F : Finset ℕ} {eig u v : ℕ → ℝ} {t Bx By : ℝ} {c : ℕ}
    (hBx : ∑ k ∈ F, (eig k) ^ (2 * c) * Real.exp (-eig k * t) * u k ^ 2 ≤ Bx)
    (hBy : ∑ k ∈ F, (eig k) ^ (2 * 0) * Real.exp (-eig k * t) * v k ^ 2 ≤ By) :
    ∑ k ∈ F, ((eig k) ^ c * Real.exp (-eig k * (t / 2)) * u k) *
        (Real.exp (-eig k * (t / 2)) * v k) ≤ Real.sqrt Bx * Real.sqrt By := by
  refine (sum_mul_le_sqrt_mul_sqrt F _ _).trans (mul_le_mul (Real.sqrt_le_sqrt ?_)
    (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  · refine (le_of_eq (Finset.sum_congr rfl fun k _ ↦ ?_)).trans hBx
    rw [mul_pow, mul_pow, ← pow_mul, mul_comm c 2, ← Real.exp_natCast_mul,
      show (2 : ℕ) * (-eig k * (t / 2)) = -eig k * t by push_cast; ring]
  · refine (le_of_eq (Finset.sum_congr rfl fun k _ ↦ ?_)).trans hBy
    rw [mul_pow, ← Real.exp_natCast_mul, show (2 : ℕ) * (-eig k * (t / 2)) = -eig k * t by
      push_cast; ring, Nat.mul_zero, pow_zero, one_mul]

private lemma iteratedDeriv_exp_neg_mul (μ : ℝ) (c : ℕ) :
    iteratedDeriv c (fun s : ℝ ↦ Real.exp (-μ * s)) = fun s ↦ (-μ) ^ c * Real.exp (-μ * s) := by
  induction c with
  | zero => ext s; simp
  | succ c ih =>
    ext s; rw [iteratedDeriv_succ, ih]
    have hd : HasDerivAt (fun y : ℝ ↦ (-μ) ^ c * Real.exp (-μ * y))
        ((-μ) ^ c * (Real.exp (-μ * s) * (-μ * 1))) s :=
      (((hasDerivAt_id s).const_mul (-μ)).exp).const_mul ((-μ) ^ c)
    rw [hd.deriv, pow_succ]; ring

private lemma norm_iteratedFDeriv_exp_neg_mul {μ : ℝ} (hμ : 0 ≤ μ) (c : ℕ) (s : ℝ) :
    ‖iteratedFDeriv ℝ c (fun t : ℝ ↦ Real.exp (-μ * t)) s‖ = μ ^ c * Real.exp (-μ * s) := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_exp_neg_mul, Real.norm_eq_abs,
    abs_mul, abs_pow, abs_neg, abs_of_nonneg hμ, abs_of_pos (Real.exp_pos _)]

private lemma norm_iteratedFDeriv_mul_le_of_isOpen {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {U : Set F} (hU : IsOpen U) {f g : F → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) {x : F} (hx : x ∈ U) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun y ↦ f y * g y) x‖ ≤ ∑ i ∈ Finset.range (j + 1),
      (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (j - i) g x‖ := by
  have h := norm_iteratedFDerivWithin_mul_le hf hg hU.uniqueDiffOn hx (n := j)
    (WithTop.coe_le_coe.2 le_top)
  rw [iteratedFDerivWithin_of_isOpen j hU hx] at h
  exact h.trans_eq (Finset.sum_congr rfl fun i _ ↦ by
    rw [iteratedFDerivWithin_of_isOpen i hU hx, iteratedFDerivWithin_of_isOpen (j - i) hU hx])

private lemma norm_iteratedFDeriv_prod3_le {V₁ V₂ : Type*} [NormedAddCommGroup V₁]
    [NormedSpace ℝ V₁] [NormedAddCommGroup V₂] [NormedSpace ℝ V₂]
    {U : Set ((V₁ × V₂) × ℝ)} (hU : IsOpen U) {f₁ : V₁ → ℝ} {f₂ : V₂ → ℝ} {f₃ : ℝ → ℝ}
    (hf₁ : ContDiffOn ℝ ∞ (fun q : (V₁ × V₂) × ℝ ↦ f₁ q.1.1) U)
    (hf₂ : ContDiffOn ℝ ∞ (fun q : (V₁ × V₂) × ℝ ↦ f₂ q.1.2) U)
    (hf₃ : ContDiffOn ℝ ∞ (fun q : (V₁ × V₂) × ℝ ↦ f₃ q.2) U)
    {q : (V₁ × V₂) × ℝ} (hq : q ∈ U) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun p : (V₁ × V₂) × ℝ ↦ f₃ p.2 * f₁ p.1.1 * f₂ p.1.2) q‖ ≤
      ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
        (∑ a ∈ Finset.range (i + 1), (i.choose a : ℝ) *
          ‖iteratedFDeriv ℝ a f₁ q.1.1‖ * ‖iteratedFDeriv ℝ (i - a) f₂ q.1.2‖) *
        ‖iteratedFDeriv ℝ (j - i) f₃ q.2‖ := by
  rw [show (fun p : (V₁ × V₂) × ℝ ↦ f₃ p.2 * f₁ p.1.1 * f₂ p.1.2) =
    fun p ↦ (f₁ p.1.1 * f₂ p.1.2) * f₃ p.2 by ext p; ring]
  refine (norm_iteratedFDeriv_mul_le_of_isOpen hU (hf₁.mul hf₂) hf₃ hq j).trans
    (Finset.sum_le_sum fun i _ ↦ mul_le_mul (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
      (Prod.norm_iteratedFDeriv_comp_snd (f := f₃) (i := j - i) q).le (norm_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ by positivity)))
  refine (norm_iteratedFDeriv_mul_le_of_isOpen hU hf₁ hf₂ hq i).trans
    (Finset.sum_le_sum fun a _ ↦ mul_le_mul (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) ?_
      (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)))
  · exact le_of_eq <| (Prod.norm_iteratedFDeriv_comp_fst (f := fun z : V₁ × V₂ ↦ f₁ z.1)
      (i := a) q).trans (Prod.norm_iteratedFDeriv_comp_fst (f := f₁) (i := a) q.1)
  · exact le_of_eq <| (Prod.norm_iteratedFDeriv_comp_fst (f := fun z : V₁ × V₂ ↦ f₂ z.2)
      (i := i - a) q).trans (Prod.norm_iteratedFDeriv_comp_snd (f := f₂) (i := i - a) q.1)

private lemma norm_iteratedFDeriv_finset_sum_le {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {U : Set F} (hU : IsOpen U) {s : Finset ℕ} {f : ℕ → F → ℝ}
    (hf : ∀ k ∈ s, ContDiffOn ℝ ∞ (f k) U) {x : F} (hx : x ∈ U) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun y ↦ ∑ k ∈ s, f k y) x‖ ≤ ∑ k ∈ s, ‖iteratedFDeriv ℝ j (f k) x‖ := by
  have hat : ∀ k ∈ s, ContDiffAt ℝ j (f k) x := fun k hk ↦
    ((hf k hk).contDiffAt (hU.mem_nhds hx)).of_le (WithTop.coe_le_coe.2 le_top)
  rw [show iteratedFDeriv ℝ j (fun y ↦ ∑ k ∈ s, f k y) x =
    ∑ k ∈ s, iteratedFDeriv ℝ j (f k) x by ext v; rw [iteratedFDeriv_fun_sum_apply hat, sum_apply]]
  exact norm_sum_le _ _

private lemma slice_time_deriv_eq {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {u : W × ℝ → ℝ} {w₀ : W} {t₀ : ℝ} (hu : DifferentiableAt ℝ u (w₀, t₀)) :
    deriv (fun s : ℝ ↦ u (w₀, s)) t₀ = iteratedFDeriv ℝ 1 u (w₀, t₀) ![((0 : W), (1 : ℝ))] := by
  have hcomp : HasDerivAt (fun s : ℝ ↦ u (w₀, s)) (fderiv ℝ u (w₀, t₀) (0, 1)) t₀ :=
    hu.hasFDerivAt.comp_hasDerivAt t₀ ((hasDerivAt_const t₀ w₀).prodMk (hasDerivAt_id t₀))
  rw [hcomp.deriv, iteratedFDeriv_one_apply]; rfl

private lemma slice_spatial_fderiv1_eq {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] {u : (V₁ × V₂) × ℝ → ℝ} {ξ₀ : V₁} {η₀ : V₂}
    {t₀ : ℝ} (hu : DifferentiableAt ℝ u ((ξ₀, η₀), t₀)) (v : V₁) :
    iteratedFDeriv ℝ 1 (fun ξ : V₁ ↦ u ((ξ, η₀), t₀)) ξ₀ ![v] =
      iteratedFDeriv ℝ 1 u ((ξ₀, η₀), t₀) ![((v, (0 : V₂)), (0 : ℝ))] := by
  have hcomp : HasFDerivAt (fun ξ : V₁ ↦ u ((ξ, η₀), t₀)) ((fderiv ℝ u ((ξ₀, η₀), t₀)).comp
      ((ContinuousLinearMap.inl ℝ V₁ V₂).prod (0 : V₁ →L[ℝ] ℝ))) ξ₀ :=
    hu.hasFDerivAt.comp ξ₀
      (((hasFDerivAt_id ξ₀).prodMk (hasFDerivAt_const η₀ ξ₀)).prodMk (hasFDerivAt_const t₀ ξ₀))
  rw [iteratedFDeriv_one_apply, iteratedFDeriv_one_apply, hcomp.fderiv]; rfl

private lemma slice_spatial_fderiv2_eq {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] {u : (V₁ × V₂) × ℝ → ℝ} {ξ₀ : V₁} {η₀ : V₂}
    {t₀ : ℝ} (hu : ContDiffAt ℝ 2 u ((ξ₀, η₀), t₀)) (v w : V₁) :
    iteratedFDeriv ℝ 2 (fun ξ : V₁ ↦ u ((ξ, η₀), t₀)) ξ₀ ![v, w] =
      iteratedFDeriv ℝ 2 u ((ξ₀, η₀), t₀)
        ![((v, (0 : V₂)), (0 : ℝ)), ((w, (0 : V₂)), (0 : ℝ))] := by
  let L : V₁ →L[ℝ] (V₁ × V₂) × ℝ := (ContinuousLinearMap.inl ℝ V₁ V₂).prod (0 : V₁ →L[ℝ] ℝ)
  let ι : V₁ → (V₁ × V₂) × ℝ := fun ξ ↦ ((ξ, η₀), t₀)
  have hι : ∀ ξ, HasFDerivAt ι L ξ := fun ξ ↦
    ((hasFDerivAt_id ξ).prodMk (hasFDerivAt_const η₀ ξ)).prodMk (hasFDerivAt_const t₀ ξ)
  have hfeq : fderiv ℝ (u ∘ ι) =ᶠ[𝓝 ξ₀] fun ξ ↦ (fderiv ℝ u (ι ξ)).comp L := by
    filter_upwards [(hι ξ₀).continuousAt.eventually
      (hu.eventually (by simp : (2 : ℕ∞ω) ≠ (∞ : ℕ∞ω)))] with ξ hξ
    exact ((hξ.differentiableAt two_ne_zero).hasFDerivAt.comp ξ (hι ξ)).fderiv
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ u) (ι ξ₀) :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hcomp_fd : HasFDerivAt (fun ξ ↦ (fderiv ℝ u (ι ξ)).comp L)
      (((ContinuousLinearMap.compL ℝ V₁ ((V₁ × V₂) × ℝ) ℝ).flip L).comp
        ((fderiv ℝ (fderiv ℝ u) (ι ξ₀)).comp L)) ξ₀ :=
    ((ContinuousLinearMap.compL ℝ V₁ ((V₁ × V₂) × ℝ) ℝ).flip L).hasFDerivAt.comp ξ₀
      (hfd_diff.hasFDerivAt.comp ξ₀ (hι ξ₀))
  rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
  change fderiv ℝ (fderiv ℝ (u ∘ ι)) ξ₀ v w = _; rw [hfeq.fderiv_eq, hcomp_fd.fderiv]; rfl

private lemma matrixBilinearForm_basisFun_gradient_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : Matrix ι ι ℝ) (u : EuclideanSpace ℝ ι → ℝ) (i : ι) (w : EuclideanSpace ℝ ι) :
    matrixBilinearForm a (EuclideanSpace.basisFun ι ℝ i) (∇ u w) =
      ∑ j, a i j * fderiv ℝ u w (EuclideanSpace.single j 1) := by
  have hcoord : ∀ j, (∇ u w) j = fderiv ℝ u w (EuclideanSpace.single j 1) := fun j ↦ by
    rw [← EuclideanSpace.inner_basisFun_real, inner_gradient_left, EuclideanSpace.basisFun_apply]
  rw [matrixBilinearForm_apply, EuclideanSpace.basisFun_apply]
  simp only [dotProduct, Matrix.mulVec]; rw [Finset.sum_eq_single i]
  · change (EuclideanSpace.single i (1 : ℝ)) i * _ = _
    simp only [PiLp.single_apply, ite_true, one_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hcoord j]
  · intro k _ hki; change (EuclideanSpace.single i (1 : ℝ)) k * _ = 0
    rw [show (EuclideanSpace.single i (1 : ℝ)) k = 0 by simp [hki], zero_mul]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

private lemma divMatrixGradient_eq_double_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {u : EuclideanSpace ℝ ι → ℝ}
    {ξ₀ : EuclideanSpace ℝ ι} (ha : ∀ i j, DifferentiableAt ℝ (fun w ↦ a w i j) ξ₀)
    (hu : ContDiffAt ℝ 2 u ξ₀) :
    divMatrixGradient a u ξ₀ = ∑ i, ∑ j,
      (fderiv ℝ (fun w ↦ a w i j) ξ₀ (EuclideanSpace.single i 1) *
          iteratedFDeriv ℝ 1 u ξ₀ ![EuclideanSpace.single j 1] +
        a ξ₀ i j *
          iteratedFDeriv ℝ 2 u ξ₀ ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]) := by
  rw [divMatrixGradient_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show (fun w ↦ matrixBilinearForm (a w) (EuclideanSpace.basisFun ι ℝ i) (∇ u w)) =
    fun w ↦ ∑ j, a w i j * fderiv ℝ u w (EuclideanSpace.single j 1) from
      funext fun w ↦ matrixBilinearForm_basisFun_gradient_eq (a w) u i w,
    EuclideanSpace.basisFun_apply]
  have hdu : DifferentiableAt ℝ (fderiv ℝ u) ξ₀ :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have htd : ∀ j, DifferentiableAt ℝ (fun w ↦ a w i j * fderiv ℝ u w (EuclideanSpace.single j 1))
      ξ₀ := fun j ↦ (ha i j).mul (hdu.clm_apply (differentiableAt_const _))
  rw [(DifferentiableAt.fun_sum fun j _ ↦ htd j).lineDeriv_eq_fderiv,
    fderiv_fun_sum fun j _ ↦ htd j, sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [((ha i j).hasFDerivAt.fun_mul
    (hdu.clm_apply (differentiableAt_const (EuclideanSpace.single j (1 : ℝ)))).hasFDerivAt).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  have h1 : fderiv ℝ u ξ₀ (EuclideanSpace.single j 1) =
      iteratedFDeriv ℝ 1 u ξ₀ ![EuclideanSpace.single j 1] := by rw [iteratedFDeriv_one_apply]; rfl
  have h2 : fderiv ℝ (fun w ↦ fderiv ℝ u w (EuclideanSpace.single j 1)) ξ₀
      (EuclideanSpace.single i 1) =
      iteratedFDeriv ℝ 2 u ξ₀ ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] := by
    have hclm := (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).hasFDerivAt.comp ξ₀
      hdu.hasFDerivAt
    change fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)) ∘ fderiv ℝ u)
      ξ₀ (EuclideanSpace.single i 1) = _
    rw [hclm.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      iteratedFDeriv_two_apply]; rfl
  rw [h1, h2]; ring

private lemma mem_ball_prod3_coords {V₁ V₂ : Type*} [PseudoMetricSpace V₁] [PseudoMetricSpace V₂]
    {ξ₀ : V₁} {η₀ : V₂} {t₀ r δ : ℝ} (hr : 0 < r) {q : (V₁ × V₂) × ℝ}
    (hq : q ∈ Metric.ball ((ξ₀, η₀), t₀) (min (3 * r / 4) (3 * δ / 4))) :
    q.1.1 ∈ Metric.ball ξ₀ r ∧ q.1.2 ∈ Metric.ball η₀ r ∧
    q.1.1 ∈ Metric.closedBall ξ₀ (3 * r / 4) ∧ q.1.2 ∈ Metric.closedBall η₀ (3 * r / 4) ∧
    t₀ - 3 * δ / 4 ≤ q.2 := by
  have hq' := Metric.mem_ball.mp hq
  have h1 : dist q.1 (ξ₀, η₀) < min (3 * r / 4) (3 * δ / 4) := lt_of_le_of_lt (le_max_left _ _) hq'
  have h11 : dist q.1.1 ξ₀ < 3 * r / 4 :=
    (lt_of_le_of_lt (le_max_left _ _) h1).trans_le (min_le_left _ _)
  have h12 : dist q.1.2 η₀ < 3 * r / 4 :=
    (lt_of_le_of_lt (le_max_right _ _) h1).trans_le (min_le_left _ _)
  have h2 : dist q.2 t₀ < 3 * δ / 4 :=
    (lt_of_le_of_lt (le_max_right _ _) hq').trans_le (min_le_right _ _)
  rw [Real.dist_eq, abs_lt] at h2
  exact ⟨Metric.mem_ball.mpr (by linarith), Metric.mem_ball.mpr (by linarith),
    Metric.mem_closedBall.mpr h11.le, Metric.mem_closedBall.mpr h12.le, by linarith⟩

end CalcHelpers

/-! ### Section 2: Chart, Smoothness, and Laplace–Beltrami Helpers -/

section ManifoldHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
private lemma contMDiffOn_finset_sum {ι : Type*} {s : Finset ι} {U : Set M}
    {f : ι → M → ℝ} (hf : ∀ k ∈ s, ContMDiffOn I 𝓘(ℝ) ∞ (f k) U) :
    ContMDiffOn I 𝓘(ℝ) ∞ (fun x ↦ ∑ k ∈ s, f k x) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contMDiffOn_const
  | @insert a t ha ih =>
    rw [show (fun x ↦ ∑ k ∈ insert a t, f k x) = fun x ↦ f a x + ∑ k ∈ t, f k x by
      ext x; exact Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

private lemma exists_chart_closedBall_in_open {n : ℕ} (hdim : Module.finrank ℝ E = n + 1)
    {U : Set M} (hU : IsOpen U) {p : M} (hp : p ∈ U) :
    ∃ r > 0, Metric.closedBall (hkCoordToEuc I hdim p p) r ⊆ hkCoordTarget I hdim p ∧
      hkCoordFromEuc I hdim p '' Metric.closedBall (hkCoordToEuc I hdim p p) r ⊆ U := by
  have hp_src := mem_chart_source H p
  have hopen := (contMDiffOn_hkCoordFromEuc (I := I) hdim p).continuousOn.isOpen_inter_preimage
    (isOpen_hkCoordTarget hdim p) hU
  have hmem : hkCoordToEuc I hdim p p ∈ hkCoordTarget I hdim p ∩ hkCoordFromEuc I hdim p ⁻¹' U :=
    ⟨hkCoordToEuc_mem_hkCoordTarget hdim hp_src,
      by simpa only [mem_preimage, hkCoordFromEuc_hkCoordToEuc hdim hp_src] using hp⟩
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hopen.mem_nhds hmem)
  exact ⟨r, hr, hsub.trans inter_subset_left, image_subset_iff.mpr (hsub.trans inter_subset_right)⟩

private lemma exists_common_chart_closedBall_in_open {n : ℕ} (hdim : Module.finrank ℝ E = n + 1)
    {U : Set M} (hU : IsOpen U) {x y : M} (hx : x ∈ U) (hy : y ∈ U) :
    ∃ r > 0, Metric.closedBall (hkCoordToEuc I hdim x x) r ⊆ hkCoordTarget I hdim x ∧
      Metric.closedBall (hkCoordToEuc I hdim y y) r ⊆ hkCoordTarget I hdim y ∧
      hkCoordFromEuc I hdim x '' Metric.closedBall (hkCoordToEuc I hdim x x) r ⊆ U ∧
      hkCoordFromEuc I hdim y '' Metric.closedBall (hkCoordToEuc I hdim y y) r ⊆ U := by
  obtain ⟨rx, hrx, hbx, hclx⟩ := exists_chart_closedBall_in_open I hdim hU hx
  obtain ⟨ry, hry, hby, hcly⟩ := exists_chart_closedBall_in_open I hdim hU hy
  exact ⟨min rx ry, lt_min hrx hry,
    (Metric.closedBall_subset_closedBall (min_le_left _ _)).trans hbx,
    (Metric.closedBall_subset_closedBall (min_le_right _ _)).trans hby,
    (image_mono (Metric.closedBall_subset_closedBall (min_le_left _ _))).trans hclx,
    (image_mono (Metric.closedBall_subset_closedBall (min_le_right _ _))).trans hcly⟩

omit [I.Boundaryless] in
private lemma chart_pullback_smooth_local {n : ℕ} (hdim : Module.finrank ℝ E = n + 1) (p : M)
    {r : ℝ} (hr_tgt : Metric.closedBall (hkCoordToEuc I hdim p p) r ⊆ hkCoordTarget I hdim p)
    {Ω : Opens M}
    (hr_Ω : hkCoordFromEuc I hdim p '' Metric.closedBall (hkCoordToEuc I hdim p p) r ⊆ (Ω : Set M))
    {u : M → ℝ} (hu : ContMDiffOn I 𝓘(ℝ) ∞ u (Ω : Set M)) :
    ContDiffOn ℝ ∞ (u ∘ hkCoordFromEuc I hdim p) (Metric.ball (hkCoordToEuc I hdim p p) r) :=
  contMDiffOn_iff_contDiffOn.mp <| hu.comp
    ((contMDiffOn_hkCoordFromEuc hdim p).mono (Metric.ball_subset_closedBall.trans hr_tgt))
    fun ξ hξ ↦ hr_Ω ⟨ξ, Metric.ball_subset_closedBall hξ, rfl⟩

omit [I.Boundaryless] in
private lemma contDiffOn_kernelTerm_factors {n : ℕ} (hdim : Module.finrank ℝ E = n + 1) (x₀ y₀ : M)
    {t₀ r δ : ℝ} (hr : 0 < r) {Ω : Opens M}
    (hbx : Metric.closedBall (hkCoordToEuc I hdim x₀ x₀) r ⊆ hkCoordTarget I hdim x₀)
    (hby : Metric.closedBall (hkCoordToEuc I hdim y₀ y₀) r ⊆ hkCoordTarget I hdim y₀)
    (hclx : hkCoordFromEuc I hdim x₀ '' Metric.closedBall (hkCoordToEuc I hdim x₀ x₀) r ⊆
      (Ω : Set M))
    (hcly : hkCoordFromEuc I hdim y₀ '' Metric.closedBall (hkCoordToEuc I hdim y₀ y₀) r ⊆
      (Ω : Set M))
    (ev : ℝ) {φ : M → ℝ} (hφ : ContMDiffOn I 𝓘(ℝ) ∞ φ (Ω : Set M)) :
    let B := Metric.ball ((hkCoordToEuc I hdim x₀ x₀, hkCoordToEuc I hdim y₀ y₀), t₀)
      (min (3 * r / 4) (3 * δ / 4))
    ContDiffOn ℝ ∞ (fun p : (EuclideanSpace ℝ (Fin (n + 1)) ×
        EuclideanSpace ℝ (Fin (n + 1))) × ℝ ↦ (φ ∘ hkCoordFromEuc I hdim x₀) p.1.1) B ∧
    ContDiffOn ℝ ∞ (fun p : (EuclideanSpace ℝ (Fin (n + 1)) ×
        EuclideanSpace ℝ (Fin (n + 1))) × ℝ ↦ (φ ∘ hkCoordFromEuc I hdim y₀) p.1.2) B ∧
    ContDiffOn ℝ ∞ (fun p : (EuclideanSpace ℝ (Fin (n + 1)) ×
        EuclideanSpace ℝ (Fin (n + 1))) × ℝ ↦ Real.exp (-ev * p.2)) B :=
  ⟨(chart_pullback_smooth_local I hdim x₀ hbx hclx hφ).comp
      (contDiff_fst.comp contDiff_fst).contDiffOn fun _ hp ↦ (mem_ball_prod3_coords hr hp).1,
   (chart_pullback_smooth_local I hdim y₀ hby hcly hφ).comp
      (contDiff_snd.comp contDiff_fst).contDiffOn fun _ hp ↦ (mem_ball_prod3_coords hr hp).2.1,
   (Real.contDiff_exp.comp (contDiff_const.mul contDiff_snd)).contDiffOn⟩

omit [I.Boundaryless] in
private lemma norm_iteratedFDeriv_kernelTerm_le {n : ℕ} (hdim : Module.finrank ℝ E = n + 1)
    (x₀ y₀ : M) {t₀ r δ : ℝ} (hr : 0 < r) {Ω : Opens M}
    (hbx : Metric.closedBall (hkCoordToEuc I hdim x₀ x₀) r ⊆ hkCoordTarget I hdim x₀)
    (hby : Metric.closedBall (hkCoordToEuc I hdim y₀ y₀) r ⊆ hkCoordTarget I hdim y₀)
    (hclx : hkCoordFromEuc I hdim x₀ '' Metric.closedBall (hkCoordToEuc I hdim x₀ x₀) r ⊆
      (Ω : Set M))
    (hcly : hkCoordFromEuc I hdim y₀ '' Metric.closedBall (hkCoordToEuc I hdim y₀ y₀) r ⊆
      (Ω : Set M))
    {ev : ℝ} (hev : 0 ≤ ev) {φ : M → ℝ} (hφ : ContMDiffOn I 𝓘(ℝ) ∞ φ (Ω : Set M))
    {q : (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) × ℝ}
    (hq : q ∈ Metric.ball ((hkCoordToEuc I hdim x₀ x₀, hkCoordToEuc I hdim y₀ y₀), t₀)
      (min (3 * r / 4) (3 * δ / 4))) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun p : (EuclideanSpace ℝ (Fin (n + 1)) ×
        EuclideanSpace ℝ (Fin (n + 1))) × ℝ ↦ Real.exp (-ev * p.2) *
        φ (hkCoordFromEuc I hdim x₀ p.1.1) * φ (hkCoordFromEuc I hdim y₀ p.1.2)) q‖ ≤
      ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * ∑ a ∈ Finset.range (i + 1), (i.choose a : ℝ) *
        ((ev ^ (j - i) * Real.exp (-ev * (q.2 / 2)) *
            ‖iteratedFDeriv ℝ a (φ ∘ hkCoordFromEuc I hdim x₀) q.1.1‖) *
          (Real.exp (-ev * (q.2 / 2)) *
            ‖iteratedFDeriv ℝ (i - a) (φ ∘ hkCoordFromEuc I hdim y₀) q.1.2‖)) := by
  obtain ⟨hf₁, hf₂, hf₃⟩ := contDiffOn_kernelTerm_factors I hdim x₀ y₀ hr hbx hby hclx hcly ev hφ
  refine (norm_iteratedFDeriv_prod3_le (f₁ := φ ∘ hkCoordFromEuc I hdim x₀)
    (f₂ := φ ∘ hkCoordFromEuc I hdim y₀) (f₃ := fun s ↦ Real.exp (-ev * s))
    isOpen_ball hf₁ hf₂ hf₃ hq j).trans_eq ?_
  have hexp : Real.exp (-ev * q.2) = Real.exp (-ev * (q.2 / 2)) * Real.exp (-ev * (q.2 / 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [norm_iteratedFDeriv_exp_neg_mul hev (j - i) q.2, hexp, mul_assoc, Finset.sum_mul]
  congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_
  exact (fun (c₁ c₂ u v e : ℝ) ↦ show c₁ * u * v * (c₂ * (e * e)) = c₁ * ((c₂ * e * u) * (e * v))
    by ring) _ _ _ _ _

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [I.Boundaryless] in
private lemma laplaceBeltrami_finset_sum_const_mul {Ω : Opens M} {φ : ℕ → M → ℝ}
    (hφ : ∀ k, ContMDiffOn I 𝓘(ℝ) ∞ (φ k) (Ω : Set M)) (F : Finset ℕ) (c : ℕ → ℝ)
    {x : M} (hx : x ∈ (Ω : Set M)) :
    laplaceBeltrami I (fun z ↦ ∑ k ∈ F, c k * φ k z) x =
      ∑ k ∈ F, c k * laplaceBeltrami I (φ k) x := by
  classical
  have h2_le : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω) := WithTop.coe_le_coe.2 le_top
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) h2_le
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hcm : ∀ G : Finset ℕ, ContMDiffAt I 𝓘(ℝ) 2 (fun z ↦ ∑ k ∈ G, c k * φ k z) x := fun G ↦
    ((contMDiffOn_finset_sum I fun k _ ↦ contMDiffOn_const.mul (hφ k)).contMDiffAt
      (Ω.isOpen.mem_nhds hx)).of_le h2_le
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hfun : (fun z ↦ ∑ k ∈ insert a t, c k * φ k z) =
        (c a • φ a) + fun z ↦ ∑ k ∈ t, c k * φ k z := by
      ext z; simp only [Finset.sum_insert ha, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have ha2 := ((hφ a).contMDiffAt (Ω.isOpen.mem_nhds hx)).of_le h2_le
    have hsmul2 : ContMDiffAt I 𝓘(ℝ) 2 (c a • φ a) x := contMDiffAt_const.mul ha2
    rw [hfun, laplaceBeltrami_add_of_contMDiffAt I hsmul2 (hcm t),
      laplaceBeltrami_smul_of_contMDiffAt I (c a) ha2, ih, Finset.sum_insert ha]

private lemma tendsto_laplaceBeltrami_of_chart_derivs {n : ℕ}
    (hdim : Module.finrank ℝ E = n + 1) (x₀ : M) {f_seq : ℕ → M → ℝ} {f_lim : M → ℝ}
    (hf_seq : ∀ N, ContMDiffAt I 𝓘(ℝ) 2 (f_seq N) x₀) (hf_lim : ContMDiffAt I 𝓘(ℝ) 2 f_lim x₀)
    (h1 : Tendsto (fun N ↦ iteratedFDeriv ℝ 1 (f_seq N ∘ hkCoordFromEuc I hdim x₀)
        (hkCoordToEuc I hdim x₀ x₀)) atTop
      (𝓝 (iteratedFDeriv ℝ 1 (f_lim ∘ hkCoordFromEuc I hdim x₀) (hkCoordToEuc I hdim x₀ x₀))))
    (h2 : Tendsto (fun N ↦ iteratedFDeriv ℝ 2 (f_seq N ∘ hkCoordFromEuc I hdim x₀)
        (hkCoordToEuc I hdim x₀ x₀)) atTop
      (𝓝 (iteratedFDeriv ℝ 2 (f_lim ∘ hkCoordFromEuc I hdim x₀) (hkCoordToEuc I hdim x₀ x₀)))) :
    Tendsto (fun N ↦ laplaceBeltrami I (f_seq N) x₀) atTop (𝓝 (laplaceBeltrami I f_lim x₀)) := by
  let Euc := EuclideanSpace ℝ (Fin (n + 1)); let ξ₀ : Euc := hkCoordToEuc I hdim x₀ x₀
  have hx₀_src := mem_chart_source H x₀
  have hξ₀_tgt : ξ₀ ∈ hkCoordTarget I hdim x₀ := hkCoordToEuc_mem_hkCoordTarget hdim hx₀_src
  have hρ_pos : 0 < chartVolumeDensity (I := I) x₀ x₀ := by
    simpa only [hkChartDensityCoord_apply, ξ₀, hkCoordFromEuc_hkCoordToEuc hdim hx₀_src] using
      hkChartDensityCoord_pos hdim x₀ hξ₀_tgt
  have hfrom_c2 : ContMDiffAt 𝓘(ℝ, Euc) I 2 (hkCoordFromEuc I hdim x₀) ξ₀ :=
    ((contMDiffOn_hkCoordFromEuc hdim x₀).contMDiffAt
      ((isOpen_hkCoordTarget hdim x₀).mem_nhds hξ₀_tgt)).of_le (WithTop.coe_le_coe.2 le_top)
  have hv_c2 : ∀ {f : M → ℝ}, ContMDiffAt I 𝓘(ℝ) 2 f x₀ →
      ContDiffAt ℝ 2 (f ∘ hkCoordFromEuc I hdim x₀) ξ₀ := fun {f} hf ↦ by
    have h' : ContMDiffAt I 𝓘(ℝ) 2 f (hkCoordFromEuc I hdim x₀ ξ₀) := by
      simpa only [ξ₀, hkCoordFromEuc_hkCoordToEuc hdim hx₀_src] using hf
    exact contMDiffAt_iff_contDiffAt.mp (h'.comp ξ₀ hfrom_c2)
  have ha_diff : ∀ i j, DifferentiableAt ℝ (fun w ↦ hkChartDivMatrix I hdim x₀ w i j) ξ₀ :=
    fun i j ↦ ((contDiffOn_hkChartDivMatrix_entry hdim x₀ i j).contDiffAt
      ((isOpen_hkCoordTarget hdim x₀).mem_nhds hξ₀_tgt)).differentiableAt (by simp)
  have hsum_t : ∀ (s : Finset (Fin (n + 1))) {g : Fin (n + 1) → ℕ → ℝ} {l : Fin (n + 1) → ℝ},
      (∀ i ∈ s, Tendsto (g i) atTop (𝓝 (l i))) →
      Tendsto (fun N ↦ ∑ i ∈ s, g i N) atTop (𝓝 (∑ i ∈ s, l i)) := fun s g l hg ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hg a (Finset.mem_insert_self a t)).add
        (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
  have hdiv_tend : Tendsto (fun N ↦ divMatrixGradient (hkChartDivMatrix I hdim x₀)
        (f_seq N ∘ hkCoordFromEuc I hdim x₀) ξ₀) atTop
      (𝓝 (divMatrixGradient (hkChartDivMatrix I hdim x₀) (f_lim ∘ hkCoordFromEuc I hdim x₀) ξ₀))
        := by
    simp_rw [divMatrixGradient_eq_double_sum ha_diff (hv_c2 (hf_seq _)),
      divMatrixGradient_eq_double_sum ha_diff (hv_c2 hf_lim)]
    refine hsum_t Finset.univ fun i _ ↦ hsum_t Finset.univ fun j _ ↦ ?_
    exact ((((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ Euc) ℝ
      ![EuclideanSpace.single j 1]).continuous.tendsto _).comp h1).const_mul _).add
      ((((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ Euc) ℝ
        ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]).continuous.tendsto _).comp
        h2).const_mul _)
  have hmul : ∀ {f : M → ℝ}, ContMDiffAt I 𝓘(ℝ) 2 f x₀ →
      chartVolumeDensity (I := I) x₀ x₀ * laplaceBeltrami I f x₀ =
        divMatrixGradient (hkChartDivMatrix I hdim x₀) (f ∘ hkCoordFromEuc I hdim x₀) ξ₀ :=
    fun hf ↦ hkChartVolumeDensity_mul_laplaceBeltrami_eq_divMatrixGradient hdim x₀ hx₀_src hf
  simpa only [← hmul (hf_seq _), ← hmul hf_lim, inv_mul_cancel_left₀ hρ_pos.ne'] using
    hdiv_tend.const_mul (chartVolumeDensity (I := I) x₀ x₀)⁻¹

private lemma laplaceBeltrami_congr_of_eqOn_open {n : ℕ} (hdim : Module.finrank ℝ E = n + 1)
    {U : Set M} (hU : IsOpen U) {f g : M → ℝ} (hfg : Set.EqOn f g U)
    {x : M} (hx : x ∈ U) (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) :
    laplaceBeltrami I f x = laplaceBeltrami I g x := by
  have hx_src := mem_chart_source H x
  have hfev : f =ᶠ[𝓝 x] g := Filter.mem_of_superset (hU.mem_nhds hx) hfg
  have hcomp_ev : (f ∘ hkCoordFromEuc I hdim x) =ᶠ[𝓝 (hkCoordToEuc I hdim x x)]
      (g ∘ hkCoordFromEuc I hdim x) := by
    have hcont := (contMDiffOn_hkCoordFromEuc (I := I) hdim x).continuousOn.continuousAt
      ((isOpen_hkCoordTarget (I := I) hdim x).mem_nhds
        (hkCoordToEuc_mem_hkCoordTarget (I := I) hdim hx_src))
    filter_upwards [hcont.preimage_mem_nhds (by
      simpa only [hkCoordFromEuc_hkCoordToEuc (I := I) hdim hx_src] using hU.mem_nhds hx)] with ξ hξ
    exact hfg hξ
  exact tendsto_nhds_unique tendsto_const_nhds <|
    tendsto_laplaceBeltrami_of_chart_derivs I hdim x (f_seq := fun _ ↦ f) (f_lim := g)
      (fun _ ↦ hf) (hf.congr_of_eventuallyEq hfev.symm)
      (by rw [(hcomp_ev.iteratedFDeriv ℝ 1).self_of_nhds]; exact tendsto_const_nhds)
      (by rw [(hcomp_ev.iteratedFDeriv ℝ 2).self_of_nhds]; exact tendsto_const_nhds)

end ManifoldHelpers

/-! ### Section 3: Spectral Definition and Basic Algebraic Properties -/

section DomainHeatKernelSection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

private def chosenSmoothBasis (hdim : 1 ≤ Module.finrank ℝ E) (Ω : Opens M)
    (hne : (Ω : Set M).Nonempty) (hΩ : IsCompact (closure (Ω : Set M))) :=
  (exists_smooth_dirichlet_eigenbasis_of_isCompact_closure I hdim Ω hne hΩ).choose

private def chosenSmoothEig (hdim : 1 ≤ Module.finrank ℝ E) (Ω : Opens M)
    (hne : (Ω : Set M).Nonempty) (hΩ : IsCompact (closure (Ω : Set M))) :=
  (exists_smooth_dirichlet_eigenbasis_of_isCompact_closure I hdim Ω hne hΩ).choose_spec.choose

private def chosenSmoothU (hdim : 1 ≤ Module.finrank ℝ E) (Ω : Opens M)
    (hne : (Ω : Set M).Nonempty) (hΩ : IsCompact (closure (Ω : Set M))) :=
  (exists_smooth_dirichlet_eigenbasis_of_isCompact_closure I hdim Ω hne
    hΩ).choose_spec.choose_spec.choose

private def chosenSmoothPhi (hdim : 1 ≤ Module.finrank ℝ E) (Ω : Opens M)
    (hne : (Ω : Set M).Nonempty) (hΩ : IsCompact (closure (Ω : Set M))) :=
  (exists_smooth_dirichlet_eigenbasis_of_isCompact_closure I hdim Ω hne
    hΩ).choose_spec.choose_spec.choose_spec.choose

private lemma chosenSmooth_spec (hdim : 1 ≤ Module.finrank ℝ E) (Ω : Opens M)
    (hne : (Ω : Set M).Nonempty) (hΩ : IsCompact (closure (Ω : Set M))) :
    let b := chosenSmoothBasis I hdim Ω hne hΩ; let eig := chosenSmoothEig I hdim Ω hne hΩ
    let u := chosenSmoothU I hdim Ω hne hΩ; let φ := chosenSmoothPhi I hdim Ω hne hΩ
    Monotone eig ∧ (∀ k, 0 ≤ eig k) ∧ Tendsto eig atTop atTop ∧
    (∀ k, DomainH10.toLpRestrict I Ω (u k) = b k) ∧
    (∀ k (v : DomainH10 I Ω),
      DomainH10.dirichletForm (u k) v = eig k * ⟪b k, DomainH10.toLpRestrict I Ω v⟫_ℝ) ∧
    (∀ k {lam : ℝ} (hlam : 0 < lam),
      dirichletResolventL2 I Ω hlam (b k) = (eig k + lam)⁻¹ • b k) ∧
    (∀ k, ContMDiffOn I 𝓘(ℝ) ∞ (φ k) (Ω : Set M)) ∧
    (∀ k, (b k : M → ℝ) =ᵐ[(riemannianVolume I M).restrict (Ω : Set M)] φ k) ∧
    (∀ k, ∀ x ∈ (Ω : Set M), -laplaceBeltrami I (φ k) x = eig k * φ k x) :=
  (exists_smooth_dirichlet_eigenbasis_of_isCompact_closure I hdim Ω hne
    hΩ).choose_spec.choose_spec.choose_spec.choose_spec

/-- **Spectral Dirichlet heat kernel on a precompact open domain**: defined on `Ω × Ω × (0, ∞)` by
the eigenfunction expansion `∑' k, exp (-eig k * t) * φ k x * φ k y` for a smooth orthonormal
Dirichlet eigenbasis `(φ k, eig k)` of `Ω`, and extended by `0` outside `Ω × Ω × (0, ∞)`. -/
def domainHeatKernel (hdim : 1 ≤ Module.finrank ℝ E) (Ω : Opens M)
    (hne : (Ω : Set M).Nonempty) (hΩ : IsCompact (closure (Ω : Set M))) (x y : M) (t : ℝ) : ℝ :=
  @ite ℝ (x ∈ (Ω : Set M) ∧ y ∈ (Ω : Set M) ∧ 0 < t) (Classical.propDecidable _)
    (∑' k : ℕ, Real.exp (-chosenSmoothEig I hdim Ω hne hΩ k * t) *
      chosenSmoothPhi I hdim Ω hne hΩ k x * chosenSmoothPhi I hdim Ω hne hΩ k y)
    0

private lemma domainHeatKernel_of_mem (hdim : 1 ≤ Module.finrank ℝ E) (Ω : Opens M)
    (hne : (Ω : Set M).Nonempty) (hΩ : IsCompact (closure (Ω : Set M)))
    {x y : M} {t : ℝ} (hx : x ∈ (Ω : Set M)) (hy : y ∈ (Ω : Set M)) (ht : 0 < t) :
    domainHeatKernel I hdim Ω hne hΩ x y t =
      ∑' k : ℕ, Real.exp (-chosenSmoothEig I hdim Ω hne hΩ k * t) *
        chosenSmoothPhi I hdim Ω hne hΩ k x * chosenSmoothPhi I hdim Ω hne hΩ k y := by
  rw [domainHeatKernel]
  exact (@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ absurd ⟨hx, hy, ht⟩ h

/-- Outside `Ω × Ω × (0, ∞)`, `domainHeatKernel` vanishes identically. -/
theorem domainHeatKernel_eq_zero_of_not_mem (hdim : 1 ≤ Module.finrank ℝ E) (Ω : Opens M)
    (hne : (Ω : Set M).Nonempty) (hΩ : IsCompact (closure (Ω : Set M)))
    {x y : M} {t : ℝ} (h : ¬ (x ∈ (Ω : Set M) ∧ y ∈ (Ω : Set M) ∧ 0 < t)) :
    domainHeatKernel I hdim Ω hne hΩ x y t = 0 := by
  rw [domainHeatKernel]
  exact (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun h' ↦ absurd h' h

/-- Spatial symmetry `p_Ω(x, y, t) = p_Ω(y, x, t)` of the Dirichlet heat kernel. -/
theorem domainHeatKernel_symm (hdim : 1 ≤ Module.finrank ℝ E) (Ω : Opens M)
    (hne : (Ω : Set M).Nonempty) (hΩ : IsCompact (closure (Ω : Set M))) (x y : M) (t : ℝ) :
    domainHeatKernel I hdim Ω hne hΩ x y t = domainHeatKernel I hdim Ω hne hΩ y x t := by
  by_cases h : x ∈ (Ω : Set M) ∧ y ∈ (Ω : Set M) ∧ 0 < t
  · rw [domainHeatKernel_of_mem I hdim Ω hne hΩ h.1 h.2.1 h.2.2,
      domainHeatKernel_of_mem I hdim Ω hne hΩ h.2.1 h.1 h.2.2]; congr 1; ext k; ring
  · rw [domainHeatKernel_eq_zero_of_not_mem I hdim Ω hne hΩ h,
      domainHeatKernel_eq_zero_of_not_mem I hdim Ω hne hΩ fun h2 ↦ h ⟨h2.2.1, h2.1, h2.2.2⟩]

/-- Nonnegativity on the spatial diagonal `0 ≤ p_Ω(x, x, t)`. -/
theorem domainHeatKernel_diag_nonneg (hdim : 1 ≤ Module.finrank ℝ E) (Ω : Opens M)
    (hne : (Ω : Set M).Nonempty) (hΩ : IsCompact (closure (Ω : Set M))) (x : M) (t : ℝ) :
    0 ≤ domainHeatKernel I hdim Ω hne hΩ x x t := by
  by_cases h : x ∈ (Ω : Set M) ∧ x ∈ (Ω : Set M) ∧ 0 < t
  · rw [domainHeatKernel_of_mem I hdim Ω hne hΩ h.1 h.2.1 h.2.2]
    exact tsum_nonneg fun k ↦ by
      rw [mul_assoc]; exact mul_nonneg (Real.exp_pos _).le (mul_self_nonneg _)
  · rw [domainHeatKernel_eq_zero_of_not_mem I hdim Ω hne hΩ h]

/-! ### Section 4: Uniform Chart Derivative Bounds, `C^∞` Regularity, and Heat Equation -/

omit [T2Space M] in
private lemma exists_uniform_partialSum_chart_bound {n : ℕ}
    (hdim : Module.finrank ℝ E = n + 1) (x₀ y₀ : M) {t₀ r δ : ℝ}
    (hr : 0 < r) (hδ : 0 < δ) (hδ_lt : δ < t₀)
    (hbx : Metric.closedBall (hkCoordToEuc I hdim x₀ x₀) r ⊆ hkCoordTarget I hdim x₀)
    (hby : Metric.closedBall (hkCoordToEuc I hdim y₀ y₀) r ⊆ hkCoordTarget I hdim y₀) (j : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (Ω : Opens M),
      hkCoordFromEuc I hdim x₀ '' Metric.closedBall (hkCoordToEuc I hdim x₀ x₀) r ⊆ (Ω : Set M) →
      hkCoordFromEuc I hdim y₀ '' Metric.closedBall (hkCoordToEuc I hdim y₀ y₀) r ⊆ (Ω : Set M) →
      ∀ (b : HilbertBasis ℕ ℝ (Lp ℝ 2 ((riemannianVolume I M).restrict (Ω : Set M))))
        (eig : ℕ → ℝ), (∀ k, 0 ≤ eig k) → ∀ (φ : ℕ → M → ℝ),
        (∀ k, ContMDiffOn I 𝓘(ℝ) ∞ (φ k) (Ω : Set M)) →
        (∀ k, (b k : M → ℝ) =ᵐ[(riemannianVolume I M).restrict (Ω : Set M)] φ k) →
        (∀ k, ∀ x ∈ (Ω : Set M), -laplaceBeltrami I (φ k) x = eig k * φ k x) →
        ∀ q ∈ Metric.ball ((hkCoordToEuc I hdim x₀ x₀, hkCoordToEuc I hdim y₀ y₀), t₀)
            (min (3 * r / 4) (3 * δ / 4)),
          ∀ F : Finset ℕ, ∑ k ∈ F, ‖iteratedFDeriv ℝ j
            (fun p : (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) × ℝ ↦
              Real.exp (-eig k * p.2) * φ k (hkCoordFromEuc I hdim x₀ p.1.1) *
                φ k (hkCoordFromEuc I hdim y₀ p.1.2)) q‖ ≤ B := by
  have hr₁_pos : 0 < 3 * r / 4 := by linarith
  have hr₁_lt : 3 * r / 4 < r := by linarith
  have ht_min : 0 < t₀ - 3 * δ / 4 := by linarith
  choose Bx _ hBx using fun a c : ℕ ↦
    exists_parseval_chart_iteratedFDeriv_bound hdim x₀ hr₁_pos hr₁_lt hbx a c ht_min
  choose By _ hBy using fun b' : ℕ ↦
    exists_parseval_chart_iteratedFDeriv_bound hdim y₀ hr₁_pos hr₁_lt hby b' 0 ht_min
  refine ⟨∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * ∑ a ∈ Finset.range (i + 1),
      (i.choose a : ℝ) * (Real.sqrt (Bx a (j - i)) * Real.sqrt (By (i - a))),
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ by positivity),
    fun Ω hclx hcly b eig heig φ hφ_cd hbφ hφ_eig q hq F ↦ ?_⟩
  obtain ⟨_, _, hq11, hq12, hqt⟩ := mem_ball_prod3_coords hr hq
  refine (Finset.sum_le_sum fun k _ ↦ norm_iteratedFDeriv_kernelTerm_le I hdim x₀ y₀ hr hbx hby
    hclx hcly (heig k) (hφ_cd k) hq j).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦ ?_) (Nat.cast_nonneg _)
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_weighted_exp_cs_bound
    (hBx a (j - i) Ω hclx b eig heig φ hφ_cd hbφ hφ_eig hqt q.1.1 hq11 F)
    (hBy (i - a) Ω hcly b eig heig φ hφ_cd hbφ hφ_eig hqt q.1.2 hq12 F)) (Nat.cast_nonneg _)

omit [T2Space M] in
private lemma summable_eigenbasis_kernel_term (hdim : 1 ≤ Module.finrank ℝ E) {Ω : Opens M}
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 ((riemannianVolume I M).restrict (Ω : Set M))))
    (eig : ℕ → ℝ) (heig : ∀ k, 0 ≤ eig k) (φ : ℕ → M → ℝ)
    (hφ_cd : ∀ k, ContMDiffOn I 𝓘(ℝ) ∞ (φ k) (Ω : Set M))
    (hbφ : ∀ k, (b k : M → ℝ) =ᵐ[(riemannianVolume I M).restrict (Ω : Set M)] φ k)
    (hφ_eig : ∀ k, ∀ x ∈ (Ω : Set M), -laplaceBeltrami I (φ k) x = eig k * φ k x)
    {x y : M} (hx : x ∈ (Ω : Set M)) (hy : y ∈ (Ω : Set M)) {t : ℝ} (ht : 0 < t) :
    Summable (fun k : ℕ ↦ Real.exp (-eig k * t) * φ k x * φ k y) := by
  obtain ⟨n, hdim'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hdim)
  obtain ⟨r, hr, hbx, hby, hclx, hcly⟩ :=
    exists_common_chart_closedBall_in_open I hdim' Ω.isOpen hx hy
  obtain ⟨B, _, hB⟩ := exists_uniform_partialSum_chart_bound I hdim' x y hr (half_pos ht)
    (half_lt_self ht) hbx hby 0
  refine Summable.of_abs (summable_of_sum_le (c := B) (fun _ ↦ abs_nonneg _) fun F ↦ ?_)
  refine (le_of_eq (Finset.sum_congr rfl fun k _ ↦ ?_)).trans (hB Ω hclx hcly b eig heig φ hφ_cd
    hbφ hφ_eig _ (Metric.mem_ball_self (lt_min (by linarith) (by linarith))) F)
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs,
    hkCoordFromEuc_hkCoordToEuc hdim' (mem_chart_source H x),
    hkCoordFromEuc_hkCoordToEuc hdim' (mem_chart_source H y)]

private lemma chart_smooth_and_unif_domainHeatKernel {n : ℕ}
    (hdim : Module.finrank ℝ E = n + 1) (x₀ y₀ : M) {t₀ r δ : ℝ}
    (hr : 0 < r) (hδ : 0 < δ) (hδ_lt : δ < t₀)
    (hbx : Metric.closedBall (hkCoordToEuc I hdim x₀ x₀) r ⊆ hkCoordTarget I hdim x₀)
    (hby : Metric.closedBall (hkCoordToEuc I hdim y₀ y₀) r ⊆ hkCoordTarget I hdim y₀)
    (Ω : Opens M) (hne : (Ω : Set M).Nonempty) (hΩ : IsCompact (closure (Ω : Set M)))
    (hclx : hkCoordFromEuc I hdim x₀ '' Metric.closedBall (hkCoordToEuc I hdim x₀ x₀) r ⊆
      (Ω : Set M))
    (hcly : hkCoordFromEuc I hdim y₀ '' Metric.closedBall (hkCoordToEuc I hdim y₀ y₀) r ⊆
      (Ω : Set M)) :
    let hdim1 : 1 ≤ Module.finrank ℝ E := by omega
    let eig := chosenSmoothEig I hdim1 Ω hne hΩ; let φ := chosenSmoothPhi I hdim1 Ω hne hΩ
    let z₀ := ((hkCoordToEuc I hdim x₀ x₀, hkCoordToEuc I hdim y₀ y₀), t₀)
    let ρ := min (3 * r / 4) (3 * δ / 4)
    ContDiffOn ℝ ∞ (fun q : (EuclideanSpace ℝ (Fin (n + 1)) ×
        EuclideanSpace ℝ (Fin (n + 1))) × ℝ ↦ domainHeatKernel I hdim1 Ω hne hΩ
          (hkCoordFromEuc I hdim x₀ q.1.1) (hkCoordFromEuc I hdim y₀ q.1.2) q.2)
      (Metric.ball z₀ ρ) ∧
    ∀ j : ℕ, ∀ r' : ℝ, 0 < r' → r' < ρ → TendstoUniformlyOn
      (fun N q ↦ iteratedFDeriv ℝ j (fun p : (EuclideanSpace ℝ (Fin (n + 1)) ×
          EuclideanSpace ℝ (Fin (n + 1))) × ℝ ↦ ∑ k ∈ Finset.range N, Real.exp (-eig k * p.2) *
            φ k (hkCoordFromEuc I hdim x₀ p.1.1) * φ k (hkCoordFromEuc I hdim y₀ p.1.2)) q)
      (iteratedFDeriv ℝ j (fun p : (EuclideanSpace ℝ (Fin (n + 1)) ×
          EuclideanSpace ℝ (Fin (n + 1))) × ℝ ↦ domainHeatKernel I hdim1 Ω hne hΩ
            (hkCoordFromEuc I hdim x₀ p.1.1) (hkCoordFromEuc I hdim y₀ p.1.2) p.2))
      atTop (Metric.closedBall z₀ r') := by
  intro hdim1 eig φ z₀ ρ
  have hspec := chosenSmooth_spec I hdim1 Ω hne hΩ
  have hterm_cd : ∀ k, ContDiffOn ℝ ∞ (fun p : (EuclideanSpace ℝ (Fin (n + 1)) ×
      EuclideanSpace ℝ (Fin (n + 1))) × ℝ ↦ Real.exp (-eig k * p.2) *
        φ k (hkCoordFromEuc I hdim x₀ p.1.1) * φ k (hkCoordFromEuc I hdim y₀ p.1.2))
      (Metric.ball z₀ ρ) := fun k ↦ by
    obtain ⟨h1, h2, h3⟩ := contDiffOn_kernelTerm_factors I hdim x₀ y₀ hr hbx hby hclx hcly
      (eig k) (hspec.2.2.2.2.2.2.1 k)
    exact (h3.mul h1).mul h2
  refine contDiffOn_infty_and_tendstoUniformlyOn_iteratedFDeriv_of_monotone
    (lt_min (by linarith) (by linarith))
    (fun N ↦ ContDiffOn.sum fun k _ ↦ hterm_cd k) (fun q hq ↦ ?_) (fun j ↦ ?_)
  · obtain ⟨hq1, hq2, _, _, hqt⟩ := mem_ball_prod3_coords hr hq
    have hxΩ := hclx ⟨q.1.1, Metric.ball_subset_closedBall hq1, rfl⟩
    have hyΩ := hcly ⟨q.1.2, Metric.ball_subset_closedBall hq2, rfl⟩
    rw [domainHeatKernel_of_mem I hdim1 Ω hne hΩ hxΩ hyΩ (by linarith)]
    exact (summable_eigenbasis_kernel_term I hdim1 (chosenSmoothBasis I hdim1 Ω hne hΩ) eig
      hspec.2.1 φ hspec.2.2.2.2.2.2.1 hspec.2.2.2.2.2.2.2.1 hspec.2.2.2.2.2.2.2.2
      hxΩ hyΩ (by linarith)).hasSum.tendsto_sum_nat
  · obtain ⟨B, _, hB⟩ := exists_uniform_partialSum_chart_bound I hdim x₀ y₀ hr hδ hδ_lt hbx hby j
    exact ⟨B, fun N q hq ↦
      (norm_iteratedFDeriv_finset_sum_le isOpen_ball (fun k _ ↦ hterm_cd k) hq j).trans
        (hB Ω hclx hcly (chosenSmoothBasis I hdim1 Ω hne hΩ) eig hspec.2.1 φ
          hspec.2.2.2.2.2.2.1 hspec.2.2.2.2.2.2.2.1 hspec.2.2.2.2.2.2.2.2 q hq (Finset.range N))⟩

/-- **Domain-independent local chart `C^j` derivative bounds for `domainHeatKernel`.**
For fixed coordinate balls around `x₀, y₀ ∈ M`, `r > 0`, `0 < δ < t₀`, and any derivative
order `j : ℕ`, there is a constant `B` independent of `Ω` bounding `‖iteratedFDeriv ℝ j‖` of the
chart pullback of `domainHeatKernel` on the closed space-time ball of radius `min (r / 2) (δ / 2)`
for every precompact open domain `Ω` containing both chart balls. -/
theorem exists_chart_iteratedFDeriv_bound_domainHeatKernel {n : ℕ}
    (hdim : Module.finrank ℝ E = n + 1) (x₀ y₀ : M) {t₀ r δ : ℝ}
    (hr : 0 < r) (hδ : 0 < δ) (hδ_lt : δ < t₀)
    (hbx : Metric.closedBall (hkCoordToEuc I hdim x₀ x₀) r ⊆ hkCoordTarget I hdim x₀)
    (hby : Metric.closedBall (hkCoordToEuc I hdim y₀ y₀) r ⊆ hkCoordTarget I hdim y₀) (j : ℕ) :
    ∃ B : ℝ, ∀ (Ω : Opens M) (hne : (Ω : Set M).Nonempty)
        (hΩ : IsCompact (closure (Ω : Set M))),
      hkCoordFromEuc I hdim x₀ '' Metric.closedBall (hkCoordToEuc I hdim x₀ x₀) r ⊆ (Ω : Set M) →
      hkCoordFromEuc I hdim y₀ '' Metric.closedBall (hkCoordToEuc I hdim y₀ y₀) r ⊆ (Ω : Set M) →
      ∀ z ∈ Metric.closedBall ((hkCoordToEuc I hdim x₀ x₀, hkCoordToEuc I hdim y₀ y₀), t₀)
          (min (r / 2) (δ / 2)),
        ‖iteratedFDeriv ℝ j
          (fun q : (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) × ℝ ↦
            domainHeatKernel I (by omega) Ω hne hΩ
              (hkCoordFromEuc I hdim x₀ q.1.1) (hkCoordFromEuc I hdim y₀ q.1.2) q.2) z‖ ≤ B := by
  obtain ⟨B, _, hB⟩ := exists_uniform_partialSum_chart_bound I hdim x₀ y₀ hr hδ hδ_lt hbx hby j
  refine ⟨B, fun Ω hne hΩ hclx hcly z hz ↦ ?_⟩
  have hdim1 : 1 ≤ Module.finrank ℝ E := by omega
  have hspec := chosenSmooth_spec I hdim1 Ω hne hΩ
  have hr'_lt : min (r / 2) (δ / 2) < min (3 * r / 4) (3 * δ / 4) := lt_min
    ((min_le_left _ _).trans_lt (by linarith)) ((min_le_right _ _).trans_lt (by linarith))
  have hz_ball := Metric.closedBall_subset_ball hr'_lt hz
  have hunif := (chart_smooth_and_unif_domainHeatKernel I hdim x₀ y₀ hr hδ hδ_lt hbx hby Ω hne hΩ
    hclx hcly).2 j _ (lt_min (half_pos hr) (half_pos hδ)) hr'_lt
  refine le_of_tendsto (hunif.tendsto_at hz).norm (Filter.Eventually.of_forall fun N ↦ ?_)
  refine (norm_iteratedFDeriv_finset_sum_le isOpen_ball (fun k _ ↦ ?_) hz_ball j).trans
    (hB Ω hclx hcly (chosenSmoothBasis I hdim1 Ω hne hΩ) (chosenSmoothEig I hdim1 Ω hne hΩ)
      hspec.2.1 (chosenSmoothPhi I hdim1 Ω hne hΩ) hspec.2.2.2.2.2.2.1 hspec.2.2.2.2.2.2.2.1
      hspec.2.2.2.2.2.2.2.2 z hz_ball (Finset.range N))
  obtain ⟨h1, h2, h3⟩ := contDiffOn_kernelTerm_factors I hdim x₀ y₀ hr hbx hby hclx hcly
    (chosenSmoothEig I hdim1 Ω hne hΩ k) (hspec.2.2.2.2.2.2.1 k)
  exact (h3.mul h1).mul h2

/-- Joint space-time `C^∞` regularity of `domainHeatKernel` on `(Ω × Ω) × (0, ∞)`. -/
theorem contMDiffOn_domainHeatKernel (hdim : 1 ≤ Module.finrank ℝ E) (Ω : Opens M)
    (hne : (Ω : Set M).Nonempty) (hΩ : IsCompact (closure (Ω : Set M))) :
    ContMDiffOn ((I.prod I).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
      (fun q : (M × M) × ℝ ↦ domainHeatKernel I hdim Ω hne hΩ q.1.1 q.1.2 q.2)
      (((Ω : Set M) ×ˢ (Ω : Set M)) ×ˢ Set.Ioi (0 : ℝ)) := by
  obtain ⟨n, hdim'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hdim)
  let Euc := EuclideanSpace ℝ (Fin (n + 1)); rintro ⟨⟨x₀, y₀⟩, t₀⟩ ⟨⟨hx₀, hy₀⟩, ht₀⟩
  have ht₀_pos : 0 < t₀ := Set.mem_Ioi.mp ht₀
  obtain ⟨r, hr, hbx, hby, hclx, hcly⟩ :=
    exists_common_chart_closedBall_in_open I hdim' Ω.isOpen hx₀ hy₀
  have hcd := (chart_smooth_and_unif_domainHeatKernel I hdim' x₀ y₀ hr (half_pos ht₀_pos)
    (half_lt_self ht₀_pos) hbx hby Ω hne hΩ hclx hcly).1
  have hx₀_src := mem_chart_source H x₀; have hy₀_src := mem_chart_source H y₀
  let Φ : (M × M) × ℝ → (Euc × Euc) × ℝ := fun q ↦
    ((hkCoordToEuc I hdim' x₀ q.1.1, hkCoordToEuc I hdim' y₀ q.1.2), q.2)
  have h1 : ContMDiffAt ((I.prod I).prod 𝓘(ℝ)) 𝓘(ℝ, Euc) ∞ (fun q : (M × M) × ℝ ↦
      hkCoordToEuc I hdim' x₀ q.1.1) ((x₀, y₀), t₀) := ((contMDiffOn_hkCoordToEuc hdim'
        x₀).contMDiffAt ((chartAt H x₀).open_source.mem_nhds hx₀_src)).comp ((x₀, y₀), t₀)
          (contMDiffAt_fst.comp ((x₀, y₀), t₀) contMDiffAt_fst)
  have h2 : ContMDiffAt ((I.prod I).prod 𝓘(ℝ)) 𝓘(ℝ, Euc) ∞ (fun q : (M × M) × ℝ ↦
      hkCoordToEuc I hdim' y₀ q.1.2) ((x₀, y₀), t₀) := ((contMDiffOn_hkCoordToEuc hdim'
        y₀).contMDiffAt ((chartAt H y₀).open_source.mem_nhds hy₀_src)).comp ((x₀, y₀), t₀)
          (contMDiffAt_snd.comp ((x₀, y₀), t₀) contMDiffAt_fst)
  have hΦ_at : ContMDiffAt ((I.prod I).prod 𝓘(ℝ)) 𝓘(ℝ, (Euc × Euc) × ℝ) ∞ Φ ((x₀, y₀), t₀) :=
    (contMDiffAt_prod_module_iff (f := Φ)).mpr
      ⟨(contMDiffAt_prod_module_iff (f := Prod.fst ∘ Φ)).mpr ⟨h1, h2⟩, contMDiffAt_snd⟩
  have hu_at := (contMDiffOn_iff_contDiffOn.mpr hcd).contMDiffAt
    (isOpen_ball.mem_nhds (Metric.mem_ball_self (lt_min (by linarith) (by linarith))))
  refine ((hu_at.comp ((x₀, y₀), t₀) hΦ_at).congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [(((chartAt H x₀).open_source.prod (chartAt H y₀).open_source).prod
    isOpen_univ).mem_nhds ⟨⟨hx₀_src, hy₀_src⟩, trivial⟩] with q hq
  simp only [Φ, Function.comp_apply, hkCoordFromEuc_hkCoordToEuc hdim' hq.1.1,
    hkCoordFromEuc_hkCoordToEuc hdim' hq.1.2]

/-- Pointwise heat equation `∂_t p_Ω(x, y, t) = Δ_x p_Ω(x, y, t)` on `Ω × Ω × (0, ∞)`. -/
theorem deriv_domainHeatKernel_eq_laplaceBeltrami (hdim : 1 ≤ Module.finrank ℝ E) (Ω : Opens M)
    (hne : (Ω : Set M).Nonempty) (hΩ : IsCompact (closure (Ω : Set M)))
    {x y : M} (hx : x ∈ (Ω : Set M)) (hy : y ∈ (Ω : Set M)) {t : ℝ} (ht : 0 < t) :
    deriv (fun s ↦ domainHeatKernel I hdim Ω hne hΩ x y s) t =
      laplaceBeltrami I (fun z ↦ domainHeatKernel I hdim Ω hne hΩ z y t) x := by
  obtain ⟨n, hdim'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hdim)
  let Euc := EuclideanSpace ℝ (Fin (n + 1))
  let eig := chosenSmoothEig I hdim Ω hne hΩ; let φ := chosenSmoothPhi I hdim Ω hne hΩ
  have hspec := chosenSmooth_spec I hdim Ω hne hΩ; have hφ_cd := hspec.2.2.2.2.2.2.1
  obtain ⟨r, hr, hbx, hby, hclx, hcly⟩ :=
    exists_common_chart_closedBall_in_open I hdim' Ω.isOpen hx hy
  obtain ⟨hu_lim_cd, hu_unif⟩ := chart_smooth_and_unif_domainHeatKernel I hdim' x y hr
    (half_pos ht) (half_lt_self ht) hbx hby Ω hne hΩ hclx hcly
  let ξ₀ : Euc := hkCoordToEuc I hdim' x x; let η₀ : Euc := hkCoordToEuc I hdim' y y
  let z₀ : (Euc × Euc) × ℝ := ((ξ₀, η₀), t); let ρ := min (3 * r / 4) (3 * (t / 2) / 4)
  have hρ : 0 < ρ := lt_min (by linarith) (by linarith)
  have hx_src := mem_chart_source H x; have hy_src := mem_chart_source H y
  let u_seq : ℕ → (Euc × Euc) × ℝ → ℝ := fun N p ↦ ∑ k ∈ Finset.range N,
    Real.exp (-eig k * p.2) * φ k (hkCoordFromEuc I hdim' x p.1.1) *
      φ k (hkCoordFromEuc I hdim' y p.1.2)
  let u_lim : (Euc × Euc) × ℝ → ℝ := fun p ↦ domainHeatKernel I hdim Ω hne hΩ
    (hkCoordFromEuc I hdim' x p.1.1) (hkCoordFromEuc I hdim' y p.1.2) p.2
  have h1_z₀ := (hu_unif 1 (ρ / 2) (half_pos hρ) (half_lt_self hρ)).tendsto_at
    (Metric.mem_closedBall_self (half_pos hρ).le)
  have h2_z₀ := (hu_unif 2 (ρ / 2) (half_pos hρ) (half_lt_self hρ)).tendsto_at
    (Metric.mem_closedBall_self (half_pos hρ).le)
  have hu_seq_c2 : ∀ N, ContDiffAt ℝ 2 (u_seq N) z₀ := fun N ↦
    ((ContDiffOn.sum fun k _ ↦ by
      obtain ⟨h1, h2, h3⟩ := contDiffOn_kernelTerm_factors I hdim' x y hr hbx hby hclx hcly
        (eig k) (hφ_cd k)
      exact (h3.mul h1).mul h2).of_le (by simp)).contDiffAt
        (isOpen_ball.mem_nhds (Metric.mem_ball_self hρ))
  have hu_lim_c2 : ContDiffAt ℝ 2 u_lim z₀ :=
    (hu_lim_cd.of_le (by simp)).contDiffAt (isOpen_ball.mem_nhds (Metric.mem_ball_self hρ))
  let P_seq : ℕ → M → M → ℝ → ℝ := fun N a b s ↦
    ∑ k ∈ Finset.range N, Real.exp (-eig k * s) * φ k a * φ k b
  have hP_eq : ∀ N, deriv (fun s ↦ P_seq N x y s) t =
      laplaceBeltrami I (fun z ↦ P_seq N z y t) x := fun N ↦ by
    have hd : HasDerivAt (fun s ↦ P_seq N x y s)
        (∑ k ∈ Finset.range N, (Real.exp (-eig k * t) * (-eig k * 1)) * φ k x * φ k y) t :=
      HasDerivAt.fun_sum fun k _ ↦
        ((((hasDerivAt_id t).const_mul (-eig k)).exp).mul_const (φ k x)).mul_const (φ k y)
    rw [hd.deriv, show (fun z ↦ P_seq N z y t) =
      fun z ↦ ∑ k ∈ Finset.range N, (Real.exp (-eig k * t) * φ k y) * φ k z by
        ext z; exact Finset.sum_congr rfl fun k _ ↦ by ring,
      laplaceBeltrami_finset_sum_const_mul I hφ_cd (Finset.range N) _ hx]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show laplaceBeltrami I (φ k) x = -eig k * φ k x by linarith [hspec.2.2.2.2.2.2.2.2 k x hx]]
    ring
  have hdt_tend : Tendsto (fun N ↦ deriv (fun s ↦ P_seq N x y s) t) atTop
      (𝓝 (deriv (fun s ↦ domainHeatKernel I hdim Ω hne hΩ x y s) t)) := by
    have hseq : ∀ N, deriv (fun s ↦ P_seq N x y s) t =
        iteratedFDeriv ℝ 1 (u_seq N) z₀ ![((0 : Euc × Euc), (1 : ℝ))] := fun N ↦ by
      rw [show (fun s ↦ P_seq N x y s) = fun s ↦ u_seq N ((ξ₀, η₀), s) by
        ext s; simp only [P_seq, u_seq, ξ₀, η₀, hkCoordFromEuc_hkCoordToEuc hdim' hx_src,
          hkCoordFromEuc_hkCoordToEuc hdim' hy_src]]
      exact slice_time_deriv_eq ((hu_seq_c2 N).differentiableAt two_ne_zero)
    have hlim : deriv (fun s ↦ domainHeatKernel I hdim Ω hne hΩ x y s) t =
        iteratedFDeriv ℝ 1 u_lim z₀ ![((0 : Euc × Euc), (1 : ℝ))] := by
      rw [show (fun s ↦ domainHeatKernel I hdim Ω hne hΩ x y s) = fun s ↦ u_lim ((ξ₀, η₀), s) by
        ext s; simp only [u_lim, ξ₀, η₀, hkCoordFromEuc_hkCoordToEuc hdim' hx_src,
          hkCoordFromEuc_hkCoordToEuc hdim' hy_src]]
      exact slice_time_deriv_eq (hu_lim_c2.differentiableAt two_ne_zero)
    simp_rw [hseq, hlim]
    exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ (Euc × Euc) × ℝ) ℝ
      ![((0 : Euc × Euc), (1 : ℝ))]).continuous.tendsto _).comp h1_z₀
  have hlap_tend : Tendsto (fun N ↦ laplaceBeltrami I (fun z ↦ P_seq N z y t) x) atTop
      (𝓝 (laplaceBeltrami I (fun z ↦ domainHeatKernel I hdim Ω hne hΩ z y t) x)) := by
    let L : Euc →L[ℝ] (Euc × Euc) × ℝ := (ContinuousLinearMap.inl ℝ Euc Euc).prod (0 : Euc →L[ℝ] ℝ)
    let Φ₁ := ContinuousMultilinearMap.compContinuousLinearMapL (𝕜 := ℝ) (F := ℝ) fun _ : Fin 1 ↦ L
    let Φ₂ := ContinuousMultilinearMap.compContinuousLinearMapL (𝕜 := ℝ) (F := ℝ) fun _ : Fin 2 ↦ L
    have h1_sl : ∀ {u : (Euc × Euc) × ℝ → ℝ}, DifferentiableAt ℝ u z₀ →
        iteratedFDeriv ℝ 1 (fun ξ ↦ u ((ξ, η₀), t)) ξ₀ = Φ₁ (iteratedFDeriv ℝ 1 u z₀) := fun hu ↦ by
      ext v; rw [show v = ![v 0] by ext i; fin_cases i; rfl, slice_spatial_fderiv1_eq hu]
      simp only [Φ₁, ContinuousMultilinearMap.compContinuousLinearMapL_apply,
        ContinuousMultilinearMap.compContinuousLinearMap_apply]
      congr 1; funext i; fin_cases i; simp [L]
    have h2_sl : ∀ {u : (Euc × Euc) × ℝ → ℝ}, ContDiffAt ℝ 2 u z₀ →
        iteratedFDeriv ℝ 2 (fun ξ ↦ u ((ξ, η₀), t)) ξ₀ = Φ₂ (iteratedFDeriv ℝ 2 u z₀) := fun hu ↦ by
      ext v; rw [show v = ![v 0, v 1] by ext i; fin_cases i <;> rfl, slice_spatial_fderiv2_eq hu]
      simp only [Φ₂, ContinuousMultilinearMap.compContinuousLinearMapL_apply,
        ContinuousMultilinearMap.compContinuousLinearMap_apply]
      congr 1; funext i; fin_cases i <;> simp [L]
    have hv_seq : ∀ N, ((fun z ↦ P_seq N z y t) ∘ hkCoordFromEuc I hdim' x) =
        fun ξ ↦ u_seq N ((ξ, η₀), t) := fun N ↦ by
      ext ξ; simp only [P_seq, u_seq, Function.comp_apply, η₀,
        hkCoordFromEuc_hkCoordToEuc hdim' hy_src]
    have hv_lim : ((fun z ↦ domainHeatKernel I hdim Ω hne hΩ z y t) ∘ hkCoordFromEuc I hdim' x) =
        fun ξ ↦ u_lim ((ξ, η₀), t) := by
      ext ξ; simp only [u_lim, Function.comp_apply, η₀, hkCoordFromEuc_hkCoordToEuc hdim' hy_src]
    refine tendsto_laplaceBeltrami_of_chart_derivs I hdim' x
      (fun N ↦ ((contMDiffOn_finset_sum I fun k _ ↦
        (contMDiffOn_const.mul (hφ_cd k)).mul contMDiffOn_const).contMDiffAt
          (Ω.isOpen.mem_nhds hx)).of_le (WithTop.coe_le_coe.2 le_top))
      ((((contMDiffOn_domainHeatKernel I hdim Ω hne hΩ).contMDiffAt
        (((Ω.isOpen.prod Ω.isOpen).prod isOpen_Ioi).mem_nhds ⟨⟨hx, hy⟩, Set.mem_Ioi.mpr ht⟩)).comp
          x ((contMDiffAt_id.prodMk contMDiffAt_const).prodMk contMDiffAt_const)).of_le
            (WithTop.coe_le_coe.2 le_top)) ?_ ?_
    · rw [hv_lim, show iteratedFDeriv ℝ 1 (fun ξ ↦ u_lim ((ξ, η₀), t)) (hkCoordToEuc I hdim' x x) =
        Φ₁ (iteratedFDeriv ℝ 1 u_lim z₀) from h1_sl (hu_lim_c2.differentiableAt two_ne_zero)]
      exact ((Φ₁.continuous.tendsto _).comp h1_z₀).congr fun N ↦ by
        rw [hv_seq N]; exact (h1_sl ((hu_seq_c2 N).differentiableAt two_ne_zero)).symm
    · rw [hv_lim, show iteratedFDeriv ℝ 2 (fun ξ ↦ u_lim ((ξ, η₀), t)) (hkCoordToEuc I hdim' x x) =
        Φ₂ (iteratedFDeriv ℝ 2 u_lim z₀) from h2_sl hu_lim_c2]
      exact ((Φ₂.continuous.tendsto _).comp h2_z₀).congr fun N ↦ by
        rw [hv_seq N]; exact (h2_sl (hu_seq_c2 N)).symm
  simp_rw [hP_eq] at hdt_tend; exact tendsto_nhds_unique hdt_tend hlap_tend

/-! ### Section 5: `L²(Ω)` Kernel Representation, Smoothness, and Spectral Expansions -/

omit [I.Boundaryless] [T2Space M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private lemma ae_eq_of_hilbertBasis_partialSum_tendsto {Ω : Opens M}
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 ((riemannianVolume I M).restrict (Ω : Set M)))) {φ : ℕ → M → ℝ}
    (hbφ : ∀ k, (b k : M → ℝ) =ᵐ[(riemannianVolume I M).restrict (Ω : Set M)] φ k)
    (v : Lp ℝ 2 ((riemannianVolume I M).restrict (Ω : Set M))) {g : M → ℝ}
    (htend : ∀ x ∈ (Ω : Set M),
      Tendsto (fun N ↦ ∑ k ∈ Finset.range N, b.repr v k * φ k x) atTop (𝓝 (g x))) :
    (v : M → ℝ) =ᵐ[(riemannianVolume I M).restrict (Ω : Set M)] g := by
  let μΩ := (riemannianVolume I M).restrict (Ω : Set M)
  obtain ⟨ns, hns_mono, hns_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (b.hasSum_repr v).tendsto_sum_nat).exists_seq_tendsto_ae
  have hsum_ae : ∀ N : ℕ, ((∑ k ∈ Finset.range N, b.repr v k • b k : Lp ℝ 2 μΩ) : M → ℝ) =ᵐ[μΩ]
      fun x ↦ ∑ k ∈ Finset.range N, b.repr v k * φ k x := fun N ↦ by
    induction N with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      exact (Lp.coeFn_zero ℝ 2 μΩ).mono fun _ hx ↦ hx
    | succ N ih =>
      filter_upwards [Lp.coeFn_add (∑ k ∈ Finset.range N, b.repr v k • b k) (b.repr v N • b N),
        Lp.coeFn_smul (b.repr v N) (b N), hbφ N, ih] with x hadd hsmul hbN ihx
      rw [Finset.sum_range_succ, hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hbN, ihx,
        Finset.sum_range_succ]
  filter_upwards [hns_ae, ae_all_iff.mpr fun i ↦ hsum_ae (ns i),
    ae_restrict_mem Ω.isOpen.measurableSet] with x hx_v hx_eq hxΩ
  exact tendsto_nhds_unique (hx_v.congr fun i ↦ hx_eq i)
    ((htend x hxΩ).comp hns_mono.tendsto_atTop)

private lemma summable_sq_exp_mul_phi (hdim : 1 ≤ Module.finrank ℝ E) (Ω : Opens M)
    (hne : (Ω : Set M).Nonempty) (hΩ : IsCompact (closure (Ω : Set M)))
    {x : M} (hx : x ∈ (Ω : Set M)) {t : ℝ} (ht : 0 < t) :
    Summable (fun k : ℕ ↦ (Real.exp (-chosenSmoothEig I hdim Ω hne hΩ k * t) *
      chosenSmoothPhi I hdim Ω hne hΩ k x) ^ 2) := by
  obtain ⟨n, hdim'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hdim)
  obtain ⟨r, hr, hbx, hclx⟩ := exists_chart_closedBall_in_open I hdim' Ω.isOpen hx
  have hspec := chosenSmooth_spec I hdim Ω hne hΩ
  obtain ⟨B, _, hB⟩ := exists_parseval_chart_iteratedFDeriv_bound hdim' x (half_pos hr)
    (half_lt_self hr) hbx 0 0 (by linarith : 0 < 2 * t)
  refine summable_of_sum_le (c := B) (fun _ ↦ sq_nonneg _) fun F ↦
    (le_of_eq (Finset.sum_congr rfl fun k _ ↦ ?_)).trans
      (hB Ω hclx (chosenSmoothBasis I hdim Ω hne hΩ) (chosenSmoothEig I hdim Ω hne hΩ) hspec.2.1
        (chosenSmoothPhi I hdim Ω hne hΩ) hspec.2.2.2.2.2.2.1 hspec.2.2.2.2.2.2.2.1
        hspec.2.2.2.2.2.2.2.2 (le_refl (2 * t)) _ (Metric.mem_closedBall_self (half_pos hr).le) F)
  have he : (2 : ℕ) * (-chosenSmoothEig I hdim Ω hne hΩ k * t) =
      -chosenSmoothEig I hdim Ω hne hΩ k * (2 * t) := by push_cast; ring
  rw [mul_pow, ← Real.exp_natCast_mul, he, Nat.mul_zero, pow_zero, one_mul,
      norm_iteratedFDeriv_zero,
    Function.comp_apply, hkCoordFromEuc_hkCoordToEuc hdim' (mem_chart_source H x), Real.norm_eq_abs,
    sq_abs]

private lemma exists_Lp_domainHeatKernel_right (hdim : 1 ≤ Module.finrank ℝ E) (Ω : Opens M)
    (hne : (Ω : Set M).Nonempty) (hΩ : IsCompact (closure (Ω : Set M)))
    {x : M} (hx : x ∈ (Ω : Set M)) {t : ℝ} (ht : 0 < t) :
    ∃ K : Lp ℝ 2 ((riemannianVolume I M).restrict (Ω : Set M)),
      (∀ k, (chosenSmoothBasis I hdim Ω hne hΩ).repr K k =
        Real.exp (-chosenSmoothEig I hdim Ω hne hΩ k * t) *
          chosenSmoothPhi I hdim Ω hne hΩ k x) ∧
      (K : M → ℝ) =ᵐ[(riemannianVolume I M).restrict (Ω : Set M)]
        fun y ↦ domainHeatKernel I hdim Ω hne hΩ x y t := by
  let b := chosenSmoothBasis I hdim Ω hne hΩ; let eig := chosenSmoothEig I hdim Ω hne hΩ
  let φ := chosenSmoothPhi I hdim Ω hne hΩ; have hspec := chosenSmooth_spec I hdim Ω hne hΩ
  have hmem : Memℓp (fun k ↦ Real.exp (-eig k * t) * φ k x) 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using
      summable_sq_exp_mul_phi I hdim Ω hne hΩ hx ht
  let K := b.repr.symm ⟨fun k ↦ Real.exp (-eig k * t) * φ k x, hmem⟩
  have hK_repr : ∀ k, b.repr K k = Real.exp (-eig k * t) * φ k x := fun k ↦ by
    change b.repr (b.repr.symm ⟨fun j ↦ Real.exp (-eig j * t) * φ j x, hmem⟩) k = _
    rw [LinearIsometryEquiv.apply_symm_apply, lp.coe_mk]
  refine ⟨K, hK_repr, ae_eq_of_hilbertBasis_partialSum_tendsto I b hspec.2.2.2.2.2.2.2.1 K
    fun y hy ↦ ?_⟩
  simp_rw [hK_repr]; rw [domainHeatKernel_of_mem I hdim Ω hne hΩ hx hy ht]
  exact (summable_eigenbasis_kernel_term I hdim b eig hspec.2.1 φ hspec.2.2.2.2.2.2.1
    hspec.2.2.2.2.2.2.2.1 hspec.2.2.2.2.2.2.2.2 hx hy ht).hasSum.tendsto_sum_nat

/-- For fixed `x ∈ Ω` and `t > 0`, `y ↦ p_Ω(x, y, t)` belongs to `L²(Ω)`. -/
theorem memLp_domainHeatKernel_right (hdim : 1 ≤ Module.finrank ℝ E) (Ω : Opens M)
    (hne : (Ω : Set M).Nonempty) (hΩ : IsCompact (closure (Ω : Set M)))
    {x : M} (hx : x ∈ (Ω : Set M)) {t : ℝ} (ht : 0 < t) :
    MemLp (fun y ↦ domainHeatKernel I hdim Ω hne hΩ x y t) 2
      ((riemannianVolume I M).restrict (Ω : Set M)) := by
  obtain ⟨K, _, hK_ae⟩ := exists_Lp_domainHeatKernel_right I hdim Ω hne hΩ hx ht
  exact (Lp.memLp K).ae_eq hK_ae

/-- For `x ∈ Ω`, `t > 0`, and `f ∈ L²(Ω)`, `y ↦ p_Ω(x, y, t) * f y` is integrable on `Ω`. -/
theorem integrableOn_domainHeatKernel_mul (hdim : 1 ≤ Module.finrank ℝ E) (Ω : Opens M)
    (hne : (Ω : Set M).Nonempty) (hΩ : IsCompact (closure (Ω : Set M)))
    {x : M} (hx : x ∈ (Ω : Set M)) {t : ℝ} (ht : 0 < t)
    (f : Lp ℝ 2 ((riemannianVolume I M).restrict (Ω : Set M))) :
    IntegrableOn (fun y ↦ domainHeatKernel I hdim Ω hne hΩ x y t * f y) (Ω : Set M)
      (riemannianVolume I M) :=
  (memLp_domainHeatKernel_right I hdim Ω hne hΩ hx ht).integrable_mul (Lp.memLp f)

private lemma integral_domainHeatKernel_mul_eq_tsum (hdim : 1 ≤ Module.finrank ℝ E) (Ω : Opens M)
    (hne : (Ω : Set M).Nonempty) (hΩ : IsCompact (closure (Ω : Set M)))
    {x : M} (hx : x ∈ (Ω : Set M)) {t : ℝ} (ht : 0 < t)
    (f : Lp ℝ 2 ((riemannianVolume I M).restrict (Ω : Set M))) :
    Summable (fun k : ℕ ↦ Real.exp (-chosenSmoothEig I hdim Ω hne hΩ k * t) *
        ⟪chosenSmoothBasis I hdim Ω hne hΩ k, f⟫_ℝ * chosenSmoothPhi I hdim Ω hne hΩ k x) ∧
      (∫ y in (Ω : Set M), domainHeatKernel I hdim Ω hne hΩ x y t * f y ∂riemannianVolume I M) =
        ∑' k : ℕ, Real.exp (-chosenSmoothEig I hdim Ω hne hΩ k * t) *
          ⟪chosenSmoothBasis I hdim Ω hne hΩ k, f⟫_ℝ * chosenSmoothPhi I hdim Ω hne hΩ k x := by
  let b := chosenSmoothBasis I hdim Ω hne hΩ; let eig := chosenSmoothEig I hdim Ω hne hΩ
  let φ := chosenSmoothPhi I hdim Ω hne hΩ
  obtain ⟨K, hK_repr, hK_ae⟩ := exists_Lp_domainHeatKernel_right I hdim Ω hne hΩ hx ht
  have hint_eq : (∫ y in (Ω : Set M),
      domainHeatKernel I hdim Ω hne hΩ x y t * f y ∂riemannianVolume I M) = ⟪K, f⟫_ℝ := by
    rw [L2.inner_def]
    exact integral_congr_ae (hK_ae.mono fun y hy ↦ by
      dsimp only; rw [RCLike.inner_apply, conj_trivial, hy, mul_comm])
  have hhas := b.hasSum_inner_mul_inner K f
  rw [show (fun k ↦ ⟪K, b k⟫_ℝ * ⟪b k, f⟫_ℝ) =
      fun k ↦ Real.exp (-eig k * t) * ⟪b k, f⟫_ℝ * φ k x from funext fun k ↦ by
    rw [real_inner_comm (b k) K, ← b.repr_apply_apply, hK_repr k]; ring] at hhas
  exact ⟨hhas.summable, hint_eq.trans hhas.tsum_eq.symm⟩

private lemma spectral_series_smooth_and_laplace (hdim : 1 ≤ Module.finrank ℝ E) (Ω : Opens M)
    (hne : (Ω : Set M).Nonempty) (hΩ : IsCompact (closure (Ω : Set M)))
    {t : ℝ} (ht : 0 < t) (f : Lp ℝ 2 ((riemannianVolume I M).restrict (Ω : Set M))) (i : ℕ) :
    let b := chosenSmoothBasis I hdim Ω hne hΩ; let eig := chosenSmoothEig I hdim Ω hne hΩ
    let φ := chosenSmoothPhi I hdim Ω hne hΩ
    let G : ℕ → M → ℝ := fun m x ↦ ∑' k, (eig k) ^ m * Real.exp (-eig k * t) * ⟪b k, f⟫_ℝ * φ k x
    (∀ x ∈ (Ω : Set M), Summable fun k ↦ (eig k) ^ i * Real.exp (-eig k * t) * ⟪b k, f⟫_ℝ * φ k x)
      ∧ ContMDiffOn I 𝓘(ℝ) ∞ (G i) (Ω : Set M) ∧
      ∀ x ∈ (Ω : Set M), -laplaceBeltrami I (G i) x = G (i + 1) x := by
  intro b eig φ G
  obtain ⟨n, hdim'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hdim)
  have hspec := chosenSmooth_spec I hdim Ω hne hΩ; have heig := hspec.2.1
  have hφ_cd := hspec.2.2.2.2.2.2.1; have hbφ := hspec.2.2.2.2.2.2.2.1
  have hφ_eig := hspec.2.2.2.2.2.2.2.2
  have hbf_sq : ∀ F : Finset ℕ, ∑ k ∈ F, ⟪b k, f⟫_ℝ ^ 2 ≤ ‖f‖ ^ 2 := fun F ↦ by
    have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    have hsum : Summable (fun k ↦ (b.repr f k) ^ 2) := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using
        (memℓp_gen_iff h2).mp (b.repr f).memℓp
    rw [← b.repr.norm_map, show ‖b.repr f‖ ^ 2 = ∑' k, (b.repr f k) ^ 2 by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using
        lp.norm_rpow_eq_tsum h2 (b.repr f)]
    simpa only [b.repr_apply_apply] using hsum.sum_le_tsum F (fun _ _ ↦ sq_nonneg _)
  have hterm_bound : ∀ (m : ℕ) (x₀ : M) {r : ℝ} (_hr : 0 < r)
      (_hbx : Metric.closedBall (hkCoordToEuc I hdim' x₀ x₀) r ⊆ hkCoordTarget I hdim' x₀)
      (_hclx : hkCoordFromEuc I hdim' x₀ '' Metric.closedBall (hkCoordToEuc I hdim' x₀ x₀) r ⊆
        (Ω : Set M)) (j : ℕ), ∃ B : ℝ, ∀ (N : ℕ), ∀ ξ ∈ Metric.ball (hkCoordToEuc I hdim' x₀ x₀)
        (r / 2), ∑ k ∈ Finset.range N, |(eig k) ^ m * Real.exp (-eig k * t) * ⟪b k, f⟫_ℝ| *
          ‖iteratedFDeriv ℝ j (φ k ∘ hkCoordFromEuc I hdim' x₀) ξ‖ ≤ B := by
    intro m x₀ r hr hbx hclx j
    obtain ⟨Bp, _, hBp⟩ := exists_parseval_chart_iteratedFDeriv_bound hdim' x₀ (half_pos hr)
      (half_lt_self hr) hbx j m (by linarith : 0 < 2 * t)
    refine ⟨‖f‖ * Real.sqrt Bp, fun N ξ hξ ↦ ?_⟩
    rw [show (∑ k ∈ Finset.range N, |(eig k) ^ m * Real.exp (-eig k * t) * ⟪b k, f⟫_ℝ| *
        ‖iteratedFDeriv ℝ j (φ k ∘ hkCoordFromEuc I hdim' x₀) ξ‖) =
      ∑ k ∈ Finset.range N, |⟪b k, f⟫_ℝ| * ((eig k) ^ m * Real.exp (-eig k * t) *
        ‖iteratedFDeriv ℝ j (φ k ∘ hkCoordFromEuc I hdim' x₀) ξ‖) from
      Finset.sum_congr rfl fun k _ ↦ by
        rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (heig k) _),
          abs_of_pos (Real.exp_pos _)]; ring]
    refine (sum_mul_le_sqrt_mul_sqrt (Finset.range N) _ _).trans
      (mul_le_mul ?_ (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _) (norm_nonneg _))
    · rw [← Real.sqrt_sq (norm_nonneg f)]
      exact Real.sqrt_le_sqrt (by simpa only [sq_abs] using hbf_sq (Finset.range N))
    · refine (le_of_eq (Finset.sum_congr rfl fun k _ ↦ ?_)).trans (hBp Ω hclx b eig heig φ hφ_cd
        hbφ hφ_eig (le_refl (2 * t)) ξ (Metric.ball_subset_closedBall hξ) (Finset.range N))
      have he : (2 : ℕ) * (-eig k * t) = -eig k * (2 * t) := by push_cast; ring
      rw [mul_pow, mul_pow, ← pow_mul, mul_comm m 2, ← Real.exp_natCast_mul, he]
  have hsumm : ∀ m : ℕ, ∀ x ∈ (Ω : Set M),
      Summable (fun k : ℕ ↦ (eig k) ^ m * Real.exp (-eig k * t) * ⟪b k, f⟫_ℝ * φ k x) := by
    intro m x hx
    obtain ⟨r, hr, hbx, hclx⟩ := exists_chart_closedBall_in_open I hdim' Ω.isOpen hx
    obtain ⟨B, hB⟩ := hterm_bound m x hr hbx hclx 0
    refine Summable.of_abs (summable_of_sum_le (c := B) (fun _ ↦ abs_nonneg _) fun F ↦ ?_)
    obtain ⟨N, hFN⟩ := Finset.exists_nat_subset_range F
    refine (Finset.sum_le_sum_of_subset_of_nonneg hFN fun _ _ _ ↦ abs_nonneg _).trans
      ((le_of_eq (Finset.sum_congr rfl fun k _ ↦ ?_)).trans (hB N _ (Metric.mem_ball_self
        (half_pos hr))))
    rw [norm_iteratedFDeriv_zero, Function.comp_apply,
      hkCoordFromEuc_hkCoordToEuc hdim' (mem_chart_source H x), Real.norm_eq_abs, abs_mul]
  have hlocal : ∀ x₀ ∈ (Ω : Set M),
      ContMDiffAt I 𝓘(ℝ) ∞ (G i) x₀ ∧ -laplaceBeltrami I (G i) x₀ = G (i + 1) x₀ := by
    intro x₀ hx₀
    obtain ⟨r, hr, hbx, hclx⟩ := exists_chart_closedBall_in_open I hdim' Ω.isOpen hx₀
    let ξ₀ := hkCoordToEuc I hdim' x₀ x₀; have hx₀_src := mem_chart_source H x₀
    let S : ℕ → M → ℝ := fun N x ↦
      ∑ k ∈ Finset.range N, (eig k) ^ i * Real.exp (-eig k * t) * ⟪b k, f⟫_ℝ * φ k x
    have hφ_ball : ∀ k, ContDiffOn ℝ ∞ (φ k ∘ hkCoordFromEuc I hdim' x₀)
        (Metric.ball ξ₀ (r / 2)) := fun k ↦
      (chart_pullback_smooth_local I hdim' x₀ hbx hclx (hφ_cd k)).mono
        (Metric.ball_subset_ball (half_lt_self hr).le)
    have hS_bound : ∀ j : ℕ, ∃ B : ℝ, ∀ N : ℕ, ∀ ξ ∈ Metric.ball ξ₀ (r / 2),
        ‖iteratedFDeriv ℝ j (S N ∘ hkCoordFromEuc I hdim' x₀) ξ‖ ≤ B := fun j ↦ by
      obtain ⟨B, hB⟩ := hterm_bound i x₀ hr hbx hclx j
      refine ⟨B, fun N ξ hξ ↦ (norm_iteratedFDeriv_finset_sum_le isOpen_ball
        (fun k _ ↦ contDiffOn_const.mul (hφ_ball k)) hξ j).trans
        ((le_of_eq (Finset.sum_congr rfl fun k _ ↦ ?_)).trans (hB N ξ hξ))⟩
      have hφ_at : ContDiffAt ℝ j (φ k ∘ hkCoordFromEuc I hdim' x₀) ξ :=
        ((hφ_ball k).contDiffAt (isOpen_ball.mem_nhds hξ)).of_le (WithTop.coe_le_coe.2 le_top)
      change ‖iteratedFDeriv ℝ j (fun w ↦ ((eig k) ^ i * Real.exp (-eig k * t) * ⟪b k, f⟫_ℝ) •
        (φ k ∘ hkCoordFromEuc I hdim' x₀) w) ξ‖ = _
      rw [iteratedFDeriv_const_smul_apply' hφ_at, norm_smul, Real.norm_eq_abs]
    obtain ⟨hG_cd, hG_unif⟩ := contDiffOn_infty_and_tendstoUniformlyOn_iteratedFDeriv_of_monotone
      (half_pos hr) (fun N ↦ ContDiffOn.sum fun k _ ↦ contDiffOn_const.mul (hφ_ball k))
      (fun ξ hξ ↦ (hsumm i _ (hclx ⟨ξ, Metric.ball_subset_closedBall
        (Metric.ball_subset_ball (half_lt_self hr).le hξ), rfl⟩)).hasSum.tendsto_sum_nat) hS_bound
    have hG_at : ContMDiffAt I 𝓘(ℝ) ∞ (G i) x₀ := by
      refine (((contMDiffOn_iff_contDiffOn.mpr hG_cd).contMDiffAt
        (isOpen_ball.mem_nhds (Metric.mem_ball_self (half_pos hr)))).comp x₀
        ((contMDiffOn_hkCoordToEuc hdim' x₀).contMDiffAt
          ((chartAt H x₀).open_source.mem_nhds hx₀_src))).congr_of_eventuallyEq ?_
      filter_upwards [(chartAt H x₀).open_source.mem_nhds hx₀_src] with z hz
      simp only [Function.comp_apply, hkCoordFromEuc_hkCoordToEuc hdim' hz]; rfl
    refine ⟨hG_at, ?_⟩
    have hlap_tend := (tendsto_laplaceBeltrami_of_chart_derivs I hdim' x₀
      (fun N ↦ ((contMDiffOn_finset_sum I fun k _ ↦ contMDiffOn_const.mul (hφ_cd k)).contMDiffAt
        (Ω.isOpen.mem_nhds hx₀)).of_le (WithTop.coe_le_coe.2 le_top))
      (hG_at.of_le (WithTop.coe_le_coe.2 le_top))
      ((hG_unif 1 (r / 4) (by linarith) (by linarith)).tendsto_at
        (Metric.mem_closedBall_self (by linarith)))
      ((hG_unif 2 (r / 4) (by linarith) (by linarith)).tendsto_at
        (Metric.mem_closedBall_self (by linarith)))).neg
    have hS_lap : ∀ N, -laplaceBeltrami I (S N) x₀ = ∑ k ∈ Finset.range N,
        (eig k) ^ (i + 1) * Real.exp (-eig k * t) * ⟪b k, f⟫_ℝ * φ k x₀ := fun N ↦ by
      rw [laplaceBeltrami_finset_sum_const_mul I hφ_cd (Finset.range N) _ hx₀,
        ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [← mul_neg, hφ_eig k x₀ hx₀, pow_succ]; ring
    exact tendsto_nhds_unique (hlap_tend.congr hS_lap)
      (hsumm (i + 1) x₀ hx₀).hasSum.tendsto_sum_nat
  exact ⟨hsumm i, fun x hx ↦ (hlocal x hx).1.contMDiffWithinAt, fun x hx ↦ (hlocal x hx).2⟩

/-- Smoothness on `Ω` of the heat-kernel integral operator applied to any `f ∈ L²(Ω)` at `t > 0`. -/
theorem contMDiffOn_integral_domainHeatKernel_mul (hdim : 1 ≤ Module.finrank ℝ E) (Ω : Opens M)
    (hne : (Ω : Set M).Nonempty) (hΩ : IsCompact (closure (Ω : Set M)))
    {t : ℝ} (ht : 0 < t) (f : Lp ℝ 2 ((riemannianVolume I M).restrict (Ω : Set M))) :
    ContMDiffOn I 𝓘(ℝ) ∞ (fun x ↦ ∫ y in (Ω : Set M),
      domainHeatKernel I hdim Ω hne hΩ x y t * f y ∂riemannianVolume I M) (Ω : Set M) :=
  (spectral_series_smooth_and_laplace I hdim Ω hne hΩ ht f 0).2.1.congr fun x hx ↦ by
    simpa only [pow_zero, one_mul] using
      (integral_domainHeatKernel_mul_eq_tsum I hdim Ω hne hΩ hx ht f).2

/-- Continuity on `Ω` of the heat-kernel integral operator applied to any `f ∈ L²(Ω)` at `t > 0`. -/
theorem continuousOn_integral_domainHeatKernel_mul (hdim : 1 ≤ Module.finrank ℝ E) (Ω : Opens M)
    (hne : (Ω : Set M).Nonempty) (hΩ : IsCompact (closure (Ω : Set M)))
    {t : ℝ} (ht : 0 < t) (f : Lp ℝ 2 ((riemannianVolume I M).restrict (Ω : Set M))) :
    ContinuousOn (fun x ↦ ∫ y in (Ω : Set M),
      domainHeatKernel I hdim Ω hne hΩ x y t * f y ∂riemannianVolume I M) (Ω : Set M) :=
  (contMDiffOn_integral_domainHeatKernel_mul I hdim Ω hne hΩ ht f).continuousOn

/-- **Integral representation of the Dirichlet heat semigroup**: for every `t > 0` and
`f ∈ L²(Ω)`, `P_t^Ω f` agrees almost everywhere on `Ω` with the integral operator having kernel
`domainHeatKernel`. -/
theorem dirichletHeatSemigroup_ae_eq_integral_domainHeatKernel (hdim : 1 ≤ Module.finrank ℝ E)
    (Ω : Opens M) (hne : (Ω : Set M).Nonempty) (hΩ : IsCompact (closure (Ω : Set M)))
    {t : ℝ} (ht : 0 < t) (f : Lp ℝ 2 ((riemannianVolume I M).restrict (Ω : Set M))) :
    (dirichletHeatSemigroup I hdim Ω hne hΩ t f : M → ℝ)
      =ᵐ[(riemannianVolume I M).restrict (Ω : Set M)]
        fun x ↦ ∫ y in (Ω : Set M),
          domainHeatKernel I hdim Ω hne hΩ x y t * f y ∂riemannianVolume I M := by
  let b := chosenSmoothBasis I hdim Ω hne hΩ; let eig := chosenSmoothEig I hdim Ω hne hΩ
  have hspec := chosenSmooth_spec I hdim Ω hne hΩ
  refine ae_eq_of_hilbertBasis_partialSum_tendsto I b hspec.2.2.2.2.2.2.2.1
    (dirichletHeatSemigroup I hdim Ω hne hΩ t f) fun x hx ↦ ?_
  have hrepr : ∀ k, b.repr (dirichletHeatSemigroup I hdim Ω hne hΩ t f) k =
      Real.exp (-eig k * t) * ⟪b k, f⟫_ℝ := fun k ↦ by
    rw [b.repr_apply_apply]
    exact inner_eigenbasis_dirichletHeatSemigroup I hdim Ω hne hΩ b eig hspec.2.1
      hspec.2.2.2.2.2.1 ht.le f k
  obtain ⟨hsum, hint⟩ := integral_domainHeatKernel_mul_eq_tsum I hdim Ω hne hΩ hx ht f
  simp_rw [hrepr]; rw [hint]; exact hsum.hasSum.tendsto_sum_nat

/-- **Bundled smooth Dirichlet eigenbasis for `domainHeatKernel`**: exposes a smooth orthonormal
Dirichlet eigenbasis `(b, eig, u, φ)` of `Ω` realizing the pointwise spectral expansion of
`domainHeatKernel`, the spectral expansion of `x ↦ ∫_Ω p_Ω(x, y, t) f(y) dV(y)` for every
`f ∈ L²(Ω)` and `t > 0`, and the spectral expansion of all iterated Laplacians `(-Δ)^i`. -/
theorem exists_eigenbasis_domainHeatKernel (hdim : 1 ≤ Module.finrank ℝ E) (Ω : Opens M)
    (hne : (Ω : Set M).Nonempty) (hΩ : IsCompact (closure (Ω : Set M))) :
    ∃ (b : HilbertBasis ℕ ℝ (Lp ℝ 2 ((riemannianVolume I M).restrict (Ω : Set M))))
      (eig : ℕ → ℝ) (u : ℕ → DomainH10 I Ω) (φ : ℕ → M → ℝ),
      Monotone eig ∧ (∀ k, 0 ≤ eig k) ∧ Tendsto eig atTop atTop ∧
      (∀ k, DomainH10.toLpRestrict I Ω (u k) = b k) ∧
      (∀ k (v : DomainH10 I Ω),
        DomainH10.dirichletForm (u k) v = eig k * ⟪b k, DomainH10.toLpRestrict I Ω v⟫_ℝ) ∧
      (∀ k {lam : ℝ} (hlam : 0 < lam),
        dirichletResolventL2 I Ω hlam (b k) = (eig k + lam)⁻¹ • b k) ∧
      (∀ k, ContMDiffOn I 𝓘(ℝ) ∞ (φ k) (Ω : Set M)) ∧
      (∀ k, (b k : M → ℝ) =ᵐ[(riemannianVolume I M).restrict (Ω : Set M)] φ k) ∧
      (∀ k, ∀ x ∈ (Ω : Set M), -laplaceBeltrami I (φ k) x = eig k * φ k x) ∧
      (∀ x ∈ (Ω : Set M), ∀ y ∈ (Ω : Set M), ∀ {t : ℝ}, 0 < t →
        Summable (fun k : ℕ ↦ Real.exp (-eig k * t) * φ k x * φ k y) ∧
        domainHeatKernel I hdim Ω hne hΩ x y t =
          ∑' k : ℕ, Real.exp (-eig k * t) * φ k x * φ k y) ∧
      (∀ (f : Lp ℝ 2 ((riemannianVolume I M).restrict (Ω : Set M))) {t : ℝ}, 0 < t →
        ∀ x ∈ (Ω : Set M),
          Summable (fun k : ℕ ↦ Real.exp (-eig k * t) * ⟪b k, f⟫_ℝ * φ k x) ∧
          (∫ y in (Ω : Set M),
              domainHeatKernel I hdim Ω hne hΩ x y t * f y ∂riemannianVolume I M) =
            ∑' k : ℕ, Real.exp (-eig k * t) * ⟪b k, f⟫_ℝ * φ k x) ∧
      (∀ (f : Lp ℝ 2 ((riemannianVolume I M).restrict (Ω : Set M))) {t : ℝ}, 0 < t →
        ∀ (i : ℕ), ∀ x ∈ (Ω : Set M),
          Summable (fun k : ℕ ↦ (eig k) ^ i * Real.exp (-eig k * t) * ⟪b k, f⟫_ℝ * φ k x) ∧
          ((fun g ↦ -laplaceBeltrami I g)^[i]
            (fun z ↦ ∫ y in (Ω : Set M),
              domainHeatKernel I hdim Ω hne hΩ z y t * f y ∂riemannianVolume I M)) x =
            ∑' k : ℕ, (eig k) ^ i * Real.exp (-eig k * t) * ⟪b k, f⟫_ℝ * φ k x) := by
  obtain ⟨n, hdim'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hdim)
  let b := chosenSmoothBasis I hdim Ω hne hΩ; let eig := chosenSmoothEig I hdim Ω hne hΩ
  let u := chosenSmoothU I hdim Ω hne hΩ; let φ := chosenSmoothPhi I hdim Ω hne hΩ
  have hspec := chosenSmooth_spec I hdim Ω hne hΩ
  refine ⟨b, eig, u, φ, hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2.1,
    hspec.2.2.2.2.2.1, hspec.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2,
    fun x hx y hy _ ht ↦ ⟨summable_eigenbasis_kernel_term I hdim b eig hspec.2.1 φ
      hspec.2.2.2.2.2.2.1 hspec.2.2.2.2.2.2.2.1 hspec.2.2.2.2.2.2.2.2 hx hy ht,
      domainHeatKernel_of_mem I hdim Ω hne hΩ hx hy ht⟩,
    fun f _ ht x hx ↦ integral_domainHeatKernel_mul_eq_tsum I hdim Ω hne hΩ hx ht f,
    fun f t ht i ↦ ?_⟩
  have hser := fun m ↦ spectral_series_smooth_and_laplace I hdim Ω hne hΩ ht f m
  have hiter : ∀ m : ℕ, ∀ x ∈ (Ω : Set M),
      ((fun g ↦ -laplaceBeltrami I g)^[m] (fun z ↦ ∫ y in (Ω : Set M),
        domainHeatKernel I hdim Ω hne hΩ z y t * f y ∂riemannianVolume I M)) x =
        ∑' k : ℕ, (eig k) ^ m * Real.exp (-eig k * t) * ⟪b k, f⟫_ℝ * φ k x := by
    intro m; induction m with
    | zero =>
      intro x hx
      simpa only [Function.iterate_zero, id_eq, pow_zero, one_mul] using
        (integral_domainHeatKernel_mul_eq_tsum I hdim Ω hne hΩ hx ht f).2
    | succ m ih =>
      intro x hx; rw [Function.iterate_succ_apply']
      have hcd_m : ContMDiffAt I 𝓘(ℝ) 2 ((fun g ↦ -laplaceBeltrami I g)^[m] (fun z ↦ ∫ y in
          (Ω : Set M), domainHeatKernel I hdim Ω hne hΩ z y t * f y ∂riemannianVolume I M)) x :=
        (((hser m).2.1.contMDiffAt (Ω.isOpen.mem_nhds hx)).of_le
          (WithTop.coe_le_coe.2 le_top)).congr_of_eventuallyEq
            (Filter.mem_of_superset (Ω.isOpen.mem_nhds hx) fun z hz ↦ ih z hz)
      change -laplaceBeltrami I _ x = _
      rw [laplaceBeltrami_congr_of_eqOn_open I hdim' Ω.isOpen ih hx hcd_m]; exact (hser m).2.2 x hx
  exact fun x hx ↦ ⟨(hser i).1 x hx, hiter i x hx⟩

end DomainHeatKernelSection

end PaperLib.RiemannianGeometry
