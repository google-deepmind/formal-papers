/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Calculus.Homogeneous
public import TauCeti.Geometry.Euclidean.Volume.Sphere
public import TauCeti.MeasureTheory.Constructions.HaarToSphere

import PaperLib.Analysis.MvPolynomial.SphericalBernstein
import PaperLib.Analysis.MvPolynomial.SphericalHarmonic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Probability.Distributions.Uniform.Sphere.Moments

/-!
# Sharp Spherical Poincaré Inequalities for $C^2$ Functions

This module establishes the sharp first-mode ($\lambda_1 = n - 1$) and second-mode /
barycenter-orthogonal ($\lambda_2 = 2 n$) Poincaré inequalities on the unit sphere
`Metric.sphere (0 : E) 1` in any finite-dimensional real inner product space `E` with
`2 ≤ Module.finrank ℝ E`, for `ContDiff ℝ 2` ambient functions in terms of
`InnerProductSpace.tangentialGrad`, with respect to both `(volume : Measure E).toSphere` and
`(Module.finrank ℝ E - 1)`-dimensional Euclidean Hausdorff measure `μHE[Module.finrank ℝ E - 1]`,
together with `[Nontrivial]` / `2 ≤ Module.finrank ℝ E` sharpness equality and failure witnesses.

## Main declarations

* **First-mode and second-mode $C^2$ spherical Poincaré inequalities**:
  `MeasureTheory.poincare_toSphere_of_contDiff`,
  `MeasureTheory.poincare_toSphere_of_contDiff_of_integral_eq_zero`,
  `MeasureTheory.poincare_toSphere_secondMode_of_contDiff`,
  `MeasureTheory.poincare_toSphere_euclideanSpace_secondMode_of_contDiff`,
  `MeasureTheory.poincare_sphere_of_contDiff`,
  `MeasureTheory.poincare_sphere_of_contDiff_of_integral_eq_zero`,
  `MeasureTheory.poincare_sphere_secondMode_of_contDiff`,
  `MeasureTheory.poincare_sphere_euclideanSpace_secondMode_of_contDiff`.
* **Sharpness and non-vacuity witnesses**:
  `MeasureTheory.poincare_toSphere_linear_eq`,
  `MeasureTheory.exists_poincare_toSphere_eq_witness`,
  `MeasureTheory.exists_poincare_sphere_eq_witness`,
  `MeasureTheory.exists_poincare_toSphere_secondMode_eq_witness`,
  `MeasureTheory.exists_poincare_sphere_secondMode_eq_witness`,
  `MeasureTheory.exists_poincare_sphere_secondMode_fails_without_barycenter`.
-/

open Filter InnerProductSpace MeasureTheory Metric Module MvPolynomial Set TauCeti
open TauCeti.Probability
open scoped ENNReal Gradient NNReal RealInnerProductSpace Topology

namespace MeasureTheory

local macro "𝔼 " n:term:arg : term => `(EuclideanSpace ℝ (Fin $n))
local macro "𝕊 " n:term:arg : term => `(sphere (0 : EuclideanSpace ℝ (Fin $n)) 1)
local macro "σₛ " n:term:arg : term =>
  `(MeasureTheory.Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin $n))))

/-! ### Section 1: Planar Rotations, Integration by Parts, and $C^2$ Spectral Poincaré -/

section PlanarRotations

private noncomputable def planarRotFun {n : ℕ} (i j : Fin n) (t : ℝ) (x : 𝔼 n) : 𝔼 n :=
  if i = j then x else WithLp.toLp 2 fun k ↦
    if k = i then Real.cos t * x i - Real.sin t * x j
    else if k = j then Real.sin t * x i + Real.cos t * x j
    else x k

private lemma planarRotFun_apply {n : ℕ} {i j : Fin n} (hij : i ≠ j) (t : ℝ) (x : 𝔼 n)
    (k : Fin n) :
    planarRotFun i j t x k =
      if k = i then Real.cos t * x i - Real.sin t * x j
      else if k = j then Real.sin t * x i + Real.cos t * x j
      else x k := by
  simp [planarRotFun, hij]

private lemma planarRotFun_left_inv {n : ℕ} (i j : Fin n) (t : ℝ) (x : 𝔼 n) :
    planarRotFun i j (-t) (planarRotFun i j t x) = x := by
  by_cases hij : i = j
  · simp [planarRotFun, hij]
  · ext k; have hji : j ≠ i := Ne.symm hij; have hsc := Real.sin_sq_add_cos_sq t
    have hi : planarRotFun i j t x i = Real.cos t * x i - Real.sin t * x j := by
      simp [planarRotFun_apply hij]
    have hj : planarRotFun i j t x j = Real.sin t * x i + Real.cos t * x j := by
      simp [planarRotFun_apply hij, hji]
    rw [planarRotFun_apply hij, Real.cos_neg, Real.sin_neg]
    by_cases hki : k = i
    · simp only [hki, ↓reduceIte, hi, hj]; linear_combination x i * hsc
    · by_cases hkj : k = j
      · simp only [hki, ↓reduceIte]; simp only [hkj, ↓reduceIte, hi, hj]
        linear_combination x j * hsc
      · simp only [hki, hkj, ↓reduceIte, planarRotFun_apply hij]

private lemma planarRotFun_norm {n : ℕ} (i j : Fin n) (t : ℝ) (x : 𝔼 n) :
    ‖planarRotFun i j t x‖ = ‖x‖ := by
  by_cases hij : i = j
  · simp [planarRotFun, hij]
  · rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    have hji : j ≠ i := Ne.symm hij
    have hsum_split (f : Fin n → ℝ) :
        ∑ k : Fin n, f k = f i + f j + ∑ k ∈ (Finset.univ.erase i).erase j, f k := by
      rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i),
        ← Finset.add_sum_erase (Finset.univ.erase i) f
          (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩), add_assoc]
    rw [hsum_split, hsum_split]
    have hi : planarRotFun i j t x i = Real.cos t * x i - Real.sin t * x j := by
      simp [planarRotFun_apply hij]
    have hj : planarRotFun i j t x j = Real.sin t * x i + Real.cos t * x j := by
      simp [planarRotFun_apply hij, hji]
    have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, planarRotFun i j t x k ^ 2 =
        ∑ k ∈ (Finset.univ.erase i).erase j, x k ^ 2 := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp [planarRotFun_apply hij, hki, hkj]
    rw [hi, hj, hrest]; linear_combination (x i ^ 2 + x j ^ 2) * Real.sin_sq_add_cos_sq t

private noncomputable def planarRot {n : ℕ} (i j : Fin n) (t : ℝ) : 𝔼 n ≃ₗᵢ[ℝ] 𝔼 n where
  toFun := planarRotFun i j t
  invFun := planarRotFun i j (-t)
  map_add' x y := by
    by_cases hij : i = j
    · simp [planarRotFun, hij]
    · ext k; simp only [PiLp.add_apply, planarRotFun_apply hij]; split_ifs <;> ring
  map_smul' c x := by
    by_cases hij : i = j
    · simp [planarRotFun, hij]
    · ext k; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, planarRotFun_apply hij]
      split_ifs <;> ring
  left_inv := planarRotFun_left_inv i j t
  right_inv x := by simpa only [neg_neg] using planarRotFun_left_inv i j (-t) x
  norm_map' := planarRotFun_norm i j t

private lemma planarRot_apply {n : ℕ} {i j : Fin n} (hij : i ≠ j) (t : ℝ) (x : 𝔼 n) (k : Fin n) :
    planarRot i j t x k =
      if k = i then Real.cos t * x i - Real.sin t * x j
      else if k = j then Real.sin t * x i + Real.cos t * x j
      else x k :=
  planarRotFun_apply hij t x k

private lemma planarRot_zero {n : ℕ} (i j : Fin n) (x : 𝔼 n) :
    planarRot i j 0 x = x := by
  by_cases hij : i = j
  · simp [planarRot, planarRotFun, hij]
  · ext k; have hji : j ≠ i := Ne.symm hij; rw [planarRot_apply hij]
    by_cases hki : k = i <;> by_cases hkj : k = j <;> simp [hki, hkj, hji]

private noncomputable def rotTangent {n : ℕ} (i j : Fin n) : 𝔼 n →L[ℝ] 𝔼 n :=
  if i = j then 0
  else (EuclideanSpace.proj i).smulRight (EuclideanSpace.single j 1) -
    (EuclideanSpace.proj j).smulRight (EuclideanSpace.single i 1)

private lemma rotTangent_apply {n : ℕ} {i j : Fin n} (hij : i ≠ j) (y : 𝔼 n) :
    rotTangent i j y =
      y i • EuclideanSpace.single j (1 : ℝ) - y j • EuclideanSpace.single i (1 : ℝ) := by
  simp [rotTangent, hij]

private lemma rotTangent_self {n : ℕ} (i : Fin n) : rotTangent i i = 0 := by
  simp [rotTangent]

private lemma hasDerivAt_planarRot {n : ℕ} (i j : Fin n) (x : 𝔼 n) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ planarRot i j s x) (rotTangent i j (planarRot i j t x)) t := by
  by_cases hij : i = j
  · subst hij
    have hfn : (fun s : ℝ ↦ planarRot i i s x) = fun _ ↦ x :=
      funext fun s ↦ by simp [planarRot, planarRotFun]
    rw [hfn, rotTangent_self, zero_apply]
    exact hasDerivAt_const t x
  · have hji : j ≠ i := Ne.symm hij
    have hcoord : ∀ k : Fin n,
        HasDerivAt (fun s : ℝ ↦ (planarRot i j s x : Fin n → ℝ) k)
          ((rotTangent i j (planarRot i j t x) : Fin n → ℝ) k) t := fun k ↦ by
      simp_rw [planarRot_apply hij]
      by_cases hki : k = i
      · subst hki
        simp only [↓reduceIte]
        have h1 := (Real.hasDerivAt_cos t).mul_const (x k)
        have h2 := (Real.hasDerivAt_sin t).mul_const (x j)
        refine (HasDerivAt.sub h1 h2).congr_deriv ?_
        simp [rotTangent_apply hij, planarRot_apply hij, hji]
        ring
      · by_cases hkj : k = j
        · subst hkj
          simp only [hki, ↓reduceIte]
          have h1 := (Real.hasDerivAt_sin t).mul_const (x i)
          have h2 := (Real.hasDerivAt_cos t).mul_const (x k)
          refine (HasDerivAt.add h1 h2).congr_deriv ?_
          simp [rotTangent_apply hij, planarRot_apply hij, hki]
          ring
        · simp only [hki, hkj, ↓reduceIte]
          refine (hasDerivAt_const t (x k)).congr_deriv ?_
          simp [rotTangent_apply hij, hki, hkj]
    have hpi : HasDerivAt (fun s : ℝ ↦ (planarRot i j s x).ofLp)
        (rotTangent i j (planarRot i j t x)).ofLp t := hasDerivAt_pi.mpr hcoord
    exact
      (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt
        t hpi

private noncomputable def rotDeriv {n : ℕ} (i j : Fin n) (f : 𝔼 n → ℝ) (y : 𝔼 n) : ℝ :=
  fderiv ℝ f y (rotTangent i j y)

private lemma hasDerivAt_comp_planarRot {n : ℕ} (i j : Fin n) {f : 𝔼 n → ℝ}
    (hf : Differentiable ℝ f) (x : 𝔼 n) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ f (planarRot i j s x))
      (rotDeriv i j f (planarRot i j t x)) t :=
  (hf (planarRot i j t x)).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_planarRot i j x t)

private lemma contDiff_rotDeriv {n : ℕ} (i j : Fin n) {f : 𝔼 n → ℝ} {m : ℕ∞}
    (hf : ContDiff ℝ (m + 1) f) : ContDiff ℝ m (rotDeriv i j f) :=
  (hf.fderiv_right (le_refl _)).clm_apply (rotTangent i j).contDiff

private lemma sum_sq_rotDeriv_eq_norm_tangentialGrad_sq {n : ℕ} {f : 𝔼 n → ℝ} {x : 𝔼 n}
    (hx : ‖x‖ = 1) :
    (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, (rotDeriv i j f x) ^ 2 =
      ‖tangentialGrad f x‖ ^ 2 := by
  have hterm (i j : Fin n) : rotDeriv i j f x =
      x i * ⟪∇ f x, EuclideanSpace.single j 1⟫ - x j * ⟪∇ f x, EuclideanSpace.single i 1⟫ := by
    by_cases hij : i = j
    · subst hij; simp [rotDeriv, rotTangent_self]
    · simp only [rotDeriv, rotTangent_apply hij, map_sub, map_smul, smul_eq_mul,
        ← inner_gradient_left]
  simp_rw [hterm]
  have hbasis_norm : ∑ j : Fin n, ⟪∇ f x, EuclideanSpace.single j 1⟫ ^ 2 = ‖∇ f x‖ ^ 2 := by
    have h := (EuclideanSpace.basisFun (Fin n) ℝ).sum_inner_mul_inner (∇ f x) (∇ f x)
    simp only [EuclideanSpace.basisFun_apply] at h
    rw [real_inner_self_eq_norm_sq] at h
    rw [← h]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_comm (∇ f x), sq]
  have hbasis_inner : ∑ i : Fin n, x i * ⟪∇ f x, EuclideanSpace.single i 1⟫ = ⟪∇ f x, x⟫ := by
    have h := (EuclideanSpace.basisFun (Fin n) ℝ).sum_inner_mul_inner (∇ f x) x
    simp only [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left,
      one_mul, conj_trivial] at h
    rw [← h]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_comm]
  have hx_norm : ∑ i : Fin n, x i ^ 2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, hx, one_pow]
  have hsq_expand : ∑ i : Fin n, ∑ j : Fin n,
      (x i * ⟪∇ f x, EuclideanSpace.single j 1⟫ -
        x j * ⟪∇ f x, EuclideanSpace.single i 1⟫) ^ 2 =
      2 * ‖∇ f x‖ ^ 2 - 2 * ⟪∇ f x, x⟫ ^ 2 := by
    have h1 : ∑ i : Fin n, ∑ j : Fin n, x i ^ 2 * ⟪∇ f x, EuclideanSpace.single j 1⟫ ^ 2 =
        (∑ i : Fin n, x i ^ 2) * ∑ j : Fin n, ⟪∇ f x, EuclideanSpace.single j 1⟫ ^ 2 := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have h2 : ∑ i : Fin n, ∑ j : Fin n,
        2 * (x i * ⟪∇ f x, EuclideanSpace.single i 1⟫) *
          (x j * ⟪∇ f x, EuclideanSpace.single j 1⟫) =
        2 * (∑ i : Fin n, x i * ⟪∇ f x, EuclideanSpace.single i 1⟫) *
          ∑ j : Fin n, x j * ⟪∇ f x, EuclideanSpace.single j 1⟫ := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, Finset.mul_sum]
    have h3 : ∑ i : Fin n, ∑ j : Fin n, x j ^ 2 * ⟪∇ f x, EuclideanSpace.single i 1⟫ ^ 2 =
        (∑ j : Fin n, x j ^ 2) * ∑ i : Fin n, ⟪∇ f x, EuclideanSpace.single i 1⟫ ^ 2 := by
      rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have hsq2 (a b c d : ℝ) :
        (a * b - c * d) ^ 2 = a ^ 2 * b ^ 2 - 2 * (a * d) * (c * b) + c ^ 2 * d ^ 2 := by ring
    simp_rw [hsq2, Finset.sum_add_distrib, Finset.sum_sub_distrib, h1, h2, h3, hx_norm,
      hbasis_norm, hbasis_inner]; ring
  rw [hsq_expand]
  linarith [norm_gradient_sq_eq_inner_sq_add_norm_tangentialGrad_sq f hx]

private lemma rotDeriv_eval_eq_eval_angularDeriv {n : ℕ} (i j : Fin n)
    (P : MvPolynomial (Fin n) ℝ) (y : 𝔼 n) :
    rotDeriv i j (fun z : 𝔼 n ↦ MvPolynomial.eval z.ofLp P) y =
      MvPolynomial.eval y.ofLp (angularDeriv i j P) := by
  by_cases hij : i = j
  · subst hij; simp [rotDeriv, rotTangent_self]
  · simp only [rotDeriv, rotTangent_apply hij, map_sub, map_smul, smul_eq_mul,
      fderiv_eval_euclidean_single, angularDeriv_apply, map_sub, map_mul, eval_X]

private lemma measurePreserving_planarRot_toSphere {n : ℕ} (i j : Fin n) (t : ℝ) :
    MeasurePreserving (planarRot i j t).unitSphereEquiv (σₛ n) (σₛ n) := by
  refine ⟨(planarRot i j t).isometry_unitSphereEquiv.continuous.measurable, ?_⟩
  have hfun : ((planarRot i j t).unitSphereEquiv : 𝕊 n → 𝕊 n) =
      Subtype.map (planarRot i j t) (fun x hx ↦ by simpa using hx) := by
    ext θ; simp
  rw [hfun, (planarRot i j t).map_toSphere volume, (planarRot i j t).measurePreserving.map_eq]

private lemma contDiff_one_rotDeriv {n : ℕ} (i j : Fin n) {f : 𝔼 n → ℝ}
    (hf : ContDiff ℝ 2 f) : ContDiff ℝ 1 (rotDeriv i j f) :=
  contDiff_rotDeriv i j (m := 1) hf

private lemma contDiff_zero_rotDeriv {n : ℕ} (i j : Fin n) {f : 𝔼 n → ℝ}
    (hf : ContDiff ℝ 1 f) : ContDiff ℝ 0 (rotDeriv i j f) :=
  contDiff_rotDeriv i j (m := 0) hf

private noncomputable def rotProd {n : ℕ} (i j : Fin n) (g W : 𝔼 n → ℝ) (t : ℝ) (x : 𝕊 n) : ℝ :=
  g (planarRot i j t x.val) * W (planarRot i j t x.val)

private noncomputable def rotProdDeriv {n : ℕ} (i j : Fin n) (g W : 𝔼 n → ℝ) (t : ℝ)
    (x : 𝕊 n) : ℝ :=
  rotDeriv i j g (planarRot i j t x.val) * W (planarRot i j t x.val) +
    g (planarRot i j t x.val) * rotDeriv i j W (planarRot i j t x.val)

private lemma continuous_planarRot_sphere {n : ℕ} (i j : Fin n) :
    Continuous fun p : ℝ × 𝕊 n ↦ planarRot i j p.1 p.2.val := by
  by_cases hij : i = j
  · have hfn : (fun p : ℝ × 𝕊 n ↦ planarRot i j p.1 p.2.val) = fun p ↦ p.2.val :=
      funext fun p ↦ by simp [planarRot, planarRotFun, hij]
    rw [hfn]; exact continuous_subtypeVal.comp continuous_snd
  · have hval (k : Fin n) : Continuous fun p : ℝ × 𝕊 n ↦ p.2.val k :=
      (EuclideanSpace.proj k).continuous.comp (continuous_subtypeVal.comp continuous_snd)
    refine (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toContinuousLinearEquiv.continuous.comp
      (continuous_pi fun k ↦ ?_)
    change Continuous fun p : ℝ × 𝕊 n ↦ planarRot i j p.1 p.2.val k
    simp_rw [planarRot_apply hij]
    by_cases hki : k = i
    · simp only [hki, ↓reduceIte]
      exact ((Real.continuous_cos.comp continuous_fst).mul (hval i)).sub
        ((Real.continuous_sin.comp continuous_fst).mul (hval j))
    · by_cases hkj : k = j
      · simp only [hki, ↓reduceIte]; simp only [hkj, ↓reduceIte]
        exact ((Real.continuous_sin.comp continuous_fst).mul (hval i)).add
          ((Real.continuous_cos.comp continuous_fst).mul (hval j))
      · simp only [hki, hkj, ↓reduceIte]; exact hval k

private lemma continuous_rotProdDeriv_prod {n : ℕ} (i j : Fin n) {g W : 𝔼 n → ℝ}
    (hg : ContDiff ℝ 1 g) (hW : ContDiff ℝ 1 W) :
    Continuous fun p : ℝ × 𝕊 n ↦ rotProdDeriv i j g W p.1 p.2 :=
  (((contDiff_zero_rotDeriv i j hg).continuous.comp (continuous_planarRot_sphere i j)).mul
    (hW.continuous.comp (continuous_planarRot_sphere i j))).add
    ((hg.continuous.comp (continuous_planarRot_sphere i j)).mul
      ((contDiff_zero_rotDeriv i j hW).continuous.comp (continuous_planarRot_sphere i j)))

private lemma hasDerivAt_integral_compact {α : Type*} [TopologicalSpace α] [CompactSpace α]
    [MeasurableSpace α] [BorelSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (F F' : ℝ → α → ℝ) (hFc : ∀ t, Continuous (F t))
    (hF'c : Continuous (fun p : ℝ × α ↦ F' p.1 p.2))
    (hdiff : ∀ x t, HasDerivAt (fun s ↦ F s x) (F' t x) t) :
    HasDerivAt (fun t ↦ ∫ x, F t x ∂μ) (∫ x, F' 0 x ∂μ) 0 := by
  obtain ⟨M, hM⟩ :=
    ((isCompact_closedBall (0 : ℝ) 1).prod isCompact_univ).exists_bound_of_continuousOn
      hF'c.continuousOn
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (α := α) (E := ℝ) (μ := μ)
    (F := F) (F' := F') (x₀ := (0 : ℝ)) (s := closedBall (0 : ℝ) 1) (bound := fun _ : α ↦ M)
    (closedBall_mem_nhds 0 zero_lt_one) (Eventually.of_forall fun t ↦ (hFc t).aestronglyMeasurable)
    ((hFc 0).integrable_of_hasCompactSupport (.of_compactSpace _))
    (hF'c.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (ae_of_all _ fun x t ht ↦ hM (t, x) ⟨ht, mem_univ x⟩) (integrable_const M)
    (ae_of_all _ fun x t _ ↦ hdiff x t)).2

private lemma hasDerivAt_integral_rotProd {n : ℕ} (μ : Measure (𝕊 n)) [IsFiniteMeasure μ]
    (i j : Fin n) {g W : 𝔼 n → ℝ} (hg : ContDiff ℝ 1 g) (hW : ContDiff ℝ 1 W) :
    HasDerivAt (fun t : ℝ ↦ ∫ x : 𝕊 n, rotProd i j g W t x ∂μ)
      (∫ x : 𝕊 n, rotProdDeriv i j g W 0 x ∂μ) 0 :=
  hasDerivAt_integral_compact μ (rotProd i j g W) (rotProdDeriv i j g W)
    (fun t ↦ (hg.continuous.comp ((planarRot i j t).continuous.comp continuous_subtypeVal)).mul
      (hW.continuous.comp ((planarRot i j t).continuous.comp continuous_subtypeVal)))
    (continuous_rotProdDeriv_prod i j hg hW) fun x t ↦
      (hasDerivAt_comp_planarRot i j (hg.differentiable one_ne_zero) x.val t).mul
        (hasDerivAt_comp_planarRot i j (hW.differentiable one_ne_zero) x.val t)

private lemma integral_rotProd_const {n : ℕ} (i j : Fin n) (g W : 𝔼 n → ℝ) (t : ℝ) :
    ∫ x : 𝕊 n, rotProd i j g W t x ∂σₛ n = ∫ x : 𝕊 n, rotProd i j g W 0 x ∂σₛ n := by
  have hmp := measurePreserving_planarRot_toSphere i j t
  have hemb : MeasurableEmbedding (planarRot i j t).unitSphereEquiv :=
    (planarRot i j t).isometry_unitSphereEquiv.isClosedEmbedding.measurableEmbedding
  have hf0 : ∀ y : 𝕊 n, rotProd i j g W 0 ((planarRot i j t).unitSphereEquiv y) =
      rotProd i j g W t y := fun y ↦ by
    simp only [rotProd, LinearIsometryEquiv.coe_unitSphereEquiv_apply, planarRot_zero]
  rw [← hmp.integral_comp hemb (rotProd i j g W 0)]
  exact integral_congr_ae (ae_of_all _ fun y ↦ (hf0 y).symm)

private lemma integral_rotDeriv_ibp {n : ℕ} (i j : Fin n) {V W : 𝔼 n → ℝ}
    (hV : ContDiff ℝ 2 V) (hW : ContDiff ℝ 1 W) :
    ∫ x : 𝕊 n, (rotDeriv i j (rotDeriv i j V) x.val * W x.val +
        rotDeriv i j V x.val * rotDeriv i j W x.val) ∂σₛ n = 0 := by
  have hg := contDiff_one_rotDeriv i j hV
  have h1 := hasDerivAt_integral_rotProd (σₛ n) i j hg hW
  have h2 : HasDerivAt (fun t : ℝ ↦ ∫ x : 𝕊 n, rotProd i j (rotDeriv i j V) W t x ∂σₛ n) 0 0 :=
    (hasDerivAt_const 0 _).congr_of_eventuallyEq
      (Eventually.of_forall (integral_rotProd_const i j (rotDeriv i j V) W))
  have heq0 := h1.unique h2
  simp_rw [rotProdDeriv, planarRot_zero] at heq0
  exact heq0

private lemma integral_sum_rotDeriv_mul_eq {n : ℕ} {V W : 𝔼 n → ℝ}
    (hV : ContDiff ℝ 2 V) (hW : ContDiff ℝ 1 W) :
    ∫ x : 𝕊 n, (1 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n,
        rotDeriv i j V x.val * rotDeriv i j W x.val) ∂σₛ n =
      ∫ x : 𝕊 n, (-(1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
        rotDeriv i j (rotDeriv i j V) x.val) * W x.val ∂σₛ n := by
  have hint1 (i j : Fin n) : Integrable (fun x : 𝕊 n ↦
      rotDeriv i j V x.val * rotDeriv i j W x.val) (σₛ n) := by
    have hc1 := (contDiff_one_rotDeriv i j hV).continuous
    have hc2 := (contDiff_zero_rotDeriv i j hW).continuous
    exact ((hc1.comp continuous_subtypeVal).mul
      (hc2.comp continuous_subtypeVal)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hint2 (i j : Fin n) : Integrable (fun x : 𝕊 n ↦
      rotDeriv i j (rotDeriv i j V) x.val * W x.val) (σₛ n) := by
    have hc1 := (contDiff_zero_rotDeriv i j (contDiff_one_rotDeriv i j hV)).continuous
    exact ((hc1.comp continuous_subtypeVal).mul
      (hW.continuous.comp continuous_subtypeVal)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hterm (i j : Fin n) :
      ∫ x : 𝕊 n, rotDeriv i j V x.val * rotDeriv i j W x.val ∂σₛ n =
        -∫ x : 𝕊 n, rotDeriv i j (rotDeriv i j V) x.val * W x.val ∂σₛ n := by
    have hibp := integral_rotDeriv_ibp i j hV hW
    rw [integral_add (hint2 i j) (hint1 i j)] at hibp
    linarith
  have hlhs : ∫ x : 𝕊 n, (1 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n,
      rotDeriv i j V x.val * rotDeriv i j W x.val) ∂σₛ n =
      (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
        ∫ x : 𝕊 n, rotDeriv i j V x.val * rotDeriv i j W x.val ∂σₛ n := by
    rw [integral_const_mul, integral_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ hint1 i j]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ hint1 i j
  have hrhs : ∫ x : 𝕊 n, (-(1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
      rotDeriv i j (rotDeriv i j V) x.val) * W x.val ∂σₛ n =
      -(1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
        ∫ x : 𝕊 n, rotDeriv i j (rotDeriv i j V) x.val * W x.val ∂σₛ n := by
    have hpt (x : 𝕊 n) : (-(1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
        rotDeriv i j (rotDeriv i j V) x.val) * W x.val =
        -(1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
          rotDeriv i j (rotDeriv i j V) x.val * W x.val := by
      rw [mul_assoc, Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_mul _ _ _
    simp_rw [hpt]
    rw [integral_const_mul, integral_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ hint2 i j]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ hint2 i j
  rw [hlhs, hrhs]
  simp_rw [hterm, Finset.sum_neg_distrib]
  ring

private noncomputable def sphereLaplaceC2 {n : ℕ} {V : 𝔼 n → ℝ} (hV : ContDiff ℝ 2 V) :
    C(𝕊 n, ℝ) where
  toFun x := -(1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, rotDeriv i j (rotDeriv i j V) x.val
  continuous_toFun :=
    continuous_const.mul (continuous_finsetSum _ fun i _ ↦
      continuous_finsetSum _ fun j _ ↦
        (contDiff_zero_rotDeriv i j (contDiff_one_rotDeriv i j hV)).continuous.comp
          continuous_subtypeVal)

private noncomputable def sphereRestrictC0 {n : ℕ} {V : 𝔼 n → ℝ} (hV : Continuous V) :
    C(𝕊 n, ℝ) where
  toFun x := V x.val
  continuous_toFun := hV.comp continuous_subtypeVal

private lemma inner_toLp_toSphere_eq_integral {n : ℕ} (f g : C(𝕊 n, ℝ)) :
    ⟪ContinuousMap.toLp 2 (σₛ n) ℝ f, ContinuousMap.toLp 2 (σₛ n) ℝ g⟫ =
      ∫ x : 𝕊 n, f x * g x ∂σₛ n := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [f.coeFn_toAEEqFun (σₛ n), g.coeFn_toAEEqFun (σₛ n)] with x h1 h2
  simp [h1, h2, mul_comm]

private lemma inner_sphereLaplaceC2_self {n : ℕ} {V : 𝔼 n → ℝ} (hV : ContDiff ℝ 2 V) :
    ⟪ContinuousMap.toLp 2 (σₛ n) ℝ (sphereLaplaceC2 hV),
      ContinuousMap.toLp 2 (σₛ n) ℝ (sphereRestrictC0 hV.continuous)⟫ =
      ∫ x : 𝕊 n, ‖tangentialGrad V x.val‖ ^ 2 ∂σₛ n := by
  rw [inner_toLp_toSphere_eq_integral]
  have hV1 : ContDiff ℝ 1 V := hV.of_le one_le_two
  have hibp := integral_sum_rotDeriv_mul_eq hV hV1
  have hrhs : ∫ x : 𝕊 n, (sphereLaplaceC2 hV) x * (sphereRestrictC0 hV.continuous) x ∂σₛ n =
      ∫ x : 𝕊 n, (1 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n,
        rotDeriv i j V x.val * rotDeriv i j V x.val) ∂σₛ n := hibp.symm
  rw [hrhs]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  simp_rw [← sq]
  exact sum_sq_rotDeriv_eq_norm_tangentialGrad_sq (norm_eq_of_mem_sphere x)

private lemma inner_sphereLaplaceC2_harmonic {n d : ℕ} {V : 𝔼 n → ℝ} (hV : ContDiff ℝ 2 V)
    {Y : C(𝕊 n, ℝ)} (hY : Y ∈ sphericalHarmonicSubmodule (Fin n) d) :
    ⟪ContinuousMap.toLp 2 (σₛ n) ℝ (sphereLaplaceC2 hV),
      ContinuousMap.toLp 2 (σₛ n) ℝ Y⟫ =
      ((d : ℝ) * ((d : ℝ) + (n : ℝ) - 2)) *
        ⟪ContinuousMap.toLp 2 (σₛ n) ℝ (sphereRestrictC0 hV.continuous),
          ContinuousMap.toLp 2 (σₛ n) ℝ Y⟫ := by
  rcases mem_sphericalHarmonicSubmodule_iff.mp hY with ⟨P, hP, rfl⟩
  rw [inner_toLp_toSphere_eq_integral, inner_toLp_toSphere_eq_integral]
  let W : 𝔼 n → ℝ := fun z ↦ MvPolynomial.eval z.ofLp P
  have hW_cd : ∀ m : ℕ∞, ContDiff ℝ m W := fun m ↦
    (AnalyticOnNhd.eval_continuousLinearMap
      (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap P).contDiff
  have hYW : ∀ x : 𝕊 n, (sphereEval P) x = W x.val := fun x ↦ sphereEval_apply P x
  have hibp1 : ∫ x : 𝕊 n, (sphereLaplaceC2 hV) x * (sphereEval P) x ∂σₛ n =
      ∫ x : 𝕊 n, (1 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n,
        rotDeriv i j V x.val * rotDeriv i j W x.val) ∂σₛ n := by
    simp_rw [hYW]
    exact (integral_sum_rotDeriv_mul_eq hV (hW_cd 1)).symm
  have hibp2 : ∫ x : 𝕊 n, (1 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n,
        rotDeriv i j W x.val * rotDeriv i j V x.val) ∂σₛ n =
      ∫ x : 𝕊 n, (-(1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
        rotDeriv i j (rotDeriv i j W) x.val) * V x.val ∂σₛ n :=
    integral_sum_rotDeriv_mul_eq (hW_cd 2) (hV.of_le one_le_two)
  have hsymm : ∫ x : 𝕊 n, (1 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n,
        rotDeriv i j V x.val * rotDeriv i j W x.val) ∂σₛ n =
      ∫ x : 𝕊 n, (1 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n,
        rotDeriv i j W x.val * rotDeriv i j V x.val) ∂σₛ n := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [hibp1, hsymm, hibp2, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only [sphereRestrictC0]
  have hcasimir : ∑ i : Fin n, ∑ j : Fin n, rotDeriv i j (rotDeriv i j W) x.val =
      -(2 * (d : ℝ) * ((d : ℝ) + (n : ℝ) - 2)) * W x.val := by
    have hstep (i j : Fin n) : rotDeriv i j (rotDeriv i j W) x.val =
        MvPolynomial.eval x.val.ofLp (angularDeriv i j (angularDeriv i j P)) := by
      have h1 : rotDeriv i j W = fun z : 𝔼 n ↦ MvPolynomial.eval z.ofLp (angularDeriv i j P) := by
        funext z; exact rotDeriv_eval_eq_eval_angularDeriv i j P z
      rw [h1, rotDeriv_eval_eq_eval_angularDeriv]
    simp_rw [hstep, ← map_sum]
    rw [sum_sq_angularDeriv_eq_of_mem_harmonicSubmodule hP, smul_eq_C_mul, eval_mul, eval_C,
      Fintype.card_fin]
    push_cast
    change -((2 * (d : ℝ) * ((d : ℝ) + (n : ℝ)) - 4 * (d : ℝ))) * W x.val = _
    ring
  rw [hcasimir, hYW x]
  dsimp only [sphereRestrictC0, ContinuousMap.coe_mk]
  ring

private lemma hasSum_eigenvalue_mul_inner_sq {n : ℕ} [NeZero n] {V : 𝔼 n → ℝ}
    (hV : ContDiff ℝ 2 V) :
    HasSum (fun idx : Σ d : ℕ, Fin (finrank ℝ (sphericalHarmonicToSphereLpSubmodule (Fin n) d)) ↦
      ((idx.1 : ℝ) * ((idx.1 : ℝ) + (n : ℝ) - 2)) *
        ⟪sphericalHarmonicToSphereHilbertBasis (σ := Fin n) idx,
          ContinuousMap.toLp 2 (σₛ n) ℝ (sphereRestrictC0 hV.continuous)⟫ ^ 2)
      (∫ x : 𝕊 n, ‖tangentialGrad V x.val‖ ^ 2 ∂σₛ n) := by
  let b := sphericalHarmonicToSphereHilbertBasis (σ := Fin n)
  have hparseval := b.hasSum_inner_mul_inner
    (ContinuousMap.toLp 2 (σₛ n) ℝ (sphereLaplaceC2 hV))
    (ContinuousMap.toLp 2 (σₛ n) ℝ (sphereRestrictC0 hV.continuous))
  rw [inner_sphereLaplaceC2_self hV] at hparseval
  refine hparseval.congr_fun fun idx ↦ ?_
  have hmem := sphericalHarmonicToSphereHilbertBasis_mem (σ := Fin n) idx
  rcases mem_sphericalHarmonicToSphereLpSubmodule_iff.mp hmem with ⟨Y, hY, hYeq⟩
  symm
  dsimp only [b]
  rw [← hYeq, inner_sphereLaplaceC2_harmonic hV hY,
    real_inner_comm (ContinuousMap.toLp 2 (σₛ n) ℝ (sphereRestrictC0 hV.continuous))]
  ring

private lemma poincare_euclideanSpace_of_contDiff_of_integral_eq_zero {n : ℕ} (hn : 2 ≤ n)
    {V : 𝔼 n → ℝ} (hV : ContDiff ℝ 2 V) (hmean : ∫ x : 𝕊 n, V x.val ∂σₛ n = 0) :
    ((n : ℝ) - 1) * ∫ x : 𝕊 n, (V x.val) ^ 2 ∂σₛ n ≤
      ∫ x : 𝕊 n, ‖tangentialGrad V x.val‖ ^ 2 ∂σₛ n := by
  have _ : NeZero n := ⟨by omega⟩
  let b := sphericalHarmonicToSphereHilbertBasis (σ := Fin n)
  let vLp := ContinuousMap.toLp 2 (σₛ n) ℝ (sphereRestrictC0 hV.continuous)
  have hv_sum : HasSum (fun idx ↦ ⟪b idx, vLp⟫ ^ 2) (∫ x : 𝕊 n, (V x.val) ^ 2 ∂σₛ n) := by
    have hp := b.hasSum_inner_mul_inner vLp vLp
    have hnorm : ⟪vLp, vLp⟫ = ∫ x : 𝕊 n, (V x.val) ^ 2 ∂σₛ n := by
      rw [inner_toLp_toSphere_eq_integral]
      exact integral_congr_ae (ae_of_all _ fun x ↦ (sq (V x.val)).symm)
    rw [hnorm] at hp
    refine hp.congr_fun fun idx ↦ ?_
    rw [real_inner_comm vLp, sq]
  have hscaled := hv_sum.mul_left ((n : ℝ) - 1)
  have heig := hasSum_eigenvalue_mul_inner_sq hV
  refine hasSum_le (fun idx ↦ ?_) hscaled heig
  rcases eq_or_ne idx.1 0 with hd0 | hd_pos
  · have hmem := sphericalHarmonicToSphereHilbertBasis_mem (σ := Fin n) idx
    rw [hd0] at hmem
    rcases mem_sphericalHarmonicToSphereLpSubmodule_iff.mp hmem with ⟨Y, hY, hYeq⟩
    rcases mem_sphericalHarmonicSubmodule_iff.mp hY with ⟨p, hp, rfl⟩
    have hp0 : p.IsHomogeneous 0 := (mem_harmonicSubmodule_iff.mp hp).1
    rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hp0
    have hinner0 : ⟪b idx, vLp⟫ = 0 := by
      change ⟪sphericalHarmonicToSphereHilbertBasis (σ := Fin n) idx, vLp⟫ = 0
      rw [← hYeq, inner_toLp_toSphere_eq_integral]
      have hconst : ∀ x : 𝕊 n, (sphereEval p) x * (sphereRestrictC0 hV.continuous) x =
          p.coeff 0 * V x.val := fun x ↦ by
        dsimp [sphereRestrictC0]
        rw [sphereEval_apply]
        conv_lhs => rw [hp0]
        rw [eval_C]
      simp_rw [hconst]
      rw [integral_const_mul, hmean, mul_zero]
    rw [hinner0]
    simp
  · have hd1 : (1 : ℝ) ≤ idx.1 := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd_pos
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hle : (n : ℝ) - 1 ≤ (idx.1 : ℝ) * ((idx.1 : ℝ) + (n : ℝ) - 2) := by nlinarith
    exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)

private lemma poincare_euclideanSpace_secondMode_of_contDiff_of_orth {n : ℕ} (hn : 2 ≤ n)
    {V : 𝔼 n → ℝ} (hV : ContDiff ℝ 2 V) (hmean : ∫ x : 𝕊 n, V x.val ∂σₛ n = 0)
    (horth : ∀ i : Fin n, ∫ x : 𝕊 n, V x.val * x.val i ∂σₛ n = 0) :
    (2 * (n : ℝ)) * ∫ x : 𝕊 n, (V x.val) ^ 2 ∂σₛ n ≤
      ∫ x : 𝕊 n, ‖tangentialGrad V x.val‖ ^ 2 ∂σₛ n := by
  have _ : NeZero n := ⟨by omega⟩
  let b := sphericalHarmonicToSphereHilbertBasis (σ := Fin n)
  let vLp := ContinuousMap.toLp 2 (σₛ n) ℝ (sphereRestrictC0 hV.continuous)
  have hv_sum : HasSum (fun idx ↦ ⟪b idx, vLp⟫ ^ 2) (∫ x : 𝕊 n, (V x.val) ^ 2 ∂σₛ n) := by
    have hp := b.hasSum_inner_mul_inner vLp vLp
    have hnorm : ⟪vLp, vLp⟫ = ∫ x : 𝕊 n, (V x.val) ^ 2 ∂σₛ n := by
      rw [inner_toLp_toSphere_eq_integral]
      exact integral_congr_ae (ae_of_all _ fun x ↦ (sq (V x.val)).symm)
    rw [hnorm] at hp
    refine hp.congr_fun fun idx ↦ ?_
    rw [real_inner_comm vLp, sq]
  have hscaled := hv_sum.mul_left (2 * (n : ℝ))
  have heig := hasSum_eigenvalue_mul_inner_sq hV
  refine hasSum_le (fun idx ↦ ?_) hscaled heig
  rcases eq_or_ne idx.1 0 with hd0 | hd_ne0
  · have hmem := sphericalHarmonicToSphereHilbertBasis_mem (σ := Fin n) idx
    rw [hd0] at hmem
    rcases mem_sphericalHarmonicToSphereLpSubmodule_iff.mp hmem with ⟨Y, hY, hYeq⟩
    rcases mem_sphericalHarmonicSubmodule_iff.mp hY with ⟨p, hp, rfl⟩
    have hp0 : p.IsHomogeneous 0 := (mem_harmonicSubmodule_iff.mp hp).1
    rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hp0
    have hinner0 : ⟪b idx, vLp⟫ = 0 := by
      change ⟪sphericalHarmonicToSphereHilbertBasis (σ := Fin n) idx, vLp⟫ = 0
      rw [← hYeq, inner_toLp_toSphere_eq_integral]
      have hconst : ∀ x : 𝕊 n, (sphereEval p) x * (sphereRestrictC0 hV.continuous) x =
          p.coeff 0 * V x.val := fun x ↦ by
        dsimp [sphereRestrictC0]
        rw [sphereEval_apply]
        conv_lhs => rw [hp0]
        rw [eval_C]
      simp_rw [hconst]
      rw [integral_const_mul, hmean, mul_zero]
    rw [hinner0]
    simp
  · rcases eq_or_ne idx.1 1 with hd1 | hd_ne1
    · have hmem := sphericalHarmonicToSphereHilbertBasis_mem (σ := Fin n) idx
      rw [hd1] at hmem
      rcases mem_sphericalHarmonicToSphereLpSubmodule_iff.mp hmem with ⟨Y, hY, hYeq⟩
      rcases mem_sphericalHarmonicSubmodule_iff.mp hY with ⟨p, hp, rfl⟩
      have hp1 : p = ∑ i : Fin n, p.coeff (Finsupp.single i 1) • X i := by
        rw [← homogeneousComponent_one_eq_sum p,
          homogeneousComponent_eq_self (mem_harmonicSubmodule_iff.mp hp).1]
      have hinner0 : ⟪b idx, vLp⟫ = 0 := by
        change ⟪sphericalHarmonicToSphereHilbertBasis (σ := Fin n) idx, vLp⟫ = 0
        rw [← hYeq, inner_toLp_toSphere_eq_integral]
        have hlin : (fun x : 𝕊 n ↦ (sphereEval p) x * (sphereRestrictC0 hV.continuous) x) =
            fun x : 𝕊 n ↦ ∑ i : Fin n,
              p.coeff (Finsupp.single i 1) * (V x.val * x.val i) := by
          funext x
          dsimp [sphereRestrictC0]
          conv_lhs => rw [sphereEval_apply, hp1, map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [smul_eq_C_mul, eval_mul, eval_C, eval_X, Algebra.algebraMap_self, RingHom.id_apply]
          ring
        rw [hlin, integral_finsetSum _ fun i _ ↦ ?_]
        · simp_rw [integral_const_mul, horth, mul_zero, Finset.sum_const_zero]
        · exact (continuous_const.mul ((hV.continuous.comp continuous_subtypeVal).mul
            ((EuclideanSpace.proj i).continuous.comp
              continuous_subtypeVal))).integrable_of_hasCompactSupport (.of_compactSpace _)
      rw [hinner0]
      simp
    · have hd2 : (2 : ℝ) ≤ idx.1 := by exact_mod_cast (by omega : 2 ≤ idx.1)
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have hle : 2 * (n : ℝ) ≤ (idx.1 : ℝ) * ((idx.1 : ℝ) + (n : ℝ) - 2) := by nlinarith
      exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)

end PlanarRotations

/-! ### Section 1b: Coordinate-Free $C^2$ Spherical Poincaré Inequalities on `E` -/

section ContDiffPoincare

private lemma tangentialGrad_comp_linearIsometryEquiv {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (l : E ≃ₗᵢ[ℝ] F) (f : F → ℝ) (x : E) :
    tangentialGrad (f ∘ l) x = l.symm (tangentialGrad f (l x)) := by
  rw [tangentialGrad_apply, tangentialGrad_apply, TauCeti.gradient_comp_linearIsometryEquiv_right,
    map_sub, map_smul, l.symm_apply_apply]
  congr 2
  calc ⟪l.symm (∇ f (l x)), x⟫
      = ⟪l.symm (∇ f (l x)), l.symm (l x)⟫ := by rw [l.symm_apply_apply]
    _ = ⟪∇ f (l x), l x⟫ := l.symm.inner_map_map _ _

private lemma integral_toSphere_comp_linearIsometryEquiv {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (l : E ≃ₗᵢ[ℝ] F) (g : sphere (0 : F) 1 → ℝ) :
    ∫ x : sphere (0 : E) 1, g (l.unitSphereEquiv x) ∂(volume : Measure E).toSphere =
      ∫ y : sphere (0 : F) 1, g y ∂(volume : Measure F).toSphere := by
  have hmp : MeasurePreserving l.unitSphereEquiv
      (volume : Measure E).toSphere (volume : Measure F).toSphere := by
    refine ⟨l.isometry_unitSphereEquiv.continuous.measurable, ?_⟩
    have hfun : (l.unitSphereEquiv : sphere (0 : E) 1 → sphere (0 : F) 1) =
        Subtype.map l (fun x hx ↦ by simpa using hx) := by
      ext θ; simp
    rw [hfun, l.map_toSphere volume, l.measurePreserving.map_eq]
  exact hmp.integral_comp l.isometry_unitSphereEquiv.isClosedEmbedding.measurableEmbedding g

private lemma integral_sphere_restrict_eq_toSphere {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (g : E → ℝ) :
    ∫ x in sphere (0 : E) 1, g x ∂μHE[finrank ℝ E - 1] =
      ∫ x : sphere (0 : E) 1, g x.val ∂(volume : Measure E).toSphere := by
  rw [euclideanHausdorffMeasure_restrict_sphere,
    (MeasurableEmbedding.subtypeVal isClosed_sphere.measurableSet).integral_map]

private lemma average_sphere_restrict_eq_toSphere {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (g : E → ℝ) :
    (⨍ x in sphere (0 : E) 1, g x ∂μHE[finrank ℝ E - 1]) =
      ⨍ x : sphere (0 : E) 1, g x.val ∂(volume : Measure E).toSphere := by
  rw [average, average, Measure.restrict_apply_univ,
    euclideanHausdorffMeasure_sphere_zero_one, ← Measure.toSphere_apply_univ,
    integral_smul_measure, integral_smul_measure, integral_sphere_restrict_eq_toSphere]

private lemma toSphere_real_univ_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] :
    0 < (volume : Measure E).toSphere.real univ := by
  rw [measureReal_def, toSphere_volume_apply_univ]
  have h1 : 0 < finrank ℝ E := Module.finrank_pos
  have hd : (0 : ℝ) < (finrank ℝ E : ℝ) / 2 := by positivity
  exact ENNReal.toReal_pos
    (ENNReal.ofReal_pos.mpr (div_pos (by positivity) (Real.Gamma_pos_of_pos hd))).ne'
    ENNReal.ofReal_ne_top

private lemma integral_inner_mul_inner_toSphere {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (h1 : 1 ≤ finrank ℝ E) (u v : E) :
    ∫ x : sphere (0 : E) 1, ⟪u, x.val⟫ * ⟪v, x.val⟫ ∂(volume : Measure E).toSphere =
      ((volume : Measure E).toSphere.real univ / (finrank ℝ E : ℝ)) * ⟪u, v⟫ := by
  have _ : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hprob := integral_inner_mul_inner_uniformSphereMeasure (E := E) u v
  rw [uniformSphereMeasure_def, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv] at hprob
  have hne : (volume : Measure E).toSphere.real univ ≠ 0 := toSphere_real_univ_pos.ne'
  rw [measureReal_def] at hne ⊢
  calc ∫ x : sphere (0 : E) 1, ⟪u, x.val⟫ * ⟪v, x.val⟫ ∂(volume : Measure E).toSphere
      = ((volume : Measure E).toSphere univ).toReal *
          (((volume : Measure E).toSphere univ).toReal⁻¹ *
            ∫ x : sphere (0 : E) 1, ⟪u, x.val⟫ * ⟪v, x.val⟫ ∂(volume : Measure E).toSphere) := by
        field_simp [hne]
    _ = (((volume : Measure E).toSphere univ).toReal / (finrank ℝ E : ℝ)) * ⟪u, v⟫ := by
        rw [hprob]; ring

private lemma integral_inner_toSphere_eq_zero {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (v : E) :
    ∫ x : sphere (0 : E) 1, ⟪v, x.val⟫ ∂(volume : Measure E).toSphere = 0 := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · simp [Subsingleton.elim v 0]
  · have hmean : ∫ x : sphere (0 : E) 1, ⟪v, x.val⟫ ∂uniformSphereMeasure E = 0 := by
      rw [integral_inner ((memLp_coe_uniformSphereMeasure 1).integrable le_rfl),
        integral_coe_uniformSphereMeasure, inner_zero_right]
    rw [uniformSphereMeasure_def, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv] at hmean
    exact (mul_eq_zero.mp hmean).resolve_left (inv_ne_zero toSphere_real_univ_pos.ne')

private lemma poincare_toSphere_general_secondMode_of_contDiff {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hn : 2 ≤ finrank ℝ E) {V : E → ℝ}
    (hV : ContDiff ℝ 2 V) :
    let σ := (volume : Measure E).toSphere
    let m := ⨍ x : sphere (0 : E) 1, V x.val ∂σ
    let b := ((finrank ℝ E : ℝ) / σ.real univ) • ∫ x : sphere (0 : E) 1, V x.val • x.val ∂σ
    (2 * (finrank ℝ E : ℝ)) *
        ((∫ x : sphere (0 : E) 1, (V x.val) ^ 2 ∂σ) - σ.real univ * m ^ 2 -
          (σ.real univ / (finrank ℝ E : ℝ)) * ‖b‖ ^ 2) ≤
      ∫ x : sphere (0 : E) 1, ‖tangentialGrad V x.val‖ ^ 2 ∂σ := by
  have _ : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  set σ := (volume : Measure E).toSphere
  set m : ℝ := ⨍ x : sphere (0 : E) 1, V x.val ∂σ
  set b : E := ((finrank ℝ E : ℝ) / σ.real univ) • ∫ x : sphere (0 : E) 1, V x.val • x.val ∂σ
  have hσ_pos : 0 < σ.real univ := toSphere_real_univ_pos
  have hn_pos : (0 : ℝ) < finrank ℝ E := by exact_mod_cast (by omega : 0 < finrank ℝ E)
  let W : E → ℝ := fun y ↦ V y - m - ⟪b, y⟫
  have hW_cd : ContDiff ℝ 2 W :=
    (hV.sub contDiff_const).sub ((innerSL ℝ b).contDiff)
  have hV_int : Integrable (fun x : sphere (0 : E) 1 ↦ V x.val) σ :=
    (hV.continuous.comp continuous_subtypeVal).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hV_smul_int : Integrable (fun x : sphere (0 : E) 1 ↦ V x.val • x.val) σ :=
    ((hV.continuous.comp continuous_subtypeVal).smul
      continuous_subtypeVal).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hm_int : ∫ x : sphere (0 : E) 1, V x.val ∂σ = σ.real univ * m := by
    have havg : m = (σ.real univ)⁻¹ * ∫ x : sphere (0 : E) 1, V x.val ∂σ := by
      rw [show m = ⨍ x : sphere (0 : E) 1, V x.val ∂σ from rfl, average_eq, smul_eq_mul]
    rw [havg, ← mul_assoc, mul_inv_cancel₀ hσ_pos.ne', one_mul]
  have hb_inner (w : E) :
      ∫ x : sphere (0 : E) 1, V x.val * ⟪w, x.val⟫ ∂σ =
        (σ.real univ / (finrank ℝ E : ℝ)) * ⟪w, b⟫ := by
    have h1 : (fun x : sphere (0 : E) 1 ↦ V x.val * ⟪w, x.val⟫) =
        fun x : sphere (0 : E) 1 ↦ ⟪w, V x.val • x.val⟫ := by
      funext x; rw [real_inner_smul_right]
    rw [h1, integral_inner hV_smul_int]
    dsimp [b]
    rw [real_inner_smul_right]
    field_simp [hσ_pos.ne', hn_pos.ne']
  have hW_mean : ∫ x : sphere (0 : E) 1, W x.val ∂σ = 0 := by
    have hint1 : Integrable (fun x : sphere (0 : E) 1 ↦ V x.val - m) σ :=
      hV_int.sub (integrable_const m)
    have hint2 : Integrable (fun x : sphere (0 : E) 1 ↦ ⟪b, x.val⟫) σ :=
      ((innerSL ℝ b).continuous.comp continuous_subtypeVal).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    change ∫ x : sphere (0 : E) 1, (V x.val - m - ⟪b, x.val⟫) ∂σ = 0
    rw [integral_sub hint1 hint2, integral_sub hV_int (integrable_const m),
      hm_int, integral_const, smul_eq_mul, integral_inner_toSphere_eq_zero]
    ring
  have hW_orth (w : E) : ∫ x : sphere (0 : E) 1, W x.val * ⟪w, x.val⟫ ∂σ = 0 := by
    have hexp (x : sphere (0 : E) 1) :
        W x.val * ⟪w, x.val⟫ =
            (V x.val * ⟪w, x.val⟫ - m * ⟪w, x.val⟫) - ⟪b, x.val⟫ * ⟪w, x.val⟫ := by
      dsimp [W]; ring
    have hi1 : Integrable (fun x : sphere (0 : E) 1 ↦ V x.val * ⟪w, x.val⟫) σ :=
      ((hV.continuous.comp continuous_subtypeVal).mul
        ((innerSL ℝ w).continuous.comp continuous_subtypeVal)).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    have hi2 : Integrable (fun x : sphere (0 : E) 1 ↦ m * ⟪w, x.val⟫) σ :=
      (continuous_const.mul ((innerSL ℝ w).continuous.comp
        continuous_subtypeVal)).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hi3 : Integrable (fun x : sphere (0 : E) 1 ↦ ⟪b, x.val⟫ * ⟪w, x.val⟫) σ :=
      (((innerSL ℝ b).continuous.comp continuous_subtypeVal).mul
        ((innerSL ℝ w).continuous.comp continuous_subtypeVal)).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    have hi12 : Integrable (fun x : sphere (0 : E) 1 ↦ V x.val * ⟪w, x.val⟫ - m * ⟪w, x.val⟫) σ :=
      hi1.sub hi2
    simp_rw [hexp]
    rw [integral_sub hi12 hi3, integral_sub hi1 hi2, integral_const_mul,
      integral_inner_toSphere_eq_zero, mul_zero, sub_zero, hb_inner w,
      integral_inner_mul_inner_toSphere (by omega) b w, real_inner_comm b w, sub_self]
  -- Transport W to EuclideanSpace ℝ (Fin (finrank ℝ E))
  let l : 𝔼 (finrank ℝ E) ≃ₗᵢ[ℝ] E := (stdOrthonormalBasis ℝ E).repr.symm
  let WE : 𝔼 (finrank ℝ E) → ℝ := W ∘ l
  have hWE_cd : ContDiff ℝ 2 WE := hW_cd.comp l.contDiff
  have hWE_mean : ∫ x : 𝕊 (finrank ℝ E), WE x.val ∂σₛ (finrank ℝ E) = 0 := by
    have htr := integral_toSphere_comp_linearIsometryEquiv l (fun y ↦ W y.val)
    simpa [WE] using htr.trans hW_mean
  have hWE_orth (i : Fin (finrank ℝ E)) :
      ∫ x : 𝕊 (finrank ℝ E), WE x.val * x.val i ∂σₛ (finrank ℝ E) = 0 := by
    let w : E := l (EuclideanSpace.single i 1)
    have htr := integral_toSphere_comp_linearIsometryEquiv l (fun y ↦ W y.val * ⟪w, y.val⟫)
    have hpt (x : 𝕊 (finrank ℝ E)) :
        W (l x.val) * ⟪w, l x.val⟫ = WE x.val * x.val i := by
      dsimp [WE, w]
      simp [l.inner_map_map, EuclideanSpace.inner_single_left]
    simpa [hpt] using htr.trans (hW_orth w)
  have hWE_poinc := poincare_euclideanSpace_secondMode_of_contDiff_of_orth hn hWE_cd
    hWE_mean hWE_orth
  -- Relate L² norm of WE and tangentialGrad of WE back to W and V on E
  have hW_l2 : ∫ x : 𝕊 (finrank ℝ E), (WE x.val) ^ 2 ∂σₛ (finrank ℝ E) =
      ∫ y : sphere (0 : E) 1, (W y.val) ^ 2 ∂σ := by
    simpa [WE] using integral_toSphere_comp_linearIsometryEquiv l (fun y ↦ (W y.val) ^ 2)
  have hW_tgrad : ∫ x : 𝕊 (finrank ℝ E), ‖tangentialGrad WE x.val‖ ^ 2 ∂σₛ (finrank ℝ E) =
      ∫ y : sphere (0 : E) 1, ‖tangentialGrad W y.val‖ ^ 2 ∂σ := by
    have hpt (x : 𝕊 (finrank ℝ E)) :
        ‖tangentialGrad WE x.val‖ ^ 2 = ‖tangentialGrad W (l x.val)‖ ^ 2 := by
      dsimp only [WE]
      rw [tangentialGrad_comp_linearIsometryEquiv, LinearIsometryEquiv.norm_map]
    simp_rw [hpt]
    simpa only [LinearIsometryEquiv.coe_unitSphereEquiv_apply] using
      integral_toSphere_comp_linearIsometryEquiv l (fun y ↦ ‖tangentialGrad W y.val‖ ^ 2)
  rw [hW_l2, hW_tgrad] at hWE_poinc
  -- Compute ∫ W^2 and ∫ ‖tangentialGrad W‖^2 in terms of V
  have hW_sq_eq : ∫ y : sphere (0 : E) 1, (W y.val) ^ 2 ∂σ =
      (∫ y : sphere (0 : E) 1, (V y.val) ^ 2 ∂σ) - σ.real univ * m ^ 2 -
        (σ.real univ / (finrank ℝ E : ℝ)) * ‖b‖ ^ 2 := by
    have hpt (y : sphere (0 : E) 1) :
        (V y.val) ^ 2 = (W y.val) ^ 2 + m ^ 2 + ⟪b, y.val⟫ ^ 2 +
          2 * m * W y.val + 2 * (W y.val * ⟪b, y.val⟫) + 2 * m * ⟪b, y.val⟫ := by
      rw [show V y.val = W y.val + m + ⟪b, y.val⟫ by dsimp [W]; ring]; ring
    have hint_c {f : sphere (0 : E) 1 → ℝ} (hf : Continuous f) : Integrable f σ :=
      hf.integrable_of_hasCompactSupport (.of_compactSpace _)
    have hcW : Continuous (fun y : sphere (0 : E) 1 ↦ W y.val) :=
      hW_cd.continuous.comp continuous_subtypeVal
    have hcb : Continuous (fun y : sphere (0 : E) 1 ↦ ⟪b, y.val⟫) :=
      (innerSL ℝ b).continuous.comp continuous_subtypeVal
    have hv2 : ∫ y : sphere (0 : E) 1, (V y.val) ^ 2 ∂σ =
        (∫ y : sphere (0 : E) 1, (W y.val) ^ 2 ∂σ) + (∫ _ : sphere (0 : E) 1, m ^ 2 ∂σ) +
        (∫ y : sphere (0 : E) 1, ⟪b, y.val⟫ ^ 2 ∂σ) + (∫ y : sphere (0 : E) 1, 2 * m * W y.val ∂σ) +
        (∫ y : sphere (0 : E) 1, 2 * (W y.val * ⟪b, y.val⟫) ∂σ) +
        (∫ y : sphere (0 : E) 1, 2 * m * ⟪b, y.val⟫ ∂σ) := by
      simp_rw [hpt]
      rw [integral_add (hint_c (by fun_prop)) (hint_c (by fun_prop)),
        integral_add (hint_c (by fun_prop)) (hint_c (by fun_prop)),
        integral_add (hint_c (by fun_prop)) (hint_c (by fun_prop)),
        integral_add (hint_c (by fun_prop)) (hint_c (by fun_prop)),
        integral_add (hint_c (by fun_prop)) (hint_c (by fun_prop))]
    have hb2 : ∫ y : sphere (0 : E) 1, ⟪b, y.val⟫ ^ 2 ∂σ =
        (σ.real univ / (finrank ℝ E : ℝ)) * ‖b‖ ^ 2 := by
      simp_rw [sq ⟪b, _⟫]
      rw [integral_inner_mul_inner_toSphere (by omega) b b, real_inner_self_eq_norm_sq]
    rw [integral_const, smul_eq_mul, hb2, integral_const_mul, hW_mean, mul_zero,
      integral_const_mul, hW_orth b, mul_zero,
      integral_const_mul, integral_inner_toSphere_eq_zero, mul_zero] at hv2
    linarith
  have hW_grad_le : ∫ y : sphere (0 : E) 1, ‖tangentialGrad W y.val‖ ^ 2 ∂σ ≤
      ∫ y : sphere (0 : E) 1, ‖tangentialGrad V y.val‖ ^ 2 ∂σ := by
    have horth_tgrad : ∫ y : sphere (0 : E) 1,
        ⟪tangentialGrad W y.val, tangentialGrad (fun z : E ↦ ⟪b, z⟫) y.val⟫ ∂σ = 0 := by
      let bE : 𝔼 (finrank ℝ E) := l.symm b
      let BE : 𝔼 (finrank ℝ E) → ℝ := fun x ↦ ⟪bE, x⟫
      have hBE_cd : ContDiff ℝ 2 BE := (innerSL ℝ bE).contDiff
      have hBE_eval : BE = fun x : 𝔼 (finrank ℝ E) ↦
          MvPolynomial.eval x.ofLp (∑ i : Fin (finrank ℝ E), C (bE i) * X i) := by
        funext x; simp [BE, PiLp.inner_apply, mul_comm]
      have hP1_harm : (∑ i : Fin (finrank ℝ E), C (bE i) * X i :
          MvPolynomial (Fin (finrank ℝ E)) ℝ) ∈
          harmonicSubmodule (Fin (finrank ℝ E)) ℝ 1 := by
        have hhom : (∑ i : Fin (finrank ℝ E), C (bE i) * X i :
            MvPolynomial (Fin (finrank ℝ E)) ℝ).IsHomogeneous 1 :=
          IsHomogeneous.sum _ _ _ fun i _ ↦ by
            simpa using (isHomogeneous_C (Fin (finrank ℝ E)) (bE i)).mul (isHomogeneous_X ℝ i)
        exact mem_harmonicSubmodule_iff.mpr ⟨hhom, hhom.laplacian_eq_zero_of_le_one le_rfl⟩
      have hpol_pt (x : 𝕊 (finrank ℝ E)) :
          (1 / 2 : ℝ) * ∑ i : Fin (finrank ℝ E), ∑ j : Fin (finrank ℝ E),
            rotDeriv i j WE x.val * rotDeriv i j BE x.val =
          ⟪tangentialGrad WE x.val, tangentialGrad BE x.val⟫ := by
        have hx1 : ‖x.val‖ = 1 := norm_eq_of_mem_sphere x
        have hdWE : DifferentiableAt ℝ WE x.val := (hWE_cd.differentiable (by simp)) x.val
        have hdBE : DifferentiableAt ℝ BE x.val := (hBE_cd.differentiable (by simp)) x.val
        have hsum_sq := sum_sq_rotDeriv_eq_norm_tangentialGrad_sq (f := WE + BE) hx1
        have hwe_sq := sum_sq_rotDeriv_eq_norm_tangentialGrad_sq (f := WE) hx1
        have hbe_sq := sum_sq_rotDeriv_eq_norm_tangentialGrad_sq (f := BE) hx1
        have hrot_add (i j : Fin (finrank ℝ E)) :
            rotDeriv i j (WE + BE) x.val = rotDeriv i j WE x.val + rotDeriv i j BE x.val := by
          simp [rotDeriv, fderiv_add hdWE hdBE]
        simp_rw [hrot_add] at hsum_sq
        rw [tangentialGrad_add hdWE hdBE, norm_add_sq_real] at hsum_sq
        have hexp : ∑ i : Fin (finrank ℝ E), ∑ j : Fin (finrank ℝ E),
            (rotDeriv i j WE x.val + rotDeriv i j BE x.val) ^ 2 =
            (∑ i, ∑ j, (rotDeriv i j WE x.val) ^ 2) +
              2 * (∑ i, ∑ j, rotDeriv i j WE x.val * rotDeriv i j BE x.val) +
              (∑ i, ∑ j, (rotDeriv i j BE x.val) ^ 2) := by
          have hsq2 (a c : ℝ) : (a + c) ^ 2 = a ^ 2 + 2 * (a * c) + c ^ 2 := by ring
          simp_rw [hsq2, Finset.sum_add_distrib, ← Finset.mul_sum]
        linarith
      have hint_E : ∫ x : 𝕊 (finrank ℝ E),
          ⟪tangentialGrad WE x.val, tangentialGrad BE x.val⟫ ∂σₛ (finrank ℝ E) = 0 := by
        simp_rw [← hpol_pt]
        rw [integral_sum_rotDeriv_mul_eq hWE_cd (hBE_cd.of_le one_le_two)]
        have hY : sphereEval (∑ i : Fin (finrank ℝ E), C (bE i) * X i) ∈
            sphericalHarmonicSubmodule (Fin (finrank ℝ E)) 1 :=
          sphereEval_mem_sphericalHarmonicSubmodule hP1_harm
        have hspec := inner_sphereLaplaceC2_harmonic hWE_cd hY
        rw [inner_toLp_toSphere_eq_integral, inner_toLp_toSphere_eq_integral] at hspec
        simp_rw [show ∀ x : 𝕊 (finrank ℝ E),
            (sphereEval (∑ i : Fin (finrank ℝ E), C (bE i) * X i)) x = BE x.val from fun x ↦ by
              simp only [sphereEval_apply, Algebra.algebraMap_self, RingHom.id_apply, hBE_eval]]
          at hspec
        change ∫ x : 𝕊 (finrank ℝ E), (sphereLaplaceC2 hWE_cd) x * BE x.val ∂σₛ (finrank ℝ E) = 0
        rw [hspec]
        have hrhs0 : ∫ x : 𝕊 (finrank ℝ E),
            (sphereRestrictC0 hWE_cd.continuous) x * BE x.val ∂σₛ (finrank ℝ E) = 0 := by
          have hlin : (fun x : 𝕊 (finrank ℝ E) ↦
              (sphereRestrictC0 hWE_cd.continuous) x * BE x.val) =
              fun x : 𝕊 (finrank ℝ E) ↦ ∑ i : Fin (finrank ℝ E), bE i * (WE x.val * x.val i) := by
            funext x; dsimp [sphereRestrictC0, BE]
            simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
          rw [hlin, integral_finsetSum _ fun i _ ↦ ?_]
          · simp_rw [integral_const_mul, hWE_orth, mul_zero, Finset.sum_const_zero]
          · exact (continuous_const.mul ((hWE_cd.continuous.comp continuous_subtypeVal).mul
              ((EuclideanSpace.proj i).continuous.comp
                continuous_subtypeVal))).integrable_of_hasCompactSupport (.of_compactSpace _)
        rw [hrhs0, mul_zero]
      have htr := integral_toSphere_comp_linearIsometryEquiv l
        (fun y ↦ ⟪tangentialGrad W y.val, tangentialGrad (fun z : E ↦ ⟪b, z⟫) y.val⟫)
      rw [← htr, ← hint_E]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp only [LinearIsometryEquiv.coe_unitSphereEquiv_apply, WE]
      have hbe_comp : BE = (fun z : E ↦ ⟪b, z⟫) ∘ l := by
        funext z; dsimp [BE, bE]; rw [← l.inner_map_map bE z, l.apply_symm_apply]
      rw [hbe_comp, tangentialGrad_comp_linearIsometryEquiv,
        tangentialGrad_comp_linearIsometryEquiv, l.symm.inner_map_map]
    have hV_tgrad (y : sphere (0 : E) 1) :
        ‖tangentialGrad V y.val‖ ^ 2 =
          ‖tangentialGrad W y.val‖ ^ 2 +
            2 * ⟪tangentialGrad W y.val, tangentialGrad (fun z : E ↦ ⟪b, z⟫) y.val⟫ +
            ‖tangentialGrad (fun z : E ↦ ⟪b, z⟫) y.val‖ ^ 2 := by
      have hdW : DifferentiableAt ℝ W y.val := (hW_cd.differentiable (by simp)) y.val
      have hdm : DifferentiableAt ℝ (fun _ : E ↦ m) y.val := differentiableAt_const m
      have hdb : DifferentiableAt ℝ (fun z : E ↦ ⟪b, z⟫) y.val := (innerSL ℝ b).differentiableAt
      conv_lhs => rw [show V = (W + fun _ ↦ m) + fun z ↦ ⟪b, z⟫ by funext z; dsimp [W]; ring]
      rw [tangentialGrad_add (hdW.add hdm) hdb, tangentialGrad_add hdW hdm,
        tangentialGrad_const, add_zero, norm_add_sq_real]
    have hint_c {f : sphere (0 : E) 1 → ℝ} (hf : Continuous f) : Integrable f σ :=
      hf.integrable_of_hasCompactSupport (.of_compactSpace _)
    have hct {f : E → ℝ} (hf : ContDiff ℝ 2 f) :
        Continuous fun y : sphere (0 : E) 1 ↦ tangentialGrad f y.val :=
      (((hf.continuous_gradient (by simp)).sub
        (((hf.continuous_gradient (by simp)).inner continuous_id).smul
          continuous_id)).comp continuous_subtypeVal)
    have hctW := hct hW_cd
    have hctB := hct ((innerSL ℝ b).contDiff (n := 2))
    have hV_int_eq : ∫ y : sphere (0 : E) 1, ‖tangentialGrad V y.val‖ ^ 2 ∂σ =
        (∫ y : sphere (0 : E) 1, ‖tangentialGrad W y.val‖ ^ 2 ∂σ) +
        2 * (∫ y : sphere (0 : E) 1,
          ⟪tangentialGrad W y.val, tangentialGrad (fun z : E ↦ ⟪b, z⟫) y.val⟫ ∂σ) +
        (∫ y : sphere (0 : E) 1, ‖tangentialGrad (fun z : E ↦ ⟪b, z⟫) y.val‖ ^ 2 ∂σ) := by
      simp_rw [hV_tgrad]
      rw [integral_add (hint_c (by fun_prop)) (hint_c (by fun_prop)),
        integral_add (hint_c (by fun_prop)) (hint_c (by fun_prop)), integral_const_mul]
    rw [horth_tgrad, mul_zero, add_zero] at hV_int_eq
    linarith [integral_nonneg (μ := σ) fun y : sphere (0 : E) 1 ↦
      sq_nonneg ‖tangentialGrad (fun z : E ↦ ⟪b, z⟫) y.val‖]
  change (2 * (finrank ℝ E : ℝ)) *
      ((∫ x : sphere (0 : E) 1, (V x.val) ^ 2 ∂σ) - σ.real univ * m ^ 2 -
        (σ.real univ / (finrank ℝ E : ℝ)) * ‖b‖ ^ 2) ≤
    ∫ x : sphere (0 : E) 1, ‖tangentialGrad V x.val‖ ^ 2 ∂σ
  rw [hW_sq_eq] at hWE_poinc
  linarith [hWE_poinc, hW_grad_le]

private lemma poincare_toSphere_general_firstMode_of_contDiff {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hn : 2 ≤ finrank ℝ E) {V : E → ℝ}
    (hV : ContDiff ℝ 2 V) :
    let σ := (volume : Measure E).toSphere
    let m := ⨍ x : sphere (0 : E) 1, V x.val ∂σ
    ((finrank ℝ E : ℝ) - 1) * ∫ x : sphere (0 : E) 1, (V x.val - m) ^ 2 ∂σ ≤
      ∫ x : sphere (0 : E) 1, ‖tangentialGrad V x.val‖ ^ 2 ∂σ := by
  have _ : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  set σ := (volume : Measure E).toSphere
  set m : ℝ := ⨍ x : sphere (0 : E) 1, V x.val ∂σ
  have hσ_pos : 0 < σ.real univ := toSphere_real_univ_pos
  let W : E → ℝ := fun y ↦ V y - m
  have hW_cd : ContDiff ℝ 2 W := hV.sub contDiff_const
  have hV_int : Integrable (fun x : sphere (0 : E) 1 ↦ V x.val) σ :=
    (hV.continuous.comp continuous_subtypeVal).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hm_int : ∫ x : sphere (0 : E) 1, V x.val ∂σ = σ.real univ * m := by
    have havg : m = (σ.real univ)⁻¹ * ∫ x : sphere (0 : E) 1, V x.val ∂σ := by
      rw [show m = ⨍ x : sphere (0 : E) 1, V x.val ∂σ from rfl, average_eq, smul_eq_mul]
    rw [havg, ← mul_assoc, mul_inv_cancel₀ hσ_pos.ne', one_mul]
  have hW_mean : ∫ x : sphere (0 : E) 1, W x.val ∂σ = 0 := by
    change ∫ x : sphere (0 : E) 1, (V x.val - m) ∂σ = 0
    rw [integral_sub hV_int (integrable_const m), hm_int, integral_const, smul_eq_mul, sub_self]
  let l : 𝔼 (finrank ℝ E) ≃ₗᵢ[ℝ] E := (stdOrthonormalBasis ℝ E).repr.symm
  let WE : 𝔼 (finrank ℝ E) → ℝ := W ∘ l
  have hWE_cd : ContDiff ℝ 2 WE := hW_cd.comp l.contDiff
  have hWE_mean : ∫ x : 𝕊 (finrank ℝ E), WE x.val ∂σₛ (finrank ℝ E) = 0 := by
    have htr := integral_toSphere_comp_linearIsometryEquiv l (fun y ↦ W y.val)
    simpa [WE] using htr.trans hW_mean
  have hWE_poinc := poincare_euclideanSpace_of_contDiff_of_integral_eq_zero hn hWE_cd hWE_mean
  have hW_l2 : ∫ x : 𝕊 (finrank ℝ E), (WE x.val) ^ 2 ∂σₛ (finrank ℝ E) =
      ∫ y : sphere (0 : E) 1, (V y.val - m) ^ 2 ∂σ := by
    simpa [WE, W] using integral_toSphere_comp_linearIsometryEquiv l (fun y ↦ (W y.val) ^ 2)
  have hW_tgrad : ∫ x : 𝕊 (finrank ℝ E), ‖tangentialGrad WE x.val‖ ^ 2 ∂σₛ (finrank ℝ E) =
      ∫ y : sphere (0 : E) 1, ‖tangentialGrad V y.val‖ ^ 2 ∂σ := by
    have hpt (x : 𝕊 (finrank ℝ E)) :
        ‖tangentialGrad WE x.val‖ ^ 2 = ‖tangentialGrad V (l x.val)‖ ^ 2 := by
      dsimp only [WE]
      rw [tangentialGrad_comp_linearIsometryEquiv, LinearIsometryEquiv.norm_map]
      have hdV : DifferentiableAt ℝ V (l x.val) := (hV.differentiable (by simp)) (l x.val)
      have hdm : DifferentiableAt ℝ (fun _ : E ↦ m) (l x.val) := differentiableAt_const m
      change ‖tangentialGrad (V - fun _ ↦ m) (l x.val)‖ ^ 2 = _
      rw [tangentialGrad_sub hdV hdm, tangentialGrad_const, sub_zero]
    simp_rw [hpt]
    simpa using integral_toSphere_comp_linearIsometryEquiv l (fun y ↦ ‖tangentialGrad V y.val‖ ^ 2)
  rwa [hW_l2, hW_tgrad] at hWE_poinc

end ContDiffPoincare

@[expose] public section

section PublicContDiffPoincare

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Sharp first-mode spherical Poincaré inequality for $C^2$ functions (`volume.toSphere`).**
For any `2 ≤ Module.finrank ℝ E` and `ContDiff ℝ 2` function `u : E → ℝ`, the variance of `u`
around its spherical average on `Metric.sphere (0 : E) 1` is bounded by `(finrank ℝ E - 1)⁻¹`
times the spherical `L²` norm squared of `InnerProductSpace.tangentialGrad u`. -/
theorem poincare_toSphere_of_contDiff (hn : 2 ≤ finrank ℝ E) {u : E → ℝ}
    (hu : ContDiff ℝ 2 u) :
    ((finrank ℝ E : ℝ) - 1) *
        (∫ x : sphere (0 : E) 1,
          (u x.val - ⨍ y : sphere (0 : E) 1, u y.val ∂(volume : Measure E).toSphere) ^ 2
          ∂(volume : Measure E).toSphere) ≤
      ∫ x : sphere (0 : E) 1, ‖tangentialGrad u x.val‖ ^ 2 ∂(volume : Measure E).toSphere :=
  poincare_toSphere_general_firstMode_of_contDiff hn hu

/-- **Mean-zero $C^2$ spherical Poincaré inequality (`volume.toSphere`).** -/
theorem poincare_toSphere_of_contDiff_of_integral_eq_zero (hn : 2 ≤ finrank ℝ E) {u : E → ℝ}
    (hu : ContDiff ℝ 2 u)
    (hmean : ∫ x : sphere (0 : E) 1, u x.val ∂(volume : Measure E).toSphere = 0) :
    ((finrank ℝ E : ℝ) - 1) *
        (∫ x : sphere (0 : E) 1, (u x.val) ^ 2 ∂(volume : Measure E).toSphere) ≤
      ∫ x : sphere (0 : E) 1, ‖tangentialGrad u x.val‖ ^ 2 ∂(volume : Measure E).toSphere := by
  have havg : (⨍ y : sphere (0 : E) 1, u y.val ∂(volume : Measure E).toSphere) = 0 := by
    rw [average_eq, hmean, smul_zero]
  simpa [havg] using poincare_toSphere_of_contDiff hn hu

/-- **General second-mode spherical Poincaré inequality for $C^2$ functions (`volume.toSphere`).**
For any `2 ≤ Module.finrank ℝ E` and `ContDiff ℝ 2` function `u : E → ℝ`, subtracting the spherical
mean and the degree-`1` spherical harmonic projection yields the `2 * finrank ℝ E` spectral gap. -/
theorem poincare_toSphere_secondMode_general_of_contDiff (hn : 2 ≤ finrank ℝ E) {u : E → ℝ}
    (hu : ContDiff ℝ 2 u) :
    let σ := (volume : Measure E).toSphere
    let m := ⨍ x : sphere (0 : E) 1, u x.val ∂σ
    let b := ((finrank ℝ E : ℝ) / σ.real univ) • ∫ x : sphere (0 : E) 1, u x.val • x.val ∂σ
    (2 * (finrank ℝ E : ℝ)) *
        ((∫ x : sphere (0 : E) 1, (u x.val) ^ 2 ∂σ) - σ.real univ * m ^ 2 -
          (σ.real univ / (finrank ℝ E : ℝ)) * ‖b‖ ^ 2) ≤
      ∫ x : sphere (0 : E) 1, ‖tangentialGrad u x.val‖ ^ 2 ∂σ :=
  poincare_toSphere_general_secondMode_of_contDiff hn hu

/-- **Sharp second-mode (barycenter-orthogonal) spherical Poincaré inequality for $C^2$ functions
(`volume.toSphere`).** When `2 ≤ Module.finrank ℝ E` and `u : E → ℝ` is `ContDiff ℝ 2` with zero
spherical mean and zero first moments `∀ v : E, ∫ u x * ⟪x, v⟫ = 0`, the sharp spectral gap
improves from `n - 1` to `2 * n`. -/
theorem poincare_toSphere_secondMode_of_contDiff (hn : 2 ≤ finrank ℝ E) {u : E → ℝ}
    (hu : ContDiff ℝ 2 u)
    (hmean : ∫ x : sphere (0 : E) 1, u x.val ∂(volume : Measure E).toSphere = 0)
    (horth : ∀ v : E, ∫ x : sphere
        (0 : E) 1, u x.val * ⟪x.val, v⟫ ∂(volume : Measure E).toSphere = 0) :
    (2 * (finrank ℝ E : ℝ)) *
        (∫ x : sphere (0 : E) 1, (u x.val) ^ 2 ∂(volume : Measure E).toSphere) ≤
      ∫ x : sphere (0 : E) 1, ‖tangentialGrad u x.val‖ ^ 2 ∂(volume : Measure E).toSphere := by
  have hgen := poincare_toSphere_general_secondMode_of_contDiff hn hu
  dsimp only at hgen
  have havg : (⨍ x : sphere (0 : E) 1, u x.val ∂(volume : Measure E).toSphere) = 0 := by
    rw [average_eq, hmean, smul_zero]
  have hbary : ∫ x : sphere (0 : E) 1, u x.val • x.val ∂(volume : Measure E).toSphere = 0 := by
    have hint : Integrable (fun x : sphere (0 : E) 1 ↦ u x.val • x.val)
        (volume : Measure E).toSphere :=
      ((hu.continuous.comp continuous_subtypeVal).smul
        continuous_subtypeVal).integrable_of_hasCompactSupport (.of_compactSpace _)
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [inner_zero_left, real_inner_comm, ← integral_inner hint]
    have hpt (x : sphere (0 : E) 1) : ⟪v, u x.val • x.val⟫ = u x.val * ⟪x.val, v⟫ := by
      rw [real_inner_smul_right, real_inner_comm]
    simp_rw [hpt]
    exact horth v
  simpa [havg, hbary] using hgen

/-- **Sharp second-mode $C^2$ spherical Poincaré inequality on `EuclideanSpace ℝ (Fin n)`.** -/
theorem poincare_toSphere_euclideanSpace_secondMode_of_contDiff {n : ℕ} (hn : 2 ≤ n)
    {u : 𝔼 n → ℝ} (hu : ContDiff ℝ 2 u) (hmean : ∫ x : 𝕊 n, u x.val ∂σₛ n = 0)
    (horth : ∀ i : Fin n, ∫ x : 𝕊 n, u x.val * x.val i ∂σₛ n = 0) :
    (2 * (n : ℝ)) * (∫ x : 𝕊 n, (u x.val) ^ 2 ∂σₛ n) ≤
      ∫ x : 𝕊 n, ‖tangentialGrad u x.val‖ ^ 2 ∂σₛ n :=
  poincare_euclideanSpace_secondMode_of_contDiff_of_orth hn hu hmean horth

/-- **Sharp first-mode spherical Poincaré inequality for $C^2$ functions (`μHE[finrank ℝ E - 1]`).**
-/
theorem poincare_sphere_of_contDiff (hn : 2 ≤ finrank ℝ E) {u : E → ℝ} (hu : ContDiff ℝ 2 u) :
    ((finrank ℝ E : ℝ) - 1) *
        (∫ x in sphere (0 : E) 1,
          (u x - ⨍ y in sphere (0 : E) 1, u y ∂μHE[finrank ℝ E - 1]) ^ 2
          ∂μHE[finrank ℝ E - 1]) ≤
      ∫ x in sphere (0 : E) 1, ‖tangentialGrad u x‖ ^ 2 ∂μHE[finrank ℝ E - 1] := by
  rw [average_sphere_restrict_eq_toSphere, integral_sphere_restrict_eq_toSphere,
    integral_sphere_restrict_eq_toSphere]
  exact poincare_toSphere_of_contDiff hn hu

/-- **Mean-zero $C^2$ spherical Poincaré inequality (`μHE[finrank ℝ E - 1]`).** -/
theorem poincare_sphere_of_contDiff_of_integral_eq_zero (hn : 2 ≤ finrank ℝ E) {u : E → ℝ}
    (hu : ContDiff ℝ 2 u) (hmean : ∫ x in sphere (0 : E) 1, u x ∂μHE[finrank ℝ E - 1] = 0) :
    ((finrank ℝ E : ℝ) - 1) *
        (∫ x in sphere (0 : E) 1, (u x) ^ 2 ∂μHE[finrank ℝ E - 1]) ≤
      ∫ x in sphere (0 : E) 1, ‖tangentialGrad u x‖ ^ 2 ∂μHE[finrank ℝ E - 1] := by
  rw [integral_sphere_restrict_eq_toSphere] at hmean
  rw [integral_sphere_restrict_eq_toSphere, integral_sphere_restrict_eq_toSphere]
  exact poincare_toSphere_of_contDiff_of_integral_eq_zero hn hu hmean

/-- **Sharp second-mode (barycenter-orthogonal) $C^2$ spherical Poincaré inequality
(`μHE[finrank ℝ E - 1]`).** -/
theorem poincare_sphere_secondMode_of_contDiff (hn : 2 ≤ finrank ℝ E) {u : E → ℝ}
    (hu : ContDiff ℝ 2 u) (hmean : ∫ x in sphere (0 : E) 1, u x ∂μHE[finrank ℝ E - 1] = 0)
    (horth : ∀ v : E, ∫ x in sphere (0 : E) 1, u x * ⟪x, v⟫ ∂μHE[finrank ℝ E - 1] = 0) :
    (2 * (finrank ℝ E : ℝ)) *
        (∫ x in sphere (0 : E) 1, (u x) ^ 2 ∂μHE[finrank ℝ E - 1]) ≤
      ∫ x in sphere (0 : E) 1, ‖tangentialGrad u x‖ ^ 2 ∂μHE[finrank ℝ E - 1] := by
  rw [integral_sphere_restrict_eq_toSphere] at hmean
  simp_rw [integral_sphere_restrict_eq_toSphere] at horth
  rw [integral_sphere_restrict_eq_toSphere, integral_sphere_restrict_eq_toSphere]
  exact poincare_toSphere_secondMode_of_contDiff hn hu hmean horth

/-- **Sharp second-mode $C^2$ spherical Poincaré inequality on `EuclideanSpace ℝ (Fin n)`
(`μHE[n - 1]`).** -/
theorem poincare_sphere_euclideanSpace_secondMode_of_contDiff {n : ℕ} (hn : 2 ≤ n) {u : 𝔼 n → ℝ}
    (hu : ContDiff ℝ 2 u) (hmean : ∫ x in 𝕊 n, u x ∂μHE[n - 1] = 0)
    (horth : ∀ i : Fin n, ∫ x in 𝕊 n, u x * x i ∂μHE[n - 1] = 0) :
    (2 * (n : ℝ)) * (∫ x in 𝕊 n, (u x) ^ 2 ∂μHE[n - 1]) ≤
      ∫ x in 𝕊 n, ‖tangentialGrad u x‖ ^ 2 ∂μHE[n - 1] := by
  have hdim1 : n - 1 = finrank ℝ (𝔼 n) - 1 := by rw [finrank_euclideanSpace_fin]
  rw [hdim1] at hmean ⊢
  simp_rw [hdim1, integral_sphere_restrict_eq_toSphere] at horth
  rw [integral_sphere_restrict_eq_toSphere] at hmean
  rw [integral_sphere_restrict_eq_toSphere, integral_sphere_restrict_eq_toSphere]
  exact poincare_toSphere_euclideanSpace_secondMode_of_contDiff hn hu hmean horth

/-- **Sharpness identity for linear functions (`volume.toSphere`).** For `1 ≤ finrank ℝ E` and
any `v : E`, `x ↦ ⟪v, x⟫` achieves equality with constant `finrank ℝ E - 1`. -/
theorem poincare_toSphere_linear_eq (h1 : 1 ≤ finrank ℝ E) (v : E) :
    ((finrank ℝ E : ℝ) - 1) *
        (∫ x : sphere (0 : E) 1, ⟪v, x.val⟫ ^ 2 ∂(volume : Measure E).toSphere) =
      ∫ x : sphere (0 : E) 1,
        ‖tangentialGrad (fun z : E ↦ ⟪v, z⟫) x.val‖ ^ 2 ∂(volume : Measure E).toSphere := by
  have hgrad (y : E) : ∇ (fun z : E ↦ ⟪v, z⟫) y = v := by
    apply (toDual ℝ E).injective
    rw [toDual_gradient, show (fun z : E ↦ ⟪v, z⟫) = innerSL ℝ v from rfl, (innerSL ℝ v).fderiv]
    ext z; simp
  have hpt (x : sphere (0 : E) 1) :
      ‖tangentialGrad (fun z : E ↦ ⟪v, z⟫) x.val‖ ^ 2 = ‖v‖ ^ 2 - ⟪v, x.val⟫ * ⟪v, x.val⟫ := by
    have hx1 : ‖x.val‖ = 1 := norm_eq_of_mem_sphere x
    rw [tangentialGrad_apply, hgrad, norm_sub_sq_real, real_inner_smul_right,
      norm_smul ⟪v, x.val⟫ x.val, Real.norm_eq_abs, hx1, mul_one, sq_abs]
    ring
  simp_rw [hpt]
  have hi1 : Integrable (fun _ : sphere (0 : E) 1 ↦ ‖v‖ ^ 2) (volume : Measure E).toSphere :=
    integrable_const _
  have hi2 : Integrable (fun x : sphere (0 : E) 1 ↦ ⟪v, x.val⟫ * ⟪v, x.val⟫)
      (volume : Measure E).toSphere :=
    (((innerSL ℝ v).continuous.comp continuous_subtypeVal).mul
      ((innerSL ℝ v).continuous.comp continuous_subtypeVal)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  rw [integral_sub hi1 hi2, integral_const, smul_eq_mul]
  simp_rw [sq ⟪v, _⟫]
  rw [integral_inner_mul_inner_toSphere h1 v v, real_inner_self_eq_norm_sq]
  have hn0 : (finrank ℝ E : ℝ) ≠ 0 := by exact_mod_cast (by omega : finrank ℝ E ≠ 0)
  field_simp [hn0]

/-- **Sharpness witness for the first-mode $C^2$ spherical Poincaré inequality
(`volume.toSphere`).** For `2 ≤ Module.finrank ℝ E`, a unit linear functional achieves equality
with nonzero `L²` norm. -/
theorem exists_poincare_toSphere_eq_witness (hn : 2 ≤ finrank ℝ E) :
    ∃ u : E → ℝ, ContDiff ℝ 2 u ∧
      (∫ x : sphere (0 : E) 1, u x.val ∂(volume : Measure E).toSphere = 0) ∧
      (0 < ∫ x : sphere (0 : E) 1, (u x.val) ^ 2 ∂(volume : Measure E).toSphere) ∧
      ((finrank ℝ E : ℝ) - 1) *
          (∫ x : sphere (0 : E) 1, (u x.val) ^ 2 ∂(volume : Measure E).toSphere) =
        ∫ x : sphere (0 : E) 1, ‖tangentialGrad u x.val‖ ^ 2 ∂(volume : Measure E).toSphere := by
  let v : E := stdOrthonormalBasis ℝ E ⟨0, by omega⟩
  have hv : ‖v‖ = 1 := (stdOrthonormalBasis ℝ E).orthonormal.1 ⟨0, by omega⟩
  have hpos : 0 < ∫ x : sphere (0 : E) 1, ⟪v, x.val⟫ ^ 2 ∂(volume : Measure E).toSphere := by
    simp_rw [sq ⟪v, _⟫]
    rw [integral_inner_mul_inner_toSphere (by omega) v v, real_inner_self_eq_norm_sq, hv, one_pow,
      mul_one]
    have _ : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
    have hσ : 0 < (volume : Measure E).toSphere.real univ := toSphere_real_univ_pos
    have hn0 : (0 : ℝ) < finrank ℝ E := by exact_mod_cast (by omega : 0 < finrank ℝ E)
    positivity
  exact ⟨fun z ↦ ⟪v, z⟫, (innerSL ℝ v).contDiff, integral_inner_toSphere_eq_zero v, hpos,
    poincare_toSphere_linear_eq (by omega) v⟩

/-- **Sharpness witness for the first-mode $C^2$ spherical Poincaré inequality
(`μHE[finrank ℝ E - 1]`).** -/
theorem exists_poincare_sphere_eq_witness (hn : 2 ≤ finrank ℝ E) :
    ∃ u : E → ℝ, ContDiff ℝ 2 u ∧
      (∫ x in sphere (0 : E) 1, u x ∂μHE[finrank ℝ E - 1] = 0) ∧
      (0 < ∫ x in sphere (0 : E) 1, (u x) ^ 2 ∂μHE[finrank ℝ E - 1]) ∧
      ((finrank ℝ E : ℝ) - 1) *
          (∫ x in sphere (0 : E) 1, (u x) ^ 2 ∂μHE[finrank ℝ E - 1]) =
        ∫ x in sphere (0 : E) 1, ‖tangentialGrad u x‖ ^ 2 ∂μHE[finrank ℝ E - 1] := by
  obtain ⟨u, hu, hm, hp, heq⟩ := exists_poincare_toSphere_eq_witness hn
  refine ⟨u, hu, ?_, ?_, ?_⟩
  · rw [integral_sphere_restrict_eq_toSphere]; exact hm
  · rw [integral_sphere_restrict_eq_toSphere]; exact hp
  · rw [integral_sphere_restrict_eq_toSphere, integral_sphere_restrict_eq_toSphere]; exact heq

/-- **Sharpness witness for the second-mode $C^2$ spherical Poincaré inequality
(`volume.toSphere`).** For `2 ≤ Module.finrank ℝ E`, the traceless quadratic harmonic
`x ↦ ⟪e₀, x⟫ ^ 2 - ⟪e₁, x⟫ ^ 2` for orthonormal `e₀, e₁` achieves equality with constant
`2 * finrank ℝ E`. -/
theorem exists_poincare_toSphere_secondMode_eq_witness (hn : 2 ≤ finrank ℝ E) :
    ∃ u : E → ℝ, ContDiff ℝ 2 u ∧
      (∫ x : sphere (0 : E) 1, u x.val ∂(volume : Measure E).toSphere = 0) ∧
      (∀ v : E, ∫ x : sphere (0 : E) 1, u x.val * ⟪x.val, v⟫ ∂(volume : Measure E).toSphere = 0) ∧
      (0 < ∫ x : sphere (0 : E) 1, (u x.val) ^ 2 ∂(volume : Measure E).toSphere) ∧
      (2 * (finrank ℝ E : ℝ)) *
          (∫ x : sphere (0 : E) 1, (u x.val) ^ 2 ∂(volume : Measure E).toSphere) =
        ∫ x : sphere (0 : E) 1, ‖tangentialGrad u x.val‖ ^ 2 ∂(volume : Measure E).toSphere := by
  have _ : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  let n := finrank ℝ E
  let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  let l : 𝔼 n ≃ₗᵢ[ℝ] E := (stdOrthonormalBasis ℝ E).repr.symm
  let e₀ : E := stdOrthonormalBasis ℝ E i₀; let e₁ : E := stdOrthonormalBasis ℝ E i₁
  let u : E → ℝ := fun z ↦ ⟪e₀, z⟫ ^ 2 - ⟪e₁, z⟫ ^ 2
  let P : MvPolynomial (Fin n) ℝ := X i₀ ^ 2 - X i₁ ^ 2
  have hP_hom : P.IsHomogeneous 2 :=
    ((isHomogeneous_X ℝ i₀).pow 2).sub ((isHomogeneous_X ℝ i₁).pow 2)
  have hP_harm : P ∈ harmonicSubmodule (Fin n) ℝ 2 := by
    refine mem_harmonicSubmodule_iff.mpr ⟨hP_hom, ?_⟩
    rw [laplacian_apply]
    have hstep (j k : Fin n) : pderiv j (pderiv j (X k ^ 2 : MvPolynomial (Fin n) ℝ)) =
        if j = k then 2 else 0 := by
      by_cases hjk : j = k
      · subst hjk; simp [sq]; norm_num
      · simp [sq, hjk]
    have hterm (j : Fin n) : pderiv j (pderiv j P) =
        (if j = i₀ then (2 : MvPolynomial (Fin n) ℝ) else 0) -
          (if j = i₁ then (2 : MvPolynomial (Fin n) ℝ) else 0) := by
      rw [map_sub, map_sub, hstep j i₀, hstep j i₁]
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp
  let U : 𝔼 n → ℝ := fun z ↦ MvPolynomial.eval z.ofLp P
  have hU_cd : ContDiff ℝ 2 U :=
    (AnalyticOnNhd.eval_continuousLinearMap (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap
      P).contDiff
  have hu_cd : ContDiff ℝ 2 u :=
    ((innerSL ℝ e₀).contDiff.pow 2).sub ((innerSL ℝ e₁).contDiff.pow 2)
  have hu_comp : u ∘ l = U := by
    funext z
    have hcoord (i : Fin n) : ⟪stdOrthonormalBasis ℝ E i, l z⟫ = z i := by
      rw [← l.symm.inner_map_map, l.symm_apply_apply]
      have hl : l.symm (stdOrthonormalBasis ℝ E i) = EuclideanSpace.single i 1 := by simp [l]
      rw [hl, EuclideanSpace.inner_single_left]; simp
    simp [u, U, P, e₀, e₁, hcoord i₀, hcoord i₁]
  have hmean : ∫ x : sphere (0 : E) 1, u x.val ∂(volume : Measure E).toSphere = 0 := by
    have hsub : (fun x : sphere (0 : E) 1 ↦ u x.val) =
        fun x : sphere (0 : E) 1 ↦ ⟪e₀, x.val⟫ * ⟪e₀, x.val⟫ - ⟪e₁, x.val⟫ * ⟪e₁, x.val⟫ := by
      funext x; simp [u, sq]
    have hi (e : E) : Integrable (fun x : sphere (0 : E) 1 ↦ ⟪e, x.val⟫ * ⟪e, x.val⟫)
        (volume : Measure E).toSphere :=
      (((innerSL ℝ e).continuous.comp continuous_subtypeVal).mul
        ((innerSL ℝ e).continuous.comp continuous_subtypeVal)).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    rw [hsub, integral_sub (hi e₀) (hi e₁), integral_inner_mul_inner_toSphere (by omega),
      integral_inner_mul_inner_toSphere (by omega), real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, (stdOrthonormalBasis ℝ E).orthonormal.1 i₀,
      (stdOrthonormalBasis ℝ E).orthonormal.1 i₁, sub_self]
  have horth (v : E) :
      ∫ x : sphere (0 : E) 1, u x.val * ⟪x.val, v⟫ ∂(volume : Measure E).toSphere = 0 := by
    let w : 𝔼 n := l.symm v
    let Q : MvPolynomial (Fin n) ℝ := ∑ i : Fin n, C (w i) * X i
    have hQ_hom : Q.IsHomogeneous 1 := IsHomogeneous.sum _ _ _ fun i _ ↦ by
      simpa using (isHomogeneous_C (Fin n) (w i)).mul (isHomogeneous_X ℝ i)
    have hQ_harm : Q ∈ harmonicSubmodule (Fin n) ℝ 1 :=
      mem_harmonicSubmodule_iff.mpr ⟨hQ_hom, hQ_hom.laplacian_eq_zero_of_le_one le_rfl⟩
    rw [← integral_toSphere_comp_linearIsometryEquiv l (fun y ↦ u y.val * ⟪y.val, v⟫)]
    have hpt (x : 𝕊 n) : u (l.unitSphereEquiv x).val * ⟪(l.unitSphereEquiv x).val, v⟫ =
        sphereEval P x * sphereEval Q x := by
      simp only [LinearIsometryEquiv.coe_unitSphereEquiv_apply, sphereEval_apply,
        Algebra.algebraMap_self, RingHom.id_apply]
      rw [show u (l x.val) = (u ∘ l) x.val from rfl, hu_comp,
        show ⟪l x.val, v⟫ = MvPolynomial.eval x.val.ofLp Q from by
          rw [← l.symm.inner_map_map, l.symm_apply_apply]; simp [Q, w, PiLp.inner_apply, mul_comm]]
    simp_rw [hpt]
    exact integral_sphereEval_mul_toSphere_eq_zero_of_ne hP_harm hQ_harm (by decide)
  have heig : (2 * (n : ℝ)) * (∫ x : 𝕊 n, (U x.val) ^ 2 ∂σₛ n) =
      ∫ x : 𝕊 n, ‖tangentialGrad U x.val‖ ^ 2 ∂σₛ n := by
    have hY : sphereEval P ∈ sphericalHarmonicSubmodule (Fin n) 2 :=
      sphereEval_mem_sphericalHarmonicSubmodule hP_harm
    have hspec := inner_sphereLaplaceC2_harmonic hU_cd hY
    have hself := inner_sphereLaplaceC2_self hU_cd
    have hrestrict : sphereRestrictC0 hU_cd.continuous = sphereEval P := by
      ext x; simp [sphereRestrictC0, sphereEval_apply, U]
    rw [hrestrict] at hself
    rw [← hself, hspec, inner_toLp_toSphere_eq_integral, ← hrestrict,
      show ((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) + (n : ℝ) - 2) = 2 * (n : ℝ) by ring]
    congr 1; exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp [sphereRestrictC0]; ring)
  have hpos_U : 0 < ∫ x : 𝕊 n, (U x.val) ^ 2 ∂σₛ n := by
    have : (σₛ n).IsOpenPosMeasure := MvPolynomial.instIsOpenPosMeasureToSphereVolume
    let x₀ : 𝕊 n := ⟨EuclideanSpace.single i₀ 1, by simp⟩
    let S : Set (𝕊 n) := {x | (1 / 2 : ℝ) < (U x.val) ^ 2}
    have hS_open : IsOpen S :=
      isOpen_lt continuous_const ((hU_cd.continuous.comp continuous_subtypeVal).pow 2)
    have hS_pos : 0 < (σₛ n).real S := by
      rw [measureReal_def]
      exact ENNReal.toReal_pos
        (hS_open.measure_pos (σₛ n) ⟨x₀, by simp [S, U, P, x₀, hi01]; norm_num⟩).ne'
        (measure_ne_top _ _)
    have hint : Integrable (fun x : 𝕊 n ↦ (U x.val) ^ 2) (σₛ n) :=
      ((hU_cd.continuous.comp continuous_subtypeVal).pow 2).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    have hset : (1 / 2 : ℝ) * (σₛ n).real S ≤ ∫ x in S, (U x.val) ^ 2 ∂σₛ n := by
      rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
      exact setIntegral_mono_on (integrableOn_const (measure_ne_top _ _)) hint.integrableOn
        hS_open.measurableSet fun x hx ↦ hx.le
    linarith [setIntegral_le_integral (s := S) hint (ae_of_all _ fun _ ↦ sq_nonneg _)]
  have hl2 : ∫ x : 𝕊 n, (U x.val) ^ 2 ∂σₛ n =
      ∫ y : sphere (0 : E) 1, (u y.val) ^ 2 ∂(volume : Measure E).toSphere := by
    rw [← integral_toSphere_comp_linearIsometryEquiv l (fun y ↦ (u y.val) ^ 2)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [LinearIsometryEquiv.coe_unitSphereEquiv_apply]
    rw [show u (l x.val) = (u ∘ l) x.val from rfl, hu_comp]
  have htgrad : ∫ x : 𝕊 n, ‖tangentialGrad U x.val‖ ^ 2 ∂σₛ n =
      ∫ y : sphere (0 : E) 1, ‖tangentialGrad u y.val‖ ^ 2 ∂(volume : Measure E).toSphere := by
    rw [← integral_toSphere_comp_linearIsometryEquiv l (fun y ↦ ‖tangentialGrad u y.val‖ ^ 2)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [LinearIsometryEquiv.coe_unitSphereEquiv_apply]
    rw [← hu_comp, tangentialGrad_comp_linearIsometryEquiv, LinearIsometryEquiv.norm_map]
  refine ⟨u, hu_cd, hmean, horth, hl2 ▸ hpos_U, ?_⟩
  rw [← hl2, ← htgrad]; exact heig

/-- **Sharpness witness for the second-mode $C^2$ spherical Poincaré inequality
(`μHE[finrank ℝ E - 1]`).** -/
theorem exists_poincare_sphere_secondMode_eq_witness (hn : 2 ≤ finrank ℝ E) :
    ∃ u : E → ℝ, ContDiff ℝ 2 u ∧
      (∫ x in sphere (0 : E) 1, u x ∂μHE[finrank ℝ E - 1] = 0) ∧
      (∀ v : E, ∫ x in sphere (0 : E) 1, u x * ⟪x, v⟫ ∂μHE[finrank ℝ E - 1] = 0) ∧
      (0 < ∫ x in sphere (0 : E) 1, (u x) ^ 2 ∂μHE[finrank ℝ E - 1]) ∧
      (2 * (finrank ℝ E : ℝ)) *
          (∫ x in sphere (0 : E) 1, (u x) ^ 2 ∂μHE[finrank ℝ E - 1]) =
        ∫ x in sphere (0 : E) 1, ‖tangentialGrad u x‖ ^ 2 ∂μHE[finrank ℝ E - 1] := by
  obtain ⟨u, hu, hm, ho, hp, heq⟩ := exists_poincare_toSphere_secondMode_eq_witness hn
  refine ⟨u, hu, ?_, fun v ↦ ?_, ?_, ?_⟩
  · rw [integral_sphere_restrict_eq_toSphere]; exact hm
  · rw [integral_sphere_restrict_eq_toSphere]; exact ho v
  · rw [integral_sphere_restrict_eq_toSphere]; exact hp
  · rw [integral_sphere_restrict_eq_toSphere, integral_sphere_restrict_eq_toSphere]; exact heq

/-- **Failure witness for the second-mode constant without zero barycenter
(`μHE[finrank ℝ E - 1]`).** For `2 ≤ Module.finrank ℝ E`, the degree-`1` spherical harmonic
witness satisfies `ContDiff ℝ 2 u` and zero mean, yet strictly violates the `2 * finrank ℝ E`
bound. -/
theorem exists_poincare_sphere_secondMode_fails_without_barycenter (hn : 2 ≤ finrank ℝ E) :
    ∃ u : E → ℝ, ContDiff ℝ 2 u ∧
      (∫ x in sphere (0 : E) 1, u x ∂μHE[finrank ℝ E - 1] = 0) ∧
      (0 < ∫ x in sphere (0 : E) 1, (u x) ^ 2 ∂μHE[finrank ℝ E - 1]) ∧
      ∫ x in sphere (0 : E) 1, ‖tangentialGrad u x‖ ^ 2 ∂μHE[finrank ℝ E - 1] <
        (2 * (finrank ℝ E : ℝ)) *
          ∫ x in sphere (0 : E) 1, (u x) ^ 2 ∂μHE[finrank ℝ E - 1] := by
  obtain ⟨u, hu, hmean, hpos, heq⟩ := exists_poincare_sphere_eq_witness hn
  refine ⟨u, hu, hmean, hpos, ?_⟩
  rw [← heq]
  have hn_pos : (0 : ℝ) < finrank ℝ E := by exact_mod_cast (by omega : 0 < finrank ℝ E)
  nlinarith

end PublicContDiffPoincare

end

end MeasureTheory
