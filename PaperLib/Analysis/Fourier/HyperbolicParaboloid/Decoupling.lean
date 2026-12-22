/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.HyperbolicParaboloid.BoxProjection
public import PaperLib.Analysis.NonlinearKineticDecoupling.CurvedHypersurface

import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent

/-!
# Bourgain–Demeter $\ell^p(L^p)$ Decoupling for the Truncated Hyperbolic Paraboloid

Unconditional $\ell^p(L^p)$ decoupling (proved under standard Lean axioms) for the truncated
hyperbolic paraboloid `hpParaboloid v` in `EuclideanSpace ℝ (Fin (m + 1))` (`1 ≤ m`) with arbitrary
sign signature `IsSignVec v` across the full Bourgain–Demeter range `2 ≤ p ≤ 2 + 4 / m`:

* `MeasureTheory.hpHalfScaleExp`, `MeasureTheory.hpHalfScaleExp_def`,
  `MeasureTheory.hpHalfScaleExp_apply`, `MeasureTheory.hpHalfScaleExp_mem_Icc`: the canonical
  parabolic scale exponent vector `(1 / 2, …, 1 / 2) : Fin m → ℝ`, partitioning `hpNbhd v R⁻¹` into
  flat plates of horizontal sidelength `R ^ (-(1 / 2))`.
* `MeasureTheory.hasFDerivAt_hpQuadForm`, `MeasureTheory.hypersurfaceHessianMatrix_hpQuadForm`,
  `MeasureTheory.hasBoundedC3NormOnUnitCube_hpQuadForm`,
  `MeasureTheory.hasNonzeroGaussianCurvatureOnUnitCube_hpQuadForm`: Fréchet derivative, diagonal
  unit-cube Hessian `Matrix.diagonal (fun i ↦ 2 * v i)`, uniform `C³([-1, 1]^m)` bound `2 * m + 2`,
  and nonvanishing Gaussian curvature `|det D² Q_v| = 2^m ≥ 1` of `hpQuadForm v`.
* `MeasureTheory.hp_lp_decoupling`, `MeasureTheory.hp_lp_decoupling_toReal`: for `1 ≤ m`,
  `IsSignVec v`, `2 ≤ p ≤ 2 + 4 / m`, and `0 < ε`, there exists `C > 0` such that for all `R ≥ 1`
  and `F ∈ L²(ℝ^{m + 1})` with Fourier support in `hpNbhd v R⁻¹`,
  `‖F‖_{L^p} ≤ C R^{(m / 2)(1 / 2 - 1 / p) + ε} (∑ θ ∈ Γ_{1/2}(R⁻¹), ‖P_θ F‖_{L^p}^p)^{1 / p}`,
  bridging Euclidean `R⁻¹`-neighborhoods over `[0, 1]^m` to vertical neighborhoods over `[-1, 1]^m`
  via parabolic frequency rescaling `(ξ', t) ↦ (4 • ξ', 16 * t)`, Schwartz spatial-cutoff
  approximation, curved-hypersurface `ℓ^p(L^p)` decoupling, and bounded-overlap coordinate-strip
  re-tiling.
* `MeasureTheory.hp_lp_decoupling_saddle_r3`, `MeasureTheory.hp_lp_decoupling_saddle_witness`:
  concrete specialization and non-vacuity / Hessian-indefiniteness witness for the saddle
  `ξ₃ = ξ₁² - ξ₂²` (`v = ![1, -1]`) in `ℝ³` (`2 ≤ p ≤ 4`).

## Main declarations

* `MeasureTheory.hpHalfScaleExp`, `MeasureTheory.hpHalfScaleExp_def`,
  `MeasureTheory.hpHalfScaleExp_apply`, `MeasureTheory.hpHalfScaleExp_mem_Icc`.
* `MeasureTheory.hasFDerivAt_hpQuadForm`, `MeasureTheory.hypersurfaceHessianMatrix_hpQuadForm`,
  `MeasureTheory.hasBoundedC3NormOnUnitCube_hpQuadForm`,
  `MeasureTheory.hasNonzeroGaussianCurvatureOnUnitCube_hpQuadForm`.
* `MeasureTheory.hp_lp_decoupling`, `MeasureTheory.hp_lp_decoupling_toReal`.
* `MeasureTheory.hp_lp_decoupling_saddle_r3`, `MeasureTheory.hp_lp_decoupling_saddle_witness`.

## References

* Changkeun Oh, *On decoupling and restriction estimates*, arXiv:2503.14276 (2025) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Topology
open scoped ENNReal NNReal FourierTransform RealInnerProductSpace Pointwise SchwartzMap

namespace MeasureTheory

open PaperLib.MeasureTheory

/-! ### Canonical parabolic scale exponent `α = (1 / 2, …, 1 / 2)` -/

section ParabolicScaleExponent

/-- The canonical parabolic scale exponent vector `(1 / 2, …, 1 / 2) : Fin m → ℝ`, partitioning the
`R⁻¹`-neighborhood of the truncated hyperbolic paraboloid into flat plates of horizontal sidelength
`R ^ (-(1 / 2))`. -/
def hpHalfScaleExp (m : ℕ) : Fin m → ℝ :=
  fun _ ↦ 1 / 2

theorem hpHalfScaleExp_def (m : ℕ) :
    hpHalfScaleExp m = fun _ ↦ 1 / 2 := by
  unfold hpHalfScaleExp
  rfl

@[simp, grind =]
theorem hpHalfScaleExp_apply (m : ℕ) (i : Fin m) :
    hpHalfScaleExp m i = 1 / 2 := by
  unfold hpHalfScaleExp
  rfl

/-- Every coordinate of `hpHalfScaleExp m` lies in `[0, 1]`. -/
theorem hpHalfScaleExp_mem_Icc (m : ℕ) (i : Fin m) :
    hpHalfScaleExp m i ∈ Set.Icc (0 : ℝ) 1 := by
  simp only [hpHalfScaleExp_apply, Set.mem_Icc]
  norm_num

end ParabolicScaleExponent

/-! ### $C^3$ regularity and nonvanishing Gaussian curvature of `hpQuadForm` -/

section QuadFormCurvature

private def hpGradQuadCLM {m : ℕ} (v : Fin m → ℝ) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  LinearMap.toContinuousLinearMap
    { toFun := hpGradQuad v
      map_add' := fun x y ↦ by
        ext i
        simp [hpGradQuad_apply, mul_add]
      map_smul' := fun r x ↦ by
        ext i
        simp only [hpGradQuad_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply]
        ring }

private def hpQuadFormFDerivCLM {m : ℕ} (v : Fin m → ℝ) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ :=
  (innerSL ℝ).comp (hpGradQuadCLM v)

private theorem hpQuadFormFDerivCLM_apply {m : ℕ} (v : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    hpQuadFormFDerivCLM v x = innerSL ℝ (hpGradQuad v x) := rfl

private theorem contDiff_hpQuadForm {m : ℕ} (v : Fin m → ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (hpQuadForm v) := by
  let L : Fin m → (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) :=
    fun i ↦ innerSL ℝ (EuclideanSpace.single i 1)
  have heq : hpQuadForm v = fun x : EuclideanSpace ℝ (Fin m) ↦ ∑ i : Fin m, v i * (L i x) ^ 2 := by
    ext x
    simp [hpQuadForm_def, L, EuclideanSpace.inner_single_left]
  rw [heq]
  exact ContDiff.sum fun i _ ↦ contDiff_const.mul ((L i).contDiff.pow 2)

/-- The Fréchet derivative of `hpQuadForm v` at `x` is the continuous linear functional
`innerSL ℝ (hpGradQuad v x)`. -/
theorem hasFDerivAt_hpQuadForm {m : ℕ} (v : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    HasFDerivAt (hpQuadForm v) (innerSL ℝ (hpGradQuad v x)) x := by
  let L : Fin m → (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) :=
    fun i ↦ innerSL ℝ (EuclideanSpace.single i 1)
  have hsum : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin m) ↦ ∑ i : Fin m, v i * (L i y) ^ 2)
      (∑ i : Fin m, (2 * v i * x i) • L i) x := by
    refine HasFDerivAt.fun_sum fun i _ ↦ ?_
    have h1 := ((L i).hasFDerivAt (x := x)).mul ((L i).hasFDerivAt (x := x))
    have h2 := h1.const_mul (v i)
    convert h2 using 1
    · ext y
      simp [sq]
    · ext w
      simp only [smul_apply, add_apply, smul_eq_mul, L, innerSL_apply_apply,
        EuclideanSpace.inner_single_left, map_one]
      ring
  convert hsum using 1
  · ext y
    simp [hpQuadForm_def, L, EuclideanSpace.inner_single_left]
  · ext w
    simp [innerSL_apply_apply, PiLp.inner_apply, hpGradQuad_apply, L, mul_comm]

/-- At every point `x ∈ unitFreqCube m`, the unit-cube Hessian matrix of `hpQuadForm v` is the
diagonal matrix `Matrix.diagonal (fun i ↦ 2 * v i)`. -/
theorem hypersurfaceHessianMatrix_hpQuadForm {m : ℕ} (v : Fin m → ℝ)
    {x : EuclideanSpace ℝ (Fin m)} (hx : x ∈ unitFreqCube m) :
    hypersurfaceHessianMatrix (hpQuadForm v) x = Matrix.diagonal fun i : Fin m ↦ 2 * v i := by
  have hc2 : ContDiffAt ℝ 2 (hpQuadForm v) x := (contDiff_hpQuadForm v).contDiffAt
  rw [hypersurfaceHessianMatrix_of_hasFDerivAt_clm (G := hpQuadFormFDerivCLM v)
    (fun y ↦ hasFDerivAt_hpQuadForm v y) hc2 hx]
  ext i j
  rw [Matrix.of_apply, hpQuadFormFDerivCLM_apply, innerSL_apply_apply,
    EuclideanSpace.inner_single_right, hpGradQuad_apply]
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij, Ne.symm hij]

private theorem norm_iteratedFDeriv_two_hpQuadForm {m : ℕ} (v : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    ‖iteratedFDeriv ℝ 2 (hpQuadForm v) x‖ = ‖hpQuadFormFDerivCLM v‖ := by
  let G := hpQuadFormFDerivCLM v
  have hfd : fderiv ℝ (hpQuadForm v) = G := by
    ext y w
    exact DFunLike.congr_fun (hasFDerivAt_hpQuadForm v y).fderiv w
  rw [← iteratedFDerivWithin_univ,
    ← norm_iteratedFDerivWithin_fderivWithin uniqueDiffOn_univ (Set.mem_univ x),
    fderivWithin_univ, hfd,
    ← norm_iteratedFDerivWithin_fderivWithin uniqueDiffOn_univ (Set.mem_univ x),
    fderivWithin_univ, norm_iteratedFDerivWithin_zero, G.fderiv]

private theorem norm_iteratedFDeriv_three_hpQuadForm {m : ℕ} (v : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    ‖iteratedFDeriv ℝ 3 (hpQuadForm v) x‖ = 0 := by
  let G := hpQuadFormFDerivCLM v
  have hfd : fderiv ℝ (hpQuadForm v) = G := by
    ext y w
    exact DFunLike.congr_fun (hasFDerivAt_hpQuadForm v y).fderiv w
  have hfd2 : fderiv ℝ (G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) =
      fun _ ↦ G := by
    ext y u w
    exact DFunLike.congr_fun (DFunLike.congr_fun G.fderiv u) w
  rw [← iteratedFDerivWithin_univ,
    ← norm_iteratedFDerivWithin_fderivWithin uniqueDiffOn_univ (Set.mem_univ x),
    fderivWithin_univ, hfd,
    ← norm_iteratedFDerivWithin_fderivWithin uniqueDiffOn_univ (Set.mem_univ x),
    fderivWithin_univ, hfd2,
    ← norm_iteratedFDerivWithin_fderivWithin uniqueDiffOn_univ (Set.mem_univ x),
    fderivWithin_univ, norm_iteratedFDerivWithin_zero, fderiv_const_apply, norm_zero]

private theorem norm_hpGradQuad_le_two_mul {m : ℕ} {v : Fin m → ℝ} (hv : IsSignVec v)
    (u : EuclideanSpace ℝ (Fin m)) :
    ‖hpGradQuad v u‖ ≤ 2 * ‖u‖ := by
  have hsq : ‖hpGradQuad v u‖ ^ 2 = (2 * ‖u‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hpGradQuad_apply, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    have hv2 : v i ^ 2 = 1 := hv.sq_eq_one i
    calc (2 * v i * u i) ^ 2 = 4 * v i ^ 2 * u i ^ 2 := by ring
      _ = (2 : ℝ) ^ 2 * u i ^ 2 := by rw [hv2]; ring
  exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by simpa [sq] using hsq.le)

private theorem opNorm_hpQuadFormFDerivCLM_le_two {m : ℕ} {v : Fin m → ℝ} (hv : IsSignVec v) :
    ‖hpQuadFormFDerivCLM v‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_two fun u ↦ ?_
  rw [hpQuadFormFDerivCLM_apply]
  have hin : ‖innerSL ℝ (hpGradQuad v u)‖ ≤ ‖hpGradQuad v u‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ by
      simpa [Real.norm_eq_abs] using abs_real_inner_le_norm (hpGradQuad v u) w
  exact hin.trans (norm_hpGradQuad_le_two_mul hv u)

/-- For any sign vector `IsSignVec v`, `hpQuadForm v` has bounded `C³` norm at most `2 * m + 2` on
`unitFreqCube m = [-1, 1]^m`. -/
theorem hasBoundedC3NormOnUnitCube_hpQuadForm {m : ℕ} {v : Fin m → ℝ} (hv : IsSignVec v) :
    HasBoundedC3NormOnUnitCube m (hpQuadForm v) (2 * (m : ℝ) + 2) := by
  rw [hasBoundedC3NormOnUnitCube_iff_of_contDiff (contDiff_hpQuadForm v)]
  refine ⟨by positivity, fun x hx ↦ ?_⟩
  have hx' := mem_unitFreqCube_iff_abs_le.mp hx
  have hnorm_sq : ‖x‖ ^ 2 ≤ (m : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    exact (Finset.sum_le_sum (g := fun _ : Fin m ↦ (1 : ℝ)) fun i _ ↦ by
      rw [Real.norm_eq_abs]
      exact pow_le_one₀ (abs_nonneg _) (hx' i)).trans_eq (by simp)
  have hnorm_sq' : ‖x‖ ^ 2 ≤ ((m : ℝ) + 1) ^ 2 := by
    have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith [hnorm_sq, hm_nn]
  have hnorm : ‖x‖ ≤ (m : ℝ) + 1 :=
    nonneg_le_nonneg_of_sq_le_sq (by positivity) (by simpa [sq] using hnorm_sq')
  have hG_le := opNorm_hpQuadFormFDerivCLM_le_two hv
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hpQuadForm_def]
    have habs : |∑ i : Fin m, v i * x i ^ 2| ≤ m := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum (g := fun _ : Fin m ↦ (1 : ℝ)) fun i _ ↦ ?_).trans_eq (by simp)
      rw [abs_mul, hv.abs_eq_one i, one_mul, abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (hx' i)
    linarith [Nat.cast_nonneg (α := ℝ) m]
  · rw [(hasFDerivAt_hpQuadForm v x).fderiv, ← hpQuadFormFDerivCLM_apply]
    calc ‖hpQuadFormFDerivCLM v x‖
        ≤ ‖hpQuadFormFDerivCLM v‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ x
      _ ≤ 2 * ((m : ℝ) + 1) := mul_le_mul hG_le hnorm (norm_nonneg x) zero_le_two
      _ = 2 * (m : ℝ) + 2 := by ring
  · rw [norm_iteratedFDeriv_two_hpQuadForm v x]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  · rw [norm_iteratedFDeriv_three_hpQuadForm v x]
    positivity

/-- For any sign vector `IsSignVec v`, `hpQuadForm v` has nonvanishing Gaussian curvature
`|det D²_{[-1, 1]^m} Q_v(x)| = 2^m ≥ 1` throughout `unitFreqCube m`. -/
theorem hasNonzeroGaussianCurvatureOnUnitCube_hpQuadForm {m : ℕ} {v : Fin m → ℝ}
    (hv : IsSignVec v) :
    HasNonzeroGaussianCurvatureOnUnitCube m (hpQuadForm v) 1 := by
  refine ⟨le_rfl, fun x hx ↦ ?_⟩
  rw [hypersurfaceHessianMatrix_hpQuadForm v hx, Matrix.det_diagonal, Finset.abs_prod]
  have hprod : (∏ i : Fin m, |2 * v i|) = (2 : ℝ) ^ m := by
    have hterm : ∀ i : Fin m, |2 * v i| = (2 : ℝ) := fun i ↦ by
      rw [abs_mul, hv.abs_eq_one i, mul_one]
      norm_num
    simp [hterm]
  rw [hprod, inv_one]
  exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)

end QuadFormCurvature

/-! ### Unconditional Bourgain–Demeter $\ell^p(L^p)$ decoupling for `hpParaboloid` -/

section HyperbolicParaboloidDecoupling

private theorem memLp_of_hasFourierSupport_isBounded_aux {d : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) (hSbd : Bornology.IsBounded S)
    {p : ℝ≥0∞} (hp2 : 2 ≤ p)
    {F : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))} (hF : HasFourierSupport S F) :
    MemLp F p volume := by
  have hproj : freqProj S hS F = F := freqProj_eq_self_of_hasFourierSupport hS hF
  have hrepr := freqProj_integral_repr_of_isBounded hS hSbd F
  have htop : MemLp F ∞ volume := by
    refine memLp_top_of_bound (Lp.aestronglyMeasurable F)
      (∫ ξ in S, ‖⇑(𝓕 F : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) ξ‖) ?_
    filter_upwards [hrepr] with x hx
    have hFx : ⇑F x = ⇑(freqProj S hS F) x := by rw [hproj]
    rw [hFx, hx]
    calc ‖∫ ξ in S, 𝐞 ⟪x, ξ⟫ • ⇑(𝓕 F : Lp ℂ 2 volume) ξ‖
        ≤ ∫ ξ in S, ‖𝐞 ⟪x, ξ⟫ • ⇑(𝓕 F : Lp ℂ 2 volume) ξ‖ := norm_integral_le_integral_norm _
      _ = ∫ ξ in S, ‖⇑(𝓕 F : Lp ℂ 2 volume) ξ‖ := by simp [Circle.norm_smul]
  exact MemLp.of_le_of_le (Lp.memLp F) htop two_ne_zero hp2 le_top

private def hpParabolicScaleVec (m : ℕ) : Fin (m + 1) → ℝ :=
  Fin.snoc (fun _ : Fin m ↦ (4 : ℝ)) 16

private def hpParabolicRescale (m : ℕ) :
    EuclideanSpace ℝ (Fin (m + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun ξ ↦ WithLp.toLp 2 fun i : Fin (m + 1) ↦ hpParabolicScaleVec m i * ξ i
      map_add' := fun x y ↦ by
        ext i
        simp [mul_add]
      map_smul' := fun r x ↦ by
        ext i
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring
      invFun := fun ξ ↦ WithLp.toLp 2 fun i : Fin (m + 1) ↦ (hpParabolicScaleVec m i)⁻¹ * ξ i
      left_inv := fun x ↦ by
        ext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i <;>
          simp [hpParabolicScaleVec, Fin.snoc_last, Fin.snoc_castSucc]
      right_inv := fun x ↦ by
        ext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i <;>
          simp [hpParabolicScaleVec, Fin.snoc_last, Fin.snoc_castSucc] }

private theorem hpParabolicRescale_castSucc {m : ℕ} (ξ : EuclideanSpace ℝ (Fin (m + 1)))
    (i : Fin m) :
    hpParabolicRescale m ξ i.castSucc = 4 * ξ i.castSucc := by
  change hpParabolicScaleVec m i.castSucc * ξ i.castSucc = 4 * ξ i.castSucc
  simp [hpParabolicScaleVec, Fin.snoc_castSucc]

private theorem hpParabolicRescale_last {m : ℕ} (ξ : EuclideanSpace ℝ (Fin (m + 1))) :
    hpParabolicRescale m ξ (Fin.last m) = 16 * ξ (Fin.last m) := by
  change hpParabolicScaleVec m (Fin.last m) * ξ (Fin.last m) = 16 * ξ (Fin.last m)
  simp [hpParabolicScaleVec, Fin.snoc_last]

private theorem hpHorizProj_hpParabolicRescale {m : ℕ} (ξ : EuclideanSpace ℝ (Fin (m + 1))) :
    hpHorizProj (hpParabolicRescale m ξ) = (4 : ℝ) • hpHorizProj ξ := by
  ext i
  simp [hpParabolicRescale_castSucc]

private theorem hpLastCoord_hpParabolicRescale {m : ℕ} (ξ : EuclideanSpace ℝ (Fin (m + 1))) :
    hpLastCoord (hpParabolicRescale m ξ) = 16 * hpLastCoord ξ := by
  simp [hpLastCoord_apply, hpParabolicRescale_last]

private def hpRescaledSupport {m : ℕ} (v : Fin m → ℝ) (δ : ℝ) :
    Set (EuclideanSpace ℝ (Fin (m + 1))) :=
  {ξ | (∀ i : Fin m, |hpHorizProj ξ i| ≤ 1 / 2) ∧
    |hpLastCoord ξ - hpQuadForm v (hpHorizProj ξ)| ≤ (1 + 3 * Real.sqrt m) * δ}

private theorem isClosed_hpRescaledSupport {m : ℕ} (v : Fin m → ℝ) (δ : ℝ) :
    IsClosed (hpRescaledSupport v δ) := by
  have h1 : IsClosed {ξ : EuclideanSpace ℝ (Fin (m + 1)) |
      ∀ i : Fin m, |hpHorizProj ξ i| ≤ 1 / 2} := by
    rw [show {ξ : EuclideanSpace ℝ (Fin (m + 1)) | ∀ i : Fin m, |hpHorizProj ξ i| ≤ 1 / 2} =
        ⋂ i : Fin m, (fun ξ : EuclideanSpace ℝ (Fin (m + 1)) ↦ |hpHorizProj ξ i|) ⁻¹'
          Set.Iic (1 / 2) by ext; simp]
    exact isClosed_iInter fun i ↦ isClosed_Iic.preimage
      (continuous_abs.comp ((PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).comp
        hpHorizProj.continuous))
  have h2 : IsClosed {ξ : EuclideanSpace ℝ (Fin (m + 1)) |
      |hpLastCoord ξ - hpQuadForm v (hpHorizProj ξ)| ≤ (1 + 3 * Real.sqrt m) * δ} :=
    isClosed_Iic.preimage (continuous_abs.comp
      (hpLastCoord.continuous.sub ((continuous_hpQuadForm v).comp hpHorizProj.continuous)))
  exact h1.inter h2

private theorem isBounded_hpRescaledSupport {m : ℕ} {v : Fin m → ℝ} (hv : IsSignVec v)
    (δ : ℝ) :
    Bornology.IsBounded (hpRescaledSupport v δ) := by
  let B : ℝ := (m : ℝ) + (1 + 3 * Real.sqrt m) * δ
  refine Bornology.IsBounded.subset
    (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin (m + 1))))
      (r := Real.sqrt ((m : ℝ) + B ^ 2))) fun ξ ⟨hhor, hvert⟩ ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right, ← Real.sqrt_sq (norm_nonneg ξ),
    ← hpSnoc_hpHorizProj_hpLastCoord ξ, norm_sq_hpSnoc]
  refine Real.sqrt_le_sqrt (add_le_add ?_ ?_)
  · rw [EuclideanSpace.norm_sq_eq]
    refine (Finset.sum_le_sum (g := fun _ : Fin m ↦ (1 : ℝ)) fun i _ ↦ ?_).trans_eq (by simp)
    rw [Real.norm_eq_abs]
    exact pow_le_one₀ (abs_nonneg _) ((hhor i).trans (by norm_num))
  · have hq : |hpQuadForm v (hpHorizProj ξ)| ≤ m := by
      rw [hpQuadForm_def]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum (g := fun _ : Fin m ↦ (1 : ℝ)) fun i _ ↦ ?_).trans_eq (by simp)
      rw [abs_mul, hv.abs_eq_one i, one_mul, abs_pow]
      exact pow_le_one₀ (abs_nonneg _) ((hhor i).trans (by norm_num))
    have hlast_le : |hpLastCoord ξ| ≤ B := by
      calc |hpLastCoord ξ|
          = |(hpLastCoord ξ - hpQuadForm v (hpHorizProj ξ)) + hpQuadForm v (hpHorizProj ξ)| := by
            ring_nf
        _ ≤ |hpLastCoord ξ - hpQuadForm v (hpHorizProj ξ)| + |hpQuadForm v (hpHorizProj ξ)| :=
            abs_add_le _ _
        _ ≤ (1 + 3 * Real.sqrt m) * δ + m := add_le_add hvert hq
        _ = B := by dsimp [B]; ring
    rw [← sq_abs (hpLastCoord ξ)]
    exact pow_le_pow_left₀ (abs_nonneg _) hlast_le 2

private theorem preimage_hpParabolicRescale_subset_hpRescaledSupport {m : ℕ} {v : Fin m → ℝ}
    (hv : IsSignVec v) {δ : ℝ} (_hδ0 : 0 ≤ δ) (hδ64 : δ < 1 / 64) :
    (fun ξ ↦ hpParabolicRescale m ξ + 0) ⁻¹' hpNbhd v δ ⊆ hpRescaledSupport v δ := by
  intro ξ hξ
  simp only [Set.mem_preimage, add_zero] at hξ
  refine ⟨fun i ↦ ?_, ?_⟩
  · have hhor := mem_hpHorizProj_Icc_of_mem_hpNbhd hξ i
    rw [hpHorizProj_hpParabolicRescale, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at hhor
    exact abs_le.mpr ⟨by linarith [hhor.1], by linarith [hhor.2]⟩
  · have hvert := abs_sub_hpQuadForm_le_of_mem_hpNbhd hv (by linarith : δ ≤ 1) hξ
    rw [hpLastCoord_hpParabolicRescale, hpHorizProj_hpParabolicRescale, hpQuadForm_smul] at hvert
    have h16 : 16 * |hpLastCoord ξ - hpQuadForm v (hpHorizProj ξ)| =
        |16 * hpLastCoord ξ - 4 ^ 2 * hpQuadForm v (hpHorizProj ξ)| := by
      rw [show (4 : ℝ) ^ 2 = 16 by norm_num, ← mul_sub, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 16)]
    have hnn := abs_nonneg (hpLastCoord ξ - hpQuadForm v (hpHorizProj ξ))
    linarith

private def hpHorizCyl {m : ℕ} (r : ℝ) (c : EuclideanSpace ℝ (Fin m)) :
    Set (EuclideanSpace ℝ (Fin (m + 1))) :=
  {ξ | hpHorizProj ξ ∈ hypersurfaceCube c r}

private theorem isClosed_hpHorizCyl {m : ℕ} (r : ℝ) (c : EuclideanSpace ℝ (Fin m)) :
    IsClosed (hpHorizCyl r c) :=
  (isClosed_hypersurfaceCube c r).preimage hpHorizProj.continuous

private theorem measurableSet_hpHorizCyl {m : ℕ} (r : ℝ) (c : EuclideanSpace ℝ (Fin m)) :
    MeasurableSet (hpHorizCyl r c) :=
  (isClosed_hpHorizCyl r c).measurableSet

private theorem hpHorizCyl_inj {m : ℕ} {r : ℝ} (hr : 0 < r)
    {c₁ c₂ : EuclideanSpace ℝ (Fin m)} (h : hpHorizCyl r c₁ = hpHorizCyl r c₂) :
    c₁ = c₂ := by
  ext i
  let e : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single i 1
  have hp_mem : hpSnoc (c₁ + (r / 2) • e) 0 ∈ hpHorizCyl r c₁ := by
    intro j
    rw [hpHorizProj_hpSnoc]
    by_cases hji : j = i
    · subst hji
      simp [e, abs_of_pos (half_pos hr)]
    · simp only [e, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
        PiLp.single_apply, hji, ↓reduceIte, mul_zero, smul_eq_mul, add_zero, sub_self, abs_zero]
      positivity
  have hm_mem : hpSnoc (c₁ - (r / 2) • e) 0 ∈ hpHorizCyl r c₁ := by
    intro j
    rw [hpHorizProj_hpSnoc]
    by_cases hji : j = i
    · subst hji
      simp [e, abs_of_pos (half_pos hr)]
    · simp only [e, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply,
        PiLp.single_apply, hji, ↓reduceIte, mul_zero, smul_eq_mul, sub_zero, sub_self, abs_zero]
      positivity
  have hp_c₂ := mem_hypersurfaceCube_iff.mp (h ▸ hp_mem : _ ∈ hpHorizCyl r c₂) i
  have hm_c₂ := mem_hypersurfaceCube_iff.mp (h ▸ hm_mem : _ ∈ hpHorizCyl r c₂) i
  rw [hpHorizProj_hpSnoc] at hp_c₂ hm_c₂
  simp only [e, WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, PiLp.single_apply, ↓reduceIte, mul_one, smul_eq_mul, abs_le] at hp_c₂ hm_c₂
  linarith

private theorem volume_coord_eq_const_zero_aux {d : ℕ} (j : Fin d) (a : ℝ) :
    volume {ξ : EuclideanSpace ℝ (Fin d) | ξ j = a} = 0 := by
  classical
  have hmeas : MeasurableSet {ξ : EuclideanSpace ℝ (Fin d) | ξ j = a} :=
    (isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j) continuous_const).measurableSet
  rw [← (PiLp.volume_preserving_toLp (Fin d)).measure_preimage hmeas.nullMeasurableSet]
  have hpre : (@WithLp.toLp 2 (Fin d → ℝ)) ⁻¹' {ξ : EuclideanSpace ℝ (Fin d) | ξ j = a} =
      Set.univ.pi fun i : Fin d ↦ if i = j then ({a} : Set ℝ) else Set.univ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ_pi]
    constructor
    · intro hxj i
      by_cases hi : i = j
      · subst hi; simp [hxj]
      · simp [hi]
    · intro h
      simpa using h j
  rw [hpre, volume_pi_pi]
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  simp

private theorem volume_inter_hpHorizCyl_eq_zero {m : ℕ} {r : ℝ} (hr : 0 < r)
    {c₁ c₂ : EuclideanSpace ℝ (Fin m)}
    (hc₁ : c₁ ∈ hypersurfaceGridTiling m r) (hc₂ : c₂ ∈ hypersurfaceGridTiling m r)
    (hne : c₁ ≠ c₂) :
    volume (hpHorizCyl r c₁ ∩ hpHorizCyl r c₂) = 0 := by
  rcases mem_hypersurfaceGridTiling_iff.mp hc₁ with ⟨k₁, rfl⟩
  rcases mem_hypersurfaceGridTiling_iff.mp hc₂ with ⟨k₂, rfl⟩
  have hk_ne : k₁ ≠ k₂ := fun h ↦ hne (congrArg _ h)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hk_ne
  rcases (Fin.val_ne_of_ne hi).lt_or_gt with hlt | hgt
  · have hstep : ((k₁ i : ℕ) : ℝ) + 1 ≤ ((k₂ i : ℕ) : ℝ) := by exact_mod_cast hlt
    have hsub : hpHorizCyl r (hypersurfaceGridCenter r k₁) ∩
          hpHorizCyl r (hypersurfaceGridCenter r k₂) ⊆
        {ξ : EuclideanSpace ℝ (Fin (m + 1)) |
          ξ i.castSucc = -1 + (((k₁ i : ℕ) : ℝ) + 1) * r} := by
      rintro ξ ⟨h₁, h₂⟩
      have hb₁ := abs_le.mp (mem_hypersurfaceCube_iff.mp h₁ i)
      have hb₂ := abs_le.mp (mem_hypersurfaceCube_iff.mp h₂ i)
      simp only [hpHorizProj_apply, hypersurfaceGridCenter_apply] at hb₁ hb₂
      have hmul : (((k₁ i : ℕ) : ℝ) + 1) * r ≤ ((k₂ i : ℕ) : ℝ) * r :=
        mul_le_mul_of_nonneg_right hstep hr.le
      exact le_antisymm (by linarith) (by linarith)
    exact measure_mono_null hsub (volume_coord_eq_const_zero_aux i.castSucc _)
  · have hstep : ((k₂ i : ℕ) : ℝ) + 1 ≤ ((k₁ i : ℕ) : ℝ) := by exact_mod_cast hgt
    have hsub : hpHorizCyl r (hypersurfaceGridCenter r k₁) ∩
          hpHorizCyl r (hypersurfaceGridCenter r k₂) ⊆
        {ξ : EuclideanSpace ℝ (Fin (m + 1)) |
          ξ i.castSucc = -1 + (((k₂ i : ℕ) : ℝ) + 1) * r} := by
      rintro ξ ⟨h₁, h₂⟩
      have hb₁ := abs_le.mp (mem_hypersurfaceCube_iff.mp h₁ i)
      have hb₂ := abs_le.mp (mem_hypersurfaceCube_iff.mp h₂ i)
      simp only [hpHorizProj_apply, hypersurfaceGridCenter_apply] at hb₁ hb₂
      have hmul : (((k₂ i : ℕ) : ℝ) + 1) * r ≤ ((k₁ i : ℕ) : ℝ) * r :=
        mul_le_mul_of_nonneg_right hstep hr.le
      exact le_antisymm (by linarith) (by linarith)
    exact measure_mono_null hsub (volume_coord_eq_const_zero_aux i.castSucc _)

private theorem freqProj_hpHorizCyl_sum_eq_self {m : ℕ} {v : Fin m → ℝ} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {G : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin (m + 1))))}
    (hG : HasFourierSupport (hpRescaledSupport v δ) G) :
    let r := Real.sqrt δ
    let 𝓣 := hypersurfaceGridTiling m r
    G = ∑ c ∈ 𝓣, freqProj (hpHorizCyl r c) (measurableSet_hpHorizCyl r c) G := by
  classical
  intro r 𝓣
  have hr0 : 0 < r := Real.sqrt_pos.mpr hδ0
  have hr1 : r ≤ 1 := (Real.sqrt_lt_sqrt hδ0.le hδ1).le.trans (by simp)
  have h𝓣 := isHypersurfaceCubeTiling_hypersurfaceGridTiling m hr0 hr1
  let 𝓤 : Finset (Set (EuclideanSpace ℝ (Fin (m + 1)))) := 𝓣.image (hpHorizCyl r)
  have hU : ∀ U ∈ 𝓤, MeasurableSet U := by
    intro U hU
    rcases Finset.mem_image.mp hU with ⟨c, _, rfl⟩
    exact measurableSet_hpHorizCyl r c
  have hdisj : ∀ U₁ ∈ 𝓤, ∀ U₂ ∈ 𝓤, U₁ ≠ U₂ → volume (U₁ ∩ U₂) = 0 := by
    intro U₁ hU₁ U₂ hU₂ hne
    rcases Finset.mem_image.mp hU₁ with ⟨c₁, hc₁, rfl⟩
    rcases Finset.mem_image.mp hU₂ with ⟨c₂, hc₂, rfl⟩
    exact volume_inter_hpHorizCyl_eq_zero hr0 hc₁ hc₂ (fun h ↦ hne (congrArg _ h))
  have hcov : volume (hpRescaledSupport v δ \ ⋃ U ∈ 𝓤, U) = 0 := by
    have hemp : hpRescaledSupport v δ \ (⋃ U ∈ 𝓤, U) = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun ξ ⟨⟨hhor, _⟩, hnot⟩ ↦ hnot ?_
      have hcube : hpHorizProj ξ ∈ unitFreqCube m :=
        mem_unitFreqCube_iff_abs_le.mpr fun i ↦ (hhor i).trans (by norm_num)
      obtain ⟨c, hc, hmem⟩ := Set.mem_iUnion₂.mp (h𝓣.2.1 hcube)
      exact Set.mem_biUnion (Finset.mem_image_of_mem _ hc) hmem
    rw [hemp, measure_empty]
  have hsum := freqProj_sum_eq_self 𝓤 hU hdisj hcov hG
  refine hsum.trans (Finset.sum_bij
    (fun c hc ↦ (⟨hpHorizCyl r c, Finset.mem_image_of_mem _ hc⟩ : {U // U ∈ 𝓤}))
    (fun _ _ ↦ Finset.mem_attach _ _)
    (fun _ _ _ _ heq ↦ hpHorizCyl_inj hr0 (congrArg Subtype.val heq))
    (fun U _ ↦ by
      rcases Finset.mem_image.mp U.property with ⟨c, hc, hUc⟩
      exact ⟨c, hc, Subtype.ext hUc⟩)
    (fun _ _ ↦ rfl)).symm

private theorem thickened_tile_subset_verticalNbhd {m : ℕ} {v : Fin m → ℝ} (hv : IsSignVec v)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {c : EuclideanSpace ℝ (Fin m)} {ρ : ℝ}
    (hρ : ρ ≤ δ / 2) :
    let r := Real.sqrt δ
    let A := 4 + 8 * Real.sqrt m
    (hpHorizCyl r c ∩ hpRescaledSupport v δ) + Metric.closedBall 0 ρ ⊆
      hypersurfaceVerticalNbhd (hpQuadForm v) (A * δ)
        (unitFreqCube m ∩ hypersurfaceCube c (A * r)) := by
  intro r A ξ hξ
  rcases Set.mem_add.mp hξ with ⟨η, ⟨hη_cyl, hη_hor, hη_vert⟩, z, hz, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  have hz_le : ‖z‖ ≤ δ / 2 := hz.trans hρ
  have hz_coord : ∀ j : Fin (m + 1), |z j| ≤ δ / 2 := fun j ↦ by
    have hj : |z j| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z j
    exact hj.trans hz_le
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hδ0
  have hδ_le_r : δ ≤ r := by
    rw [← Real.sqrt_sq hδ0.le]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hunit : hypersurfaceHorizProj (η + z) ∈ unitFreqCube m := by
    refine mem_unitFreqCube_iff_abs_le.mpr fun i ↦ ?_
    simp only [hypersurfaceHorizProj_apply, WithLp.ofLp_add, Pi.add_apply]
    have h1 : |η i.castSucc| ≤ 1 / 2 := hη_hor i
    have h2 : |z i.castSucc| ≤ 1 / 2 := (hz_coord i.castSucc).trans (by linarith)
    exact (abs_add_le _ _).trans (by linarith)
  have hcube : hypersurfaceHorizProj (η + z) ∈ hypersurfaceCube c (A * r) := by
    refine mem_hypersurfaceCube_iff.mpr fun i ↦ ?_
    simp only [hypersurfaceHorizProj_apply, WithLp.ofLp_add, Pi.add_apply]
    have h1 : |η i.castSucc - c i| ≤ r / 2 := mem_hypersurfaceCube_iff.mp hη_cyl i
    have h2 : |z i.castSucc| ≤ r / 2 := (hz_coord i.castSucc).trans (by linarith)
    have hsum : |η i.castSucc + z i.castSucc - c i| ≤ r := by
      calc |η i.castSucc + z i.castSucc - c i|
          = |(η i.castSucc - c i) + z i.castSucc| := by ring_nf
        _ ≤ |η i.castSucc - c i| + |z i.castSucc| := abs_add_le _ _
        _ ≤ r / 2 + r / 2 := add_le_add h1 h2
        _ = r := add_halves r
    have hAr : r ≤ A * r / 2 := by
      have hA2 : (2 : ℝ) ≤ A := by
        dsimp [A]
        linarith [Real.sqrt_nonneg (m : ℝ)]
      have hmul := mul_le_mul_of_nonneg_right hA2 hr_pos.le
      linarith
    exact hsum.trans hAr
  refine ⟨⟨hunit, hcube⟩, ?_⟩
  let η' := hpHorizProj η
  let ξ' := hypersurfaceHorizProj (η + z)
  have hdiff_norm : ‖η' - ξ'‖ ≤ δ / 2 := by
    have hsq : ‖η' - ξ'‖ ^ 2 ≤ (δ / 2) ^ 2 := by
      calc ‖η' - ξ'‖ ^ 2
          = ∑ i : Fin m, ‖z i.castSucc‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp [η', ξ', Real.norm_eq_abs]
        _ ≤ ‖z‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
            exact le_add_of_nonneg_right (sq_nonneg _)
        _ ≤ (δ / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hz_le 2
    exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by simpa [sq] using hsq)
  have hquad_diff : |hpQuadForm v η' - hpQuadForm v ξ'| ≤ Real.sqrt m * δ := by
    calc |hpQuadForm v η' - hpQuadForm v ξ'|
        ≤ ∑ i : Fin m, |η' i - ξ' i| * |η' i + ξ' i| := abs_hpQuadForm_sub_le hv η' ξ'
      _ ≤ ∑ i : Fin m, 2 * |η' i - ξ' i| := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [mul_comm]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          have h1 : |η' i| ≤ 1 / 2 := hη_hor i
          have h2 : |ξ' i| ≤ 1 := mem_unitFreqCube_iff_abs_le.mp hunit i
          exact (abs_add_le _ _).trans (by linarith)
      _ = 2 * ∑ i : Fin m, |η' i - ξ' i| := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * (Real.sqrt m * ‖η' - ξ'‖) := by
          refine mul_le_mul_of_nonneg_left ?_ zero_le_two
          have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin m))
            (fun _ ↦ (1 : ℝ)) (fun i ↦ |η' i - ξ' i|)
          simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_one, one_mul, sq_abs] at hcs
          refine hcs.trans_eq ?_
          rw [EuclideanSpace.norm_eq]
          simp [Real.norm_eq_abs]
      _ ≤ 2 * (Real.sqrt m * (δ / 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hdiff_norm (Real.sqrt_nonneg _)) zero_le_two
      _ = Real.sqrt m * δ := by ring
  have hlast_z : |z (Fin.last m)| ≤ δ := (hz_coord (Fin.last m)).trans (by linarith)
  have hsplit : (η + z) (Fin.last m) - hpQuadForm v ξ' =
      (hpLastCoord η - hpQuadForm v η') + z (Fin.last m) +
        (hpQuadForm v η' - hpQuadForm v ξ') := by
    simp only [WithLp.ofLp_add, Pi.add_apply, hpLastCoord_apply]
    ring
  calc |(η + z) (Fin.last m) - hpQuadForm v ξ'|
      ≤ |hpLastCoord η - hpQuadForm v η'| + |z (Fin.last m)| +
          |hpQuadForm v η' - hpQuadForm v ξ'| := by
        rw [hsplit]
        exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ (1 + 3 * Real.sqrt m) * δ + δ + Real.sqrt m * δ :=
        add_le_add (add_le_add hη_vert hlast_z) hquad_diff
    _ ≤ A * δ := by
        dsimp [A]
        nlinarith [Real.sqrt_nonneg (m : ℝ), hδ0.le]

private theorem tendsto_finset_sum_ennreal {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ≥0∞)
    (g : ι → ℝ≥0∞) (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun k ↦ ∑ i ∈ s, f i k) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem rescaled_lp_decoupling_on_grid {m : ℕ} {v : Fin m → ℝ} (hv : IsSignVec v)
    {p ε C_dim C_dec δ : ℝ} (hp2 : 2 ≤ p)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hBD : ∀ (K δ' : ℝ), 1 ≤ K → 0 < δ' → δ' < 1 →
      ∀ φ, HasBoundedC3NormOnUnitCube m φ (2 * (m : ℝ) + 2) →
        HasNonzeroGaussianCurvatureOnUnitCube m φ K →
        ∀ 𝓣, IsHypersurfaceCubeTiling m (Real.sqrt δ') 𝓣 → ∀ f,
          IsHypersurfaceDecouplingSupported φ δ' (4 + 8 * Real.sqrt m) 𝓣 f →
          HypersurfaceDecouplingBound 𝓣 f p p
            (C_dec * K ^ C_dim * δ' ^ (-ε) * (𝓣.card : ℝ) ^ ((1 : ℝ) / 2 - 1 / p)))
    {G : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin (m + 1))))}
    (hG : HasFourierSupport (hpRescaledSupport v δ) G) :
    let r := Real.sqrt δ
    let 𝓣 := hypersurfaceGridTiling m r
    eLpNorm G (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (C_dec * δ ^ (-ε) * (𝓣.card : ℝ) ^ ((1 : ℝ) / 2 - 1 / p)) *
        (∑ c ∈ 𝓣,
          eLpNorm (freqProj (hpHorizCyl r c) (measurableSet_hpHorizCyl r c) G)
            (ENNReal.ofReal p) volume ^ p) ^ (1 / p) := by
  classical
  intro r 𝓣
  let q : ℝ≥0∞ := ENNReal.ofReal p
  have hp_pos : 0 < p := by linarith
  have hq2 : (2 : ℝ≥0∞) ≤ q := by
    rw [← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal hp2
  have hq1 : 1 ≤ q := (by norm_num : (1 : ℝ≥0∞) ≤ 2).trans hq2
  have hr0 : 0 < r := Real.sqrt_pos.mpr hδ0
  have hr1 : r ≤ 1 := (Real.sqrt_lt_sqrt hδ0.le hδ1).le.trans (by simp)
  have h𝓣 := isHypersurfaceCubeTiling_hypersurfaceGridTiling m hr0 hr1
  let G_c : EuclideanSpace ℝ (Fin m) →
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) :=
    fun c ↦ freqProj (hpHorizCyl r c) (measurableSet_hpHorizCyl r c) G
  let S_c : EuclideanSpace ℝ (Fin m) → Set (EuclideanSpace ℝ (Fin (m + 1))) :=
    fun c ↦ hpHorizCyl r c ∩ hpRescaledSupport v δ
  have hS_closed : ∀ c, IsClosed (S_c c) :=
    fun c ↦ (isClosed_hpHorizCyl r c).inter (isClosed_hpRescaledSupport v δ)
  have hS_bd : ∀ c, Bornology.IsBounded (S_c c) :=
    fun _ ↦ (isBounded_hpRescaledSupport hv δ).subset Set.inter_subset_right
  have hGc_supp : ∀ c, HasFourierSupport (S_c c) (G_c c) := by
    intro c
    have heq : G_c c = freqProj (S_c c) (hS_closed c).measurableSet G := by
      calc G_c c
          = freqProj (hpHorizCyl r c) (measurableSet_hpHorizCyl r c)
              (freqProj (hpRescaledSupport v δ)
                (isClosed_hpRescaledSupport v δ).measurableSet G) := by
            rw [freqProj_eq_self_of_hasFourierSupport
              (isClosed_hpRescaledSupport v δ).measurableSet hG]
        _ = freqProj (S_c c) (hS_closed c).measurableSet G :=
            freqProj_freqProj_eq_inter _ _ _ _ G
    rw [heq]
    exact hasFourierSupport_freqProj _ _ G
  have hGc_memLp : ∀ c, MemLp (G_c c) q volume :=
    fun c ↦ memLp_of_hasFourierSupport_isBounded_aux (hS_closed c).measurableSet (hS_bd c)
      hq2 (hGc_supp c)
  have hex_approx : ∀ c : EuclideanSpace ℝ (Fin m),
      ∃ g_k : ℕ → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ),
        (∀ k, tsupport (𝓕 (g_k k : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) ⊆
          S_c c + Metric.closedBall 0 ((k : ℝ) + 1)⁻¹) ∧
        Tendsto (fun k ↦ eLpNorm ((g_k k : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) - ⇑(G_c c))
          q volume) atTop (𝓝 0) := by
    intro c
    obtain ⟨g_k, hts, hlp, _⟩ := exists_schwartz_approx_of_hasFourierSupport
      ENNReal.ofReal_ne_top (hS_bd c) (hS_closed c).measurableSet (hGc_supp c) (hGc_memLp c)
    rw [(hS_closed c).closure_eq] at hts
    exact ⟨g_k, hts, hlp⟩
  choose g_approx hg_supp hg_lim using hex_approx
  let B_const : ℝ := C_dec * δ ^ (-ε) * (𝓣.card : ℝ) ^ ((1 : ℝ) / 2 - 1 / p)
  let err : ℕ → ℝ≥0∞ := fun k ↦
    ∑ c ∈ 𝓣, eLpNorm ((g_approx c k : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) - ⇑(G_c c)) q volume
  let rhs : ℕ → ℝ≥0∞ := fun k ↦
    ENNReal.ofReal B_const *
      (∑ c ∈ 𝓣, (eLpNorm ⇑(G_c c) q volume +
        eLpNorm ((g_approx c k : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) - ⇑(G_c c)) q volume) ^ p) ^
        (1 / p) + err k
  let k₀ : ℕ := ⌈2 / δ⌉₊
  have hev : ∀ᶠ k in atTop, eLpNorm ⇑G q volume ≤ rhs k := by
    refine Filter.eventually_atTop.mpr ⟨k₀, fun k hk ↦ ?_⟩
    have hk_inv : ((k : ℝ) + 1)⁻¹ ≤ δ / 2 := by
      have h2δ : 2 / δ ≤ (k : ℝ) + 1 := by
        have h1 : 2 / δ ≤ (k₀ : ℝ) := Nat.le_ceil (2 / δ)
        have h2 : (k₀ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
        linarith
      rw [inv_le_comm₀ (by positivity) (by positivity), inv_div]
      exact h2δ
    let f_k : EuclideanSpace ℝ (Fin m) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ) :=
      fun c ↦ if c ∈ 𝓣 then g_approx c k else 0
    have hf_supp : IsHypersurfaceDecouplingSupported (hpQuadForm v) δ
        (4 + 8 * Real.sqrt m) 𝓣 f_k := by
      intro c hc
      simp only [f_k, hc, ↓reduceIte]
      exact (hg_supp c k).trans (thickened_tile_subset_verticalNbhd hv hδ0 hδ1 hk_inv)
    have hdec := hBD 1 δ le_rfl hδ0 hδ1 (hpQuadForm v)
      (hasBoundedC3NormOnUnitCube_hpQuadForm hv)
      (hasNonzeroGaussianCurvatureOnUnitCube_hpQuadForm hv) 𝓣 h𝓣 f_k hf_supp
    rw [hypersurfaceDecouplingBound_iff, Real.one_rpow, mul_one] at hdec
    have hf_sum_eq : (∑ c ∈ 𝓣, (f_k c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) =
        ∑ c ∈ 𝓣, (g_approx c k : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) :=
      Finset.sum_congr rfl fun c hc ↦ by simp [f_k, hc]
    have hG_sum := freqProj_hpHorizCyl_sum_eq_self hδ0 hδ1 hG
    have hG_ae : ⇑G =ᵐ[volume] ∑ c ∈ 𝓣, ⇑(G_c c) := by
      filter_upwards [Lp.coeFn_fun_finsetSum 𝓣 G_c] with x hx
      have hGx : ⇑G x = ⇑(∑ c ∈ 𝓣, G_c c) x := by rw [← hG_sum]
      rw [hGx, hx, Finset.sum_apply]
    have hlhs : eLpNorm ⇑G q volume ≤
        eLpNorm (∑ c ∈ 𝓣, (f_k c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) q volume + err k := by
      rw [eLpNorm_congr_ae hG_ae, hf_sum_eq]
      have hsplit_fn : (∑ c ∈ 𝓣, ⇑(G_c c)) =
          (∑ c ∈ 𝓣, (g_approx c k : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) +
            ∑ c ∈ 𝓣, (⇑(G_c c) - (g_approx c k : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) := by
        ext x
        simp
      rw [hsplit_fn]
      have htri1 : eLpNorm ((∑ c ∈ 𝓣, (g_approx c k : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) +
            ∑ c ∈ 𝓣, (⇑(G_c c) - (g_approx c k : EuclideanSpace ℝ (Fin (m + 1)) → ℂ))) q volume ≤
          eLpNorm (∑ c ∈ 𝓣, (g_approx c k : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) q volume +
            eLpNorm (∑ c ∈ 𝓣,
              (⇑(G_c c) - (g_approx c k : EuclideanSpace ℝ (Fin (m + 1)) → ℂ))) q volume :=
        eLpNorm_add_le hq1
      have htri2 : eLpNorm (∑ c ∈ 𝓣,
            (⇑(G_c c) - (g_approx c k : EuclideanSpace ℝ (Fin (m + 1)) → ℂ))) q volume ≤
          err k :=
        (eLpNorm_sum_le hq1).trans_eq (Finset.sum_congr rfl fun _ _ ↦ eLpNorm_sub_comm _ _ _ _)
      exact htri1.trans (add_le_add le_rfl htri2)
    have hrhs_le : ENNReal.ofReal B_const *
          (∑ c ∈ 𝓣, eLpNorm (f_k c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) q volume ^ p) ^
            (1 / p) ≤
        ENNReal.ofReal B_const *
          (∑ c ∈ 𝓣, (eLpNorm ⇑(G_c c) q volume +
            eLpNorm ((g_approx c k : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) - ⇑(G_c c))
              q volume) ^ p) ^ (1 / p) := by
      refine mul_le_mul_right (ENNReal.rpow_le_rpow (Finset.sum_le_sum fun c hc ↦ ?_)
        (by positivity)) _
      simp only [f_k, hc, ↓reduceIte]
      refine ENNReal.rpow_le_rpow ?_ hp_pos.le
      have hdecomp : (g_approx c k : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) =
          ⇑(G_c c) + ((g_approx c k : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) - ⇑(G_c c)) := by
        ext x
        simp
      conv_lhs => rw [hdecomp]
      exact eLpNorm_add_le hq1
    exact hlhs.trans (add_le_add_left (hdec.trans hrhs_le) (err k))
  have herr_lim : Tendsto err atTop (𝓝 0) := by
    simpa using tendsto_finset_sum_ennreal 𝓣
      (fun c k ↦ eLpNorm ((g_approx c k : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) - ⇑(G_c c)) q volume)
      (fun _ ↦ 0) (fun c _ ↦ hg_lim c)
  have hsum_lim : Tendsto (fun k ↦ ∑ c ∈ 𝓣, (eLpNorm ⇑(G_c c) q volume +
        eLpNorm ((g_approx c k : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) - ⇑(G_c c)) q volume) ^ p)
      atTop (𝓝 (∑ c ∈ 𝓣, eLpNorm ⇑(G_c c) q volume ^ p)) := by
    refine tendsto_finset_sum_ennreal 𝓣 _ _ fun c _ ↦ ?_
    have hadd : Tendsto (fun k ↦ eLpNorm ⇑(G_c c) q volume +
          eLpNorm ((g_approx c k : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) - ⇑(G_c c)) q volume)
        atTop (𝓝 (eLpNorm ⇑(G_c c) q volume)) := by
      simpa using tendsto_const_nhds.add (hg_lim c)
    exact ((ENNReal.continuous_rpow_const).tendsto _).comp hadd
  have hrpow_lim : Tendsto (fun k ↦ (∑ c ∈ 𝓣, (eLpNorm ⇑(G_c c) q volume +
        eLpNorm ((g_approx c k : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) - ⇑(G_c c))
          q volume) ^ p) ^ (1 / p))
      atTop (𝓝 ((∑ c ∈ 𝓣, eLpNorm ⇑(G_c c) q volume ^ p) ^ (1 / p))) :=
    ((ENNReal.continuous_rpow_const).tendsto _).comp hsum_lim
  have hrhs_lim : Tendsto rhs atTop
      (𝓝 (ENNReal.ofReal B_const *
        (∑ c ∈ 𝓣, eLpNorm ⇑(G_c c) q volume ^ p) ^ (1 / p))) := by
    have hmul := ENNReal.Tendsto.const_mul hrpow_lim (Or.inr (@ENNReal.ofReal_ne_top B_const))
    simpa [rhs, add_zero] using hmul.add herr_lim
  exact ge_of_tendsto hrhs_lim hev

private def hpCoarseStripLo {m : ℕ} (r : ℝ) (c : EuclideanSpace ℝ (Fin m)) :
    Fin (m + 1) → ℝ :=
  Fin.snoc (fun i : Fin m ↦ 4 * c i - 2 * r) 0

private def hpCoarseStripHi {m : ℕ} (r : ℝ) (c : EuclideanSpace ℝ (Fin m)) :
    Fin (m + 1) → ℝ :=
  Fin.snoc (fun i : Fin m ↦ 4 * c i + 2 * r) 0

private theorem preimage_hpParabolicRescale_hpCoordStrip {m : ℕ} (r : ℝ)
    (c : EuclideanSpace ℝ (Fin m)) :
    (fun ξ ↦ hpParabolicRescale m ξ + 0) ⁻¹'
        hpCoordStrip (Finset.univ.map Fin.castSuccEmb)
          (hpCoarseStripLo r c) (hpCoarseStripHi r c) =
      hpHorizCyl r c := by
  ext ξ
  simp only [Set.mem_preimage, add_zero, mem_hpCoordStrip_iff, Finset.mem_map,
    Finset.mem_univ, true_and, forall_exists_index, Fin.castSuccEmb_apply, forall_apply_eq_imp_iff,
    hpParabolicRescale_castSucc, hpCoarseStripLo, hpCoarseStripHi, Fin.snoc_castSucc,
    Set.mem_Icc, hpHorizCyl, Set.mem_ofPred_eq, mem_hypersurfaceCube_iff, hpHorizProj_apply,
    abs_le]
  exact forall_congr' fun i ↦
    ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

private theorem card_Icc_ceil_sub_three_floor_add_two_le (s : ℝ) :
    (Finset.Icc ⌈s - 3⌉ ⌊s + 2⌋).card ≤ 6 := by
  rw [Int.card_Icc]
  have hup : (⌊s + 2⌋ : ℝ) ≤ s + 2 := Int.floor_le (s + 2)
  have hlow : s - 3 ≤ (⌈s - 3⌉ : ℝ) := Int.le_ceil (s - 3)
  have hcast : ((⌊s + 2⌋ - ⌈s - 3⌉ : ℤ) : ℝ) < ((6 : ℤ) : ℝ) := by
    push_cast
    linarith
  have hilt : ⌊s + 2⌋ - ⌈s - 3⌉ < 6 := Int.cast_lt.mp hcast
  exact Int.toNat_le.mpr (by omega)

private theorem card_Icc_ceil_sub_one_floor_add_one_le (s : ℝ) :
    (Finset.Icc ⌈s - 1⌉ ⌊s + 1⌋).card ≤ 3 := by
  rw [Int.card_Icc]
  have hup : (⌊s + 1⌋ : ℝ) ≤ s + 1 := Int.floor_le (s + 1)
  have hlow : s - 1 ≤ (⌈s - 1⌉ : ℝ) := Int.le_ceil (s - 1)
  have hcast : ((⌊s + 1⌋ - ⌈s - 1⌉ : ℤ) : ℝ) < ((3 : ℤ) : ℝ) := by
    push_cast
    linarith
  have hilt : ⌊s + 1⌋ - ⌈s - 1⌉ < 3 := Int.cast_lt.mp hcast
  exact Int.toNat_le.mpr (by omega)

private def hpGridCenterZ {m : ℕ} (r : ℝ) (z : Fin m → ℤ) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i : Fin m ↦ -1 + ((z i : ℝ) + 1 / 2) * r

private theorem retile_hpCoarseStrip_le {m : ℕ} (v : Fin m → ℝ) {p : ℝ} (hp : 1 < p)
    {C_strip : ℝ≥0}
    (hC_strip : ∀ (I₀ : Finset (Fin (m + 1))) (a₀ b₀ : Fin (m + 1) → ℝ)
      (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin (m + 1))))),
      eLpNorm (freqProj (hpCoordStrip I₀ a₀ b₀) (measurableSet_hpCoordStrip I₀ a₀ b₀) g)
          (ENNReal.ofReal p) volume ≤
        (C_strip : ℝ≥0∞) * eLpNorm g (ENNReal.ofReal p) volume)
    {R : ℝ} (hR : 1 ≤ R)
    {F : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin (m + 1))))}
    (hF : HasFourierSupport (hpNbhd v R⁻¹) F) :
    let r := Real.sqrt R⁻¹
    let 𝓣 := hypersurfaceGridTiling m r
    let I₀ : Finset (Fin (m + 1)) := Finset.univ.map Fin.castSuccEmb
    (∑ c ∈ 𝓣,
        eLpNorm (freqProj (hpCoordStrip I₀ (hpCoarseStripLo r c) (hpCoarseStripHi r c))
          (measurableSet_hpCoordStrip I₀ (hpCoarseStripLo r c) (hpCoarseStripHi r c)) F)
          (ENNReal.ofReal p) volume ^ p) ^ (1 / p) ≤
      ENNReal.ofReal ((C_strip : ℝ) * ((6 ^ m : ℕ) : ℝ) ^ (1 - 1 / p) *
        ((3 ^ m : ℕ) : ℝ) ^ (1 / p)) *
        (∑ θ ∈ (hpGridCollection v (hpHalfScaleExp m) R).attach,
          eLpNorm (freqProj θ.val (measurableSet_of_mem_hpGridCollection θ.property) F)
            (ENNReal.ofReal p) volume ^ p) ^ (1 / p) := by
  classical
  intro r 𝓣 I₀
  have hR_pos : 0 < R := zero_lt_one.trans_le hR
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (inv_pos.mpr hR_pos)
  have hr_eq : ∀ i : Fin m, R ^ (-hpHalfScaleExp m i) = r := fun i ↦ by
    rw [hpHalfScaleExp_apply, Real.rpow_neg hR_pos.le, ← Real.inv_rpow hR_pos.le,
      ← Real.sqrt_eq_rpow]
  let 𝓥₀ := hpGridCollection v (hpHalfScaleExp m) R
  let S_fn : EuclideanSpace ℝ (Fin m) → Set (EuclideanSpace ℝ (Fin (m + 1))) :=
    fun c ↦ hpCoordStrip I₀ (hpCoarseStripLo r c) (hpCoarseStripHi r c)
  let sub : EuclideanSpace ℝ (Fin m) → Finset {θ // θ ∈ 𝓥₀} :=
    fun u ↦ 𝓥₀.attach.filter fun θ ↦ (S_fn u ∩ θ.val).Nonempty
  have hM_bound : ∀ u ∈ 𝓣, (sub u).card ≤ 6 ^ m := by
    intro u _
    let J_M : Finset (Fin m → ℤ) := Fintype.piFinset fun i : Fin m ↦
      Finset.Icc ⌈4 * u i * r⁻¹ - 3⌉ ⌊4 * u i * r⁻¹ + 2⌋
    have hinj : ∀ x ∈ sub u, ∀ y ∈ sub u, x.val = y.val → x = y :=
      fun _ _ _ _ h ↦ Subtype.ext h
    have himg : (sub u).image Subtype.val ⊆
        J_M.image (hpGridPiece v (hpHalfScaleExp m) R) := by
      intro θ hθ
      rcases Finset.mem_image.mp hθ with ⟨θ', hθ', rfl⟩
      obtain ⟨_, ξ, hξS, hξθ⟩ := Finset.mem_filter.mp hθ'
      obtain ⟨c₂, _, hθ_eq⟩ := (mem_hpGridCollection_iff hR_pos).mp θ'.property
      rw [hθ_eq] at hξθ ⊢
      refine Finset.mem_image.mpr ⟨c₂, Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr ?_, rfl⟩
      have hb₁ := mem_hpCoordStrip_iff.mp hξS i.castSucc
        (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩)
      simp only [hpCoarseStripLo, hpCoarseStripHi, Fin.snoc_castSucc, Set.mem_Icc] at hb₁
      have hb₂ := (mem_hpGridPiece_iff.mp hξθ).1 i
      rw [hr_eq i, hpHorizProj_apply] at hb₂
      constructor
      · refine Int.ceil_le.mpr ?_
        have h1 : (4 * u i - 2 * r) * r⁻¹ ≤ (((c₂ i : ℝ) + 1) * r) * r⁻¹ :=
          mul_le_mul_of_nonneg_right (hb₁.1.trans hb₂.2) (inv_nonneg.mpr hr_pos.le)
        have h1l : (4 * u i - 2 * r) * r⁻¹ = 4 * u i * r⁻¹ - 2 * (r * r⁻¹) := by ring
        have h1r : (((c₂ i : ℝ) + 1) * r) * r⁻¹ = ((c₂ i : ℝ) + 1) * (r * r⁻¹) := by ring
        rw [h1l, h1r, mul_inv_cancel₀ hr_pos.ne', mul_one, mul_one] at h1
        linarith
      · refine Int.le_floor.mpr ?_
        have h2 : ((c₂ i : ℝ) * r) * r⁻¹ ≤ (4 * u i + 2 * r) * r⁻¹ :=
          mul_le_mul_of_nonneg_right (hb₂.1.trans hb₁.2) (inv_nonneg.mpr hr_pos.le)
        have h2l : ((c₂ i : ℝ) * r) * r⁻¹ = (c₂ i : ℝ) * (r * r⁻¹) := by ring
        have h2r : (4 * u i + 2 * r) * r⁻¹ = 4 * u i * r⁻¹ + 2 * (r * r⁻¹) := by ring
        rw [h2l, h2r, mul_inv_cancel₀ hr_pos.ne', mul_one, mul_one] at h2
        linarith
    calc (sub u).card
        = ((sub u).image Subtype.val).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (J_M.image (hpGridPiece v (hpHalfScaleExp m) R)).card := Finset.card_le_card himg
      _ ≤ J_M.card := Finset.card_image_le
      _ = ∏ i : Fin m, (Finset.Icc ⌈4 * u i * r⁻¹ - 3⌉ ⌊4 * u i * r⁻¹ + 2⌋).card :=
          Fintype.card_piFinset _
      _ ≤ ∏ _i : Fin m, 6 :=
          Finset.prod_le_prod fun i _ ↦ card_Icc_ceil_sub_three_floor_add_two_le _
      _ = 6 ^ m := by simp
  have hK_bound : ∀ θ ∈ 𝓥₀.attach, (𝓣.filter fun u ↦ θ ∈ sub u).card ≤ 3 ^ m := by
    intro θ _
    obtain ⟨c₂, _, hθ_eq⟩ := (mem_hpGridCollection_iff hR_pos).mp θ.property
    let t_fn : Fin m → ℝ := fun i ↦ ((c₂ i : ℝ) + 4 * r⁻¹) / 4
    let J_K : Finset (Fin m → ℤ) := Fintype.piFinset fun i : Fin m ↦
      Finset.Icc ⌈t_fn i - 1⌉ ⌊t_fn i + 1⌋
    have himg : (𝓣.filter fun u ↦ θ ∈ sub u) ⊆ J_K.image (hpGridCenterZ r) := by
      intro u hu
      obtain ⟨hu𝓣, hu_sub⟩ := Finset.mem_filter.mp hu
      obtain ⟨_, ξ, hξS, hξθ⟩ := Finset.mem_filter.mp hu_sub
      rw [hθ_eq] at hξθ
      rcases mem_hypersurfaceGridTiling_iff.mp hu𝓣 with ⟨k, rfl⟩
      let z : Fin m → ℤ := fun i ↦ ((k i : ℕ) : ℤ)
      have hz_eq : hpGridCenterZ r z = hypersurfaceGridCenter r k := by
        ext i
        simp [hpGridCenterZ, z]
      refine Finset.mem_image.mpr ⟨z, Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr ?_,
        hz_eq⟩
      have hb₁ := mem_hpCoordStrip_iff.mp hξS i.castSucc
        (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩)
      simp only [hpCoarseStripLo, hpCoarseStripHi, Fin.snoc_castSucc,
        hypersurfaceGridCenter_apply, Set.mem_Icc] at hb₁
      have hb₂ := (mem_hpGridPiece_iff.mp hξθ).1 i
      rw [hr_eq i, hpHorizProj_apply] at hb₂
      have hzi : (z i : ℝ) = ((k i : ℕ) : ℝ) := by simp [z]
      constructor
      · refine Int.ceil_le.mpr ?_
        have h1 : ((c₂ i : ℝ) * r) * r⁻¹ ≤
            (4 * (-1 + (((k i : ℕ) : ℝ) + 1 / 2) * r) + 2 * r) * r⁻¹ :=
          mul_le_mul_of_nonneg_right (hb₂.1.trans hb₁.2) (inv_nonneg.mpr hr_pos.le)
        have hsimp1 : (4 * (-1 + (((k i : ℕ) : ℝ) + 1 / 2) * r) + 2 * r) * r⁻¹ =
            -4 * r⁻¹ + (4 * ((k i : ℕ) : ℝ) + 4) * (r * r⁻¹) := by ring
        rw [mul_assoc, mul_inv_cancel₀ hr_pos.ne', mul_one, hsimp1,
          mul_inv_cancel₀ hr_pos.ne', mul_one, ← hzi] at h1
        dsimp [t_fn]
        linarith
      · refine Int.le_floor.mpr ?_
        have h2 : (4 * (-1 + (((k i : ℕ) : ℝ) + 1 / 2) * r) - 2 * r) * r⁻¹ ≤
            (((c₂ i : ℝ) + 1) * r) * r⁻¹ :=
          mul_le_mul_of_nonneg_right (hb₁.1.trans hb₂.2) (inv_nonneg.mpr hr_pos.le)
        have hsimp2 : (4 * (-1 + (((k i : ℕ) : ℝ) + 1 / 2) * r) - 2 * r) * r⁻¹ =
            -4 * r⁻¹ + 4 * ((k i : ℕ) : ℝ) * (r * r⁻¹) := by ring
        rw [hsimp2, mul_inv_cancel₀ hr_pos.ne', mul_one,
          mul_assoc, mul_inv_cancel₀ hr_pos.ne', mul_one, ← hzi] at h2
        dsimp [t_fn]
        linarith
    calc (𝓣.filter fun u ↦ θ ∈ sub u).card
        ≤ (J_K.image (hpGridCenterZ r)).card := Finset.card_le_card himg
      _ ≤ J_K.card := Finset.card_image_le
      _ = ∏ i : Fin m, (Finset.Icc ⌈t_fn i - 1⌉ ⌊t_fn i + 1⌋).card := Fintype.card_piFinset _
      _ ≤ ∏ _i : Fin m, 3 :=
          Finset.prod_le_prod fun i _ ↦ card_Icc_ceil_sub_one_floor_add_one_le _
      _ = 3 ^ m := by simp
  have hcov : ∀ u ∈ 𝓣, volume ((S_fn u ∩ hpNbhd v R⁻¹) \ ⋃ θ ∈ sub u, θ.val) = 0 := by
    intro u _
    have hemp : (S_fn u ∩ hpNbhd v R⁻¹) \ (⋃ θ ∈ sub u, θ.val) = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun ξ ⟨⟨hξS, hξE⟩, hnot⟩ ↦ hnot ?_
      rw [← hpGridCollection_biUnion_eq v (hpHalfScaleExp m) hR_pos] at hξE
      obtain ⟨θ₀, hθ₀, hξθ₀⟩ := Set.mem_iUnion₂.mp hξE
      exact Set.mem_biUnion
        (Finset.mem_filter.mpr ⟨Finset.mem_attach 𝓥₀ ⟨θ₀, hθ₀⟩, ⟨ξ, hξS, hξθ₀⟩⟩) hξθ₀
    rw [hemp, measure_empty]
  exact eLpNorm_sum_hpCoordStrip_retile_le hp hC_strip 𝓣 (fun _ ↦ I₀)
    (hpCoarseStripLo r) (hpCoarseStripHi r) S_fn
    (fun c ↦ measurableSet_hpCoordStrip I₀ (hpCoarseStripLo r c) (hpCoarseStripHi r c))
    (fun _ _ ↦ by simp [S_fn]) 𝓥₀.attach Subtype.val
    (fun θ ↦ measurableSet_of_mem_hpGridCollection θ.property) sub
    (fun _ _ ↦ Finset.filter_subset _ _) hM_bound hK_bound
    (fun _ _ θ₁ _ θ₂ _ hne ↦ volume_inter_eq_zero_of_ne_mem_hpGrid θ₁.property θ₂.property
      (fun heq ↦ hne (Subtype.ext heq))) hcov hF

/-- **Unconditional Bourgain–Demeter $\ell^p(L^p)$ decoupling for the truncated hyperbolic
paraboloid** `hpParaboloid v` in `ℝ^{m + 1}` (`1 ≤ m`, arbitrary sign signature `IsSignVec v`):
for every `2 ≤ p ≤ 2 + 4 / m` and `0 < ε`, there exists `C > 0` such that for every `R ≥ 1` and
every `F ∈ L²(ℝ^{m + 1})` with Fourier support in `hpNbhd v R⁻¹`, decomposing along the canonical
parabolic partition `hpGridCollection v (hpHalfScaleExp m) R` satisfies
`‖F‖_{L^p} ≤ C R^{(m / 2)(1 / 2 - 1 / p) + ε} (∑ θ, ‖P_θ F‖_{L^p}^p)^{1 / p}`. -/
theorem hp_lp_decoupling {m : ℕ} (hm : 1 ≤ m) {v : Fin m → ℝ} (hv : IsSignVec v)
    {p ε : ℝ} (hp2 : 2 ≤ p) (hp_hi : p ≤ 2 + 4 / (m : ℝ)) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {R : ℝ}, 1 ≤ R →
        ∀ (F : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin (m + 1))))),
        HasFourierSupport (hpNbhd v R⁻¹) F →
        eLpNorm F (ENNReal.ofReal p) volume ≤
          ENNReal.ofReal (C * R ^ ((1 / 2 : ℝ) * (m : ℝ) * (1 / 2 - 1 / p) + ε)) *
            (∑ θ ∈ (hpGridCollection v (hpHalfScaleExp m) R).attach,
              eLpNorm (freqProj θ.val (measurableSet_of_mem_hpGridCollection θ.property) F)
                (ENNReal.ofReal p) volume ^ p) ^ (1 / p) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp_pos : 0 < p := by linarith
  have hp1 : 1 < p := by linarith
  have hp_hi' : p ≤ 2 * ((m : ℝ) + 2) / (m : ℝ) := by
    refine hp_hi.trans_eq ?_
    field_simp [hm_pos.ne']
    ring
  have h12_nn : 0 ≤ (1 : ℝ) / 2 - 1 / p := by
    have hinv : 1 / p ≤ (1 : ℝ) / 2 := one_div_le_one_div_of_le zero_lt_two hp2
    linarith
  have hexp_nn : 0 ≤ (1 / 2 : ℝ) * (m : ℝ) * (1 / 2 - 1 / p) + ε :=
    add_nonneg (mul_nonneg (by positivity) h12_nn) hε.le
  obtain ⟨C_dim, _, hBD1⟩ := bourgainDemeter_nondegenerate_hypersurface_lp hm
  obtain ⟨C_dec, hC_dec_pos, hBD⟩ := hBD1 ε p (2 * (m : ℝ) + 2) (4 + 8 * Real.sqrt m)
    hε hp2 hp_hi' (by positivity) (by linarith [Real.sqrt_nonneg (m : ℝ)])
  obtain ⟨C_strip, hC_strip_pos, hC_strip⟩ := exists_eLpNorm_freqProj_hpCoordStrip_le (d := m + 1)
    (p := ENNReal.ofReal p) (ENNReal.one_lt_ofReal.mpr hp1) ENNReal.ofReal_ne_top
  let C_ret : ℝ :=
    (C_strip : ℝ) * ((6 ^ m : ℕ) : ℝ) ^ (1 - 1 / p) * ((3 ^ m : ℕ) : ℝ) ^ (1 / p)
  have hC_ret_pos : 0 < C_ret := by
    dsimp [C_ret]
    positivity
  let C_small : ℝ := (40 : ℝ) ^ m
  let C_large : ℝ := C_dec * ((4 : ℝ) ^ m) ^ ((1 : ℝ) / 2 - 1 / p) * C_ret
  let C : ℝ := max C_small C_large
  refine ⟨C, lt_of_lt_of_le (by positivity : 0 < C_small) (le_max_left _ _),
    fun {R} hR F hF ↦ ?_⟩
  have hR_pos : 0 < R := zero_lt_one.trans_le hR
  rcases le_or_gt R 64 with hR64 | hR64
  · let 𝓤 := hpGridCollection v (hpHalfScaleExp m) R
    have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := (ENNReal.one_lt_ofReal.mpr hp1).le
    have hceil := eLpNorm_le_card_rpow_sum_freqProj hq1 ENNReal.ofReal_ne_top 𝓤
      (fun _ hθ ↦ measurableSet_of_mem_hpGridCollection hθ)
      (fun _ h1 _ h2 hne ↦ volume_inter_eq_zero_of_ne_mem_hpGrid h1 h2 hne)
      (by rw [hpGridCollection_biUnion_eq v (hpHalfScaleExp m) hR_pos, Set.sdiff_self,
        measure_empty]) hF
    rw [ENNReal.toReal_ofReal hp_pos.le] at hceil
    refine hceil.trans (mul_le_mul_left ?_ _)
    have hcard_le : (𝓤.card : ℝ) ≤ (40 : ℝ) ^ m := by
      have h1 := card_hpGridCollection_le v (hpHalfScaleExp_mem_Icc m) hR
      have hR12 : ∀ i : Fin m, R ^ hpHalfScaleExp m i ≤ 8 := fun i ↦ by
        rw [hpHalfScaleExp_apply,
          show (8 : ℝ) = (64 : ℝ) ^ (1 / 2 : ℝ) by
            rw [show (64 : ℝ) = 8 ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast 8 2,
              ← Real.rpow_mul (by positivity)]
            norm_num]
        exact Real.rpow_le_rpow hR_pos.le hR64 (by positivity)
      calc (𝓤.card : ℝ)
          ≤ 5 ^ m * ∏ i : Fin m, R ^ hpHalfScaleExp m i := h1
        _ ≤ 5 ^ m * ∏ _i : Fin m, (8 : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ hR12 i) (by positivity)
        _ = (40 : ℝ) ^ m := by
            rw [Finset.prod_const, Finset.card_fin, ← mul_pow]
            norm_num
    have h1p_nn : 0 ≤ 1 - 1 / p := sub_nonneg.mpr (div_le_one_of_le₀ hp1.le hp_pos.le)
    have h1p_le : 1 - 1 / p ≤ 1 := sub_le_self 1 (by positivity)
    have hpow_le : (𝓤.card : ℝ) ^ (1 - 1 / p) ≤ C * R ^ ((1 / 2 : ℝ) * (m : ℝ) *
        (1 / 2 - 1 / p) + ε) := by
      calc (𝓤.card : ℝ) ^ (1 - 1 / p)
          ≤ ((40 : ℝ) ^ m) ^ (1 - 1 / p) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hcard_le h1p_nn
        _ ≤ ((40 : ℝ) ^ m) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 40)) h1p_le
        _ = C_small := Real.rpow_one _
        _ ≤ C * 1 := by
            rw [mul_one]
            exact le_max_left _ _
        _ ≤ C * R ^ ((1 / 2 : ℝ) * (m : ℝ) * (1 / 2 - 1 / p) + ε) :=
            mul_le_mul_of_nonneg_left (Real.one_le_rpow hR hexp_nn)
              (le_trans (by positivity : 0 ≤ C_small) (le_max_left _ _))
    rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) h1p_nn]
    exact ENNReal.ofReal_le_ofReal hpow_le
  · let δ : ℝ := R⁻¹
    have hδ0 : 0 < δ := inv_pos.mpr hR_pos
    have hδ64 : δ < 1 / 64 := by
      rw [one_div]
      exact inv_strictAnti₀ (by norm_num : (0 : ℝ) < 64) hR64
    have hδ1 : δ < 1 := hδ64.trans (by norm_num)
    let D := hpParabolicRescale m
    let G := freqAffinePullback D 0 F
    have hG_supp : HasFourierSupport (hpRescaledSupport v δ) G :=
      (hasFourierSupport_freqAffinePullback D 0 hF).mono
        (preimage_hpParabolicRescale_subset_hpRescaledSupport hv hδ0.le hδ64)
    let r : ℝ := Real.sqrt δ
    let 𝓣 := hypersurfaceGridTiling m r
    let q : ℝ≥0∞ := ENNReal.ofReal p
    have hgrid : eLpNorm ⇑G q volume ≤
        ENNReal.ofReal (C_dec * δ ^ (-ε) * (𝓣.card : ℝ) ^ ((1 : ℝ) / 2 - 1 / p)) *
          (∑ c ∈ 𝓣,
            eLpNorm ⇑(freqProj (hpHorizCyl r c) (measurableSet_hpHorizCyl r c) G) q volume ^ p) ^
            (1 / p) :=
      rescaled_lp_decoupling_on_grid hv hp2 hδ0 hδ1 hBD hG_supp
    have hq_toR : q.toReal = p := ENNReal.toReal_ofReal hp_pos.le
    have hdet_pos : 0 < |D.toLinearEquiv.toLinearMap.det| :=
      abs_pos.mpr D.toLinearEquiv.isUnit_det'.ne_zero
    let J : ℝ := |D.toLinearEquiv.toLinearMap.det| ^ (-1 + 1 / p)
    have hJ_pos : 0 < J := Real.rpow_pos_of_pos hdet_pos _
    have hJ0 : ENNReal.ofReal J ≠ 0 := (ENNReal.ofReal_pos.mpr hJ_pos).ne'
    have hJtop : ENNReal.ofReal J ≠ ∞ := ENNReal.ofReal_ne_top
    have hG_norm : eLpNorm ⇑G q volume = ENNReal.ofReal J * eLpNorm ⇑F q volume := by
      simpa [G, J, hq_toR] using eLpNorm_freqAffinePullback D 0 (p := q) F
    let I₀ : Finset (Fin (m + 1)) := Finset.univ.map Fin.castSuccEmb
    have hGc_norm : ∀ c : EuclideanSpace ℝ (Fin m),
        eLpNorm ⇑(freqProj (hpHorizCyl r c) (measurableSet_hpHorizCyl r c) G) q volume =
          ENNReal.ofReal J *
            eLpNorm ⇑(freqProj (hpCoordStrip I₀ (hpCoarseStripLo r c) (hpCoarseStripHi r c))
              (measurableSet_hpCoordStrip I₀ (hpCoarseStripLo r c) (hpCoarseStripHi r c)) F)
              q volume := by
      intro c
      let S_c := hpCoordStrip I₀ (hpCoarseStripLo r c) (hpCoarseStripHi r c)
      let hSc := measurableSet_hpCoordStrip I₀ (hpCoarseStripLo r c) (hpCoarseStripHi r c)
      have hpre := preimage_hpParabolicRescale_hpCoordStrip r c
      have hcongr : freqProj (hpHorizCyl r c) (measurableSet_hpHorizCyl r c) G =
          freqAffinePullback D 0 (freqProj S_c hSc F) := by
        calc freqProj (hpHorizCyl r c) (measurableSet_hpHorizCyl r c) G
            = freqProj ((fun ξ ↦ D ξ + 0) ⁻¹' S_c)
                (hSc.preimage (D.continuous.add continuous_const).measurable)
                (freqAffinePullback D 0 F) :=
              congrFun (congrArg DFunLike.coe
                (freqProj_congr_ae _ _ (by rw [hpre]; simp))) G
          _ = freqAffinePullback D 0 (freqProj S_c hSc F) :=
              freqProj_freqAffinePullback D 0 hSc F
      rw [hcongr]
      simpa [J, hq_toR] using eLpNorm_freqAffinePullback D 0 (p := q) (freqProj S_c hSc F)
    have hsum_J : (∑ c ∈ 𝓣,
          eLpNorm ⇑(freqProj (hpHorizCyl r c) (measurableSet_hpHorizCyl r c) G) q volume ^ p) ^
          (1 / p) =
        ENNReal.ofReal J *
          (∑ c ∈ 𝓣,
            eLpNorm ⇑(freqProj (hpCoordStrip I₀ (hpCoarseStripLo r c) (hpCoarseStripHi r c))
              (measurableSet_hpCoordStrip I₀ (hpCoarseStripLo r c) (hpCoarseStripHi r c)) F)
              q volume ^ p) ^ (1 / p) := by
      have hterm : ∀ c ∈ 𝓣,
          eLpNorm ⇑(freqProj (hpHorizCyl r c) (measurableSet_hpHorizCyl r c) G) q volume ^ p =
            ENNReal.ofReal J ^ p *
              eLpNorm ⇑(freqProj (hpCoordStrip I₀ (hpCoarseStripLo r c) (hpCoarseStripHi r c))
                (measurableSet_hpCoordStrip I₀ (hpCoarseStripLo r c) (hpCoarseStripHi r c)) F)
                q volume ^ p := fun c _ ↦ by
        rw [hGc_norm c, ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
        mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]
    rw [hG_norm, hsum_J, ← mul_assoc, mul_comm _ (ENNReal.ofReal J), mul_assoc] at hgrid
    have hF_coarse : eLpNorm ⇑F q volume ≤
        ENNReal.ofReal (C_dec * δ ^ (-ε) * (𝓣.card : ℝ) ^ ((1 : ℝ) / 2 - 1 / p)) *
          (∑ c ∈ 𝓣,
            eLpNorm ⇑(freqProj (hpCoordStrip I₀ (hpCoarseStripLo r c) (hpCoarseStripHi r c))
              (measurableSet_hpCoordStrip I₀ (hpCoarseStripLo r c) (hpCoarseStripHi r c)) F)
              q volume ^ p) ^ (1 / p) :=
      (ENNReal.mul_le_mul_iff_right hJ0 hJtop).mp hgrid
    have hret := retile_hpCoarseStrip_le v hp1 hC_strip hR hF
    have hcomb : eLpNorm ⇑F q volume ≤
        ENNReal.ofReal (C_dec * δ ^ (-ε) * (𝓣.card : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) * C_ret) *
          (∑ θ ∈ (hpGridCollection v (hpHalfScaleExp m) R).attach,
            eLpNorm (freqProj θ.val
                (measurableSet_of_mem_hpGridCollection θ.property) F) q volume ^ p) ^
            (1 / p) := by
      calc eLpNorm ⇑F q volume
          ≤ ENNReal.ofReal (C_dec * δ ^ (-ε) * (𝓣.card : ℝ) ^ ((1 : ℝ) / 2 - 1 / p)) *
              (ENNReal.ofReal C_ret *
                (∑ θ ∈ (hpGridCollection v (hpHalfScaleExp m) R).attach,
                  eLpNorm (freqProj θ.val (measurableSet_of_mem_hpGridCollection θ.property) F)
                    q volume ^ p) ^ (1 / p)) :=
            hF_coarse.trans (mul_le_mul_right hret _)
        _ = ENNReal.ofReal (C_dec * δ ^ (-ε) * (𝓣.card : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) * C_ret) *
              (∑ θ ∈ (hpGridCollection v (hpHalfScaleExp m) R).attach,
                eLpNorm (freqProj θ.val (measurableSet_of_mem_hpGridCollection θ.property) F)
                  q volume ^ p) ^ (1 / p) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    refine hcomb.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    have hr0 : 0 < r := Real.sqrt_pos.mpr hδ0
    have hr1 : r ≤ 1 := (Real.sqrt_lt_sqrt hδ0.le hδ1).le.trans (by simp)
    have h𝓣_tiling := isHypersurfaceCubeTiling_hypersurfaceGridTiling m hr0 hr1
    have hcard_r : (𝓣.card : ℝ) ≤ (4 : ℝ) ^ m * R ^ ((1 / 2 : ℝ) * (m : ℝ)) := by
      have hc := h𝓣_tiling.card_le_four_div_pow
      have hdiv : (4 / r) ^ m = (4 : ℝ) ^ m * R ^ ((1 / 2 : ℝ) * (m : ℝ)) := by
        have hrinv : r⁻¹ = R ^ (1 / 2 : ℝ) := by
          dsimp [r, δ]
          rw [Real.sqrt_eq_rpow, Real.inv_rpow hR_pos.le, inv_inv]
        rw [div_eq_mul_inv, mul_pow, hrinv, ← Real.rpow_natCast (R ^ (1 / 2 : ℝ)) m,
          ← Real.rpow_mul hR_pos.le]
      exact hc.trans_eq hdiv
    have hcard_pow : (𝓣.card : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) ≤
        ((4 : ℝ) ^ m) ^ ((1 : ℝ) / 2 - 1 / p) *
          R ^ ((1 / 2 : ℝ) * (m : ℝ) * (1 / 2 - 1 / p)) := by
      calc (𝓣.card : ℝ) ^ ((1 : ℝ) / 2 - 1 / p)
          ≤ ((4 : ℝ) ^ m * R ^ ((1 / 2 : ℝ) * (m : ℝ))) ^ ((1 : ℝ) / 2 - 1 / p) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hcard_r h12_nn
        _ = ((4 : ℝ) ^ m) ^ ((1 : ℝ) / 2 - 1 / p) *
              R ^ ((1 / 2 : ℝ) * (m : ℝ) * (1 / 2 - 1 / p)) := by
            rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hR_pos.le]
    have hδ_eps : δ ^ (-ε) = R ^ ε := by
      dsimp [δ]
      rw [← Real.rpow_neg_one R, ← Real.rpow_mul hR_pos.le, neg_one_mul, neg_neg]
    calc C_dec * δ ^ (-ε) * (𝓣.card : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) * C_ret
        ≤ C_dec * R ^ ε *
            (((4 : ℝ) ^ m) ^ ((1 : ℝ) / 2 - 1 / p) *
              R ^ ((1 / 2 : ℝ) * (m : ℝ) * (1 / 2 - 1 / p))) * C_ret := by
          rw [hδ_eps]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hcard_pow (by positivity)) hC_ret_pos.le
      _ = C_large * R ^ ((1 / 2 : ℝ) * (m : ℝ) * (1 / 2 - 1 / p) + ε) := by
          have hR_add : R ^ ((1 / 2 : ℝ) * (m : ℝ) * (1 / 2 - 1 / p) + ε) =
              R ^ ((1 / 2 : ℝ) * (m : ℝ) * (1 / 2 - 1 / p)) * R ^ ε :=
            Real.rpow_add hR_pos _ _
          rw [hR_add]
          dsimp [C_large]
          ring
      _ ≤ C * R ^ ((1 / 2 : ℝ) * (m : ℝ) * (1 / 2 - 1 / p) + ε) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- Real-valued `L^p` norm formulation of unconditional Bourgain–Demeter `ℓ^p(L^p)` decoupling for
the truncated hyperbolic paraboloid `hpParaboloid v` in `ℝ^{m + 1}` (`1 ≤ m`,
`2 ≤ p ≤ 2 + 4 / m`). -/
theorem hp_lp_decoupling_toReal {m : ℕ} (hm : 1 ≤ m) {v : Fin m → ℝ} (hv : IsSignVec v)
    {p ε : ℝ} (hp2 : 2 ≤ p) (hp_hi : p ≤ 2 + 4 / (m : ℝ)) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {R : ℝ}, 1 ≤ R →
        ∀ (F : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin (m + 1))))),
        HasFourierSupport (hpNbhd v R⁻¹) F →
        (eLpNorm F (ENNReal.ofReal p) volume).toReal ≤
          C * R ^ ((1 / 2 : ℝ) * (m : ℝ) * (1 / 2 - 1 / p) + ε) *
            (∑ θ ∈ (hpGridCollection v (hpHalfScaleExp m) R).attach,
              (eLpNorm (freqProj θ.val (measurableSet_of_mem_hpGridCollection θ.property) F)
                (ENNReal.ofReal p) volume).toReal ^ p) ^ (1 / p) := by
  obtain ⟨C, hC_pos, hdec⟩ := hp_lp_decoupling hm hv hp2 hp_hi hε
  refine ⟨C, hC_pos, fun {R} hR F hF ↦ ?_⟩
  have hp_pos : 0 < p := by linarith
  have hq2 : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal hp2
  have hfin : ∀ θ ∈ (hpGridCollection v (hpHalfScaleExp m) R).attach,
      eLpNorm (freqProj θ.val (measurableSet_of_mem_hpGridCollection θ.property) F)
        (ENNReal.ofReal p) volume ≠ ⊤ := by
    intro θ _
    exact (memLp_of_hasFourierSupport_isBounded_aux
      (measurableSet_of_mem_hpGridCollection θ.property)
      (isCompact_of_mem_hpGridCollection hv θ.property).isBounded hq2
      (hasFourierSupport_freqProj θ.val
          (measurableSet_of_mem_hpGridCollection θ.property) F)).eLpNorm_ne_top
  let K_R : ℝ := C * R ^ ((1 / 2 : ℝ) * (m : ℝ) * (1 / 2 - 1 / p) + ε)
  have hK_nn : 0 ≤ K_R := by
    dsimp [K_R]
    have hR0 : 0 ≤ R := zero_le_one.trans hR
    positivity
  have hrhs_eq : ENNReal.ofReal K_R *
        (∑ θ ∈ (hpGridCollection v (hpHalfScaleExp m) R).attach,
          eLpNorm (freqProj θ.val (measurableSet_of_mem_hpGridCollection θ.property) F)
            (ENNReal.ofReal p) volume ^ p) ^ (1 / p) =
      ENNReal.ofReal (K_R *
        (∑ θ ∈ (hpGridCollection v (hpHalfScaleExp m) R).attach,
          (eLpNorm (freqProj θ.val (measurableSet_of_mem_hpGridCollection θ.property) F)
            (ENNReal.ofReal p) volume).toReal ^ p) ^ (1 / p)) := by
    rw [ENNReal.ofReal_mul hK_nn,
      ← ENNReal.ofReal_rpow_of_nonneg
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg p) (by positivity),
      ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg p]
    congr 2
    exact Finset.sum_congr rfl fun θ hθ ↦ by
      rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp_pos.le,
        ENNReal.ofReal_toReal (hfin θ hθ)]
  exact ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg hK_nn (Real.rpow_nonneg
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg p) _))
    (hrhs_eq ▸ hdec hR F hF)

/-! ### Three-dimensional saddle specialization and non-vacuity witness -/

/-- Unconditional Bourgain–Demeter `ℓ^p(L^p)` decoupling for the two-dimensional hyperbolic
paraboloid saddle `ξ₃ = ξ₁² - ξ₂²` (`v = ![1, -1]`) in `ℝ³` across the full range `2 ≤ p ≤ 4`. -/
theorem hp_lp_decoupling_saddle_r3 {p ε : ℝ} (hp2 : 2 ≤ p) (hp4 : p ≤ 4) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {R : ℝ}, 1 ≤ R →
        ∀ (F : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))),
        HasFourierSupport (hpNbhd (![1, -1] : Fin 2 → ℝ) R⁻¹) F →
        eLpNorm F (ENNReal.ofReal p) volume ≤
          ENNReal.ofReal (C * R ^ (1 / 2 - 1 / p + ε)) *
            (∑ θ ∈ (hpGridCollection (![1, -1] : Fin 2 → ℝ) (hpHalfScaleExp 2) R).attach,
              eLpNorm (freqProj θ.val (measurableSet_of_mem_hpGridCollection θ.property) F)
                (ENNReal.ofReal p) volume ^ p) ^ (1 / p) := by
  have hp_hi : p ≤ 2 + 4 / ((2 : ℕ) : ℝ) := by
    norm_num
    exact hp4
  obtain ⟨C, hC_pos, hdec⟩ := hp_lp_decoupling (m := 2) (by decide) isSignVec_saddle hp2 hp_hi hε
  refine ⟨C, hC_pos, fun {R} hR F hF ↦ ?_⟩
  have hexp : (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) * (1 / 2 - 1 / p) + ε = 1 / 2 - 1 / p + ε := by
    norm_num
  simpa [hexp] using hdec hR F hF

/-- Concrete non-vacuity and Hessian-indefiniteness witness for `hp_lp_decoupling_saddle_r3` in
`ℝ³` (`m = 2`, saddle signature `v = ![1, -1]`, endpoint `p = 4`, scale `R = 16`): `hpQuadForm v`
fails `HasDefiniteHessianOnUnitCube`, while `locBump` at scale `R = 16` embeds into `L²(ℝ³)` as a
nonzero function supported on `hpNbhd v 16⁻¹` with strictly positive `L⁴` norm and finite
`ℓ⁴(L⁴)` parabolic plate sum. -/
theorem hp_lp_decoupling_saddle_witness :
    let v : Fin 2 → ℝ := ![1, -1]
    let g : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ) := locBump (by norm_num : (0 : ℝ) < 16) 0
    let F : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))) := g.toLp 2 volume
    ¬ HasDefiniteHessianOnUnitCube 2 (hpQuadForm v) ∧
      F ≠ 0 ∧
      HasFourierSupport (hpNbhd v (16 : ℝ)⁻¹) F ∧
      0 < eLpNorm F (ENNReal.ofReal 4) volume ∧
      (∑ θ ∈ (hpGridCollection v (hpHalfScaleExp 2) 16).attach,
          eLpNorm (freqProj θ.val (measurableSet_of_mem_hpGridCollection θ.property) F)
            (ENNReal.ofReal 4) volume ^ (4 : ℝ)) ^ (1 / (4 : ℝ)) < ∞ := by
  intro v g F
  have hindef : ¬ HasDefiniteHessianOnUnitCube 2 (hpQuadForm v) := by
    have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ unitFreqCube 2 :=
      interior_subset (zero_mem_interior_unitFreqCube 2)
    rintro (hpos | hneg)
    · have hq := (hpos 0 h0).dotProduct_mulVec_nonneg ![0, 1]
      rw [hypersurfaceHessianMatrix_hpQuadForm v h0] at hq
      simp [v, Fin.sum_univ_two, dotProduct, Matrix.mulVec] at hq
      linarith
    · have hq := (hneg 0 h0).dotProduct_mulVec_nonneg ![1, 0]
      rw [hypersurfaceHessianMatrix_hpQuadForm v h0] at hq
      simp [v, Fin.sum_univ_two, dotProduct, Matrix.mulVec] at hq
      linarith
  have hF_ne : F ≠ 0 := by
    intro h0
    have hae : (g : EuclideanSpace ℝ (Fin 3) → ℂ) =ᵐ[volume] 0 := by
      filter_upwards [g.coeFn_toLp (p := 2) two_ne_zero volume,
        Lp.coeFn_zero ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))] with x hx hz
      have hFx : ⇑(g.toLp 2 volume) x = ⇑F x := rfl
      rw [← hx, hFx, h0, hz]
    have heq0 := (Continuous.ae_eq_iff_eq volume g.continuous continuous_zero).mp hae
    have h1 := one_le_norm_locBump (d := 3) (by norm_num : (0 : ℝ) < 16)
      (y := 0) (x := 0) (by simp)
    rw [congrFun heq0 0] at h1
    norm_num at h1
  have hball_sub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (16 : ℝ)⁻¹ ⊆
      hpNbhd v (16 : ℝ)⁻¹ := by
    intro ξ hξ
    rw [Metric.mem_closedBall, dist_zero_right] at hξ
    have h0_mem : (0 : EuclideanSpace ℝ (Fin 3)) ∈ hpParaboloid v := by
      refine ⟨0, zero_mem_hpUnitCube 2, ?_⟩
      ext i
      fin_cases i
      · exact hpLift_apply_castSucc v 0 0
      · exact hpLift_apply_castSucc v 0 1
      · exact (hpLift_apply_last v 0).trans (hpQuadForm_zero v)
    rw [mem_hpNbhd_iff]
    exact (Metric.infDist_le_dist_of_mem h0_mem).trans (by simpa [dist_zero_right] using hξ)
  have hF_supp : HasFourierSupport (hpNbhd v (16 : ℝ)⁻¹) F :=
    (freqProj_schwartz_toLp (measurableSet_hpNbhd v (16 : ℝ)⁻¹) g
      ((tsupport_fourier_locBump (by norm_num : (0 : ℝ) < 16) 0).trans hball_sub)).1
  have hF_pos : 0 < eLpNorm F (ENNReal.ofReal 4) volume := by
    have hq0 : ENNReal.ofReal 4 ≠ 0 := (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
    refine pos_iff_ne_zero.mpr fun h0 ↦ hF_ne ?_
    have hae0 : ⇑F =ᵐ[volume] 0 := (eLpNorm_eq_zero_iff hq0).mp h0
    refine Lp.ext ?_
    filter_upwards [hae0, Lp.coeFn_zero ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))]
      with x hx hz
    exact hx.trans hz.symm
  have hq2_4 : (2 : ℝ≥0∞) ≤ ENNReal.ofReal 4 := by
    rw [← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  have hsum_lt : ∑ θ ∈ (hpGridCollection v (hpHalfScaleExp 2) 16).attach,
      eLpNorm (freqProj θ.val (measurableSet_of_mem_hpGridCollection θ.property) F)
        (ENNReal.ofReal 4) volume ^ (4 : ℝ) < ∞ := by
    refine ENNReal.sum_lt_top.mpr fun θ _ ↦ ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
    exact (memLp_of_hasFourierSupport_isBounded_aux
      (measurableSet_of_mem_hpGridCollection θ.property)
      (isCompact_of_mem_hpGridCollection isSignVec_saddle θ.property).isBounded hq2_4
      (hasFourierSupport_freqProj θ.val
          (measurableSet_of_mem_hpGridCollection θ.property) F)).eLpNorm_ne_top
  exact ⟨hindef, hF_ne, hF_supp, hF_pos,
    ENNReal.rpow_lt_top_of_nonneg (by positivity) hsum_lt.ne⟩

end HyperbolicParaboloidDecoupling

end MeasureTheory

end
