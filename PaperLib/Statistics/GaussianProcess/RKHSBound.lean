/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PositiveDefinite.Aronszajn
public import PaperLib.Statistics.Bayesian.ExpectedImprovement
public import PaperLib.Statistics.Bayesian.OrdinaryKriging
public import PaperLib.Statistics.GaussianProcess.Kernel

import TauCeti.Analysis.PositiveDefinite.Kernel.Finsupp
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Reproducing Kernel Kriging Error Bounds and Bull's Uniform Expected Improvement Inequality

RKHS prediction error bounds for simple and ordinary kriging and Bull's uniform expected
improvement inequalities on top of `PaperLib.Analysis.PositiveDefinite.Aronszajn`,
`PaperLib.Statistics.Bayesian.ExpectedImprovement`,
`PaperLib.Statistics.Bayesian.OrdinaryKriging`, and
`PaperLib.Statistics.GaussianProcess.Kernel`: unit EI monotonicity and Bull ratio calculus;
scalar-operator RKHS kernel equivalence, empty-design, simple kriging, and ordinary kriging error
bounds; Loewner outer-kernel transfer for `gaussianRBFKernel` and finite kernel-combination norm
bounds; Bull's uniform expected improvement inequalities; and a nontrivial `Fin 2` witness.

## Main declarations

* `ProbabilityTheory.strictMono_unitExpectedImprovement`,
  `ProbabilityTheory.unitExpectedImprovement_mono`, `ProbabilityTheory.bullEIRatio`,
  `ProbabilityTheory.max_le_bullEIRatio_mul_unitExpectedImprovement`: unit EI monotonicity and
  Bull ratio scalar inequality.
* `ProbabilityTheory.outerKernel_real_eq_positiveDefiniteKernelOperator`,
  `ProbabilityTheory.posSemidef_positiveDefiniteKernelOperator_iff`,
  `ProbabilityTheory.posSemidef_smul_positiveDefiniteKernelOperator_sub_outerKernel_iff`,
  `ProbabilityTheory.kernel_eq_positiveDefiniteKernelOperator`,
  `ProbabilityTheory.posSemidef_sub_outerKernel_of_rkhs`: scalar-operator RKHS kernel bridge.
* `ProbabilityTheory.abs_le_mul_sqrt_diag_of_posSemidef`,
  `ProbabilityTheory.abs_le_norm_mul_sqrt_diag`,
  `ProbabilityTheory.abs_sub_simpleKrigingMean_le_mul_sqrt_of_posSemidef`,
  `ProbabilityTheory.abs_sub_simpleKrigingMean_le_of_posSemidef`,
  `ProbabilityTheory.abs_sub_simpleKrigingMean_le_simpleKrigingStd_of_posSemidef`,
  `ProbabilityTheory.abs_sub_simpleKrigingMean_le_mul_sqrt`,
  `ProbabilityTheory.abs_sub_simpleKrigingMean_le`,
  `ProbabilityTheory.abs_sub_simpleKrigingMean_le_simpleKrigingStd`,
  `ProbabilityTheory.abs_sub_krigingMean_le_of_posSemidef`,
  `ProbabilityTheory.abs_sub_krigingMean_le`,
  `ProbabilityTheory.mul_sqrt_simpleKriging_le_sqrt_krigingVariance`,
  `ProbabilityTheory.posSemidef_sub_outerKernel_of_le`,
  `ProbabilityTheory.posSemidef_sub_outerKernel_sum`: pointwise RKHS kriging error bounds,
  Gaussian RBF Loewner transfer, and finite kernel-combination norm bounds.
* `ProbabilityTheory.max_sub_le_bullEIRatio_mul_expectedImprovement`,
  `ProbabilityTheory.unitExpectedImprovement_neg_mul_le_expectedImprovement`,
  `ProbabilityTheory.max_sub_le_bullEIRatio_mul_expectedImprovement_kriging_of_posSemidef`,
  `ProbabilityTheory.unitExpectedImprovement_neg_mul_le_kriging_of_posSemidef`,
  `ProbabilityTheory.max_sub_le_bullEIRatio_mul_expectedImprovement_kriging`,
  `ProbabilityTheory.unitExpectedImprovement_neg_mul_le_kriging`,
  `ProbabilityTheory.max_sub_le_bullEIRatio_mul_expectedImprovement_simpleKriging_of_posSemidef`,
  `ProbabilityTheory.unitExpectedImprovement_neg_mul_le_simpleKriging_of_posSemidef`,
  `ProbabilityTheory.max_sub_le_bullEIRatio_mul_expectedImprovement_simpleKriging`,
  `ProbabilityTheory.unitExpectedImprovement_neg_mul_le_simpleKriging`,
  `ProbabilityTheory.exists_nontrivial_rkhs_bull_witness`: Bull's uniform EI inequalities and
  nontrivial `Fin 2` witness.

## References

* Wei Xie, Yuan Yi, Hua Zheng, *Global-Local Metamodel Assisted Two-Stage Optimization via
  Simulation*, arXiv:1910.05863 (2019) (source licensed under CC BY 4.0).
-/

public section

open scoped ComplexOrder InnerProductSpace Matrix Real

namespace ProbabilityTheory

/-! ### 1. Unit Expected Improvement properties and Bull ratio -/

section BullRatio

/-- Strict monotonicity of `ProbabilityTheory.unitExpectedImprovement` on `ℝ`. -/
theorem strictMono_unitExpectedImprovement : StrictMono unitExpectedImprovement := by
  refine strictMono_of_deriv_pos fun w ↦ ?_
  rw [(hasDerivAt_unitExpectedImprovement w).deriv]
  exact TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero w

/-- Monotonicity of `ProbabilityTheory.unitExpectedImprovement` on `ℝ`. -/
theorem unitExpectedImprovement_mono : Monotone unitExpectedImprovement :=
  strictMono_unitExpectedImprovement.monotone

/-- Bull's expected improvement ratio
$\Gamma(C) = \psi_{\mathrm{EI}}(C) / \psi_{\mathrm{EI}}(-C)$ for $C \in \mathbb{R}$. -/
@[expose] noncomputable def bullEIRatio (C : ℝ) : ℝ :=
  unitExpectedImprovement C / unitExpectedImprovement (-C)

/-- Unfolding equation for `ProbabilityTheory.bullEIRatio`. -/
lemma bullEIRatio_def (C : ℝ) :
    bullEIRatio C = unitExpectedImprovement C / unitExpectedImprovement (-C) := rfl

/-- Evaluation of `ProbabilityTheory.bullEIRatio` at zero: $\Gamma(0) = 1$. -/
@[simp, grind =]
lemma bullEIRatio_zero : bullEIRatio 0 = 1 := by
  rw [bullEIRatio_def, neg_zero, div_self (unitExpectedImprovement_pos 0).ne']

/-- Additive representation $\Gamma(C) = 1 + C / \psi_{\mathrm{EI}}(-C)$. -/
theorem bullEIRatio_eq_one_add (C : ℝ) :
    bullEIRatio C = 1 + C / unitExpectedImprovement (-C) := by
  have hpos := unitExpectedImprovement_pos (-C)
  have hsub : unitExpectedImprovement C = C + unitExpectedImprovement (-C) := by
    linarith [unitExpectedImprovement_sub_self C]
  rw [bullEIRatio_def, hsub]; field_simp [hpos.ne']; ring

/-- For $C \ge 0$, `ProbabilityTheory.bullEIRatio` is at least $1$. -/
theorem one_le_bullEIRatio {C : ℝ} (hC : 0 ≤ C) : 1 ≤ bullEIRatio C := by
  rw [bullEIRatio_eq_one_add]
  exact le_add_of_nonneg_right (div_nonneg hC (unitExpectedImprovement_pos (-C)).le)

/-- For $C \ge 0$, `ProbabilityTheory.bullEIRatio` satisfies
$1 + C / \psi_{\mathrm{EI}}(0) \le \Gamma(C)$. -/
theorem one_add_div_unitExpectedImprovement_zero_le_bullEIRatio {C : ℝ} (hC : 0 ≤ C) :
    1 + C / unitExpectedImprovement 0 ≤ bullEIRatio C := by
  rw [bullEIRatio_eq_one_add]
  exact add_le_add_right (div_le_div_of_nonneg_left hC (unitExpectedImprovement_pos (-C))
    (unitExpectedImprovement_mono (neg_nonpos.mpr hC))) 1

/-- Strict positivity of `ProbabilityTheory.bullEIRatio` everywhere on `ℝ`. -/
theorem bullEIRatio_pos (C : ℝ) : 0 < bullEIRatio C :=
  div_pos (unitExpectedImprovement_pos C) (unitExpectedImprovement_pos (-C))

/-- Strict monotonicity of `ProbabilityTheory.bullEIRatio` on `ℝ`. -/
theorem strictMono_bullEIRatio : StrictMono bullEIRatio := fun C₁ C₂ hlt ↦ by
  rw [bullEIRatio_def, bullEIRatio_def]
  calc unitExpectedImprovement C₁ / unitExpectedImprovement (-C₁)
      < unitExpectedImprovement C₁ / unitExpectedImprovement (-C₂) :=
        div_lt_div_of_pos_left (unitExpectedImprovement_pos C₁)
          (unitExpectedImprovement_pos (-C₂)) (strictMono_unitExpectedImprovement (neg_lt_neg hlt))
    _ < unitExpectedImprovement C₂ / unitExpectedImprovement (-C₂) :=
        div_lt_div_of_pos_right (strictMono_unitExpectedImprovement hlt)
          (unitExpectedImprovement_pos (-C₂))

/-- Monotonicity of `ProbabilityTheory.bullEIRatio` on `ℝ`. -/
theorem bullEIRatio_mono : Monotone bullEIRatio := strictMono_bullEIRatio.monotone

/-- Bull's scalar inequality for the unit expected improvement profile: for all $C \ge 0$,
$t \in \mathbb{R}$, and $u \ge t - C$, $\max(t, 0) \le \Gamma(C)\,\psi_{\mathrm{EI}}(u)$. -/
theorem max_le_bullEIRatio_mul_unitExpectedImprovement {C t u : ℝ} (hC : 0 ≤ C)
    (htu : t - C ≤ u) :
    max t 0 ≤ bullEIRatio C * unitExpectedImprovement u := by
  rcases le_or_gt t 0 with ht0 | ht0
  · rw [max_eq_right ht0]
    exact mul_nonneg (bullEIRatio_pos C).le (unitExpectedImprovement_pos u).le
  rw [max_eq_left ht0.le]
  rcases le_or_gt t C with htC | htC
  · have hC_eq : unitExpectedImprovement C = bullEIRatio C * unitExpectedImprovement (-C) := by
      rw [bullEIRatio_def, div_mul_cancel₀ _ (unitExpectedImprovement_pos (-C)).ne']
    calc t ≤ C := htC
      _ ≤ unitExpectedImprovement C := by
          linarith [unitExpectedImprovement_sub_self C, unitExpectedImprovement_pos (-C)]
      _ = bullEIRatio C * unitExpectedImprovement (-C) := hC_eq
      _ ≤ bullEIRatio C * unitExpectedImprovement u :=
          mul_le_mul_of_nonneg_left (unitExpectedImprovement_mono (by linarith))
            (bullEIRatio_pos C).le
  have hpsi0_pos := unitExpectedImprovement_pos 0
  have hγ := one_add_div_unitExpectedImprovement_zero_le_bullEIRatio hC
  rcases le_or_gt t (C + unitExpectedImprovement 0) with htmid | _
  · have ht_eq : C + unitExpectedImprovement 0 =
        (1 + C / unitExpectedImprovement 0) * unitExpectedImprovement 0 := by
      field_simp [hpsi0_pos.ne']; ring
    calc t ≤ C + unitExpectedImprovement 0 := htmid
      _ = (1 + C / unitExpectedImprovement 0) * unitExpectedImprovement 0 := ht_eq
      _ ≤ bullEIRatio C * unitExpectedImprovement u :=
          mul_le_mul hγ (unitExpectedImprovement_mono (by linarith))
            hpsi0_pos.le (bullEIRatio_pos C).le
  · have htc_pos : 0 < t - C := by linarith
    have hpsi_tc : t - C ≤ unitExpectedImprovement (t - C) := by
      linarith [unitExpectedImprovement_sub_self (t - C), unitExpectedImprovement_pos (-(t - C))]
    have hfac : 1 + C / (t - C) ≤ bullEIRatio C :=
      (add_le_add_right (div_le_div_of_nonneg_left hC hpsi0_pos (by linarith)) 1).trans hγ
    have ht_eq : t = (1 + C / (t - C)) * (t - C) := by field_simp [htc_pos.ne']; ring
    calc t = (1 + C / (t - C)) * (t - C) := ht_eq
      _ ≤ bullEIRatio C * unitExpectedImprovement u :=
          mul_le_mul hfac (hpsi_tc.trans (unitExpectedImprovement_mono htu))
            htc_pos.le (bullEIRatio_pos C).le

end BullRatio

/-! ### 2. Scalar-operator RKHS bridge and pointwise kriging error bounds -/

section ScalarOperatorBridge

private lemma positiveDefiniteKernelOperator_smul {X : Type*} (c : ℝ) (K : X → X → ℝ) :
    c • TauCeti.positiveDefiniteKernelOperator K =
      TauCeti.positiveDefiniteKernelOperator (c • K) := by
  ext x y; simp [TauCeti.positiveDefiniteKernelOperator_apply]

private lemma positiveDefiniteKernelOperator_sub {X : Type*} (K₁ K₂ : X → X → ℝ) :
    TauCeti.positiveDefiniteKernelOperator K₁ - TauCeti.positiveDefiniteKernelOperator K₂ =
      TauCeti.positiveDefiniteKernelOperator (K₁ - K₂) := by
  ext x y; simp [TauCeti.positiveDefiniteKernelOperator_apply]

/-- Over `ℝ`, `RKHS.outerKernel ℝ q` equals
`TauCeti.positiveDefiniteKernelOperator (fun x y ↦ q x * q y)`. -/
theorem outerKernel_real_eq_positiveDefiniteKernelOperator {X : Type*} (q : X → ℝ) :
    RKHS.outerKernel ℝ q = TauCeti.positiveDefiniteKernelOperator (fun x y ↦ q x * q y) := by
  ext x y
  rw [RKHS.outerKernel_apply, TauCeti.positiveDefiniteKernelOperator_apply,
    InnerProductSpace.rankOne_apply, RCLike.inner_apply, conj_trivial, smul_eq_mul]
  ring

/-- A scalar kernel `K : X → X → ℝ` is positive semidefinite if and only if
`TauCeti.positiveDefiniteKernelOperator K` is positive semidefinite. -/
theorem posSemidef_positiveDefiniteKernelOperator_iff {X : Type*} {K : X → X → ℝ} :
    (TauCeti.positiveDefiniteKernelOperator K).PosSemidef ↔ Matrix.PosSemidef K := by
  have hsymm_of (hK : (TauCeti.positiveDefiniteKernelOperator K).PosSemidef) (a b : X) :
      K b a = K a b := by
    have hadj : (TauCeti.positiveDefiniteKernelOperator K b a).adjoint =
        TauCeti.positiveDefiniteKernelOperator K a b := hK.isHermitian.apply a b
    have hin : ⟪TauCeti.positiveDefiniteKernelOperator K a b 1, (1 : ℝ)⟫_ℝ =
        ⟪(1 : ℝ), TauCeti.positiveDefiniteKernelOperator K b a 1⟫_ℝ := by
      rw [← hadj, ContinuousLinearMap.adjoint_inner_left]
    simpa [TauCeti.positiveDefiniteKernelOperator_apply, RCLike.inner_apply] using hin.symm
  refine ⟨fun hK ↦ ⟨?_, fun x ↦ ?_⟩, TauCeti.posSemidef_positiveDefiniteKernelOperator⟩
  · ext a b; change K b a = K a b; exact hsymm_of hK a b
  · have hre := hK.re_sum_kernel' x
    simp only [RCLike.re_to_real, TauCeti.positiveDefiniteKernelOperator_apply, RCLike.inner_apply,
      conj_trivial] at hre
    refine hre.trans_eq (Finsupp.sum_congr fun a _ ↦ Finsupp.sum_congr fun b _ ↦ ?_)
    rw [hsymm_of hK b a, star_trivial]; ring

/-- Equivalence between operator-kernel Aronszajn domination
`(c • TauCeti.positiveDefiniteKernelOperator K - RKHS.outerKernel ℝ q).PosSemidef` and scalar
kernel domination `Matrix.PosSemidef (c • K - fun x y ↦ q x * q y)`. -/
theorem posSemidef_smul_positiveDefiniteKernelOperator_sub_outerKernel_iff
    {X : Type*} (K : X → X → ℝ) (q : X → ℝ) (c : ℝ) :
    (c • TauCeti.positiveDefiniteKernelOperator K - RKHS.outerKernel ℝ q).PosSemidef ↔
      Matrix.PosSemidef (c • K - fun x y ↦ q x * q y) := by
  rw [positiveDefiniteKernelOperator_smul, outerKernel_real_eq_positiveDefiniteKernelOperator,
    positiveDefiniteKernelOperator_sub, posSemidef_positiveDefiniteKernelOperator_iff]

/-- If a complete real scalar RKHS `H` over `X` satisfies `RKHS.kernel H x y 1 = K x y` for all
`x, y`, then `RKHS.kernel H = TauCeti.positiveDefiniteKernelOperator K`. -/
theorem kernel_eq_positiveDefiniteKernelOperator {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {K : X → X → ℝ}
    (hker : ∀ x y : X, RKHS.kernel H x y 1 = K x y) :
    RKHS.kernel H = TauCeti.positiveDefiniteKernelOperator K := by
  ext x y
  rw [TauCeti.positiveDefiniteKernelOperator_apply, hker x y, mul_one]

/-- Any element `f : H` of a complete real scalar RKHS over `X` with kernel `K` satisfies
`(‖f‖ ^ 2) • TauCeti.positiveDefiniteKernelOperator K - RKHS.outerKernel ℝ ⇑f ≥_PSD 0`. -/
theorem posSemidef_sub_outerKernel_of_rkhs {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {K : X → X → ℝ}
    (hker : ∀ x y : X, RKHS.kernel H x y 1 = K x y) (f : H) :
    ((‖f‖ ^ 2) • TauCeti.positiveDefiniteKernelOperator K -
      RKHS.outerKernel ℝ ⇑f).PosSemidef := by
  have hmem := (RKHS.exists_coe_eq_and_norm_le_iff_posSemidef (H := H) (g := ⇑f)
    (norm_nonneg f)).mp ⟨f, fun _ ↦ rfl, le_rfl⟩
  rwa [kernel_eq_positiveDefiniteKernelOperator hker] at hmem

end ScalarOperatorBridge

section PointwiseBounds

/-- Empty-design RKHS pointwise bound directly from Aronszajn's positive-semidefinite condition:
if `0 ≤ M` and `(M ^ 2) • TauCeti.positiveDefiniteKernelOperator K - RKHS.outerKernel ℝ q` is
positive semidefinite, then `|q z| ≤ M * √(K z z)` for every `z : X`. -/
theorem abs_le_mul_sqrt_diag_of_posSemidef {X : Type*} {K : X → X → ℝ} {q : X → ℝ} {M : ℝ}
    (hM : 0 ≤ M)
    (hpsd : ((M ^ 2) • TauCeti.positiveDefiniteKernelOperator K -
      RKHS.outerKernel ℝ q).PosSemidef) (z : X) :
    |q z| ≤ M * √(K z z) := by
  have hscal := (posSemidef_smul_positiveDefiniteKernelOperator_sub_outerKernel_iff K q
    (M ^ 2)).mp hpsd
  have hdiag : 0 ≤ M ^ 2 * K z z - q z * q z := by
    simpa [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] using hscal.diag_nonneg (i := z)
  rcases eq_or_lt_of_le hM with rfl | hM_pos
  · simp [show q z = 0 by nlinarith]
  · have hKnn : 0 ≤ K z z := by nlinarith [sq_nonneg (q z), sq_pos_of_pos hM_pos]
    have hsq : q z ^ 2 ≤ (M * √(K z z)) ^ 2 := by rw [mul_pow, Real.sq_sqrt hKnn]; linarith
    exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hM (Real.sqrt_nonneg _))).mp
      (by simpa [sq_abs] using hsq)

/-- Empty-design RKHS pointwise bound for an element `f : H` of a complete real scalar RKHS
with kernel `K`: `|f z| ≤ ‖f‖ * √(K z z)`. -/
theorem abs_le_norm_mul_sqrt_diag {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {K : X → X → ℝ}
    (hker : ∀ x y : X, RKHS.kernel H x y 1 = K x y) (f : H) (z : X) :
    |f z| ≤ ‖f‖ * √(K z z) :=
  abs_le_mul_sqrt_diag_of_posSemidef (norm_nonneg f)
    (posSemidef_sub_outerKernel_of_rkhs hker f) z

private lemma symm_of_posSemidef_sub_outerKernel {X : Type*} {K : X → X → ℝ} {q : X → ℝ}
    {M : ℝ} (hM : 0 < M)
    (hpsd : ((M ^ 2) • TauCeti.positiveDefiniteKernelOperator K -
      RKHS.outerKernel ℝ q).PosSemidef) (x y : X) : K x y = K y x := by
  have hsymm := ((posSemidef_smul_positiveDefiniteKernelOperator_sub_outerKernel_iff K q
    (M ^ 2)).mp hpsd).isHermitian.apply y x
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, star_trivial] at hsymm
  exact mul_left_cancel₀ (pow_ne_zero 2 hM.ne') (by linarith)

private lemma sq_sub_dotProduct_le_of_posSemidef {X n : Type*} [Fintype n]
    {K : X → X → ℝ} {q : X → ℝ} {M : ℝ} (hM : 0 < M)
    (hpsd : ((M ^ 2) • TauCeti.positiveDefiniteKernelOperator K -
      RKHS.outerKernel ℝ q).PosSemidef) (p : n → X) (z : X) (w : n → ℝ) :
    (q z - w ⬝ᵥ (q ∘ p)) ^ 2 ≤ M ^ 2 * (K z z - 2 * (w ⬝ᵥ fun i ↦ K z (p i)) +
        w ⬝ᵥ ((Matrix.of fun i j : n ↦ K (p i) (p j)) *ᵥ w)) := by
  have hscal := (posSemidef_smul_positiveDefiniteKernelOperator_sub_outerKernel_iff K q
    (M ^ 2)).mp hpsd
  let aug : n ⊕ Fin 1 → X := Sum.elim p (fun _ ↦ z)
  let v : n ⊕ Fin 1 → ℝ := Sum.elim w (fun _ ↦ -1)
  have hnn := (hscal.submatrix aug).dotProduct_mulVec_nonneg v
  have hsymm (i : n) : K (p i) z = K z (p i) :=
    symm_of_posSemidef_sub_outerKernel hM hpsd (p i) z
  let K_aug : Matrix (n ⊕ Fin 1) (n ⊕ Fin 1) ℝ := Matrix.of fun a b ↦ K (aug a) (aug b)
  let Q_aug : Matrix (n ⊕ Fin 1) (n ⊕ Fin 1) ℝ := Matrix.of fun a b ↦ q (aug a) * q (aug b)
  have hquad_K : v ⬝ᵥ (K_aug *ᵥ v) = K z z - 2 * (w ⬝ᵥ fun i ↦ K z (p i)) +
      w ⬝ᵥ ((Matrix.of fun i j : n ↦ K (p i) (p j)) *ᵥ w) := by
    have hrow_inl (i : n) : (K_aug *ᵥ v) (Sum.inl i) =
        ((Matrix.of fun a b : n ↦ K (p a) (p b)) *ᵥ w) i - K z (p i) := by
      simp only [Matrix.mulVec, dotProduct, K_aug, v, aug, Fintype.sum_sum_type, Sum.elim_inl,
        Sum.elim_inr, Fin.sum_univ_one, Matrix.of_apply, hsymm i, mul_neg, mul_one, sub_eq_add_neg]
    have hrow_inr : (K_aug *ᵥ v) (Sum.inr 0) = (w ⬝ᵥ fun i ↦ K z (p i)) - K z z := by
      simp only [Matrix.mulVec, dotProduct, K_aug, v, aug, Fintype.sum_sum_type, Sum.elim_inl,
        Sum.elim_inr, Fin.sum_univ_one, Matrix.of_apply, mul_neg, mul_one, sub_eq_add_neg]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    simp only [dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one, Sum.elim_inl, Sum.elim_inr, v,
      hrow_inl, hrow_inr, mul_sub, Finset.sum_sub_distrib]
    ring
  have hquad_q : v ⬝ᵥ (Q_aug *ᵥ v) = (q z - w ⬝ᵥ (q ∘ p)) ^ 2 := by
    have hsum : (∑ a : n ⊕ Fin 1, v a * q (aug a)) = w ⬝ᵥ (q ∘ p) - q z := by
      simp [v, aug, dotProduct, Fintype.sum_sum_type, sub_eq_add_neg]
    have hmul : v ⬝ᵥ (Q_aug *ᵥ v) = (∑ a : n ⊕ Fin 1, v a * q (aug a)) ^ 2 := by
      simp only [Q_aug, dotProduct, Matrix.mulVec, Matrix.of_apply, sq, Finset.sum_mul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hmul, hsum]; ring
  have hsplit : star v ⬝ᵥ
      (Matrix.submatrix (M ^ 2 • K - fun x y ↦ q x * q y) aug aug *ᵥ v) =
      M ^ 2 * (v ⬝ᵥ (K_aug *ᵥ v)) - v ⬝ᵥ (Q_aug *ᵥ v) := by
    have hsub_entry (a b : n ⊕ Fin 1) :
        Matrix.submatrix (M ^ 2 • K - fun x y ↦ q x * q y) aug aug a b =
          M ^ 2 * K (aug a) (aug b) - q (aug a) * q (aug b) := rfl
    simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.of_apply, K_aug, Q_aug, hsub_entry,
      sub_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hsplit, hquad_K, hquad_q, sub_nonneg] at hnn; exact hnn

private lemma abs_sub_dotProduct_le_mul_sqrt_of_posSemidef {X n : Type*} [Fintype n]
    {K : X → X → ℝ} {q : X → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hpsd : ((M ^ 2) • TauCeti.positiveDefiniteKernelOperator K -
      RKHS.outerKernel ℝ q).PosSemidef) (p : n → X) (z : X) (w : n → ℝ) :
    |q z - w ⬝ᵥ (q ∘ p)| ≤ M * √(K z z - 2 * (w ⬝ᵥ fun i ↦ K z (p i)) +
        w ⬝ᵥ ((Matrix.of fun i j : n ↦ K (p i) (p j)) *ᵥ w)) := by
  rcases eq_or_lt_of_le hM with rfl | hM_pos
  · have hq0 (x : X) : q x = 0 := by simpa using abs_le_mul_sqrt_diag_of_posSemidef le_rfl hpsd x
    simp [hq0 z, show q ∘ p = 0 from funext fun i ↦ hq0 (p i)]
  · have hsq := sq_sub_dotProduct_le_of_posSemidef hM_pos hpsd p z w
    set S := K z z - 2 * (w ⬝ᵥ fun i ↦ K z (p i)) +
      w ⬝ᵥ ((Matrix.of fun i j : n ↦ K (p i) (p j)) *ᵥ w)
    have hS_nn : 0 ≤ S := by nlinarith [sq_nonneg (q z - w ⬝ᵥ (q ∘ p)), sq_pos_of_pos hM_pos]
    have hsq' : (q z - w ⬝ᵥ (q ∘ p)) ^ 2 ≤ (M * √S) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hS_nn]; exact hsq
    exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hM (Real.sqrt_nonneg S))).mp
      (by simpa [sq_abs] using hsq')

/-- **Pointwise RKHS error bound for simple kriging** (scale-free form) directly from Aronszajn's
positive-semidefinite condition `((M ^ 2) • TauCeti.positiveDefiniteKernelOperator K -
RKHS.outerKernel ℝ q).PosSemidef`. -/
theorem abs_sub_simpleKrigingMean_le_mul_sqrt_of_posSemidef {X n : Type*} [Fintype n]
    [DecidableEq n] {K : X → X → ℝ} {q : X → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hpsd : ((M ^ 2) • TauCeti.positiveDefiniteKernelOperator K - RKHS.outerKernel ℝ q).PosSemidef)
    (p : n → X) (hK_S : (Matrix.of fun i j : n ↦ K (p i) (p j)).PosDef) (z : X) :
    let K_S := Matrix.of fun i j : n ↦ K (p i) (p j); let k_z := fun i : n ↦ K z (p i)
    |q z - simpleKrigingMean K_S k_z (q ∘ p) 0| ≤
      M * √(K z z - k_z ⬝ᵥ (K_S⁻¹ *ᵥ k_z)) := by
  dsimp only
  let K_S := Matrix.of fun i j : n ↦ K (p i) (p j); let k_z := fun i : n ↦ K z (p i)
  let α : n → ℝ := K_S⁻¹ *ᵥ k_z
  have hK_S_α : K_S *ᵥ α = k_z := by
    dsimp [α]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hK_S.det_pos.ne'.isUnit,
      Matrix.one_mulVec]
  have hmean : simpleKrigingMean K_S k_z (q ∘ p) 0 = α ⬝ᵥ (q ∘ p) := by
    rw [simpleKrigingMean_def, zero_smul, sub_zero, zero_add, dotProduct_comm]
  have hvar : K z z - 2 * (α ⬝ᵥ k_z) + α ⬝ᵥ (K_S *ᵥ α) = K z z - k_z ⬝ᵥ (K_S⁻¹ *ᵥ k_z) := by
    rw [hK_S_α, dotProduct_comm α k_z]; ring
  have hbd := abs_sub_dotProduct_le_mul_sqrt_of_posSemidef hM hpsd p z α
  change |q z - α ⬝ᵥ (q ∘ p)| ≤ M * √(K z z - 2 * (α ⬝ᵥ k_z) + α ⬝ᵥ (K_S *ᵥ α)) at hbd
  rw [hvar] at hbd; rw [hmean]; exact hbd

/-- **Pointwise RKHS error bound for simple kriging** directly from Aronszajn's
positive-semidefinite condition `((M ^ 2) • TauCeti.positiveDefiniteKernelOperator K -
RKHS.outerKernel ℝ q).PosSemidef`. -/
theorem abs_sub_simpleKrigingMean_le_of_posSemidef {X n : Type*} [Fintype n] [DecidableEq n]
    {K : X → X → ℝ} {q : X → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hpsd : ((M ^ 2) • TauCeti.positiveDefiniteKernelOperator K - RKHS.outerKernel ℝ q).PosSemidef)
    (p : n → X) (hK_S : (Matrix.of fun i j : n ↦ K (p i) (p j)).PosDef)
    {σ : ℝ} (hσ : 0 < σ) (z : X) :
    let K_S := Matrix.of fun i j : n ↦ K (p i) (p j); let k_z := fun i : n ↦ K z (p i)
    |q z - simpleKrigingMean K_S k_z (q ∘ p) 0| ≤
      (M / σ) * (σ * √(K z z - k_z ⬝ᵥ (K_S⁻¹ *ᵥ k_z))) := by
  dsimp only; rw [← mul_assoc, div_mul_cancel₀ M hσ.ne']
  exact abs_sub_simpleKrigingMean_le_mul_sqrt_of_posSemidef hM hpsd p hK_S z

/-- **Pointwise RKHS error bound for simple kriging** at unit diagonal $K(z, z) = 1$ in terms of
`ProbabilityTheory.simpleKrigingStd`. -/
theorem abs_sub_simpleKrigingMean_le_simpleKrigingStd_of_posSemidef {X n : Type*} [Fintype n]
    [DecidableEq n] {K : X → X → ℝ} {q : X → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hpsd : ((M ^ 2) • TauCeti.positiveDefiniteKernelOperator K - RKHS.outerKernel ℝ q).PosSemidef)
    (p : n → X) (hK_S : (Matrix.of fun i j : n ↦ K (p i) (p j)).PosDef)
    {σ : ℝ} (hσ : 0 < σ) {z : X} (hdiag : K z z = 1) :
    let K_S := Matrix.of fun i j : n ↦ K (p i) (p j); let k_z := fun i : n ↦ K z (p i)
    |q z - simpleKrigingMean K_S k_z (q ∘ p) 0| ≤ (M / σ) * simpleKrigingStd K_S k_z σ := by
  dsimp only; rw [simpleKrigingStd_def, ← hdiag]
  exact abs_sub_simpleKrigingMean_le_of_posSemidef hM hpsd p hK_S hσ z

/-- **Pointwise RKHS error bound for simple kriging** (scale-free form) for an element `f : H` of
a complete real scalar RKHS with kernel `K`. -/
theorem abs_sub_simpleKrigingMean_le_mul_sqrt {X H n : Type*} [Fintype n] [DecidableEq n]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    {K : X → X → ℝ} (hker : ∀ x y : X, RKHS.kernel H x y 1 = K x y) (f : H)
    (p : n → X) (hK_S : (Matrix.of fun i j : n ↦ K (p i) (p j)).PosDef) (z : X) :
    let K_S := Matrix.of fun i j : n ↦ K (p i) (p j); let k_z := fun i : n ↦ K z (p i)
    |f z - simpleKrigingMean K_S k_z (f ∘ p) 0| ≤
      ‖f‖ * √(K z z - k_z ⬝ᵥ (K_S⁻¹ *ᵥ k_z)) :=
  abs_sub_simpleKrigingMean_le_mul_sqrt_of_posSemidef (norm_nonneg f)
    (posSemidef_sub_outerKernel_of_rkhs hker f) p hK_S z

/-- **Pointwise RKHS error bound for simple kriging** for an element `f : H` of a complete real
scalar RKHS with kernel `K`. -/
theorem abs_sub_simpleKrigingMean_le {X H n : Type*} [Fintype n] [DecidableEq n]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    {K : X → X → ℝ} (hker : ∀ x y : X, RKHS.kernel H x y 1 = K x y) (f : H)
    (p : n → X) (hK_S : (Matrix.of fun i j : n ↦ K (p i) (p j)).PosDef)
    {σ : ℝ} (hσ : 0 < σ) (z : X) :
    let K_S := Matrix.of fun i j : n ↦ K (p i) (p j); let k_z := fun i : n ↦ K z (p i)
    |f z - simpleKrigingMean K_S k_z (f ∘ p) 0| ≤
      (‖f‖ / σ) * (σ * √(K z z - k_z ⬝ᵥ (K_S⁻¹ *ᵥ k_z))) :=
  abs_sub_simpleKrigingMean_le_of_posSemidef (norm_nonneg f)
    (posSemidef_sub_outerKernel_of_rkhs hker f) p hK_S hσ z

/-- **Pointwise RKHS error bound for simple kriging** at unit diagonal $K(z, z) = 1$ for `f : H`
in terms of `ProbabilityTheory.simpleKrigingStd`. -/
theorem abs_sub_simpleKrigingMean_le_simpleKrigingStd {X H n : Type*} [Fintype n] [DecidableEq n]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    {K : X → X → ℝ} (hker : ∀ x y : X, RKHS.kernel H x y 1 = K x y) (f : H)
    (p : n → X) (hK_S : (Matrix.of fun i j : n ↦ K (p i) (p j)).PosDef)
    {σ : ℝ} (hσ : 0 < σ) {z : X} (hdiag : K z z = 1) :
    let K_S := Matrix.of fun i j : n ↦ K (p i) (p j); let k_z := fun i : n ↦ K z (p i)
    |f z - simpleKrigingMean K_S k_z (f ∘ p) 0| ≤ (‖f‖ / σ) * simpleKrigingStd K_S k_z σ :=
  abs_sub_simpleKrigingMean_le_simpleKrigingStd_of_posSemidef (norm_nonneg f)
    (posSemidef_sub_outerKernel_of_rkhs hker f) p hK_S hσ hdiag

private lemma injective_mulVec_constDesign_local {n : Type*} [Nonempty n] :
    Function.Injective (constDesign n).mulVec := by
  obtain ⟨i₀⟩ := ‹Nonempty n›
  intro u v huv; ext j; fin_cases j
  simpa [Matrix.mulVec, dotProduct, constDesign_apply] using congrFun huv i₀

private lemma krigingVariance_constDesign_gen {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {Ψ : Matrix n n ℝ} (hΨ : Ψ.PosDef) (σSq ψ₀ : ℝ) (v : n → ℝ) :
    krigingVariance Ψ (constDesign n) σSq ψ₀ (fun _ ↦ 1) v =
      σSq * (ψ₀ - v ⬝ᵥ (Ψ⁻¹ *ᵥ v) +
        (1 - (fun _ ↦ 1) ⬝ᵥ (Ψ⁻¹ *ᵥ v)) ^ 2 / ((fun _ ↦ 1) ⬝ᵥ (Ψ⁻¹ *ᵥ (fun _ ↦ 1)))) := by
  have hmul := glsGramMatrix_mul_glsDispersionMatrix hΨ injective_mulVec_constDesign_local
  have hgram00 : glsGramMatrix Ψ (constDesign n) 0 0 = (fun _ ↦ 1) ⬝ᵥ (Ψ⁻¹ *ᵥ (fun _ ↦ 1)) := by
    rw [glsGramMatrix_apply, Matrix.mul_assoc, Matrix.mul_apply]
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, constDesign_apply]
  have hmul00 : glsGramMatrix Ψ (constDesign n) 0 0 *
      glsDispersionMatrix Ψ (constDesign n) 0 0 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_one] using congrFun (congrFun hmul 0) 0
  have hdisp00 : glsDispersionMatrix Ψ (constDesign n) 0 0 =
      ((fun _ ↦ 1) ⬝ᵥ (Ψ⁻¹ *ᵥ (fun _ ↦ 1)))⁻¹ :=
    eq_inv_of_mul_eq_one_right (hgram00 ▸ hmul00)
  have hdisc0 : krigingDiscrepancy Ψ (constDesign n) (fun _ ↦ 1) v 0 =
      1 - (fun _ ↦ 1) ⬝ᵥ (Ψ⁻¹ *ᵥ v) := by
    rw [krigingDiscrepancy_apply]; simp [Matrix.mulVec, dotProduct, constDesign_apply]
  rw [krigingVariance_def]; simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, hdisc0, hdisp00]
  ring

/-- **Pointwise RKHS error bound for ordinary kriging** directly from Aronszajn's
positive-semidefinite condition `((M ^ 2) • TauCeti.positiveDefiniteKernelOperator K -
RKHS.outerKernel ℝ q).PosSemidef`. -/
theorem abs_sub_krigingMean_le_of_posSemidef {X n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {K : X → X → ℝ} {q : X → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hpsd : ((M ^ 2) • TauCeti.positiveDefiniteKernelOperator K - RKHS.outerKernel ℝ q).PosSemidef)
    (p : n → X) (hK_S : (Matrix.of fun i j : n ↦ K (p i) (p j)).PosDef)
    {σ : ℝ} (hσ : 0 < σ) (z : X) :
    let K_S := Matrix.of fun i j : n ↦ K (p i) (p j); let k_z := fun i : n ↦ K z (p i)
    |q z - krigingMean K_S (constDesign n) (q ∘ p) (fun _ ↦ 1) k_z| ≤
      (M / σ) * √(krigingVariance K_S (constDesign n) (σ ^ 2) (K z z) (fun _ ↦ 1) k_z) := by
  dsimp only
  let K_S := Matrix.of fun i j : n ↦ K (p i) (p j); let k_z := fun i : n ↦ K z (p i)
  let ones : n → ℝ := fun _ ↦ 1; let α : n → ℝ := K_S⁻¹ *ᵥ k_z; let γ : n → ℝ := K_S⁻¹ *ᵥ ones
  let den : ℝ := ones ⬝ᵥ γ; let β : ℝ := (1 - ones ⬝ᵥ α) / den; let w_OK : n → ℝ := α + β • γ
  have hden_pos : 0 < den := hK_S.inv.dotProduct_mulVec_pos fun h0 ↦
    let ⟨i₀⟩ := ‹Nonempty n›; one_ne_zero (congrFun h0 i₀)
  have hsymm_inv : (K_S⁻¹)ᵀ = K_S⁻¹ := hK_S.inv.isHermitian.isSymm.eq
  have hK_S_mul (v : n → ℝ) : K_S *ᵥ (K_S⁻¹ *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hK_S.det_pos.ne'.isUnit, Matrix.one_mulVec]
  have hγ_dot (v : n → ℝ) : γ ⬝ᵥ v = ones ⬝ᵥ (K_S⁻¹ *ᵥ v) := by
    dsimp [γ]; rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm_inv]
  have hmean : krigingMean K_S (constDesign n) (q ∘ p) (fun _ ↦ 1) k_z = w_OK ⬝ᵥ (q ∘ p) := by
    rw [krigingMean_constDesign hK_S.isHermitian.isSymm (q ∘ p) k_z, simpleKrigingMean_def]
    set μ := ordinaryKrigingMean K_S (q ∘ p)
    have hμ : μ = (γ ⬝ᵥ (q ∘ p)) / den := by
      rw [show μ = ordinaryKrigingMean K_S (q ∘ p) from rfl, ordinaryKrigingMean_def, hγ_dot]
    have hsub : ((q ∘ p) - μ • ones) ⬝ᵥ α = (q ∘ p) ⬝ᵥ α - μ * (ones ⬝ᵥ α) := by
      rw [sub_dotProduct, smul_dotProduct, smul_eq_mul]
    rw [show (fun _ : n ↦ (1 : ℝ)) = ones from rfl, hsub,
      show μ + ((q ∘ p) ⬝ᵥ α - μ * (ones ⬝ᵥ α)) =
        α ⬝ᵥ (q ∘ p) + μ * (1 - ones ⬝ᵥ α) by rw [dotProduct_comm α (q ∘ p)]; ring,
      hμ, show ((γ ⬝ᵥ (q ∘ p)) / den) * (1 - ones ⬝ᵥ α) = β * (γ ⬝ᵥ (q ∘ p)) by dsimp [β]; ring]
    dsimp [w_OK]; rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
  have hquad : K z z - 2 * (w_OK ⬝ᵥ k_z) + w_OK ⬝ᵥ (K_S *ᵥ w_OK) =
      K z z - k_z ⬝ᵥ α + (1 - ones ⬝ᵥ α) ^ 2 / den := by
    have hKw : K_S *ᵥ w_OK = k_z + β • ones := by
      dsimp [w_OK, α, γ]; rw [Matrix.mulVec_add, Matrix.mulVec_smul, hK_S_mul, hK_S_mul]
    have hwKw : w_OK ⬝ᵥ (K_S *ᵥ w_OK) =
        α ⬝ᵥ k_z + β * (ones ⬝ᵥ α) + β * (γ ⬝ᵥ k_z) + β ^ 2 * den := by
      rw [hKw]; dsimp [w_OK, den]
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        dotProduct_comm α ones, dotProduct_comm γ ones]; ring
    have hwkz : w_OK ⬝ᵥ k_z = α ⬝ᵥ k_z + β * (γ ⬝ᵥ k_z) := by
      dsimp [w_OK]; rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
    have hβ : -β * (ones ⬝ᵥ α) + β ^ 2 * den + β * (ones ⬝ᵥ α) = (1 - ones ⬝ᵥ α) ^ 2 / den := by
      dsimp [β]; field_simp [hden_pos.ne']; ring
    rw [hwKw, hwkz, hγ_dot k_z, dotProduct_comm α k_z]; linarith [hβ]
  have hvar_eq : krigingVariance K_S (constDesign n) (σ ^ 2) (K z z) (fun _ ↦ 1) k_z =
      σ ^ 2 * (K z z - 2 * (w_OK ⬝ᵥ k_z) + w_OK ⬝ᵥ (K_S *ᵥ w_OK)) := by
    rw [krigingVariance_constDesign_gen hK_S (σ ^ 2) (K z z) k_z, hquad]
  have hbd := abs_sub_dotProduct_le_mul_sqrt_of_posSemidef hM hpsd p z w_OK
  change |q z - w_OK ⬝ᵥ (q ∘ p)| ≤ M * √(K z z - 2 * (w_OK ⬝ᵥ k_z) + w_OK ⬝ᵥ (K_S *ᵥ w_OK))
    at hbd
  rw [hmean, hvar_eq, Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ.le, ← mul_assoc,
    div_mul_cancel₀ M hσ.ne']; exact hbd

/-- **Pointwise RKHS error bound for ordinary kriging** for an element `f : H` of a complete real
scalar RKHS with kernel `K`. -/
theorem abs_sub_krigingMean_le {X H n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    {K : X → X → ℝ} (hker : ∀ x y : X, RKHS.kernel H x y 1 = K x y) (f : H)
    (p : n → X) (hK_S : (Matrix.of fun i j : n ↦ K (p i) (p j)).PosDef)
    {σ : ℝ} (hσ : 0 < σ) (z : X) :
    let K_S := Matrix.of fun i j : n ↦ K (p i) (p j); let k_z := fun i : n ↦ K z (p i)
    |f z - krigingMean K_S (constDesign n) (f ∘ p) (fun _ ↦ 1) k_z| ≤
      (‖f‖ / σ) * √(krigingVariance K_S (constDesign n) (σ ^ 2) (K z z) (fun _ ↦ 1) k_z) :=
  abs_sub_krigingMean_le_of_posSemidef (norm_nonneg f)
    (posSemidef_sub_outerKernel_of_rkhs hker f) p hK_S hσ z

/-- Monotonicity of predictive standard deviations: when `K` is positive semidefinite,
`K_S` is positive definite, `n` is nonempty, and `0 ≤ σ`,
`0 ≤ σ * √(K z z - k_z ⬝ᵥ (K_S⁻¹ *ᵥ k_z)) ≤
√(krigingVariance K_S (constDesign n) (σ ^ 2) (K z z) (fun _ ↦ 1) k_z)`. -/
theorem mul_sqrt_simpleKriging_le_sqrt_krigingVariance {X n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {K : X → X → ℝ} (hK : Matrix.PosSemidef K)
    (p : n → X) (hK_S : (Matrix.of fun i j : n ↦ K (p i) (p j)).PosDef)
    {σ : ℝ} (hσ : 0 ≤ σ) (z : X) :
    let K_S := Matrix.of fun i j : n ↦ K (p i) (p j); let k_z := fun i : n ↦ K z (p i)
    σ * √(K z z - k_z ⬝ᵥ (K_S⁻¹ *ᵥ k_z)) ≤
      √(krigingVariance K_S (constDesign n) (σ ^ 2) (K z z) (fun _ ↦ 1) k_z) := by
  dsimp only; let K_S := Matrix.of fun i j : n ↦ K (p i) (p j); let k_z := fun i : n ↦ K z (p i)
  have hsymm (i : n) : K (p i) z = K z (p i) := hK.isHermitian.apply z (p i)
  have hblock : (Matrix.fromBlocks K_S (Matrix.of fun i (_ : Fin 1) ↦ k_z i)
      (Matrix.of fun (_ : Fin 1) j ↦ k_z j) (Matrix.of fun (_ _ : Fin 1) ↦ K z z)).PosSemidef := by
    have heq : Matrix.fromBlocks K_S (Matrix.of fun i (_ : Fin 1) ↦ k_z i)
        (Matrix.of fun (_ : Fin 1) j ↦ k_z j) (Matrix.of fun (_ _ : Fin 1) ↦ K z z) =
        (Matrix.of K).submatrix (Sum.elim p (fun _ ↦ z)) (Sum.elim p (fun _ ↦ z)) := by
      ext (i | i) (j | j) <;> simp [k_z, K_S, hsymm]
    exact heq ▸ hK.submatrix (Sum.elim p (fun _ ↦ z))
  have hschur := schurComplement_nonneg_of_fromBlocks_posSemidef hK_S hblock
  have hden_pos : 0 < (fun _ : n ↦ (1 : ℝ)) ⬝ᵥ (K_S⁻¹ *ᵥ (fun _ ↦ 1)) :=
    hK_S.inv.dotProduct_mulVec_pos fun h0 ↦ let ⟨i₀⟩ := ‹Nonempty n›; one_ne_zero (congrFun h0 i₀)
  have hle : σ ^ 2 * (K z z - k_z ⬝ᵥ (K_S⁻¹ *ᵥ k_z)) ≤
      krigingVariance K_S (constDesign n) (σ ^ 2) (K z z) (fun _ ↦ 1) k_z := by
    rw [krigingVariance_constDesign_gen hK_S (σ ^ 2) (K z z) k_z]
    exact mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) hden_pos.le)) (sq_nonneg σ)
  have hvar_nn : 0 ≤ krigingVariance K_S (constDesign n) (σ ^ 2) (K z z) (fun _ ↦ 1) k_z :=
    (mul_nonneg (sq_nonneg σ) hschur).trans hle
  conv_lhs => rw [← Real.sqrt_sq hσ, ← Real.sqrt_mul (sq_nonneg σ)]
  exact (Real.sqrt_le_sqrt_iff hvar_nn).mpr hle

end PointwiseBounds

section LoewnerAndFiniteSum

/-- **Loewner transfer of RKHS norm bounds for anisotropic Gaussian RBF kernels**: if
`0 < φ₁ j ≤ φ₂ j` for all `j` and
`((M ^ 2) • TauCeti.positiveDefiniteKernelOperator (gaussianRBFKernel φ₁) -
RKHS.outerKernel ℝ q).PosSemidef`, then `q` satisfies the scaled Aronszajn bound against
`gaussianRBFKernel φ₂` with constant `M * √(∏ j, √(φ₂ j / φ₁ j))`. -/
theorem posSemidef_sub_outerKernel_of_le {ι : Type*} [Fintype ι] {φ₁ φ₂ : ι → ℝ}
    (hφ₁ : ∀ j, 0 < φ₁ j) (hle : ∀ j, φ₁ j ≤ φ₂ j)
    {q : (ι → ℝ) → ℝ} {M : ℝ}
    (hpsd : ((M ^ 2) • TauCeti.positiveDefiniteKernelOperator (gaussianRBFKernel φ₁) -
      RKHS.outerKernel ℝ q).PosSemidef) :
    (((M * √(∏ j : ι, √(φ₂ j / φ₁ j))) ^ 2) •
      TauCeti.positiveDefiniteKernelOperator (gaussianRBFKernel φ₂) -
      RKHS.outerKernel ℝ q).PosSemidef := by
  set C : ℝ := ∏ j : ι, √(φ₂ j / φ₁ j)
  have hC_sq : (M * √C) ^ 2 = M ^ 2 * C := by
    rw [mul_pow, Real.sq_sqrt (Finset.prod_nonneg fun _ _ ↦ Real.sqrt_nonneg _)]
  have hloew : Matrix.PosSemidef (M ^ 2 • (C • gaussianRBFKernel φ₂ - gaussianRBFKernel φ₁)) :=
    (posSemidef_sub_gaussianRBFKernel_of_le hφ₁ hle).smul (sq_nonneg M)
  have hscal := (posSemidef_smul_positiveDefiniteKernelOperator_sub_outerKernel_iff
    (gaussianRBFKernel φ₁) q (M ^ 2)).mp hpsd
  have heq : Matrix.of ((M * √C) ^ 2 • gaussianRBFKernel φ₂ - fun x y ↦ q x * q y) =
      Matrix.of (M ^ 2 • (C • gaussianRBFKernel φ₂ - gaussianRBFKernel φ₁)) +
        Matrix.of (M ^ 2 • gaussianRBFKernel φ₁ - fun x y ↦ q x * q y) := by
    ext x y
    change (M * √C) ^ 2 * gaussianRBFKernel φ₂ x y - q x * q y =
      M ^ 2 * (C * gaussianRBFKernel φ₂ x y - gaussianRBFKernel φ₁ x y) +
        (M ^ 2 * gaussianRBFKernel φ₁ x y - q x * q y)
    rw [hC_sq]; ring
  exact (posSemidef_smul_positiveDefiniteKernelOperator_sub_outerKernel_iff
    (gaussianRBFKernel φ₂) q ((M * √C) ^ 2)).mpr (show Matrix.PosSemidef
      (Matrix.of ((M * √C) ^ 2 • gaussianRBFKernel φ₂ - fun x y ↦ q x * q y)) from
      heq ▸ hloew.add hscal)

private lemma cauchySchwarz_positiveDefiniteKernelFinsuppForm {X : Type*} {K : X → X → ℝ}
    (hK : Matrix.PosSemidef K) (v w : X →₀ ℝ) :
    (TauCeti.positiveDefiniteKernelFinsuppForm K v w) ^ 2 ≤
      TauCeti.positiveDefiniteKernelFinsuppForm K v v *
        TauCeti.positiveDefiniteKernelFinsuppForm K w w := by
  set B := TauCeti.positiveDefiniteKernelFinsuppForm K
  have hsymm (a b : X →₀ ℝ) : B a b = B b a := by
    simpa only [starRingEnd_apply, star_trivial] using
      TauCeti.positiveDefiniteKernelFinsuppForm_conj_symm hK a b
  have hnn (a : X →₀ ℝ) : 0 ≤ B a a := TauCeti.positiveDefiniteKernelFinsuppForm_self_nonneg hK a
  have hexp (t : ℝ) : 0 ≤ t ^ 2 * B v v + 2 * t * B v w + B w w := by
    have h0 := hnn (t • v + w)
    simp only [B, TauCeti.positiveDefiniteKernelFinsuppForm_add_left,
      TauCeti.positiveDefiniteKernelFinsuppForm_add_right,
      TauCeti.positiveDefiniteKernelFinsuppForm_smul_left,
      TauCeti.positiveDefiniteKernelFinsuppForm_smul_right, starRingEnd_apply, star_trivial] at h0
    rw [show TauCeti.positiveDefiniteKernelFinsuppForm K w v =
      TauCeti.positiveDefiniteKernelFinsuppForm K v w from hsymm w v] at h0
    linarith
  rcases eq_or_lt_of_le (hnn v) with hv0 | hv_pos
  · have hvw0 : B v w = 0 := by
      by_contra hne
      have hbig : 0 ≤ 2 * (-(B w w + 1) / (2 * B v w)) * B v w + B w w := by
        simpa [← hv0] using hexp (-(B w w + 1) / (2 * B v w))
      have hval : 2 * (-(B w w + 1) / (2 * B v w)) * B v w + B w w = -1 := by
        field_simp [hne]; ring
      linarith
    rw [hvw0, ← hv0]; norm_num
  · have hdisc := hexp (-(B v w) / B v v)
    have hsimp : (-(B v w) / B v v) ^ 2 * B v v + 2 * (-(B v w) / B v v) * B v w + B w w =
        (B v v * B w w - (B v w) ^ 2) / B v v := by field_simp [hv_pos.ne']; ring
    rw [hsimp, div_nonneg_iff] at hdisc; rcases hdisc with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith

private lemma positiveDefiniteKernelFinsuppForm_sum_single_left {X I : Type*} (K : X → X → ℝ)
    (s : Finset I) (z₀ : I → X) (α : I → ℝ) (u : X →₀ ℝ) :
    TauCeti.positiveDefiniteKernelFinsuppForm K (∑ i ∈ s, Finsupp.single (z₀ i) (α i)) u =
      ∑ i ∈ s, α i * TauCeti.positiveDefiniteKernelFinsuppForm K (Finsupp.single (z₀ i) 1) u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
    rw [Finset.sum_insert his, Finset.sum_insert his,
      TauCeti.positiveDefiniteKernelFinsuppForm_add_left, ih, ← Finsupp.smul_single_one,
      TauCeti.positiveDefiniteKernelFinsuppForm_smul_left, starRingEnd_apply, star_trivial]

private lemma positiveDefiniteKernelFinsuppForm_sum_single_right {X I : Type*} (K : X → X → ℝ)
    (s : Finset I) (z₀ : I → X) (α : I → ℝ) (u : X →₀ ℝ) :
    TauCeti.positiveDefiniteKernelFinsuppForm K u (∑ i ∈ s, Finsupp.single (z₀ i) (α i)) =
      ∑ i ∈ s, α i * TauCeti.positiveDefiniteKernelFinsuppForm K u (Finsupp.single (z₀ i) 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
    rw [Finset.sum_insert his, Finset.sum_insert his,
      TauCeti.positiveDefiniteKernelFinsuppForm_add_right, ih, ← Finsupp.smul_single_one,
      TauCeti.positiveDefiniteKernelFinsuppForm_smul_right]

/-- **Explicit RKHS norm bound for finite kernel combinations**: if `K : X → X → ℝ` is positive
semidefinite and $q(z) = \sum_{i \in I} \alpha_i K(z, z_{0, i})$ with
$\sum_{i, j \in I} \alpha_i K(z_{0, i}, z_{0, j}) \alpha_j \le M^2$, then
`((M ^ 2) • TauCeti.positiveDefiniteKernelOperator K - RKHS.outerKernel ℝ q).PosSemidef`. -/
theorem posSemidef_sub_outerKernel_sum {X I : Type*} [Fintype I] {K : X → X → ℝ}
    (hK : Matrix.PosSemidef K) (z₀ : I → X) (α : I → ℝ) {q : X → ℝ}
    (hq : ∀ z : X, q z = ∑ i : I, α i * K z (z₀ i))
    {M : ℝ} (hnorm : ∑ i : I, ∑ j : I, α i * K (z₀ i) (z₀ j) * α j ≤ M ^ 2) :
    ((M ^ 2) • TauCeti.positiveDefiniteKernelOperator K - RKHS.outerKernel ℝ q).PosSemidef := by
  classical
  refine (posSemidef_smul_positiveDefiniteKernelOperator_sub_outerKernel_iff K q (M ^ 2)).mpr
    ⟨?_, fun v ↦ ?_⟩
  · ext x y
    change (M ^ 2 • K - fun x y ↦ q x * q y) y x = (M ^ 2 • K - fun x y ↦ q x * q y) x y
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [show K y x = K x y by simpa using hK.isHermitian.apply x y, mul_comm (q y) (q x)]
  · let w : X →₀ ℝ := ∑ i : I, Finsupp.single (z₀ i) (α i)
    have hBvv : TauCeti.positiveDefiniteKernelFinsuppForm K v v =
        v.sum fun x vx ↦ v.sum fun y vy ↦ vx * K x y * vy := by
      simp only [TauCeti.positiveDefiniteKernelFinsuppForm_def, starRingEnd_apply, star_trivial]
      exact Finsupp.sum_congr fun x _ ↦ Finsupp.sum_congr fun y _ ↦ by ring
    have hBww : TauCeti.positiveDefiniteKernelFinsuppForm K w w =
        ∑ i : I, ∑ j : I, α i * K (z₀ i) (z₀ j) * α j := by
      rw [positiveDefiniteKernelFinsuppForm_sum_single_left]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [positiveDefiniteKernelFinsuppForm_sum_single_right, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        simp only [TauCeti.positiveDefiniteKernelFinsuppForm_single_single, map_one, one_mul]; ring
    have hBvw : TauCeti.positiveDefiniteKernelFinsuppForm K v w = v.sum fun x vx ↦ vx * q x := by
      have hsingle (i : I) : TauCeti.positiveDefiniteKernelFinsuppForm K v
          (Finsupp.single (z₀ i) 1) = v.sum fun x vx ↦ vx * K x (z₀ i) := by
        simp [TauCeti.positiveDefiniteKernelFinsuppForm_def]
      rw [positiveDefiniteKernelFinsuppForm_sum_single_right]
      simp_rw [hsingle, Finsupp.sum, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [hq x, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hmain : (v.sum fun x vx ↦ vx * q x) ^ 2 ≤
        M ^ 2 * (v.sum fun x vx ↦ v.sum fun y vy ↦ vx * K x y * vy) := by
      rw [← hBvw, ← hBvv]
      have hBvv_nn := TauCeti.positiveDefiniteKernelFinsuppForm_self_nonneg hK v
      exact (cauchySchwarz_positiveDefiniteKernelFinsuppForm hK v w).trans
        (by rw [mul_comm, hBww]; exact mul_le_mul_of_nonneg_right hnorm hBvv_nn)
    have hsplit : (v.sum fun x vx ↦ v.sum fun y vy ↦
        star vx * ((M ^ 2 • K - fun x y ↦ q x * q y) x y) * vy) =
        M ^ 2 * (v.sum fun x vx ↦ v.sum fun y vy ↦ vx * K x y * vy) -
          (v.sum fun x vx ↦ vx * q x) ^ 2 := by
      simp only [star_trivial, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, sub_mul,
        Finsupp.sum, Finset.sum_sub_distrib, sq]
      rw [Finset.sum_mul, Finset.mul_sum]; congr 1
      · refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ by ring
      · refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ by ring
    rw [hsplit, sub_nonneg]; exact hmain

end LoewnerAndFiniteSum

/-! ### 3. Bull's uniform expected improvement inequalities -/

section UniformExpectedImprovement

/-- **Bull's scalar uniform expected improvement upper bound**: whenever `0 ≤ s`, `0 ≤ C`, and
`|f_z - m| ≤ C * s`,
$\max(y_{\mathrm{target}} - f_z, 0) \le \Gamma(C)\,\mathrm{EI}(y_{\mathrm{target}}, m, s)$. -/
theorem max_sub_le_bullEIRatio_mul_expectedImprovement {yTarget f_z m s C : ℝ} (hs : 0 ≤ s)
    (hC : 0 ≤ C) (hbound : |f_z - m| ≤ C * s) :
    max (yTarget - f_z) 0 ≤ bullEIRatio C * expectedImprovement yTarget m s := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · rw [expectedImprovement_zero, show f_z = m from sub_eq_zero.mp
      (abs_nonpos_iff.mp (by simpa using hbound))]
    exact le_mul_of_one_le_left (le_max_right _ _) (one_le_bullEIRatio hC)
  · have hm_le : m - f_z ≤ C * s := by linarith [(abs_le.mp hbound).1]
    have htu : (yTarget - f_z) / s - C ≤ standardizedImprovement yTarget m s := by
      rw [standardizedImprovement_def, div_sub' hs_pos.ne']
      exact div_le_div_of_nonneg_right (by linarith) hs_pos.le
    have hmul := mul_le_mul_of_nonneg_left
      (max_le_bullEIRatio_mul_unitExpectedImprovement hC htu) hs_pos.le
    rwa [mul_max_of_nonneg _ _ hs_pos.le, mul_div_cancel₀ _ hs_pos.ne', mul_zero,
      mul_left_comm, ← expectedImprovement_eq_mul_unitExpectedImprovement hs_pos] at hmul

/-- **Bull's scalar uniform expected improvement lower bound**: whenever `0 ≤ s`,
`|f_z - m| ≤ C * s`, and `f_z ≤ yTarget`,
$\psi_{\mathrm{EI}}(-C) \cdot s \le \mathrm{EI}(y_{\mathrm{target}}, m, s)$. -/
theorem unitExpectedImprovement_neg_mul_le_expectedImprovement {yTarget f_z m s C : ℝ}
    (hs : 0 ≤ s) (hbound : |f_z - m| ≤ C * s) (hy : f_z ≤ yTarget) :
    unitExpectedImprovement (-C) * s ≤ expectedImprovement yTarget m s := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · simp [expectedImprovement_zero]
  · have hfm : -(C * s) ≤ f_z - m := (abs_le.mp hbound).1
    have hle_arg : -C ≤ standardizedImprovement yTarget m s := by
      rw [standardizedImprovement_def, le_div_iff₀ hs_pos]; linarith
    rw [expectedImprovement_eq_mul_unitExpectedImprovement hs_pos, mul_comm _ s]
    exact mul_le_mul_of_nonneg_left (unitExpectedImprovement_mono hle_arg) hs_pos.le

private lemma div_le_div_of_nonneg_of_pos {a b c d : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hc : 0 < c) (hcd : c ≤ d) : a / d ≤ b / c :=
  (div_le_div_of_nonneg_left ha hc hcd).trans (div_le_div_of_nonneg_right hab hc.le)

private lemma kriging_uniform_err_le {X n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {K : X → X → ℝ} {q : X → ℝ} {M M_bar : ℝ} (hM : 0 ≤ M) (hM_bar : M ≤ M_bar)
    (hpsd : ((M ^ 2) • TauCeti.positiveDefiniteKernelOperator K - RKHS.outerKernel ℝ q).PosSemidef)
    (p : n → X) (hK_S : (Matrix.of fun i j : n ↦ K (p i) (p j)).PosDef)
    {σ_lo σ : ℝ} (hσ_lo : 0 < σ_lo) (hσ : σ_lo ≤ σ) (z : X) :
    let K_S := Matrix.of fun i j : n ↦ K (p i) (p j); let k_z := fun i : n ↦ K z (p i)
    |q z - krigingMean K_S (constDesign n) (q ∘ p) (fun _ ↦ 1) k_z| ≤
      (M_bar / σ_lo) * √(krigingVariance K_S (constDesign n) (σ ^ 2) (K z z) (fun _ ↦ 1) k_z) :=
  (abs_sub_krigingMean_le_of_posSemidef hM hpsd p hK_S (hσ_lo.trans_le hσ) z).trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_of_pos hM hM_bar hσ_lo hσ)
      (Real.sqrt_nonneg _))

private lemma simpleKriging_uniform_err_le {X n : Type*} [Fintype n] [DecidableEq n]
    {K : X → X → ℝ} {q : X → ℝ} {M M_bar : ℝ} (hM : 0 ≤ M) (hM_bar : M ≤ M_bar)
    (hpsd : ((M ^ 2) • TauCeti.positiveDefiniteKernelOperator K - RKHS.outerKernel ℝ q).PosSemidef)
    (p : n → X) (hK_S : (Matrix.of fun i j : n ↦ K (p i) (p j)).PosDef)
    {σ_lo σ : ℝ} (hσ_lo : 0 < σ_lo) (hσ : σ_lo ≤ σ) (z : X) :
    let K_S := Matrix.of fun i j : n ↦ K (p i) (p j); let k_z := fun i : n ↦ K z (p i)
    |q z - simpleKrigingMean K_S k_z (q ∘ p) 0| ≤
      (M_bar / σ_lo) * (σ * √(K z z - k_z ⬝ᵥ (K_S⁻¹ *ᵥ k_z))) :=
  (abs_sub_simpleKrigingMean_le_of_posSemidef hM hpsd p hK_S (hσ_lo.trans_le hσ) z).trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_of_pos hM hM_bar hσ_lo hσ)
      (mul_nonneg (hσ_lo.trans_le hσ).le (Real.sqrt_nonneg _)))

/-- **Bull's uniform expected improvement upper bound for ordinary kriging** from Aronszajn's
positive-semidefinite condition. -/
theorem max_sub_le_bullEIRatio_mul_expectedImprovement_kriging_of_posSemidef {X n : Type*}
    [Fintype n] [DecidableEq n] [Nonempty n] {K : X → X → ℝ} {q : X → ℝ} {M M_bar : ℝ}
    (hM : 0 ≤ M) (hM_bar : M ≤ M_bar) (hpsd : ((M ^ 2) • TauCeti.positiveDefiniteKernelOperator K -
      RKHS.outerKernel ℝ q).PosSemidef) (p : n → X)
    (hK_S : (Matrix.of fun i j : n ↦ K (p i) (p j)).PosDef) {σ_lo σ : ℝ} (hσ_lo : 0 < σ_lo)
    (hσ : σ_lo ≤ σ) (yTarget : ℝ) (z : X) :
    let K_S := Matrix.of fun i j : n ↦ K (p i) (p j); let k_z := fun i : n ↦ K z (p i)
    max (yTarget - q z) 0 ≤ bullEIRatio (M_bar / σ_lo) * expectedImprovement yTarget
      (krigingMean K_S (constDesign n) (q ∘ p) (fun _ ↦ 1) k_z)
      (√(krigingVariance K_S (constDesign n) (σ ^ 2) (K z z) (fun _ ↦ 1) k_z)) :=
  max_sub_le_bullEIRatio_mul_expectedImprovement (Real.sqrt_nonneg _)
    (div_nonneg (hM.trans hM_bar) hσ_lo.le)
    (kriging_uniform_err_le hM hM_bar hpsd p hK_S hσ_lo hσ z)

/-- **Bull's uniform expected improvement lower bound for ordinary kriging** from Aronszajn's
positive-semidefinite condition when `q z ≤ yTarget`. -/
theorem unitExpectedImprovement_neg_mul_le_kriging_of_posSemidef {X n : Type*} [Fintype n]
    [DecidableEq n] [Nonempty n] {K : X → X → ℝ} {q : X → ℝ} {M M_bar : ℝ} (hM : 0 ≤ M)
    (hM_bar : M ≤ M_bar) (hpsd : ((M ^ 2) • TauCeti.positiveDefiniteKernelOperator K -
      RKHS.outerKernel ℝ q).PosSemidef) (p : n → X)
    (hK_S : (Matrix.of fun i j : n ↦ K (p i) (p j)).PosDef) {σ_lo σ : ℝ} (hσ_lo : 0 < σ_lo)
    (hσ : σ_lo ≤ σ) {yTarget : ℝ} {z : X} (hy : q z ≤ yTarget) :
    let K_S := Matrix.of fun i j : n ↦ K (p i) (p j); let k_z := fun i : n ↦ K z (p i)
    let s := √(krigingVariance K_S (constDesign n) (σ ^ 2) (K z z) (fun _ ↦ 1) k_z)
    unitExpectedImprovement (-(M_bar / σ_lo)) * s ≤ expectedImprovement yTarget
      (krigingMean K_S (constDesign n) (q ∘ p) (fun _ ↦ 1) k_z) s :=
  unitExpectedImprovement_neg_mul_le_expectedImprovement (Real.sqrt_nonneg _)
    (kriging_uniform_err_le hM hM_bar hpsd p hK_S hσ_lo hσ z) hy

/-- **Bull's uniform expected improvement upper bound for ordinary kriging** for `f : H` in a
complete real scalar RKHS with kernel `K`. -/
theorem max_sub_le_bullEIRatio_mul_expectedImprovement_kriging {X H n : Type*} [Fintype n]
    [DecidableEq n] [Nonempty n] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X ℝ] {K : X → X → ℝ} (hker : ∀ x y : X, RKHS.kernel H x y 1 = K x y) {f : H}
    {M_bar : ℝ} (hM_bar : ‖f‖ ≤ M_bar) (p : n → X)
    (hK_S : (Matrix.of fun i j : n ↦ K (p i) (p j)).PosDef) {σ_lo σ : ℝ} (hσ_lo : 0 < σ_lo)
    (hσ : σ_lo ≤ σ) (yTarget : ℝ) (z : X) :
    let K_S := Matrix.of fun i j : n ↦ K (p i) (p j); let k_z := fun i : n ↦ K z (p i)
    max (yTarget - f z) 0 ≤ bullEIRatio (M_bar / σ_lo) * expectedImprovement yTarget
      (krigingMean K_S (constDesign n) (f ∘ p) (fun _ ↦ 1) k_z)
      (√(krigingVariance K_S (constDesign n) (σ ^ 2) (K z z) (fun _ ↦ 1) k_z)) :=
  max_sub_le_bullEIRatio_mul_expectedImprovement_kriging_of_posSemidef (norm_nonneg f) hM_bar
    (posSemidef_sub_outerKernel_of_rkhs hker f) p hK_S hσ_lo hσ yTarget z

/-- **Bull's uniform expected improvement lower bound for ordinary kriging** for `f : H` in a
complete real scalar RKHS with kernel `K` when `f z ≤ yTarget`. -/
theorem unitExpectedImprovement_neg_mul_le_kriging {X H n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    {K : X → X → ℝ} (hker : ∀ x y : X, RKHS.kernel H x y 1 = K x y) {f : H} {M_bar : ℝ}
    (hM_bar : ‖f‖ ≤ M_bar) (p : n → X) (hK_S : (Matrix.of fun i j : n ↦ K (p i) (p j)).PosDef)
    {σ_lo σ : ℝ} (hσ_lo : 0 < σ_lo) (hσ : σ_lo ≤ σ) {yTarget : ℝ} {z : X} (hy : f z ≤ yTarget) :
    let K_S := Matrix.of fun i j : n ↦ K (p i) (p j); let k_z := fun i : n ↦ K z (p i)
    let s := √(krigingVariance K_S (constDesign n) (σ ^ 2) (K z z) (fun _ ↦ 1) k_z)
    unitExpectedImprovement (-(M_bar / σ_lo)) * s ≤ expectedImprovement yTarget
      (krigingMean K_S (constDesign n) (f ∘ p) (fun _ ↦ 1) k_z) s :=
  unitExpectedImprovement_neg_mul_le_kriging_of_posSemidef (norm_nonneg f) hM_bar
    (posSemidef_sub_outerKernel_of_rkhs hker f) p hK_S hσ_lo hσ hy

/-- **Bull's uniform expected improvement upper bound for simple kriging** from Aronszajn's
positive-semidefinite condition (valid for arbitrary finite `n`, including empty designs). -/
theorem max_sub_le_bullEIRatio_mul_expectedImprovement_simpleKriging_of_posSemidef {X n : Type*}
    [Fintype n] [DecidableEq n] {K : X → X → ℝ} {q : X → ℝ} {M M_bar : ℝ} (hM : 0 ≤ M)
    (hM_bar : M ≤ M_bar) (hpsd : ((M ^ 2) • TauCeti.positiveDefiniteKernelOperator K -
      RKHS.outerKernel ℝ q).PosSemidef) (p : n → X)
    (hK_S : (Matrix.of fun i j : n ↦ K (p i) (p j)).PosDef) {σ_lo σ : ℝ} (hσ_lo : 0 < σ_lo)
    (hσ : σ_lo ≤ σ) (yTarget : ℝ) (z : X) :
    let K_S := Matrix.of fun i j : n ↦ K (p i) (p j); let k_z := fun i : n ↦ K z (p i)
    max (yTarget - q z) 0 ≤ bullEIRatio (M_bar / σ_lo) * expectedImprovement yTarget
      (simpleKrigingMean K_S k_z (q ∘ p) 0) (σ * √(K z z - k_z ⬝ᵥ (K_S⁻¹ *ᵥ k_z))) :=
  max_sub_le_bullEIRatio_mul_expectedImprovement
    (mul_nonneg (hσ_lo.trans_le hσ).le (Real.sqrt_nonneg _))
    (div_nonneg (hM.trans hM_bar) hσ_lo.le)
    (simpleKriging_uniform_err_le hM hM_bar hpsd p hK_S hσ_lo hσ z)

/-- **Bull's uniform expected improvement lower bound for simple kriging** from Aronszajn's
positive-semidefinite condition when `q z ≤ yTarget`. -/
theorem unitExpectedImprovement_neg_mul_le_simpleKriging_of_posSemidef {X n : Type*} [Fintype n]
    [DecidableEq n] {K : X → X → ℝ} {q : X → ℝ} {M M_bar : ℝ} (hM : 0 ≤ M) (hM_bar : M ≤ M_bar)
    (hpsd : ((M ^ 2) • TauCeti.positiveDefiniteKernelOperator K -
      RKHS.outerKernel ℝ q).PosSemidef) (p : n → X)
    (hK_S : (Matrix.of fun i j : n ↦ K (p i) (p j)).PosDef) {σ_lo σ : ℝ} (hσ_lo : 0 < σ_lo)
    (hσ : σ_lo ≤ σ) {yTarget : ℝ} {z : X} (hy : q z ≤ yTarget) :
    let K_S := Matrix.of fun i j : n ↦ K (p i) (p j); let k_z := fun i : n ↦ K z (p i)
    let s := σ * √(K z z - k_z ⬝ᵥ (K_S⁻¹ *ᵥ k_z))
    unitExpectedImprovement (-(M_bar / σ_lo)) * s ≤
      expectedImprovement yTarget (simpleKrigingMean K_S k_z (q ∘ p) 0) s :=
  unitExpectedImprovement_neg_mul_le_expectedImprovement
    (mul_nonneg (hσ_lo.trans_le hσ).le (Real.sqrt_nonneg _))
    (simpleKriging_uniform_err_le hM hM_bar hpsd p hK_S hσ_lo hσ z) hy

/-- **Bull's uniform expected improvement upper bound for simple kriging** for `f : H` in a
complete real scalar RKHS with kernel `K`. -/
theorem max_sub_le_bullEIRatio_mul_expectedImprovement_simpleKriging {X H n : Type*} [Fintype n]
    [DecidableEq n] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    {K : X → X → ℝ} (hker : ∀ x y : X, RKHS.kernel H x y 1 = K x y) {f : H} {M_bar : ℝ}
    (hM_bar : ‖f‖ ≤ M_bar) (p : n → X) (hK_S : (Matrix.of fun i j : n ↦ K (p i) (p j)).PosDef)
    {σ_lo σ : ℝ} (hσ_lo : 0 < σ_lo) (hσ : σ_lo ≤ σ) (yTarget : ℝ) (z : X) :
    let K_S := Matrix.of fun i j : n ↦ K (p i) (p j); let k_z := fun i : n ↦ K z (p i)
    max (yTarget - f z) 0 ≤ bullEIRatio (M_bar / σ_lo) * expectedImprovement yTarget
      (simpleKrigingMean K_S k_z (f ∘ p) 0) (σ * √(K z z - k_z ⬝ᵥ (K_S⁻¹ *ᵥ k_z))) :=
  max_sub_le_bullEIRatio_mul_expectedImprovement_simpleKriging_of_posSemidef (norm_nonneg f)
    hM_bar (posSemidef_sub_outerKernel_of_rkhs hker f) p hK_S hσ_lo hσ yTarget z

/-- **Bull's uniform expected improvement lower bound for simple kriging** for `f : H` in a
complete real scalar RKHS with kernel `K` when `f z ≤ yTarget`. -/
theorem unitExpectedImprovement_neg_mul_le_simpleKriging {X H n : Type*} [Fintype n] [DecidableEq n]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    {K : X → X → ℝ} (hker : ∀ x y : X, RKHS.kernel H x y 1 = K x y) {f : H} {M_bar : ℝ}
    (hM_bar : ‖f‖ ≤ M_bar) (p : n → X) (hK_S : (Matrix.of fun i j : n ↦ K (p i) (p j)).PosDef)
    {σ_lo σ : ℝ} (hσ_lo : 0 < σ_lo) (hσ : σ_lo ≤ σ) {yTarget : ℝ} {z : X} (hy : f z ≤ yTarget) :
    let K_S := Matrix.of fun i j : n ↦ K (p i) (p j); let k_z := fun i : n ↦ K z (p i)
    let s := σ * √(K z z - k_z ⬝ᵥ (K_S⁻¹ *ᵥ k_z))
    unitExpectedImprovement (-(M_bar / σ_lo)) * s ≤
      expectedImprovement yTarget (simpleKrigingMean K_S k_z (f ∘ p) 0) s :=
  unitExpectedImprovement_neg_mul_le_simpleKriging_of_posSemidef
    (norm_nonneg f) hM_bar (posSemidef_sub_outerKernel_of_rkhs hker f) p hK_S hσ_lo hσ hy

end UniformExpectedImprovement

/-! ### 4. Nontrivial `Fin 2` witness -/

section FinTwoWitness

/-- Concrete nontrivial two-node witness on `Fin 2` with an anisotropic Gaussian RBF kernel
verifying strict variance positivity, Loewner RKHS transfer, strictly nonzero pointwise prediction
error, pointwise simple and ordinary kriging RKHS error bounds, and Bull's upper and lower
expected improvement inequalities with `M > 0`. -/
theorem exists_nontrivial_rkhs_bull_witness :
    let φ₁ : Fin 1 → ℝ := fun _ ↦ 1
    let φ₂ : Fin 1 → ℝ := fun _ ↦ 4
    let p : Fin 2 → (Fin 1 → ℝ) := ![fun _ ↦ 0, fun _ ↦ 1]
    let z : Fin 1 → ℝ := fun _ ↦ 2
    let q : (Fin 1 → ℝ) → ℝ := fun x ↦ gaussianRBFKernel φ₁ x z
    let K_S : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ gaussianRBFKernel φ₁ (p i) (p j)
    let k_z : Fin 2 → ℝ := fun i ↦ gaussianRBFKernel φ₁ z (p i)
    let mSK : ℝ := simpleKrigingMean K_S k_z (q ∘ p) 0
    let sSK : ℝ := simpleKrigingStd K_S k_z 1
    let mOK : ℝ := krigingMean K_S (constDesign (Fin 2)) (q ∘ p) (fun _ ↦ 1) k_z
    let sOK : ℝ := √(krigingVariance K_S (constDesign (Fin 2)) 1 1 (fun _ ↦ 1) k_z)
    let M : ℝ := 1
    let yTarget : ℝ := 2
    0 < M ∧
      ((M ^ 2) • TauCeti.positiveDefiniteKernelOperator (gaussianRBFKernel φ₁) -
        RKHS.outerKernel ℝ q).PosSemidef ∧
      (((M * √(∏ j : Fin 1, √(φ₂ j / φ₁ j))) ^ 2) •
        TauCeti.positiveDefiniteKernelOperator (gaussianRBFKernel φ₂) -
        RKHS.outerKernel ℝ q).PosSemidef ∧
      K_S.PosDef ∧
      0 < sSK ∧ sSK ≤ sOK ∧
      0 < |q z - mSK| ∧
      |q z - mSK| ≤ M * sSK ∧
      |q z - mOK| ≤ M * sOK ∧
      0 < max (yTarget - q z) 0 ∧
      max (yTarget - q z) 0 ≤ bullEIRatio M * expectedImprovement yTarget mOK sOK ∧
      unitExpectedImprovement (-M) * sOK ≤ expectedImprovement yTarget mOK sOK := by
  extract_lets φ₁ φ₂ p z q K_S k_z mSK sSK mOK sOK M yTarget
  have hK1_psd := posSemidef_gaussianRBFKernel (φ := φ₁) (fun _ ↦ zero_le_one)
  have hpsd₁ : ((M ^ 2) • TauCeti.positiveDefiniteKernelOperator (gaussianRBFKernel φ₁) -
      RKHS.outerKernel ℝ q).PosSemidef :=
    posSemidef_sub_outerKernel_sum hK1_psd (fun _ : Fin 1 ↦ z) (fun _ : Fin 1 ↦ 1)
      (fun x ↦ by simp [q]) (by simp [gaussianRBFKernel_self, M])
  have hp_inj : Function.Injective p := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> try rfl
    all_goals exact absurd (congrFun hij 0) (by norm_num [p])
  have hK_S : K_S.PosDef := posDef_gaussianRBFKernel_submatrix (fun _ ↦ zero_lt_one) hp_inj
  have haug_inj : Function.Injective (Sum.elim p (fun _ : Fin 1 ↦ z)) := by
    rintro (i | i) (j | j) hab
    · exact congrArg Sum.inl (hp_inj hab)
    · exact absurd (congrFun hab 0) (by fin_cases i <;> norm_num [p, z])
    · exact absurd (congrFun hab 0) (by fin_cases j <;> norm_num [p, z])
    · exact congrArg Sum.inr (Subsingleton.elim i j)
  have hB : (Matrix.fromBlocks K_S (Matrix.replicateCol (Fin 1) k_z)
      (Matrix.replicateRow (Fin 1) k_z) (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef := by
    have heq : (Matrix.of fun i j : Fin 2 ⊕ Fin 1 ↦
        gaussianRBFKernel φ₁ (Sum.elim p (fun _ ↦ z) i) (Sum.elim p (fun _ ↦ z) j)) =
        Matrix.fromBlocks K_S (Matrix.replicateCol (Fin 1) k_z)
          (Matrix.replicateRow (Fin 1) k_z) (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext (i | i) (j | j)
      · rfl
      · simp [k_z, gaussianRBFKernel_symm]
      · simp [k_z]
      · fin_cases i; fin_cases j; simp [gaussianRBFKernel_self]
    exact heq ▸ posDef_gaussianRBFKernel_submatrix (φ := φ₁) (fun _ ↦ zero_lt_one) haug_inj
  have hsSK_var_pos := simpleKrigingVar_pos_of_fromBlocks_posDef hB zero_lt_one
  have hsSK_pos : 0 < sSK := by
    dsimp [sSK]; rw [simpleKrigingStd_def, one_mul, Real.sqrt_pos]
    simpa [simpleKrigingVar_def] using hsSK_var_pos
  have hqz : q z = 1 := gaussianRBFKernel_self φ₁ z
  have herr_SK_eq : q z - mSK = simpleKrigingVar K_S k_z 1 := by
    have hqp : q ∘ p = k_z := funext fun i ↦ by simp [q, k_z, gaussianRBFKernel_symm]
    rw [show mSK = simpleKrigingMean K_S k_z (q ∘ p) 0 from rfl, simpleKrigingMean_def,
      simpleKrigingVar_def, hqz, hqp, zero_smul, sub_zero, zero_add, one_mul]
  have hbull_upper := max_sub_le_bullEIRatio_mul_expectedImprovement_kriging_of_posSemidef
    zero_le_one le_rfl hpsd₁ p hK_S zero_lt_one le_rfl yTarget z
  have hbull_lower := unitExpectedImprovement_neg_mul_le_kriging_of_posSemidef
    zero_le_one le_rfl hpsd₁ p hK_S zero_lt_one le_rfl (yTarget := yTarget) (by rw [hqz]; norm_num)
  simp only [div_one, one_pow, gaussianRBFKernel_self] at hbull_upper hbull_lower
  exact ⟨zero_lt_one, hpsd₁, posSemidef_sub_outerKernel_of_le (φ₂ := φ₂) (fun _ ↦ zero_lt_one)
    (fun _ ↦ by norm_num [φ₁, φ₂]) hpsd₁, hK_S, hsSK_pos,
    (by simpa [sSK, sOK, simpleKrigingStd_def, gaussianRBFKernel_self] using
          mul_sqrt_simpleKriging_le_sqrt_krigingVariance hK1_psd p hK_S zero_le_one z),
    (by rw [herr_SK_eq, abs_of_pos hsSK_var_pos]; exact hsSK_var_pos),
    (by simpa [M, mSK, sSK] using abs_sub_simpleKrigingMean_le_simpleKrigingStd_of_posSemidef
          zero_le_one hpsd₁ p hK_S zero_lt_one (gaussianRBFKernel_self φ₁ z)),
    (by simpa [M, mOK, sOK, gaussianRBFKernel_self] using
          abs_sub_krigingMean_le_of_posSemidef zero_le_one hpsd₁ p hK_S zero_lt_one z),
    (by rw [hqz]; norm_num [yTarget]), hbull_upper, hbull_lower⟩

end FinTwoWitness

end ProbabilityTheory
