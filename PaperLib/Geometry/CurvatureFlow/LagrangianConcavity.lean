module

public import PaperLib.Geometry.CurvatureFlow.LagrangianPotential

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Ellipticity, Uniform Parabolicity, and Spectral Concavity of the Lagrangian Hessian Angle

This module establishes Loewner ellipticity, operator-norm and entrywise uniform parabolicity,
positive-semidefinite spectral concavity, and $2 \times 2$ sharpness witnesses under standard Lean
axioms for `CurvatureFlow.lagrangianHessianAngle`:

1. **Loewner monotonicity and degenerate ellipticity**: $\Theta(M) \le \Theta(N)$ whenever
   symmetric matrices satisfy $M \le N$, yielding `TauCeti.PDE.IsDegenerateEllipticOn` for
   $(t, x, r, p, M) \mapsto \Theta(M) - \Theta_0$ and $\Theta(M)$.
2. **Uniform parabolicity**: operator-norm bound $\lVert M \xi \rVert_2 \le \Lambda
   \lVert \xi \rVert_2$ implies
   `IsUniformlyParabolicMatrix ((1 + Λ ^ 2)⁻¹) 1 (graphicalLagrangianMetric M)⁻¹`,
   and entrywise bound $\lvert M_{ij} \rvert \le C$ on symmetric $M$ implies
   `IsUniformlyParabolicMatrix ((1 + (n : ℝ) ^ 2 * C ^ 2)⁻¹) 1` for
   `symPart (matrixPartialDeriv lagrangianHessianAngle M)`.
3. **Positive-semidefinite concavity and `Fin 2` witnesses**: concavity of $\Theta$ on the
   positive semidefinite cone (`ConcaveOn ℝ {M | M.PosSemidef} lagrangianHessianAngle`), the
   first-order trace inequality $\Theta(R') - \Theta(R) \le \mathrm{tr}((I + R^2)^{-1}(R' - R))$,
   strict midpoint concavity between $0$ and $I_2$, and failure of global concavity on general
   $2 \times 2$ symmetric matrices.

## Main declarations

- **Ellipticity & parabolicity**: `CurvatureFlow.lagrangianHessianAngle_mono_of_le`,
  `CurvatureFlow.isDegenerateEllipticOn_lagrangianHessianAngle_sub`,
  `CurvatureFlow.isDegenerateEllipticOn_lagrangianHessianAngle`,
  `CurvatureFlow.isUniformlyParabolicMatrix_inv_graphicalLagrangianMetric`,
  `CurvatureFlow.isUniformlyParabolicMatrix_inv_one_add_sq`,
  `CurvatureFlow.isUniformlyParabolicMatrix_lagrangianHessianAngle_of_norm_le`,
  `CurvatureFlow.isUniformlyParabolicMatrix_lagrangianHessianAngle`.
- **Concavity & sharpness**: `CurvatureFlow.lagrangianHessianAngle_concave_posSemidef`,
  `CurvatureFlow.concaveOn_lagrangianHessianAngle_posSemidef`,
  `CurvatureFlow.lagrangianHessianAngle_sub_le_trace_of_posSemidef`,
  `CurvatureFlow.lagrangianHessianAngle_fin2_posSemidef_witness`,
  `CurvatureFlow.exists_isSymm_not_concave_lagrangianHessianAngle_fin2`,
  `CurvatureFlow.not_concaveOn_lagrangianHessianAngle_isSymm_fin2`.

## References

* Arunima Bhattacharya, Micah Warren, Daniel Weser, *A Liouville type theorem for ancient
  Lagrangian mean curvature flows*, arXiv:2407.12733 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace CurvatureFlow

open Filter Function Matrix MeasureTheory Set Topology TauCeti
open scoped ContDiff Matrix.Norms.Elementwise MatrixOrder RealInnerProductSpace

/-! ### Loewner ellipticity and positive-semidefinite concavity -/

section EllipticityAndConcavity

section GeneralIndex

private lemma spectral_decomp_real {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.IsHermitian) :
    let U : Matrix ι ι ℝ := hS.eigenvectorUnitary
    U * Uᵀ = 1 ∧ Uᵀ * U = 1 ∧ S = U * diagonal hS.eigenvalues * Uᵀ := by
  intro U
  have hU_mul : U * star U = 1 := Unitary.coe_mul_star_self hS.eigenvectorUnitary
  have hstar_mul : star U * U = 1 := Unitary.coe_star_mul_self hS.eigenvectorUnitary
  have hstar : star U = Uᵀ := rfl
  have hspec := hS.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  refine ⟨hstar ▸ hU_mul, hstar ▸ hstar_mul, ?_⟩
  simpa only [U, hstar, RCLike.ofReal_real_eq_id, Function.id_comp] using hspec

private lemma trace_mul_nonneg_of_posSemidef {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace := by
  classical
  obtain ⟨_, _, hB_eq⟩ := spectral_decomp_real hB.isHermitian
  let U : Matrix ι ι ℝ := hB.isHermitian.eigenvectorUnitary
  let μ := hB.isHermitian.eigenvalues
  have htr : (A * B).trace = ∑ i : ι, (Uᵀ * A * U) i i * μ i := by
    calc (A * B).trace
        = (A * (U * diagonal μ * Uᵀ)).trace := by rw [← hB_eq]
      _ = ((A * (U * diagonal μ)) * Uᵀ).trace := by simp only [Matrix.mul_assoc]
      _ = (Uᵀ * (A * (U * diagonal μ))).trace := Matrix.trace_mul_comm _ _
      _ = ((Uᵀ * A * U) * diagonal μ).trace := by simp only [Matrix.mul_assoc]
      _ = ∑ i : ι, (Uᵀ * A * U) i i * μ i := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal]
  rw [htr]
  refine Finset.sum_nonneg fun i _ ↦ mul_nonneg ?_ (hB.eigenvalues_nonneg i)
  have hUAU : (Uᵀ * A * U).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hA.conjTranspose_mul_mul_same U
  simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using
    hUAU.dotProduct_mulVec_nonneg (Pi.single i (1 : ℝ))

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma contDiff_matrix_det_conc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E → Matrix ι ι ℝ} (hA : ContDiff ℝ ∞ A) :
    ContDiff ℝ ∞ (fun x ↦ (A x).det) := by
  rw [show (fun x ↦ (A x).det) = fun x ↦
      ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : ι, A x (σ i) i by
    ext x; simp [Matrix.det_apply']]
  exact ContDiff.sum fun σ _ ↦ contDiff_const.mul
    (contDiff_prod fun i _ ↦ contDiff_pi.mp (contDiff_pi.mp hA (σ i)) i)

private lemma contDiff_fderiv_lagrangianHessianAngle_dir (H : Matrix ι ι ℝ) :
    ContDiff ℝ ∞ (fun X : Matrix ι ι ℝ ↦ fderiv ℝ lagrangianHessianAngle X H) := by
  rw [funext fun X ↦ fderiv_lagrangianHessianAngle_eq_sum X H]
  have hS : ContDiff ℝ ∞ (TauCeti.PDE.coefficientSymmetricPart : Matrix ι ι ℝ → Matrix ι ι ℝ) :=
    contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦ by
      simp only [TauCeti.PDE.coefficientSymmetricPart_apply]
      exact ((contDiff_pi.mp (contDiff_pi.mp contDiff_id i) j).add
        (contDiff_pi.mp (contDiff_pi.mp contDiff_id j) i)).div_const 2
  have hg : ContDiff ℝ ∞ (fun X : Matrix ι ι ℝ ↦
      graphicalLagrangianMetric (TauCeti.PDE.coefficientSymmetricPart X)) :=
    contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦ by
      simp only [graphicalLagrangianMetric_apply]
      exact contDiff_const.add (ContDiff.sum fun k _ ↦
        (contDiff_pi.mp (contDiff_pi.mp hS k) i).mul (contDiff_pi.mp (contDiff_pi.mp hS k) j))
  have hadj : ContDiff ℝ ∞ (fun X : Matrix ι ι ℝ ↦
      (graphicalLagrangianMetric (TauCeti.PDE.coefficientSymmetricPart X)).adjugate) :=
    contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦ by
      rw [funext fun X ↦ Matrix.adjugate_apply _ i j]
      refine contDiff_matrix_det_conc (contDiff_pi.mpr fun a ↦ contDiff_pi.mpr fun b ↦ ?_)
      by_cases haj : a = j
      · subst haj; simp only [Matrix.updateRow_self]; exact contDiff_const
      · simp only [Matrix.updateRow_ne haj]; exact contDiff_pi.mp (contDiff_pi.mp hg a) b
  have hinv : ContDiff ℝ ∞ (fun X : Matrix ι ι ℝ ↦
      (graphicalLagrangianMetric (TauCeti.PDE.coefficientSymmetricPart X))⁻¹) := by
    rw [show (fun X : Matrix ι ι ℝ ↦
        (graphicalLagrangianMetric (TauCeti.PDE.coefficientSymmetricPart X))⁻¹) =
        fun X ↦ ((graphicalLagrangianMetric (TauCeti.PDE.coefficientSymmetricPart X)).det)⁻¹ •
          (graphicalLagrangianMetric (TauCeti.PDE.coefficientSymmetricPart X)).adjugate by
      ext X i j; rw [Matrix.inv_def, Ring.inverse_eq_inv']]
    exact ((contDiff_matrix_det_conc hg).inv fun _ ↦
      (det_graphicalLagrangianMetric_pos _).ne').smul hadj
  exact ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
    (contDiff_pi.mp (contDiff_pi.mp hinv i) j).mul contDiff_const

/-- **Loewner monotonicity**: for symmetric matrices $M \le N$ ($N - M \ge 0$),
`lagrangianHessianAngle M ≤ lagrangianHessianAngle N`. -/
theorem lagrangianHessianAngle_mono_of_le {M N : Matrix ι ι ℝ}
    (hM : M.IsSymm) (hN : N.IsSymm) (hMN : M ≤ N) :
    lagrangianHessianAngle M ≤ lagrangianHessianAngle N := by
  let D := N - M
  have hD_psd : D.PosSemidef := Matrix.le_iff.mp hMN
  have hD_symm : D.IsSymm := hN.sub hM
  let g : ℝ → ℝ := fun θ ↦ lagrangianHessianAngle (M + θ • D)
  let g' : ℝ → ℝ := fun θ ↦ ((1 + (M + θ • D) ^ 2)⁻¹ * D).trace
  have hg_deriv : ∀ θ : ℝ, HasDerivAt g (g' θ) θ := fun θ ↦ by
    have hline := ((hasDerivAt_id' θ).smul_const D).const_add M
    rw [one_smul] at hline
    have hcomp :=
      (differentiable_lagrangianHessianAngle (M + θ • D)).hasFDerivAt.comp_hasDerivAt θ hline
    refine hcomp.congr_deriv ?_
    change fderiv ℝ lagrangianHessianAngle (M + θ • D) D = _
    exact fderiv_lagrangianHessianAngle_of_isSymm (hM.add (hD_symm.smul θ)) D
  have hg'_cd : ContDiff ℝ ∞ g' := by
    have heq : g' = fun θ : ℝ ↦ fderiv ℝ lagrangianHessianAngle (M + θ • D) D :=
      funext fun θ ↦ (fderiv_lagrangianHessianAngle_of_isSymm (hM.add (hD_symm.smul θ)) D).symm
    rw [heq]
    exact (contDiff_fderiv_lagrangianHessianAngle_dir D).comp
      (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun θ _ ↦ hg_deriv θ) (hg'_cd.continuous.intervalIntegrable 0 1)
  have hnonneg : 0 ≤ ∫ θ in (0 : ℝ)..1, g' θ := by
    refine intervalIntegral.integral_nonneg zero_le_one fun θ _ ↦ ?_
    dsimp only [g']
    rw [← graphicalLagrangianMetric_eq_one_add_sq (hM.add (hD_symm.smul θ))]
    exact trace_mul_nonneg_of_posSemidef (posSemidef_inv_graphicalLagrangianMetric _) hD_psd
  have hg0 : g 0 = lagrangianHessianAngle M := by simp [g]
  have hg1 : g 1 = lagrangianHessianAngle N := by simp [g, D]
  linarith

/-- For any space-time domain $Q$ and phase $\Theta_0 \in \mathbb{R}$, the potential Lagrangian
mean curvature flow operator $(t, x, r, p, M) \mapsto \Theta(M) - \Theta_0$ is degenerate
elliptic (`TauCeti.PDE.IsDegenerateEllipticOn`). -/
theorem isDegenerateEllipticOn_lagrangianHessianAngle_sub
    (Q : Set (ℝ × EuclideanSpace ℝ ι)) (Θ₀ : ℝ) :
    TauCeti.PDE.IsDegenerateEllipticOn Q (fun _ _ _ _ M ↦ lagrangianHessianAngle M - Θ₀) := by
  rw [TauCeti.PDE.isDegenerateEllipticOn_iff]
  intro _ _ _ _ _ M N hM hN hMN
  exact sub_le_sub_right (lagrangianHessianAngle_mono_of_le hM hN hMN) Θ₀

/-- Specialization of `isDegenerateEllipticOn_lagrangianHessianAngle_sub` to $\Theta_0 = 0$. -/
theorem isDegenerateEllipticOn_lagrangianHessianAngle (Q : Set (ℝ × EuclideanSpace ℝ ι)) :
    TauCeti.PDE.IsDegenerateEllipticOn Q (fun _ _ _ _ M ↦ lagrangianHessianAngle M) := by
  simpa only [sub_zero] using isDegenerateEllipticOn_lagrangianHessianAngle_sub Q 0

/-- **Positive-semidefinite concavity**: for positive semidefinite matrices $R_1, R_2$ and
$\theta \in [0, 1]$, the convex combination $(1 - \theta) R_1 + \theta R_2$ is positive
semidefinite and satisfies
$(1 - \theta)\Theta(R_1) + \theta \Theta(R_2) \le
\Theta\bigl((1 - \theta) R_1 + \theta R_2\bigr)$. -/
theorem lagrangianHessianAngle_concave_posSemidef {R₁ R₂ : Matrix ι ι ℝ}
    (hR₁ : R₁.PosSemidef) (hR₂ : R₂.PosSemidef) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    ((1 - θ) • R₁ + θ • R₂).PosSemidef ∧
      (1 - θ) * lagrangianHessianAngle R₁ + θ * lagrangianHessianAngle R₂ ≤
        lagrangianHessianAngle ((1 - θ) • R₁ + θ • R₂) := by
  have hpsd_seg : ∀ t ∈ Set.Icc (0 : ℝ) 1, ((1 - t) • R₁ + t • R₂).PosSemidef := fun t ht ↦
    (hR₁.smul (sub_nonneg.mpr ht.2)).add (hR₂.smul ht.1)
  refine ⟨hpsd_seg θ hθ, ?_⟩
  have hR₁_symm : R₁.IsSymm := isHermitian_iff_isSymm.mp hR₁.isHermitian
  have hR₂_symm : R₂.IsSymm := isHermitian_iff_isSymm.mp hR₂.isHermitian
  let H := R₂ - R₁
  have hH_symm : H.IsSymm := hR₂_symm.sub hR₁_symm
  let S : ℝ → Matrix ι ι ℝ := fun t ↦ R₁ + t • H
  have hS_seg : ∀ t : ℝ, (1 - t) • R₁ + t • R₂ = S t := fun t ↦ by
    dsimp only [S, H]; rw [sub_smul, one_smul, smul_sub]; abel
  let g : ℝ → ℝ := fun t ↦ lagrangianHessianAngle (S t)
  let g' : ℝ → ℝ := fun t ↦ fderiv ℝ lagrangianHessianAngle (S t) H
  let g'' : ℝ → ℝ := fun t ↦ fderiv ℝ (fun X ↦ fderiv ℝ lagrangianHessianAngle X H) (S t) H
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t ↦ by
    have hline := ((hasDerivAt_id' t).smul_const H).const_add R₁
    rw [one_smul] at hline
    exact (differentiable_lagrangianHessianAngle (S t)).hasFDerivAt.comp_hasDerivAt t hline
  have hg'_deriv : ∀ t : ℝ, HasDerivAt g' (g'' t) t := fun t ↦ by
    have hline := ((hasDerivAt_id' t).smul_const H).const_add R₁
    rw [one_smul] at hline
    exact ((contDiff_fderiv_lagrangianHessianAngle_dir H).differentiable (by simp)
      (S t)).hasFDerivAt.comp_hasDerivAt t hline
  have hg''_nonpos : ∀ t ∈ Set.Icc (0 : ℝ) 1, g'' t ≤ 0 := fun t ht ↦ by
    have hSt_psd : (S t).PosSemidef := hS_seg t ▸ hpsd_seg t ht
    dsimp only [g'']
    rw [fderiv_fderiv_lagrangianHessianAngle_eq_sum_eigenvalues
      hSt_psd.isHermitian hH_symm hH_symm]
    refine neg_nonpos.mpr (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
    have hli : 0 ≤ hSt_psd.isHermitian.eigenvalues i := hSt_psd.eigenvalues_nonneg i
    have hlj : 0 ≤ hSt_psd.isHermitian.eigenvalues j := hSt_psd.eigenvalues_nonneg j
    have hcoef : 0 ≤ (hSt_psd.isHermitian.eigenvalues i + hSt_psd.isHermitian.eigenvalues j) /
        ((1 + (hSt_psd.isHermitian.eigenvalues i) ^ 2) *
          (1 + (hSt_psd.isHermitian.eigenvalues j) ^ 2)) := by positivity
    have hsq := mul_self_nonneg (((hSt_psd.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ * H *
      (hSt_psd.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ)) i j)
    nlinarith
  have hg'_anti : AntitoneOn g' (Set.Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun t _ ↦ (hg'_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hg'_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [(hg'_deriv t).deriv]
    exact hg''_nonpos t (interior_subset ht)
  have hg'_cont : Continuous g' :=
    continuous_iff_continuousAt.mpr fun t ↦ (hg'_deriv t).continuousAt
  have hint1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hg_deriv s) (hg'_cont.intervalIntegrable 0 θ)
  have hint2 := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hg_deriv s) (hg'_cont.intervalIntegrable θ 1)
  have hlow : θ * g' θ ≤ ∫ s in (0 : ℝ)..θ, g' s := by
    rw [show θ * g' θ = ∫ _s in (0 : ℝ)..θ, g' θ by simp]
    exact intervalIntegral.integral_mono_on hθ.1 (continuous_const.intervalIntegrable 0 θ)
      (hg'_cont.intervalIntegrable 0 θ) fun s hs ↦ hg'_anti ⟨hs.1, hs.2.trans hθ.2⟩ hθ hs.2
  have hhigh : (∫ s in θ..1, g' s) ≤ (1 - θ) * g' θ := by
    rw [show (1 - θ) * g' θ = ∫ _s in θ..1, g' θ by simp]
    exact intervalIntegral.integral_mono_on hθ.2 (hg'_cont.intervalIntegrable θ 1)
      (continuous_const.intervalIntegrable θ 1) fun s hs ↦
        hg'_anti hθ ⟨hθ.1.trans hs.1, hs.2⟩ hs.1
  rw [hint1] at hlow
  rw [hint2] at hhigh
  have hg0 : g 0 = lagrangianHessianAngle R₁ := by simp [g, S]
  have hg1 : g 1 = lagrangianHessianAngle R₂ := by simp [g, S, H]
  have hgθ : g θ = lagrangianHessianAngle ((1 - θ) • R₁ + θ • R₂) := by rw [hS_seg]
  have hsum : (1 - θ) * g 0 + θ * g 1 ≤ g θ := by nlinarith [hθ.1, hθ.2]
  rwa [hg0, hg1, hgθ] at hsum

/-- `lagrangianHessianAngle` is `ConcaveOn ℝ` over the positive semidefinite cone
`{M : Matrix ι ι ℝ | M.PosSemidef}`. -/
theorem concaveOn_lagrangianHessianAngle_posSemidef :
    ConcaveOn ℝ {M : Matrix ι ι ℝ | M.PosSemidef} lagrangianHessianAngle := by
  refine ⟨?_, fun R₁ hR₁ R₂ hR₂ a b ha hb hab ↦ ?_⟩
  · intro R₁ hR₁ R₂ hR₂ a b ha hb _
    exact (hR₁.smul ha).add (hR₂.smul hb)
  · have ha_eq : a = 1 - b := by linarith
    have hb_mem : b ∈ Set.Icc (0 : ℝ) 1 := ⟨hb, by linarith⟩
    rw [ha_eq, smul_eq_mul, smul_eq_mul]
    exact (lagrangianHessianAngle_concave_posSemidef hR₁ hR₂ hb_mem).2

/-- First-order concavity inequality on positive semidefinite matrices $R, R'$:
$\Theta(R') - \Theta(R) \le \mathrm{tr}\bigl((1 + R^2)^{-1}(R' - R)\bigr)$. -/
theorem lagrangianHessianAngle_sub_le_trace_of_posSemidef {R R' : Matrix ι ι ℝ}
    (hR : R.PosSemidef) (hR' : R'.PosSemidef) :
    lagrangianHessianAngle R' - lagrangianHessianAngle R ≤
      ((1 + R ^ 2)⁻¹ * (R' - R)).trace := by
  have hR_symm : R.IsSymm := isHermitian_iff_isSymm.mp hR.isHermitian
  let H := R' - R
  have hline := ((hasDerivAt_id' (0 : ℝ)).smul_const H).const_add R
  rw [one_smul] at hline
  have hcomp : HasDerivAt (fun θ : ℝ ↦ lagrangianHessianAngle (R + θ • H))
      (fderiv ℝ lagrangianHessianAngle R H) 0 := by
    let L₀ := fderiv ℝ lagrangianHessianAngle R
    have h0 : R + (0 : ℝ) • H = R := by simp
    have hf : HasFDerivAt lagrangianHessianAngle L₀ (R + (0 : ℝ) • H) :=
      h0.symm ▸ ((differentiable_lagrangianHessianAngle R).hasFDerivAt :
        HasFDerivAt lagrangianHessianAngle L₀ R)
    exact hf.comp_hasDerivAt 0 hline
  rw [← fderiv_lagrangianHessianAngle_of_isSymm hR_symm H]
  have htend : Tendsto (fun θ : ℝ ↦ (lagrangianHessianAngle (R + θ • H) -
        lagrangianHessianAngle R) / θ)
      (𝓝[>] (0 : ℝ)) (𝓝 (fderiv ℝ lagrangianHessianAngle R H)) := by
    have hsub : Set.Ioi (0 : ℝ) ⊆ {(0 : ℝ)}ᶜ := fun x hx ↦
      Set.mem_compl_singleton_iff.mpr (ne_of_gt hx)
    have h1 := (hasDerivAt_iff_tendsto_slope_zero.mp hcomp).mono_left (nhdsWithin_mono 0 hsub)
    refine h1.congr fun θ ↦ ?_
    simp only [zero_add, zero_smul, add_zero, smul_eq_mul, div_eq_inv_mul]
  refine ge_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with θ hθ
  have hseg : (1 - θ) • R + θ • R' = R + θ • H := by
    dsimp only [H]; rw [sub_smul, one_smul, smul_sub]; abel
  have hc := (lagrangianHessianAngle_concave_posSemidef hR hR' ⟨hθ.1.le, hθ.2.le⟩).2
  rw [hseg] at hc
  rw [le_div_iff₀ hθ.1]
  linarith

end GeneralIndex

/-! ### Uniform parabolicity on `Fin n` -/

section UniformParabolicityFin

variable {n : ℕ}

/-- **Operator-norm uniform parabolicity**: if
$M : \mathrm{Matrix}\,(\mathrm{Fin}\,n)\,(\mathrm{Fin}\,n)\,\mathbb{R}$ satisfies the Euclidean
operator bound $\lVert M \xi \rVert_2 \le \Lambda \lVert \xi \rVert_2$, then
`(graphicalLagrangianMetric M)⁻¹` is `((1 + Λ ^ 2)⁻¹, 1)`-uniformly parabolic. -/
theorem isUniformlyParabolicMatrix_inv_graphicalLagrangianMetric
    {M : Matrix (Fin n) (Fin n) ℝ} {Λ : ℝ}
    (hM_op : ∀ ξ : EuclideanSpace ℝ (Fin n), ‖WithLp.toLp 2 (M *ᵥ ξ.ofLp)‖ ≤ Λ * ‖ξ‖) :
    TauCeti.PDE.IsUniformlyParabolicMatrix ((1 + Λ ^ 2)⁻¹) 1
      (graphicalLagrangianMetric M)⁻¹ := by
  let g := graphicalLagrangianMetric M
  let A := g⁻¹
  have hop_dot : ∀ v : Fin n → ℝ, (M *ᵥ v) ⬝ᵥ (M *ᵥ v) ≤ Λ ^ 2 * (v ⬝ᵥ v) := fun v ↦ by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (hM_op (WithLp.toLp 2 v)) 2
    have hn1 : ‖WithLp.toLp 2 (M *ᵥ v)‖ ^ 2 = (M *ᵥ v) ⬝ᵥ (M *ᵥ v) := by
      rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
    have hn2 : ‖WithLp.toLp 2 v‖ ^ 2 = v ⬝ᵥ v := by
      rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
    rwa [mul_pow, hn1, hn2] at hsq
  refine TauCeti.PDE.isUniformlyParabolicMatrix_iff.mpr
    ⟨inv_pos.mpr (by positivity), inv_le_one_of_one_le₀ (by linarith [sq_nonneg Λ]),
      isSymm_inv_graphicalLagrangianMetric M, fun ξ ↦ ?_⟩
  let x : Fin n → ℝ := ξ.ofLp
  let y : Fin n → ℝ := A *ᵥ x
  let w : Fin n → ℝ := M *ᵥ y
  let z : Fin n → ℝ := Mᵀ *ᵥ w
  have hgA : g * A = 1 :=
    Matrix.mul_nonsing_inv g
      (isUnit_iff_isUnit_det _ |>.mp (isUnit_graphicalLagrangianMetric M))
  have hx_eq : x = y + z := by
    calc x = (g * A) *ᵥ x := by rw [hgA, Matrix.one_mulVec]
      _ = g *ᵥ y := (Matrix.mulVec_mulVec x g A).symm
      _ = y + z := by
          rw [show g = 1 + Mᵀ * M from graphicalLagrangianMetric_def M,
            Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
  have hquad_eq : ∑ i : Fin n, ∑ j : Fin n, A i j * ξ i * ξ j = x ⬝ᵥ y := by
    simp only [x, y, dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hzy : z ⬝ᵥ y = w ⬝ᵥ w := by
    rw [show z = w ᵥ* M from Matrix.mulVec_transpose M w, ← Matrix.dotProduct_mulVec]
  have hxy : x ⬝ᵥ y = y ⬝ᵥ y + w ⬝ᵥ w := by rw [hx_eq, add_dotProduct, hzy]
  have hxx : x ⬝ᵥ x = y ⬝ᵥ y + 2 * (w ⬝ᵥ w) + z ⬝ᵥ z := by
    rw [hx_eq, add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm y z, hzy]; ring
  have hnorm_ξ : ‖ξ‖ ^ 2 = x ⬝ᵥ x := by
    rw [EuclideanSpace.norm_sq_eq]; simp [x, dotProduct, sq]
  have hww_nn : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hzz_nn : 0 ≤ z ⬝ᵥ z := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hyy_nn : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hw_le : w ⬝ᵥ w ≤ Λ ^ 2 * (y ⬝ᵥ y) := hop_dot y
  have hz_le : z ⬝ᵥ z ≤ Λ ^ 2 * (w ⬝ᵥ w) := by
    have hzz_eq : z ⬝ᵥ z = (M *ᵥ z) ⬝ᵥ w := by
      calc z ⬝ᵥ z = (w ᵥ* M) ⬝ᵥ z := by rw [dotProduct_comm, ← Matrix.mulVec_transpose]
        _ = (M *ᵥ z) ⬝ᵥ w := by rw [← Matrix.dotProduct_mulVec, dotProduct_comm]
    have hcs : ((M *ᵥ z) ⬝ᵥ w) ^ 2 ≤ ((M *ᵥ z) ⬝ᵥ (M *ᵥ z)) * (w ⬝ᵥ w) := by
      simpa only [dotProduct, sq] using
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ (M *ᵥ z) i) w
    have hsq_le : (z ⬝ᵥ z) ^ 2 ≤ (Λ ^ 2 * (z ⬝ᵥ z)) * (w ⬝ᵥ w) :=
      calc (z ⬝ᵥ z) ^ 2 = ((M *ᵥ z) ⬝ᵥ w) ^ 2 := by rw [hzz_eq]
        _ ≤ (Λ ^ 2 * (z ⬝ᵥ z)) * (w ⬝ᵥ w) :=
            hcs.trans (mul_le_mul_of_nonneg_right (hop_dot z) hww_nn)
    rcases hzz_nn.eq_or_lt with hz0 | hz_pos
    · rw [← hz0]; positivity
    · nlinarith
  rw [hquad_eq, one_mul]
  exact ⟨(inv_mul_le_iff₀ (by positivity : 0 < 1 + Λ ^ 2)).mpr (by nlinarith), by linarith⟩

/-- Symmetric specialization: if $M$ is symmetric and
$\lVert M \xi \rVert_2 \le \Lambda \lVert \xi \rVert_2$, then $(1 + M^2)^{-1}$ is
`((1 + Λ ^ 2)⁻¹, 1)`-uniformly parabolic. -/
theorem isUniformlyParabolicMatrix_inv_one_add_sq
    {M : Matrix (Fin n) (Fin n) ℝ} {Λ : ℝ} (hM : M.IsSymm)
    (hM_op : ∀ ξ : EuclideanSpace ℝ (Fin n), ‖WithLp.toLp 2 (M *ᵥ ξ.ofLp)‖ ≤ Λ * ‖ξ‖) :
    TauCeti.PDE.IsUniformlyParabolicMatrix ((1 + Λ ^ 2)⁻¹) 1 (1 + M ^ 2)⁻¹ := by
  rw [← graphicalLagrangianMetric_eq_one_add_sq hM]
  exact isUniformlyParabolicMatrix_inv_graphicalLagrangianMetric hM_op

/-- Symmetric operator-norm uniform parabolicity for
`TauCeti.PDE.symPart (TauCeti.PDE.matrixPartialDeriv lagrangianHessianAngle M)`. -/
theorem isUniformlyParabolicMatrix_lagrangianHessianAngle_of_norm_le
    {M : Matrix (Fin n) (Fin n) ℝ} {Λ : ℝ} (hM : M.IsSymm)
    (hM_op : ∀ ξ : EuclideanSpace ℝ (Fin n), ‖WithLp.toLp 2 (M *ᵥ ξ.ofLp)‖ ≤ Λ * ‖ξ‖) :
    TauCeti.PDE.IsUniformlyParabolicMatrix ((1 + Λ ^ 2)⁻¹) 1
      (TauCeti.PDE.symPart (TauCeti.PDE.matrixPartialDeriv lagrangianHessianAngle M)) := by
  rw [symPart_matrixPartialDeriv_lagrangianHessianAngle_of_isSymm hM]
  exact isUniformlyParabolicMatrix_inv_one_add_sq hM hM_op

/-- **Entrywise uniform parabolicity**: if $M$ is symmetric and satisfies
$\lvert M_{ij} \rvert \le C$ for all $i, j$ ($C \ge 0$), then
`TauCeti.PDE.symPart (TauCeti.PDE.matrixPartialDeriv lagrangianHessianAngle M)` is
`((1 + (n : ℝ) ^ 2 * C ^ 2)⁻¹, 1)`-uniformly parabolic. -/
theorem isUniformlyParabolicMatrix_lagrangianHessianAngle
    {M : Matrix (Fin n) (Fin n) ℝ} {C : ℝ} (hM : M.IsSymm) (hC : 0 ≤ C)
    (hM_bd : ∀ i j : Fin n, |M i j| ≤ C) :
    TauCeti.PDE.IsUniformlyParabolicMatrix ((1 + (n : ℝ) ^ 2 * C ^ 2)⁻¹) 1
      (TauCeti.PDE.symPart (TauCeti.PDE.matrixPartialDeriv lagrangianHessianAngle M)) := by
  rw [show (n : ℝ) ^ 2 * C ^ 2 = ((n : ℝ) * C) ^ 2 by ring]
  refine isUniformlyParabolicMatrix_lagrangianHessianAngle_of_norm_le hM fun ξ ↦ ?_
  have hsq : ‖WithLp.toLp 2 (M *ᵥ ξ.ofLp)‖ ^ 2 ≤ ((n : ℝ) * C * ‖ξ‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hξ_sq : ∑ j : Fin n, (ξ j) ^ 2 = ‖ξ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
    calc ∑ i : Fin n, ‖(M *ᵥ ξ.ofLp) i‖ ^ 2
        = ∑ i : Fin n, (∑ j : Fin n, M i j * ξ j) ^ 2 :=
            Finset.sum_congr rfl fun i _ ↦ by
              simp [Matrix.mulVec, dotProduct, Real.norm_eq_abs, sq_abs]
      _ ≤ ∑ i : Fin n, (∑ j : Fin n, (M i j) ^ 2) * (∑ j : Fin n, (ξ j) ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (M i) ξ.ofLp
      _ ≤ ∑ _i : Fin n, ((n : ℝ) * C ^ 2) * ‖ξ‖ ^ 2 := by
            rw [hξ_sq]
            refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            calc ∑ j : Fin n, (M i j) ^ 2
                = ∑ j : Fin n, |M i j| ^ 2 := Finset.sum_congr rfl fun j _ ↦ (sq_abs _).symm
              _ ≤ ∑ _j : Fin n, C ^ 2 := Finset.sum_le_sum fun j _ ↦
                    pow_le_pow_left₀ (abs_nonneg _) (hM_bd i j) 2
              _ = (n : ℝ) * C ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      _ = ((n : ℝ) * C * ‖ξ‖) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hrhs_nn : 0 ≤ (n : ℝ) * C * ‖ξ‖ := by positivity
  nlinarith [norm_nonneg (WithLp.toLp 2 (M *ᵥ ξ.ofLp))]

end UniformParabolicityFin

end EllipticityAndConcavity

/-! ### Non-vacuity and sharpness witnesses on `Fin 2` -/

section Fin2Witnesses

/-- **Positive witness on `Fin 2`**: explicit evaluation of `lagrangianHessianAngle` at the
$2 \times 2$ identity matrix $I_2$ ($\frac{\pi}{2} \neq 0$) and $\frac{1}{2} I_2$
($2\arctan(\frac{1}{2})$), together with strict midpoint concavity between $0$ and $I_2$. -/
theorem lagrangianHessianAngle_fin2_posSemidef_witness :
    lagrangianHessianAngle (1 : Matrix (Fin 2) (Fin 2) ℝ) = Real.pi / 2 ∧
      lagrangianHessianAngle (1 : Matrix (Fin 2) (Fin 2) ℝ) ≠ 0 ∧
      lagrangianHessianAngle ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
        2 * Real.arctan (1 / 2) ∧
      (1 / 2 : ℝ) * lagrangianHessianAngle (0 : Matrix (Fin 2) (Fin 2) ℝ) +
          (1 / 2 : ℝ) * lagrangianHessianAngle (1 : Matrix (Fin 2) (Fin 2) ℝ) <
        lagrangianHessianAngle
          ((1 / 2 : ℝ) • (0 : Matrix (Fin 2) (Fin 2) ℝ) +
            (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  have h1 : lagrangianHessianAngle (1 : Matrix (Fin 2) (Fin 2) ℝ) = Real.pi / 2 := by
    rw [lagrangianHessianAngle_one, Fintype.card_fin]; push_cast; ring
  have hhalf : lagrangianHessianAngle ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      2 * Real.arctan (1 / 2) := by
    rw [lagrangianHessianAngle_smul_one, Fintype.card_fin]; push_cast; ring
  refine ⟨h1, by rw [h1]; exact (half_pos Real.pi_pos).ne', hhalf, ?_⟩
  rw [lagrangianHessianAngle_zero, h1, smul_zero, zero_add, hhalf]
  let φ : ℝ → ℝ := fun u ↦ 2 * Real.arctan (u / 2) - Real.arctan u
  have hφ_deriv : ∀ u : ℝ, HasDerivAt φ ((1 + (u / 2) ^ 2)⁻¹ - (1 + u ^ 2)⁻¹) u := fun u ↦ by
    have hd1 : HasDerivAt (fun t : ℝ ↦ 2 * Real.arctan (t / 2)) ((1 + (u / 2) ^ 2)⁻¹) u := by
      have hc :=
        ((Real.hasDerivAt_arctan' (u / 2)).comp u ((hasDerivAt_id u).div_const 2)).const_mul 2
      exact hc.congr_deriv (by ring)
    exact hd1.sub (Real.hasDerivAt_arctan' u)
  have hmono : StrictMonoOn φ (Set.Icc 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
      (fun u _ ↦ (hφ_deriv u).continuousAt.continuousWithinAt) fun u hu ↦ ?_
    rw [interior_Icc] at hu
    rw [(hφ_deriv u).deriv, sub_pos]
    exact inv_strictAnti₀ (by positivity) (by nlinarith [hu.1, hu.2])
  have h01 : φ 0 < φ 1 := hmono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφ1 : φ 1 = 2 * Real.arctan (1 / 2) - Real.pi / 4 := by
    simp [φ, Real.arctan_one]
  linarith

/-- **Sharpness / negative witness on `Fin 2`**: on indefinite / negative definite symmetric
matrices ($R_1 = -2 I_2$, $R_2 = 0$, $\theta = \frac{1}{2}$), the concavity inequality fails
strictly because $-\frac{\pi}{2} < -\arctan 2$. -/
theorem exists_isSymm_not_concave_lagrangianHessianAngle_fin2 :
    ∃ R₁ R₂ : Matrix (Fin 2) (Fin 2) ℝ,
      R₁.IsSymm ∧ R₂.IsSymm ∧
        ∃ θ ∈ Set.Icc (0 : ℝ) 1,
          lagrangianHessianAngle ((1 - θ) • R₁ + θ • R₂) <
            (1 - θ) * lagrangianHessianAngle R₁ + θ * lagrangianHessianAngle R₂ := by
  let R₁ : Matrix (Fin 2) (Fin 2) ℝ := (-2 : ℝ) • 1
  let R₂ : Matrix (Fin 2) (Fin 2) ℝ := 0
  refine ⟨R₁, R₂, Matrix.isSymm_one.smul (-2), Matrix.isSymm_zero, 1 / 2,
    ⟨by norm_num, by norm_num⟩, ?_⟩
  have hcomb : ((1 - (1 / 2 : ℝ)) • R₁ + (1 / 2 : ℝ) • R₂) =
      -(1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; simp [R₁, R₂]; ring
  have hR₁_val : lagrangianHessianAngle R₁ = -2 * Real.arctan 2 := by
    dsimp only [R₁]
    rw [lagrangianHessianAngle_smul_one, Fintype.card_fin, Real.arctan_neg]; push_cast; ring
  rw [hcomb, lagrangianHessianAngle_neg, lagrangianHessianAngle_one, Fintype.card_fin,
    hR₁_val, lagrangianHessianAngle_zero]
  push_cast
  linarith [Real.arctan_lt_pi_div_two 2]

/-- `lagrangianHessianAngle` is not globally `ConcaveOn ℝ` on the space of all symmetric
$2 \times 2$ real matrices. -/
theorem not_concaveOn_lagrangianHessianAngle_isSymm_fin2 :
    ¬ ConcaveOn ℝ {M : Matrix (Fin 2) (Fin 2) ℝ | M.IsSymm} lagrangianHessianAngle := by
  intro hconc
  obtain ⟨R₁, R₂, hR₁, hR₂, θ, hθ, hlt⟩ := exists_isSymm_not_concave_lagrangianHessianAngle_fin2
  have hle := hconc.2 hR₁ hR₂ (sub_nonneg.mpr hθ.2) hθ.1 (by ring)
  simp only [smul_eq_mul] at hle
  linarith

end Fin2Witnesses

end CurvatureFlow
end
