module

public import PaperLib.Probability.RandomMatrixUniversality.DysonHeatFlow
public import PaperLib.Probability.RandomMatrixUniversality.DysonKernel

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Analysis.Matrix.HoffmanWielandt
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Exact Finite-`N` Fredholm Determinant Expansion for Perturbed GUE

Pure-proof under standard Lean axioms of the exact finite-`N` multiplicative eigenvalue
expectation formula
`E[∏_i φ(λ_i(A + √t GUE(N)))] = hgDet φ N t hA.eigenvalues` via the Hermitian heat-flow
PDE `contourDet_heat_pde`, followed by the determinantal-ratio and finite-`N` Johansson
Fredholm determinant expansions for the top eigenvalue cumulative distribution function
`P(λ_max(A + √t GUE(N)) ≤ r)`.

## Main declarations

- `ProbabilityTheory.integral_prod_eigenvalues_perturbedGUE_eq_hgDet`: exact multiplicative
  eigenvalue expectation for smooth compactly supported `φ : ℝ → ℝ`.
- `ProbabilityTheory.integral_prod_eigenvalues_perturbedGUE_eq_det_div_vandermonde`:
  distinct-eigenvalue specialization as a determinant ratio divided by the Vandermonde
  determinant.
- `ProbabilityTheory.integral_prod_indicator_Iic_perturbedGUE_eq_det_div_vandermonde`:
  dominated-convergence extension to the half-line indicator `Set.Iic r`.
- `ProbabilityTheory.measureReal_eigenvalues₀_zero_le_perturbedGUE_eq_det_div_vandermonde`:
  exact determinant-ratio formula for the top eigenvalue CDF `P(λ_max ≤ r)`.
- `ProbabilityTheory.measureReal_eigenvalues₀_zero_le_perturbedGUE_eq_fredholm`:
  exact finite-`N` Fredholm determinant expansion of the top eigenvalue CDF in terms of
  `ProbabilityTheory.johanssonKernel`.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory Polynomial ProbabilityTheory Set TauCeti.Probability
open scoped ComplexConjugate ContDiff ENNReal Matrix Matrix.Norms.Frobenius NNReal Topology

namespace ProbabilityTheory

/-! ### Part 1: Hermite--Genocchi Continuous Extension and Sorted Eigenvalues -/

private lemma exists_bound_of_continuous_zero_outside {K : ℝ} {f : ℝ → ℝ}
    (hf : Continuous f) (h0 : ∀ x, K < |x| → f x = 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |f x| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -K) (b := K)).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun x ↦ ?_⟩
  by_cases hx : K < |x|
  · rw [h0 x hx, abs_zero]; exact le_max_right _ _
  · exact ((Real.norm_eq_abs _ ▸ hM x (abs_le.mp (not_lt.mp hx)))).trans (le_max_left _ _)

private lemma iteratedDeriv_zero_outside {K : ℝ} {f : ℝ → ℝ}
    (h0 : ∀ x, K < |x| → f x = 0) (m : ℕ) (x : ℝ) (hx : K < |x|) :
    iteratedDeriv m f x = 0 := by
  have hev : f =ᶠ[𝓝 x] (fun _ : ℝ ↦ (0 : ℝ)) :=
    Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_abs).mem_nhds hx) h0
  rw [hev.iteratedDeriv_eq m]; cases m <;> simp

private lemma contDiff_iteratedDeriv_top {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (m : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv m g) :=
  (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin m) ℝ).symm.contDiff.comp
    (hg.iteratedFDeriv_right (i := m) (m := (⊤ : ℕ∞)) (by simp))

private lemma contDiffAt_deriv_one {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) :
    ContDiffAt ℝ 1 (deriv f) x := by
  have h : (deriv f) = fun s ↦ (fderiv ℝ f s) 1 := funext fun _ ↦ rfl
  rw [h]; exact (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const

private lemma continuousOn_iteratedDeriv_two_dir {N : ℕ} {f : Matrix (Fin N) (Fin N) ℂ → ℝ}
    {U : Set (Matrix (Fin N) (Fin N) ℂ)} (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U)
    (p : Fin N × Fin N) :
    ContinuousOn (fun X ↦ iteratedDeriv 2 (fun s : ℝ ↦ f (X + (s : ℂ) • gueHBasis N p)) 0) U := by
  have h2nd_eq (X : Matrix (Fin N) (Fin N) ℂ) (hX : X ∈ U) :
      iteratedDeriv 2 (fun s : ℝ ↦ f (X + (s : ℂ) • gueHBasis N p)) 0 =
        fderiv ℝ (fderiv ℝ f) X (gueHBasis N p) (gueHBasis N p) := by
    have hfX := hf.contDiffAt (hU.mem_nhds hX)
    have hsmul (u : ℝ) : X + (u : ℂ) • gueHBasis N p = X + u • gueHBasis N p := by
      ext i j; simp [Complex.real_smul]
    simp_rw [hsmul]
    have hlin (s : ℝ) : HasDerivAt (fun u : ℝ ↦ X + u • gueHBasis N p) (gueHBasis N p) s :=
      (((hasDerivAt_id s).smul_const (gueHBasis N p)).const_add X).congr_deriv (one_smul ℝ _)
    have h1 : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ), HasDerivAt (fun u : ℝ ↦ f (X + u • gueHBasis N p))
        (fderiv ℝ f (X + s • gueHBasis N p) (gueHBasis N p)) s := by
      have hev : ∀ᶠ Y in 𝓝 (X + (0 : ℝ) • gueHBasis N p), ContDiffAt ℝ 2 f Y := by
        rw [zero_smul, add_zero]; exact hfX.eventually (by simp)
      filter_upwards [(hlin 0).continuousAt.eventually hev] with s hs
      exact (hs.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s (hlin s)
    have hdf := (hfX.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hEv := hdf.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) (gueHBasis N p) X)
    have hX_eq : X + (0 : ℝ) • gueHBasis N p = X := by simp
    rw [← hX_eq] at hEv
    have h2 : HasDerivAt (fun s : ℝ ↦ fderiv ℝ f (X + s • gueHBasis N p) (gueHBasis N p))
        (fderiv ℝ (fderiv ℝ f) X (gueHBasis N p) (gueHBasis N p)) 0 := by
      refine (hEv.comp_hasDerivAt 0 (hlin 0)).congr_deriv ?_
      rw [hX_eq]; simp only [add_apply, ContinuousLinearMap.flip_apply]
      change (fderiv ℝ f X) 0 + _ = _; rw [map_zero, zero_add]; rfl
    rw [iteratedDeriv_succ, iteratedDeriv_one,
      Filter.EventuallyEq.deriv_eq (h1.mono fun _ h ↦ h.deriv), h2.deriv]
  have hfd2 : ContinuousOn (fderiv ℝ (fderiv ℝ f)) U :=
    (hf.fderiv_of_isOpen hU (by norm_num)).continuousOn_fderiv_of_isOpen hU le_rfl
  exact ((hfd2.clm_apply (continuousOn_const (c := gueHBasis N p))).clm_apply
    (continuousOn_const (c := gueHBasis N p))).congr h2nd_eq

private def eigSorted {N : ℕ} {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.IsHermitian) :
    Fin N → ℝ :=
  fun i ↦ hH.eigenvalues₀ (finCongr (Fintype.card_fin N).symm i)

private lemma eigenvalues_eq_eigSorted_comp {N : ℕ} {H : Matrix (Fin N) (Fin N) ℂ}
    (hH : H.IsHermitian) :
    ∃ σ : Equiv.Perm (Fin N), hH.eigenvalues = eigSorted hH ∘ σ := by
  let e : Fin N ≃ Fin (Fintype.card (Fin N)) := (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
  let e0 : Fin N ≃ Fin (Fintype.card (Fin N)) := finCongr (Fintype.card_fin N).symm
  refine ⟨e.trans e0.symm, funext fun i ↦ ?_⟩
  simp only [Function.comp_apply, eigSorted, Equiv.trans_apply, e0, Equiv.apply_symm_apply]
  rfl

private lemma dist_eigSorted_le {N : ℕ} {X Y : Matrix (Fin N) (Fin N) ℂ}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    dist (eigSorted hX) (eigSorted hY) ≤ ‖X - Y‖ := by
  rw [dist_pi_le_iff (norm_nonneg _)]
  intro i; rw [Real.dist_eq]
  have hsq : (eigSorted hX i - eigSorted hY i) ^ 2 ≤ ‖X - Y‖ ^ 2 :=
    (Finset.single_le_sum (f := fun j ↦ (hX.eigenvalues₀ j - hY.eigenvalues₀ j) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ _)).trans
      (hX.sum_sq_eigenvalues₀_sub_le_frobenius_norm_sub_sq hY)
  nlinarith [sq_abs (eigSorted hX i - eigSorted hY i), abs_nonneg (eigSorted hX i - eigSorted hY i),
    norm_nonneg (X - Y)]

private lemma continuous_eigSorted_comp {α : Type*} [PseudoMetricSpace α] {N : ℕ}
    {f : α → Matrix (Fin N) (Fin N) ℂ} (hf : Continuous f) (hH : ∀ a, (f a).IsHermitian) :
    Continuous (fun a ↦ eigSorted (hH a)) :=
  Metric.continuous_iff.mpr fun a ε hε ↦ by
    obtain ⟨δ, hδ, hclose⟩ := Metric.continuous_iff.mp hf a ε hε
    exact ⟨δ, hδ, fun b hb ↦ (dist_eigSorted_le (hH b) (hH a)).trans_lt
      (by simpa [dist_eq_norm] using hclose b hb)⟩

private lemma integrable_gaussianHeatKernel_mul_one_add_abs_pow {t : ℝ} (ht : 0 < t) {N : ℕ}
    (hN : 0 < N) (m : ℕ) :
    Integrable (fun x : ℝ ↦ gaussianHeatKernel t N x * (1 + |x|) ^ m) volume := by
  have hb : 0 < (N : ℝ) / (2 * t) := div_pos (Nat.cast_pos.mpr hN) (by positivity)
  exact ((integrable_one_add_abs_pow_mul_exp_neg_mul_sq hb m).const_mul
    (Real.sqrt (2 * Real.pi * t / N))⁻¹).congr
    (ae_of_all _ fun x ↦ by dsimp only; rw [gaussianHeatKernel_def]; ring_nf)

/-! ### Part 2: 1D Heat Kernel, FTC IBP, Hermitian Coordinates, and Box Representation -/

private lemma hasDerivAt_gaussianHeatKernel {N : ℕ} (hN : 0 < N) {s : ℝ} (hs : 0 < s) (u : ℝ) :
    HasDerivAt (gaussianHeatKernel s N) (-(N * u / s) * gaussianHeatKernel s N u) u ∧
    HasDerivAt (fun x ↦ -(N * x / s) * gaussianHeatKernel s N x)
      (((N * u / s) ^ 2 - N / s) * gaussianHeatKernel s N u) u ∧
    HasDerivAt (fun τ ↦ gaussianHeatKernel τ N u)
      ((2 * (N : ℝ))⁻¹ * (((N * u / s) ^ 2 - N / s) * gaussianHeatKernel s N u)) s := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hd1 (x : ℝ) :
      HasDerivAt (gaussianHeatKernel s N) (-(N * x / s) * gaussianHeatKernel s N x) x := by
    have hfun : gaussianHeatKernel s N = fun y ↦ (Real.sqrt (2 * Real.pi * s / N))⁻¹ *
        Real.exp (-(N : ℝ) * y ^ 2 / (2 * s)) := funext fun y ↦ gaussianHeatKernel_def s N y
    rw [hfun]; dsimp only
    have hexp : HasDerivAt (fun y : ℝ ↦ -(N : ℝ) * y ^ 2 / (2 * s)) (-(N * x / s)) x :=
      (((hasDerivAt_pow 2 x).const_mul (-(N : ℝ))).div_const (2 * s)).congr_deriv
        (by field_simp [hs.ne']; ring)
    exact ((hexp.exp).const_mul _).congr_deriv (by ring)
  refine ⟨hd1 u, ?_, ?_⟩
  · have hlin : HasDerivAt (fun x : ℝ ↦ -(N * x / s)) (-(N / s)) u :=
      ((((hasDerivAt_id u).const_mul (N : ℝ)).div_const s).neg).congr_deriv (by ring)
    exact (hlin.mul (hd1 u)).congr_deriv (by ring)
  · have hfun : (fun τ ↦ gaussianHeatKernel τ N u) = fun τ ↦
        (Real.sqrt (2 * Real.pi * τ / N))⁻¹ * Real.exp (-(N : ℝ) * u ^ 2 / (2 * τ)) :=
      funext fun τ ↦ gaussianHeatKernel_def τ N u
    rw [hfun]
    have hpos : 0 < 2 * Real.pi * s / N := by positivity
    have hsq_d : HasDerivAt (fun τ ↦ (Real.sqrt (2 * Real.pi * τ / N))⁻¹)
        (-(2 * s)⁻¹ * (Real.sqrt (2 * Real.pi * s / N))⁻¹) s := by
      have hlin : HasDerivAt (fun τ ↦ 2 * Real.pi * τ / N) (2 * Real.pi / N) s := by
        simpa [mul_div_assoc] using ((hasDerivAt_id s).const_mul (2 * Real.pi)).div_const (N : ℝ)
      refine (((Real.hasDerivAt_sqrt hpos.ne').comp s hlin).inv
        (Real.sqrt_pos.mpr hpos).ne').congr_deriv ?_
      dsimp only [Function.comp_apply]
      have hne : Real.sqrt (2 * Real.pi * s / N) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      rw [Real.sq_sqrt hpos.le]; field_simp [hne, hs.ne', hN0, Real.pi_ne_zero]
    have hexp_d : HasDerivAt (fun τ ↦ Real.exp (-(N : ℝ) * u ^ 2 / (2 * τ)))
        ((N : ℝ) * u ^ 2 / (2 * s ^ 2) * Real.exp (-(N : ℝ) * u ^ 2 / (2 * s))) s := by
      have hinv := ((hasDerivAt_id s).const_mul (2 : ℝ)).inv (by positivity : (2 : ℝ) * s ≠ 0)
      have h2 : HasDerivAt (fun τ ↦ -(N : ℝ) * u ^ 2 / (2 * τ))
          ((N : ℝ) * u ^ 2 / (2 * s ^ 2)) s := by
        have h3 := hinv.const_mul (-(N : ℝ) * u ^ 2)
        refine h3.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ by simp [div_eq_mul_inv])
          |>.congr_deriv ?_
        dsimp only [id_eq]; field_simp [hs.ne']
      simpa [mul_comm] using h2.exp
    exact (hsq_d.mul hexp_d).congr_deriv
      (by rw [gaussianHeatKernel_def]; field_simp [hs.ne', hN0]; ring)

private lemma continuousOn_gaussianHeatKernel_joint {N : ℕ} (hN : 0 < N) :
    ContinuousOn (fun q : ℝ × ℝ ↦ gaussianHeatKernel q.1 N q.2) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
  have hrew : (fun q : ℝ × ℝ ↦ gaussianHeatKernel q.1 N q.2) = fun q ↦
      (Real.sqrt (2 * Real.pi * q.1 / N))⁻¹ * Real.exp (-(N : ℝ) * q.2 ^ 2 / (2 * q.1)) :=
    funext fun q ↦ gaussianHeatKernel_def q.1 N q.2
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [hrew]
  have hsq : ContinuousOn (fun q : ℝ × ℝ ↦ (Real.sqrt (2 * Real.pi * q.1 / N))⁻¹)
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) :=
    ((Real.continuous_sqrt.comp
      ((continuous_const.mul continuous_fst).div_const _)).continuousOn).inv₀
      fun q hq ↦ (Real.sqrt_pos.mpr
        (div_pos (mul_pos (mul_pos zero_lt_two Real.pi_pos) hq.1) hN0)).ne'
  refine hsq.mul (Real.continuous_exp.continuousOn.comp
    (((continuous_const.mul (continuous_snd.pow 2)).continuousOn).div
      (continuousOn_const.mul continuousOn_fst) fun q hq ↦ (mul_pos zero_lt_two hq.1).ne')
    fun _ _ ↦ Set.mem_univ _)

private lemma intervalIntegral_eta_mul_h_deriv2 {R : ℝ} (hR : 0 < R)
    {η w h h' h'' : ℝ → ℝ} (hη : ContDiff ℝ 2 η) (hη_supp : ∀ x, 3 / 2 * R ≤ |x| → η x = 0)
    (hw : ContDiffOn ℝ 2 w (Set.Ioo (-(5 / 2 * R)) (5 / 2 * R)))
    (hh' : ∀ u, HasDerivAt h (h' u) u) (hh'' : ∀ u, HasDerivAt h' (h'' u) u)
    (hh''_c : Continuous h'') :
    ∫ u in (-(2 * R))..(2 * R), η u * w u * h'' u =
      (∫ u in (-(2 * R))..(2 * R), η u * iteratedDeriv 2 w u * h u) -
      ∫ u in (-(2 * R))..(2 * R), (iteratedDeriv 2 η u * h u + 2 * deriv η u * h' u) * w u := by
  let G : ℝ → ℝ := fun u ↦ η u * w u * h' u - η u * deriv w u * h u + deriv η u * w u * h u
  have hsub : Set.uIcc (-(2 * R)) (2 * R) ⊆ Set.Ioo (-(5 / 2 * R)) (5 / 2 * R) := fun u hu ↦ by
    rw [Set.uIcc_of_le (by linarith)] at hu; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hdG (u : ℝ) (hu : u ∈ Set.uIcc (-(2 * R)) (2 * R)) : HasDerivAt G
      (η u * w u * h'' u - η u * iteratedDeriv 2 w u * h u +
        (iteratedDeriv 2 η u * h u + 2 * deriv η u * h' u) * w u) u := by
    have hwAt := hw.contDiffAt (isOpen_Ioo.mem_nhds (hsub hu))
    have hdw : HasDerivAt (deriv w) (iteratedDeriv 2 w u) u := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact ((contDiffAt_deriv_one hwAt).differentiableAt one_ne_zero).hasDerivAt
    have hdη : HasDerivAt (deriv η) (iteratedDeriv 2 η u) u := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact ((contDiffAt_deriv_one hη.contDiffAt).differentiableAt one_ne_zero).hasDerivAt
    have hd_η := (hη.differentiable (by norm_num) u).hasDerivAt
    have hd_w := (hwAt.differentiableAt (by norm_num)).hasDerivAt
    exact ((((hd_η.mul hd_w).mul (hh'' u)).sub ((hd_η.mul hdw).mul (hh' u))).add
      ((hdη.mul hd_w).mul (hh' u))).congr_deriv (by simp only [Pi.mul_apply]; ring)
  have hh_c : Continuous h := continuous_iff_continuousAt.mpr fun u ↦ (hh' u).continuousAt
  have hh'_c : Continuous h' := continuous_iff_continuousAt.mpr fun u ↦ (hh'' u).continuousAt
  have hd2w_c : ContinuousOn (iteratedDeriv 2 w) (Set.uIcc (-(2 * R)) (2 * R)) :=
    ((hw.continuousOn_iteratedDerivWithin le_rfl isOpen_Ioo.uniqueDiffOn).congr
      fun _ hx ↦ (iteratedDerivWithin_of_isOpen isOpen_Ioo hx).symm).mono hsub
  have hi1 : IntervalIntegrable (fun u ↦ η u * w u * h'' u) volume (-(2 * R)) (2 * R) :=
    ((hη.continuous.continuousOn.mul (hw.continuousOn.mono hsub)).mul
      hh''_c.continuousOn).intervalIntegrable
  have hi2 : IntervalIntegrable (fun u ↦ η u * iteratedDeriv 2 w u * h u)
      volume (-(2 * R)) (2 * R) :=
    ((hη.continuous.continuousOn.mul hd2w_c).mul hh_c.continuousOn).intervalIntegrable
  have hi3 : IntervalIntegrable (fun u ↦ (iteratedDeriv 2 η u * h u + 2 * deriv η u * h' u) * w u)
      volume (-(2 * R)) (2 * R) :=
    ((((hη.continuous_iteratedDeriv 2 le_rfl).continuousOn.mul hh_c.continuousOn).add
      ((continuousOn_const.mul (hη.continuous_deriv (by norm_num)).continuousOn).mul
        hh'_c.continuousOn)).mul (hw.continuousOn.mono hsub)).intervalIntegrable
  have hG0 (u : ℝ) (hu : 3 / 2 * R < |u|) : G u = 0 := by
    have h1 : deriv η u = 0 := by
      simpa [iteratedDeriv_one] using
        iteratedDeriv_zero_outside (fun x hx ↦ hη_supp x hx.le) 1 u hu
    simp [G, hη_supp u hu.le, h1]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hdG ((hi1.sub hi2).add hi3)
  rw [hG0 (2 * R) (by rw [abs_of_pos (by positivity)]; linarith),
    hG0 (-(2 * R)) (by rw [abs_neg, abs_of_pos (by positivity)]; linarith), sub_self,
    intervalIntegral.integral_add (hi1.sub hi2) hi3, intervalIntegral.integral_sub hi1 hi2] at hftc
  linarith

private def hermSum {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (x : Fin N × Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  A + ∑ p : Fin N × Fin N, (x p : ℂ) • gueHBasis N p

private lemma continuous_hermSum {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    Continuous (hermSum A) :=
  continuous_const.add (continuous_finsetSum _ fun p _ ↦
    (Complex.continuous_ofReal.comp (continuous_apply p)).smul continuous_const)

private lemma isHermitian_hermSum {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (x : Fin N × Fin N → ℝ) : (hermSum A x).IsHermitian :=
  hA.add (by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        (isHermitian_gueHBasis N p).eq])

private lemma perturbedGUE_eq_hermSum {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) {s : ℝ} (hs : 0 ≤ s)
    (g : Fin N × Fin N → ℝ) :
    perturbedGUE A s g = hermSum A (fun p ↦ Real.sqrt (s / N) * g p) := by
  rw [perturbedGUE_def, gaussianEnsemble_eq_sum_hermBasis, hermSum, smul_smul, Finset.smul_sum]
  congr 1; refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [smul_smul]; congr 1; rw [Real.sqrt_div hs, div_eq_mul_inv]; push_cast; ring

private lemma continuous_perturbedGUE {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (s : ℝ) :
    Continuous (fun g : Fin N × Fin N → ℝ ↦ perturbedGUE A s g) := by
  have hrew : (fun g : Fin N × Fin N → ℝ ↦ perturbedGUE A s g) =
      fun g ↦ hermSum A (fun p ↦ Real.sqrt s * (Real.sqrt N)⁻¹ * g p) := funext fun g ↦ by
    rw [perturbedGUE_def, gaussianEnsemble_eq_sum_hermBasis, hermSum, smul_smul, Finset.smul_sum]
    congr 1; exact Finset.sum_congr rfl fun p _ ↦ by rw [smul_smul]; push_cast; rfl
  rw [hrew]
  exact (continuous_hermSum A).comp
    (continuous_pi fun p ↦ continuous_const.mul (continuous_apply p))

private lemma hermSum_update {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (x : Fin N × Fin N → ℝ)
    (p : Fin N × Fin N) (u : ℝ) :
    hermSum A (Function.update x p u) = hermSum A x + ((u - x p : ℝ) : ℂ) • gueHBasis N p := by
  rw [hermSum, hermSum, add_assoc]; congr 1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ p), Function.update_self,
    Finset.sum_congr rfl fun q hq ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hq)],
    add_right_comm, ← add_smul]
  congr 2; push_cast; ring

private def boxRadius {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (R : ℝ) : ℝ :=
  ‖A‖ + 3 * R * (∑ p : Fin N × Fin N, ‖gueHBasis N p‖) + 1

private lemma boxRadius_pos {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) {R : ℝ} (hR : 0 < R) :
    0 < boxRadius A R := by
  have : 0 ≤ ∑ p : Fin N × Fin N, ‖gueHBasis N p‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  rw [boxRadius]; positivity

private lemma norm_hermSum_lt {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) {R : ℝ} (hR : 0 < R)
    {x : Fin N × Fin N → ℝ} (hx : ∀ p, |x p| ≤ 5 / 2 * R) :
    ‖hermSum A x‖ < boxRadius A R := by
  have hsum : ‖∑ p : Fin N × Fin N, (x p : ℂ) • gueHBasis N p‖ ≤
      5 / 2 * R * ∑ p : Fin N × Fin N, ‖gueHBasis N p‖ := by
    rw [Finset.mul_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hx p) (norm_nonneg _))
  have hnn : 0 ≤ R * ∑ p : Fin N × Fin N, ‖gueHBasis N p‖ :=
    mul_nonneg hR.le (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  rw [hermSum, boxRadius]; linarith [norm_add_le A (∑ p : Fin N × Fin N, (x p : ℂ) • gueHBasis N p)]

private def unifBox (R : ℝ) : Measure ℝ :=
  ENNReal.ofReal (4 * R)⁻¹ • volume.restrict (Set.Icc (-(2 * R)) (2 * R))

private def unifBoxPi (N : ℕ) (R : ℝ) : Measure (Fin N × Fin N → ℝ) :=
  Measure.pi (fun _ : Fin N × Fin N ↦ unifBox R)

private def boxSet (N : ℕ) (R : ℝ) : Set (Fin N × Fin N → ℝ) :=
  Set.univ.pi fun _ ↦ Set.Icc (-(2 * R)) (2 * R)

private lemma isProbabilityMeasure_unifBox {R : ℝ} (hR : 0 < R) :
    IsProbabilityMeasure (unifBox R) :=
  ⟨by rw [unifBox, smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Icc,
        show 2 * R - -(2 * R) = 4 * R by ring, ← ENNReal.ofReal_mul (by positivity),
        inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]⟩

private lemma integral_unifBox {R : ℝ} (hR : 0 < R) (f : ℝ → ℝ) :
    ∫ u, f u ∂unifBox R = (4 * R)⁻¹ * ∫ u in (-(2 * R))..(2 * R), f u := by
  rw [unifBox, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
    intervalIntegral.integral_of_le (by linarith), MeasureTheory.integral_Icc_eq_integral_Ioc]

private lemma ae_mem_boxSet {N : ℕ} {R : ℝ} (hR : 0 < R) :
    ∀ᵐ x ∂unifBoxPi N R, x ∈ boxSet N R := by
  have hprob := isProbabilityMeasure_unifBox hR
  have hprobPi : IsProbabilityMeasure (unifBoxPi N R) := by rw [unifBoxPi]; infer_instance
  have hbm : MeasurableSet (boxSet N R) := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  refine mem_ae_iff.mpr ((prob_compl_eq_zero_iff hbm).mpr ?_)
  change (Measure.pi fun _ : Fin N × Fin N ↦ unifBox R)
    (Set.univ.pi fun _ ↦ Set.Icc (-(2 * R)) (2 * R)) = 1
  rw [Measure.pi_pi]; refine Finset.prod_eq_one fun _ _ ↦ ?_
  rw [unifBox, smul_apply, smul_eq_mul, Measure.restrict_apply_self, Real.volume_Icc,
    show 2 * R - -(2 * R) = 4 * R by ring, ← ENNReal.ofReal_mul (by positivity),
    inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]

private lemma integrable_of_continuousOn_boxSet {N : ℕ} {R : ℝ} (hR : 0 < R)
    {f : (Fin N × Fin N → ℝ) → ℝ} (hf : ContinuousOn f (boxSet N R)) :
    Integrable f (unifBoxPi N R) := by
  have hprob := isProbabilityMeasure_unifBox hR
  have hprobPi : IsProbabilityMeasure (unifBoxPi N R) := by rw [unifBoxPi]; infer_instance
  obtain ⟨M, hM⟩ := (isCompact_univ_pi fun _ : Fin N × Fin N ↦
    isCompact_Icc (a := -(2 * R)) (b := 2 * R)).exists_bound_of_continuousOn hf
  have hbm : MeasurableSet (boxSet N R) := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hres : (unifBoxPi N R).restrict (boxSet N R) = unifBoxPi N R :=
    Measure.restrict_eq_self_of_ae_mem (ae_mem_boxSet hR)
  refine (integrable_const (max M 0)).mono' (hres ▸ hf.aestronglyMeasurable hbm) ?_
  filter_upwards [ae_mem_boxSet hR] with x hx; exact (hM x hx).trans (le_max_left _ _)

private lemma integral_perturbedGUE_eq_unifBox {N : ℕ} (hN : 0 < N) {s R : ℝ} (hs : 0 < s)
    (hR : 0 < R) {F : (Fin N × Fin N → ℝ) → ℝ} (hF_cont : Continuous F)
    (hF_supp : ∀ x, (∃ p, 2 * R < |x p|) → F x = 0) :
    ∫ g, F (fun p ↦ Real.sqrt (s / N) * g p) ∂gaussianMatrixMeasure N =
      ∫ x, (∏ p : Fin N × Fin N, 4 * R * gaussianHeatKernel s N (x p)) * F x ∂unifBoxPi N R := by
  let v : ℝ≥0 := ⟨s / N, div_nonneg hs.le (Nat.cast_nonneg N)⟩
  have hv : v ≠ 0 := fun h0 ↦ (div_pos hs (Nat.cast_pos.mpr hN)).ne' (congr_arg NNReal.toReal h0)
  have h1d : (gaussianReal 0 1).map (Real.sqrt (s / N) * ·) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]; congr 1
    exact NNReal.eq (Real.sq_sqrt (div_nonneg hs.le (Nat.cast_nonneg N)))
  have hmap : (gaussianMatrixMeasure N).map (fun g p ↦ Real.sqrt (s / N) * g p) =
      Measure.pi (fun _ : Fin N × Fin N ↦ gaussianReal 0 v) := by
    rw [gaussianMatrixMeasure_def N, Measure.pi_map_pi fun _ ↦ (by fun_prop)]; simp_rw [h1d]
  have hS_meas : AEMeasurable (fun g : Fin N × Fin N → ℝ ↦ fun p ↦ Real.sqrt (s / N) * g p)
      (gaussianMatrixMeasure N) :=
    (continuous_pi fun p ↦ continuous_const.mul (continuous_apply p)).measurable.aemeasurable
  let w : (Fin N × Fin N → ℝ) → ℝ := fun x ↦ ∏ p, 4 * R * gaussianHeatKernel s N (x p)
  have hw_nn (x : Fin N × Fin N → ℝ) : 0 ≤ w x :=
    Finset.prod_nonneg fun p _ ↦ mul_nonneg (by positivity) (gaussianHeatKernel_nonneg s N _)
  have hw_meas : Measurable (fun x ↦ ENNReal.ofReal (w x)) :=
    ENNReal.measurable_ofReal.comp ((continuous_finsetProd _ fun p _ ↦ continuous_const.mul
      ((continuous_gaussianHeatKernel s N).comp (continuous_apply p))).measurable)
  have hpi_eq : (Measure.pi (fun _ : Fin N × Fin N ↦ gaussianReal 0 v)).restrict (boxSet N R) =
      (unifBoxPi N R).withDensity (fun x ↦ ENNReal.ofReal (w x)) := by
    have hprob := isProbabilityMeasure_unifBox hR
    have hpi_res : (Measure.pi (fun _ : Fin N × Fin N ↦ gaussianReal 0 v)).restrict (boxSet N R) =
        Measure.pi (fun _ : Fin N × Fin N ↦
          (gaussianReal 0 v).restrict (Set.Icc (-(2 * R)) (2 * R))) := by
      symm; refine Measure.pi_eq fun S hS ↦ ?_
      rw [boxSet, Measure.restrict_apply (MeasurableSet.univ_pi hS), ← Set.pi_inter_distrib,
        Measure.pi_pi]
      exact Finset.prod_congr rfl fun p _ ↦ (Measure.restrict_apply (hS p)).symm
    rw [hpi_res, unifBoxPi]; refine Measure.pi_eq fun S hS ↦ ?_
    rw [withDensity_apply _ (MeasurableSet.univ_pi hS),
      ← lintegral_indicator (MeasurableSet.univ_pi hS)]
    let φ1 : ℝ → ℝ≥0∞ := fun u ↦ ENNReal.ofReal (4 * R * gaussianHeatKernel s N u)
    have hφ1_m : Measurable φ1 := ENNReal.measurable_ofReal.comp
      (continuous_const.mul (continuous_gaussianHeatKernel s N)).measurable
    have hind : (Set.univ.pi S).indicator (fun x ↦ ENNReal.ofReal (w x)) =
        fun x ↦ ∏ p, (S p).indicator φ1 (x p) := by
      ext x; by_cases hx : x ∈ Set.univ.pi S
      · rw [Set.indicator_of_mem hx, ENNReal.ofReal_prod_of_nonneg fun p _ ↦
          mul_nonneg (by positivity) (gaussianHeatKernel_nonneg s N _)]
        exact Finset.prod_congr rfl fun p _ ↦ (Set.indicator_of_mem (hx p (Set.mem_univ p)) φ1).symm
      · rw [Set.indicator_of_notMem hx]
        simp only [Set.mem_univ_pi, not_forall] at hx; obtain ⟨p, hp⟩ := hx
        exact (Finset.prod_eq_zero (Finset.mem_univ p) (Set.indicator_of_notMem hp φ1)).symm
    rw [hind, TauCeti.lintegral_fintype_prod_eq_prod (fun _ ↦ unifBox R)
      fun p ↦ hφ1_m.indicator (hS p)]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [lintegral_indicator (hS p), Measure.restrict_apply (hS p), gaussianReal_of_var_ne_zero 0 hv,
      withDensity_apply _ ((hS p).inter measurableSet_Icc), unifBox, Measure.restrict_smul,
      lintegral_smul_measure, smul_eq_mul, Measure.restrict_restrict (hS p),
      ← lintegral_const_mul _ hφ1_m]
    refine setLIntegral_congr_fun ((hS p).inter measurableSet_Icc) fun u _ ↦ ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul,
      gaussianPDF, gaussianHeatKernel_eq_gaussianPDFReal hs hN]; rfl
  have hstep2 : ∫ x, F x ∂Measure.pi (fun _ : Fin N × Fin N ↦ gaussianReal 0 v) =
      ∫ x in boxSet N R, F x ∂Measure.pi (fun _ : Fin N × Fin N ↦ gaussianReal 0 v) :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ hF_supp x (by
      simp only [boxSet, Set.mem_univ_pi, Set.mem_Icc, not_forall] at hx; obtain ⟨p, hp⟩ := hx
      exact ⟨p, by by_contra hle; exact hp (abs_le.mp (not_lt.mp hle))⟩)).symm
  rw [← integral_map hS_meas hF_cont.aestronglyMeasurable, hmap, hstep2, hpi_eq,
    integral_withDensity_eq_integral_toReal_smul hw_meas
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by
    dsimp only; rw [ENNReal.toReal_ofReal (hw_nn x), smul_eq_mul])

/-! ### Part 3: Factored Cutoff Heat-Flow Differentiation and Error Bounds -/

private def bumpUnit : ContDiffBump (0 : ℝ) := ⟨1, 3 / 2, zero_lt_one, by norm_num⟩

private lemma contDiff_bumpUnit : ContDiff ℝ (⊤ : ℕ∞) (bumpUnit : ℝ → ℝ) := bumpUnit.contDiff

private lemma bumpUnit_zero {y : ℝ} (hy : 3 / 2 ≤ |y|) : bumpUnit y = 0 := by
  by_contra hne
  have hmem : y ∈ Function.support (bumpUnit : ℝ → ℝ) := hne
  rw [bumpUnit.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at hmem
  dsimp only [bumpUnit] at hmem; linarith

private lemma bumpUnit_deriv_zero_in {y : ℝ} (hy : |y| < 1) :
    deriv (bumpUnit : ℝ → ℝ) y = 0 ∧ iteratedDeriv 2 (bumpUnit : ℝ → ℝ) y = 0 := by
  have hev : (bumpUnit : ℝ → ℝ) =ᶠ[𝓝 y] fun _ ↦ (1 : ℝ) :=
    Filter.eventually_of_mem
      (Metric.isOpen_ball.mem_nhds (by simpa [Real.dist_eq, bumpUnit] using hy))
      fun z hz ↦ bumpUnit.one_of_mem_closedBall (Metric.ball_subset_closedBall hz)
  exact ⟨by rw [hev.deriv_eq, deriv_const],
    by rw [hev.iteratedDeriv_eq 2, iteratedDeriv_const]; simp⟩

private lemma bumpUnit_deriv_zero_out {y : ℝ} (hy : 3 / 2 < |y|) :
    deriv (bumpUnit : ℝ → ℝ) y = 0 ∧ iteratedDeriv 2 (bumpUnit : ℝ → ℝ) y = 0 :=
  ⟨by simpa [iteratedDeriv_one] using
      iteratedDeriv_zero_outside (fun z hz ↦ bumpUnit_zero hz.le) 1 y hy,
    iteratedDeriv_zero_outside (fun z hz ↦ bumpUnit_zero hz.le) 2 y hy⟩

private def hkD1 (N : ℕ) (s u : ℝ) : ℝ := -(N * u / s) * gaussianHeatKernel s N u

private def hkD2 (N : ℕ) (s u : ℝ) : ℝ := ((N * u / s) ^ 2 - N / s) * gaussianHeatKernel s N u

private def cutoffStep {N : ℕ} (φ : ℝ → ℝ) (A : Matrix (Fin N) (Fin N) ℂ) (t R s : ℝ) : ℝ :=
  ∫ x, (∏ p : Fin N × Fin N, 4 * R * gaussianHeatKernel s N (x p) * bumpUnit (x p / R)) *
    contourDet (boxRadius A R) φ N (t - s) (hermSum A x) ∂unifBoxPi N R

private lemma cutoffStep_eq_integral_gaussian {N : ℕ} (hN : 0 < N) {t : ℝ}
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hsupp : HasCompactSupport φ)
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    {R s : ℝ} (hR : 1 ≤ R) (hs0 : 0 < s) (hst : s < t) :
    cutoffStep φ A t R s =
      ∫ g, (∏ p : Fin N × Fin N, bumpUnit (Real.sqrt (s / N) * g p / R)) *
        hgDetExt φ N (t - s) (eigSorted (isHermitian_perturbedGUE hA s g))
        ∂gaussianMatrixMeasure N := by
  have hR0 : 0 < R := by linarith
  have hL : 0 < boxRadius A R := boxRadius_pos A hR0
  have hhg_cont := (bound_and_continuous_hgDetExt hφ hsupp N).2
  let Φ : (Fin N × Fin N → ℝ) → ℝ := fun x ↦
    (∏ p : Fin N × Fin N, bumpUnit (x p / R)) *
      hgDetExt φ N (t - s) (eigSorted (isHermitian_hermSum hA x))
  have hΦ_cont : Continuous Φ :=
    (continuous_finsetProd _ fun p _ ↦ contDiff_bumpUnit.continuous.comp
      ((continuous_apply (A := fun _ : Fin N × Fin N ↦ ℝ) p).div_const R)).mul
      (hhg_cont.comp (continuous_const.prodMk
        (continuous_eigSorted_comp (continuous_hermSum A) (isHermitian_hermSum hA))))
  have hΦ_supp : ∀ x, (∃ p, 2 * R < |x p|) → Φ x = 0 := fun x ⟨p, hp⟩ ↦ by
    have h0 : bumpUnit (x p / R) = 0 := bumpUnit_zero (by
      rw [abs_div, abs_of_pos hR0, le_div_iff₀ hR0]; linarith)
    dsimp only [Φ]
    rw [Finset.prod_eq_zero (f := fun q ↦ (bumpUnit (x q / R) : ℝ)) (Finset.mem_univ p) h0,
      zero_mul]
  have heq_g : (∫ g, (∏ p, bumpUnit (Real.sqrt (s / N) * g p / R)) *
        hgDetExt φ N (t - s) (eigSorted (isHermitian_perturbedGUE hA s g))
        ∂gaussianMatrixMeasure N) =
      ∫ g, Φ (fun p ↦ Real.sqrt (s / N) * g p) ∂gaussianMatrixMeasure N :=
    integral_congr_ae (ae_of_all _ fun g ↦ by
      have hpe : eigSorted (isHermitian_perturbedGUE hA s g) =
          eigSorted (isHermitian_hermSum hA (fun p ↦ Real.sqrt (s / N) * g p)) := by
        rw [← dist_eq_zero]; exact le_antisymm ((dist_eigSorted_le _ _).trans (by
          rw [perturbedGUE_eq_hermSum A hs0.le g, sub_self, norm_zero])) dist_nonneg
      simp only [Φ, hpe])
  rw [heq_g, integral_perturbedGUE_eq_unifBox hN hs0 hR0 hΦ_cont hΦ_supp, cutoffStep]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only [Φ]; rw [Finset.prod_mul_distrib, mul_assoc]
  by_cases hx : ∀ p, |x p| ≤ 2 * R
  · have hnorm := norm_hermSum_lt A hR0 (x := x) fun p ↦ by linarith [hx p]
    rw [contourDet_eq_hgDet hL hφ hsupp hN (sub_pos.mpr hst) (isHermitian_hermSum hA x) hnorm,
      hgDetExt_of_pos hφ hsupp hN (sub_pos.mpr hst)]
    obtain ⟨σ, hσ⟩ := eigenvalues_eq_eigSorted_comp (isHermitian_hermSum hA x)
    rw [hσ, hgDet_comp_perm hφ.continuous hsupp]
  · push Not at hx; obtain ⟨p, hp⟩ := hx
    have h0 : bumpUnit (x p / R) = 0 := bumpUnit_zero (by
      rw [abs_div, abs_of_pos hR0, le_div_iff₀ hR0]; linarith)
    rw [Finset.prod_eq_zero (f := fun q ↦ (bumpUnit (x q / R) : ℝ)) (Finset.mem_univ p) h0]; ring

private lemma hasDerivAt_cutoffStep {N : ℕ} (hN : 0 < N) {t : ℝ}
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hsupp : HasCompactSupport φ)
    {A : Matrix (Fin N) (Fin N) ℂ} {R s : ℝ} (hR : 1 ≤ R) (hs0 : 0 < s) (hst : s < t) :
    HasDerivAt (cutoffStep φ A t R)
      (∫ x, ((∏ p, 4 * R * gaussianHeatKernel s N (x p) * bumpUnit (x p / R)) *
          (-deriv (fun τ ↦ contourDet (boxRadius A R) φ N τ (hermSum A x)) (t - s)) +
        (2 * (N : ℝ))⁻¹ * ∑ p, (4 * R * hkD2 N s (x p) * bumpUnit (x p / R) *
          ∏ q ∈ Finset.univ.erase p, 4 * R * gaussianHeatKernel s N (x q) * bumpUnit (x q / R)) *
          contourDet (boxRadius A R) φ N (t - s) (hermSum A x)) ∂unifBoxPi N R) s := by
  have hR0 : 0 < R := by linarith
  have hL : 0 < boxRadius A R := boxRadius_pos A hR0
  have hprob := isProbabilityMeasure_unifBox hR0
  have hprobPi : IsProbabilityMeasure (unifBoxPi N R) := by rw [unifBoxPi]; infer_instance
  let L : ℝ := boxRadius A R
  let η : ℝ → ℝ := fun u ↦ bumpUnit (u / R)
  let Φ : ℝ × Matrix (Fin N) (Fin N) ℂ → ℝ := fun q ↦ contourDet L φ N q.1 q.2
  have hη_c : Continuous η := contDiff_bumpUnit.continuous.comp (continuous_id.div_const R)
  have hΦ_cd := contDiffOn_contourDet hL hφ hsupp hN
  have hW_open : IsOpen (Set.Ioi (0 : ℝ) ×ˢ {X : Matrix (Fin N) (Fin N) ℂ | ‖X‖ < L}) :=
    isOpen_Ioi.prod (isOpen_lt continuous_norm continuous_const)
  have hnorm_B (x : Fin N × Fin N → ℝ) (hx : x ∈ boxSet N R) : ‖hermSum A x‖ < L :=
    norm_hermSum_lt A hR0 fun p ↦ by linarith [abs_le.mpr (hx p (Set.mem_univ p))]
  let δ : ℝ := min s (t - s) / 2
  have hδ : 0 < δ := half_pos (lt_min hs0 (sub_pos.mpr hst))
  let I_s : Set ℝ := Set.Icc (s - δ) (s + δ)
  have hI_sub (s' : ℝ) (hs' : s' ∈ I_s) : 0 < s' ∧ s' < t := by
    have h1 : δ ≤ s / 2 := div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
    have h2 : δ ≤ (t - s) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
    exact ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
  have hK_c := continuousOn_gaussianHeatKernel_joint hN
  have hK2_c : ContinuousOn (fun q : ℝ × ℝ ↦ hkD2 N q.1 q.2) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
    have hinv : ContinuousOn (fun q : ℝ × ℝ ↦ q.1⁻¹) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) :=
      continuousOn_fst.inv₀ fun q hq ↦ ne_of_gt hq.1
    have hrew : (fun q : ℝ × ℝ ↦ hkD2 N q.1 q.2) = fun q ↦
        (((N : ℝ) * q.2 * q.1⁻¹) ^ 2 - (N : ℝ) * q.1⁻¹) * gaussianHeatKernel q.1 N q.2 :=
      funext fun q ↦ by simp [hkD2, div_eq_mul_inv]
    rw [hrew]
    exact ((((continuousOn_const.mul continuousOn_snd).mul hinv).pow 2).sub
      (continuousOn_const.mul hinv)).mul hK_c
  let F' : ℝ → (Fin N × Fin N → ℝ) → ℝ := fun s' x ↦
    (∏ p, 4 * R * gaussianHeatKernel s' N (x p) * η (x p)) *
      (-fderiv ℝ Φ (t - s', hermSum A x) (1, 0)) +
    (2 * (N : ℝ))⁻¹ * ∑ p, (4 * R * hkD2 N s' (x p) * η (x p) *
      ∏ q ∈ Finset.univ.erase p, 4 * R * gaussianHeatKernel s' N (x q) * η (x q)) *
      contourDet L φ N (t - s') (hermSum A x)
  have hF'_cont : ContinuousOn (fun q : ℝ × (Fin N × Fin N → ℝ) ↦ F' q.1 q.2)
      (I_s ×ˢ boxSet N R) := by
    have hm_p (p : Fin N × Fin N) : ContinuousOn (fun q : ℝ × (Fin N × Fin N → ℝ) ↦ (q.1, q.2 p))
        (I_s ×ˢ boxSet N R) :=
      (continuous_fst.prodMk ((continuous_apply p).comp continuous_snd)).continuousOn
    have hp_c (p : Fin N × Fin N) : ContinuousOn (fun q : ℝ × (Fin N × Fin N → ℝ) ↦
        4 * R * gaussianHeatKernel q.1 N (q.2 p) * η (q.2 p)) (I_s ×ˢ boxSet N R) :=
      (continuousOn_const.mul (hK_c.comp (hm_p p) fun q hq ↦ ⟨(hI_sub q.1 hq.1).1, trivial⟩)).mul
        (hη_c.comp ((continuous_apply p).comp continuous_snd)).continuousOn
    have hmΦ : ContinuousOn (fun q : ℝ × (Fin N × Fin N → ℝ) ↦ (t - q.1, hermSum A q.2))
        (I_s ×ˢ boxSet N R) :=
      ((continuous_const.sub continuous_fst).prodMk
        ((continuous_hermSum A).comp continuous_snd)).continuousOn
    have hmaps : Set.MapsTo (fun q : ℝ × (Fin N × Fin N → ℝ) ↦ (t - q.1, hermSum A q.2))
        (I_s ×ˢ boxSet N R) (Set.Ioi (0 : ℝ) ×ˢ {X : Matrix (Fin N) (Fin N) ℂ | ‖X‖ < L}) :=
      fun q hq ↦ ⟨sub_pos.mpr (hI_sub q.1 hq.1).2, hnorm_B q.2 hq.2⟩
    refine ((continuousOn_finsetProd _ fun p _ ↦ hp_c p).mul
        (((hΦ_cd.continuousOn_fderiv_of_isOpen hW_open (by norm_num)).comp hmΦ hmaps).clm_apply
          continuousOn_const).neg).add
      (continuousOn_const.mul (continuousOn_finsetSum _ fun p _ ↦
        (((continuousOn_const.mul
          (hK2_c.comp (hm_p p) fun q hq ↦ ⟨(hI_sub q.1 hq.1).1, trivial⟩)).mul
          (hη_c.comp ((continuous_apply p).comp continuous_snd)).continuousOn).mul
          (continuousOn_finsetProd _ fun q _ ↦ hp_c q)).mul (hΦ_cd.continuousOn.comp hmΦ hmaps)))
  obtain ⟨M_d, hM_d⟩ := (isCompact_Icc.prod (isCompact_univ_pi fun _ ↦
    isCompact_Icc)).exists_bound_of_continuousOn hF'_cont
  have hF_int (s' : ℝ) (hs' : s' < t) : Integrable (fun x ↦
      (∏ p, 4 * R * gaussianHeatKernel s' N (x p) * η (x p)) *
        contourDet L φ N (t - s') (hermSum A x)) (unifBoxPi N R) :=
    integrable_of_continuousOn_boxSet hR0
      ((continuous_finsetProd _ fun p _ ↦ (continuous_const.mul
        ((continuous_gaussianHeatKernel s' N).comp (continuous_apply p))).mul
        (hη_c.comp (continuous_apply p))).continuousOn.mul
        (hΦ_cd.continuousOn.comp (continuousOn_const.prodMk (continuous_hermSum A).continuousOn)
          fun x hx ↦ ⟨sub_pos.mpr hs', hnorm_B x hx⟩))
  have hdom := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s' x ↦ (∏ p, 4 * R * gaussianHeatKernel s' N (x p) * η (x p)) *
      contourDet L φ N (t - s') (hermSum A x))
    (F' := F') (bound := fun _ ↦ max M_d 0) (s := Metric.ball s δ) (x₀ := s) (μ := unifBoxPi N R)
    (Metric.ball_mem_nhds s hδ)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds s hδ) fun s' hs' ↦ by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs'
      exact (hF_int s' (hI_sub s' ⟨by linarith, by linarith⟩).2).aestronglyMeasurable)
    (hF_int s hst)
    (integrable_of_continuousOn_boxSet hR0
      (hF'_cont.comp (continuousOn_const.prodMk continuousOn_id)
      fun x hx ↦ ⟨⟨by linarith, by linarith⟩, hx⟩)).aestronglyMeasurable
    (by filter_upwards [ae_mem_boxSet hR0] with x hx s' hs'
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs'
        exact (hM_d (s', x) ⟨⟨by linarith, by linarith⟩, hx⟩).trans (le_max_left _ _))
    (integrable_const (max M_d 0))
    (by filter_upwards [ae_mem_boxSet hR0] with x hx s' hs'
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs'
        have hbi := hI_sub s' ⟨by linarith, by linarith⟩
        have hmem : (t - s', hermSum A x) ∈
            Set.Ioi (0 : ℝ) ×ˢ {X : Matrix (Fin N) (Fin N) ℂ | ‖X‖ < L} :=
          ⟨sub_pos.mpr hbi.2, hnorm_B x hx⟩
        have hv_d : HasDerivAt (fun τ ↦ contourDet L φ N (t - τ) (hermSum A x))
            (-fderiv ℝ Φ (t - s', hermSum A x) (1, 0)) s' := by
          have hfd := ((hΦ_cd.contDiffAt (hW_open.mem_nhds hmem)).differentiableAt
            (by norm_num)).hasFDerivAt
          refine (hfd.comp_hasDerivAt s' (HasDerivAt.prodMk
            ((hasDerivAt_id s').const_sub t) (hasDerivAt_const s' (hermSum A x)))).congr_deriv ?_
          rw [show ((-1 : ℝ), (0 : Matrix (Fin N) (Fin N) ℂ)) = -((1 : ℝ), 0) by ext <;> simp,
            map_neg]; rfl
        have hprod_d : HasDerivAt (fun τ ↦ ∏ p, 4 * R * gaussianHeatKernel τ N (x p) * η (x p))
            ((2 * (N : ℝ))⁻¹ * ∑ p, 4 * R * hkD2 N s' (x p) * η (x p) *
              ∏ q ∈ Finset.univ.erase p, 4 * R * gaussianHeatKernel s' N (x q) * η (x q)) s' := by
          have hfac (p : Fin N × Fin N) (_ : p ∈ Finset.univ) :
              HasDerivAt (fun τ ↦ 4 * R * gaussianHeatKernel τ N (x p) * η (x p))
                ((2 * (N : ℝ))⁻¹ * (4 * R * hkD2 N s' (x p) * η (x p))) s' :=
            (((hasDerivAt_gaussianHeatKernel hN hbi.1 (x p)).2.2.const_mul (4 * R)).mul_const
              (η (x p))).congr_deriv (by dsimp only [hkD2]; ring)
          refine (HasDerivAt.fun_finsetProd hfac).congr_deriv ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ ↦ by rw [smul_eq_mul]; ring
        exact (hprod_d.mul hv_d).congr_deriv
          (by dsimp only [F']; rw [mul_assoc, Finset.sum_mul]; ring))
  refine hdom.2.congr_deriv (integral_congr_ae ?_)
  filter_upwards [ae_mem_boxSet hR0] with x hx
  have hmem : (t - s, hermSum A x) ∈
      Set.Ioi (0 : ℝ) ×ˢ {X : Matrix (Fin N) (Fin N) ℂ | ‖X‖ < L} :=
    ⟨sub_pos.mpr hst, hnorm_B x hx⟩
  have hfd := ((hΦ_cd.contDiffAt (hW_open.mem_nhds hmem)).differentiableAt
    (by norm_num)).hasFDerivAt
  have hdt : fderiv ℝ Φ (t - s, hermSum A x) (1, 0) =
      deriv (fun τ ↦ contourDet L φ N τ (hermSum A x)) (t - s) :=
    (hfd.comp_hasDerivAt (t - s) (HasDerivAt.prodMk (hasDerivAt_id (t - s))
      (hasDerivAt_const (t - s) (hermSum A x)))).deriv.symm
  dsimp only [F', η, L]; rw [hdt]

private lemma integrable_cutoffTerms {N : ℕ} (hN : 0 < N) {t : ℝ}
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hsupp : HasCompactSupport φ)
    (A : Matrix (Fin N) (Fin N) ℂ) {R s : ℝ} (hR : 1 ≤ R) (hst : s < t)
    (p : Fin N × Fin N) :
    Integrable (fun x ↦ (4 * R * hkD2 N s (x p) * bumpUnit (x p / R) *
        ∏ q ∈ Finset.univ.erase p, 4 * R * gaussianHeatKernel s N (x q) * bumpUnit (x q / R)) *
        contourDet (boxRadius A R) φ N (t - s) (hermSum A x)) (unifBoxPi N R) ∧
    Integrable (fun x ↦ (∏ q, 4 * R * gaussianHeatKernel s N (x q) * bumpUnit (x q / R)) *
        iteratedDeriv 2 (fun ε : ℝ ↦
          contourDet (boxRadius A R) φ N (t - s) (hermSum A x + (ε : ℂ) • gueHBasis N p)) 0)
        (unifBoxPi N R) ∧
    Integrable (fun x ↦ (4 * R * (iteratedDeriv 2 (fun u ↦ bumpUnit (u / R)) (x p) *
          gaussianHeatKernel s N (x p) +
        2 * deriv (fun u ↦ bumpUnit (u / R)) (x p) * hkD1 N s (x p)) *
        ∏ q ∈ Finset.univ.erase p, 4 * R * gaussianHeatKernel s N (x q) * bumpUnit (x q / R)) *
        contourDet (boxRadius A R) φ N (t - s) (hermSum A x)) (unifBoxPi N R) := by
  have hR0 : 0 < R := by linarith
  have hL : 0 < boxRadius A R := boxRadius_pos A hR0
  let L : ℝ := boxRadius A R
  let η : ℝ → ℝ := fun u ↦ bumpUnit (u / R)
  have hη_cd : ContDiff ℝ 2 η := (contDiff_bumpUnit.of_le (by simp)).comp (contDiff_id.div_const R)
  have hcd_vs : ContDiffOn ℝ 2 (contourDet L φ N (t - s))
      {X : Matrix (Fin N) (Fin N) ℂ | ‖X‖ < L} :=
    (contDiffOn_contourDet hL hφ hsupp hN).comp (contDiff_const.prodMk contDiff_id).contDiffOn
      fun X hX ↦ ⟨sub_pos.mpr hst, hX⟩
  have hnorm_B (x : Fin N × Fin N → ℝ) (hx : x ∈ boxSet N R) : ‖hermSum A x‖ < L :=
    norm_hermSum_lt A hR0 fun q ↦ by linarith [abs_le.mpr (hx q (Set.mem_univ q))]
  have hK1_c : Continuous (hkD1 N s) :=
    ((continuous_const.mul continuous_id).div_const s).neg.mul (continuous_gaussianHeatKernel s N)
  have hK2_c : Continuous (hkD2 N s) :=
    ((((continuous_const.mul continuous_id).div_const s).pow 2).sub continuous_const).mul
      (continuous_gaussianHeatKernel s N)
  have hfac_c (q : Fin N × Fin N) : Continuous (fun x : Fin N × Fin N → ℝ ↦
      4 * R * gaussianHeatKernel s N (x q) * η (x q)) :=
    (continuous_const.mul ((continuous_gaussianHeatKernel s N).comp (continuous_apply q))).mul
      (hη_cd.continuous.comp (continuous_apply q))
  have hv_c : ContinuousOn (fun x ↦ contourDet L φ N (t - s) (hermSum A x)) (boxSet N R) :=
    hcd_vs.continuousOn.comp (continuous_hermSum A).continuousOn hnorm_B
  refine ⟨integrable_of_continuousOn_boxSet hR0 ((((continuous_const.mul (hK2_c.comp
      (continuous_apply p))).mul (hη_cd.continuous.comp (continuous_apply p))).mul
      (continuous_finsetProd _ fun q _ ↦ hfac_c q)).continuousOn.mul hv_c),
    integrable_of_continuousOn_boxSet hR0 ((continuous_finsetProd _ fun q _ ↦
      hfac_c q).continuousOn.mul ((continuousOn_iteratedDeriv_two_dir
        (isOpen_lt continuous_norm continuous_const) hcd_vs p).comp
          (continuous_hermSum A).continuousOn hnorm_B)),
    integrable_of_continuousOn_boxSet hR0 ((((continuous_const.mul
      (((hη_cd.continuous_iteratedDeriv 2 le_rfl).comp (continuous_apply p)).mul
        ((continuous_gaussianHeatKernel s N).comp (continuous_apply p))
      |>.add ((continuous_const.mul ((hη_cd.continuous_deriv (by norm_num)).comp
        (continuous_apply p))).mul (hK1_c.comp (continuous_apply p))))).mul
      (continuous_finsetProd _ fun q _ ↦ hfac_c q)).continuousOn).mul hv_c)⟩

private lemma ibp_cutoffStep_coord {N : ℕ} (hN : 0 < N) {t : ℝ}
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hsupp : HasCompactSupport φ)
    {A : Matrix (Fin N) (Fin N) ℂ} {R s : ℝ} (hR : 1 ≤ R) (hs0 : 0 < s) (hst : s < t)
    (p : Fin N × Fin N) :
    ∫ x, (4 * R * hkD2 N s (x p) * bumpUnit (x p / R) *
        ∏ q ∈ Finset.univ.erase p, 4 * R * gaussianHeatKernel s N (x q) * bumpUnit (x q / R)) *
        contourDet (boxRadius A R) φ N (t - s) (hermSum A x) ∂unifBoxPi N R =
      (∫ x, (∏ q, 4 * R * gaussianHeatKernel s N (x q) * bumpUnit (x q / R)) *
          iteratedDeriv 2 (fun ε : ℝ ↦
            contourDet (boxRadius A R) φ N (t - s) (hermSum A x + (ε : ℂ) • gueHBasis N p)) 0
          ∂unifBoxPi N R) -
      ∫ x, (4 * R * (iteratedDeriv 2 (fun u ↦ bumpUnit (u / R)) (x p) *
            gaussianHeatKernel s N (x p) +
          2 * deriv (fun u ↦ bumpUnit (u / R)) (x p) * hkD1 N s (x p)) *
        ∏ q ∈ Finset.univ.erase p, 4 * R * gaussianHeatKernel s N (x q) * bumpUnit (x q / R)) *
        contourDet (boxRadius A R) φ N (t - s) (hermSum A x) ∂unifBoxPi N R := by
  have hR0 : 0 < R := by linarith
  have hL : 0 < boxRadius A R := boxRadius_pos A hR0
  have hprob := isProbabilityMeasure_unifBox hR0
  obtain ⟨hint1, hint2, hinterr⟩ := integrable_cutoffTerms hN hφ hsupp A hR hst p
  let L : ℝ := boxRadius A R
  let η : ℝ → ℝ := fun u ↦ bumpUnit (u / R)
  have hη_cd : ContDiff ℝ 2 η := (contDiff_bumpUnit.of_le (by simp)).comp (contDiff_id.div_const R)
  have hη_supp (u : ℝ) (hu : 3 / 2 * R ≤ |u|) : η u = 0 :=
    bumpUnit_zero (by rw [abs_div, abs_of_pos hR0, le_div_iff₀ hR0]; exact hu)
  have hcd_vs : ContDiffOn ℝ 2 (contourDet L φ N (t - s))
      {X : Matrix (Fin N) (Fin N) ℂ | ‖X‖ < L} :=
    (contDiffOn_contourDet hL hφ hsupp hN).comp (contDiff_const.prodMk contDiff_id).contDiffOn
      fun X hX ↦ ⟨sub_pos.mpr hst, hX⟩
  have hK2_c : Continuous (hkD2 N s) :=
    ((((continuous_const.mul continuous_id).div_const s).pow 2).sub continuous_const).mul
      (continuous_gaussianHeatKernel s N)
  have hpeel {f : (Fin N × Fin N → ℝ) → ℝ} (hf : Integrable f (unifBoxPi N R)) :
      ∫ x, f x ∂unifBoxPi N R = ∫ x, ∫ u, f (Function.update x p u) ∂unifBox R ∂unifBoxPi N R :=
    (TauCeti.integral_integral_update_pi (fun _ ↦ unifBox R) p hf).symm
  rw [hpeel hint1, hpeel hint2, hpeel hinterr, ← integral_sub]
  · refine integral_congr_ae ?_
    filter_upwards [ae_mem_boxSet hR0] with x hx
    let Cp : ℝ := ∏ q ∈ Finset.univ.erase p, 4 * R * gaussianHeatKernel s N (x q) * η (x q)
    let w : ℝ → ℝ := fun u ↦ contourDet L φ N (t - s) (hermSum A (Function.update x p u))
    have hupd_norm (u : ℝ) (hu : u ∈ Set.Ioo (-(5 / 2 * R)) (5 / 2 * R)) :
        ‖hermSum A (Function.update x p u)‖ < L := norm_hermSum_lt A hR0 fun q ↦ by
      by_cases hqp : q = p
      · subst hqp; rw [Function.update_self]; exact (abs_lt.mpr hu).le
      · rw [Function.update_of_ne hqp]; linarith [abs_le.mpr (hx q (Set.mem_univ q))]
    have hw_cd : ContDiffOn ℝ 2 w (Set.Ioo (-(5 / 2 * R)) (5 / 2 * R)) := by
      have hlin : ContDiff ℝ 2 (fun u : ℝ ↦ hermSum A (Function.update x p u)) := by
        have hrew : (fun u : ℝ ↦ hermSum A (Function.update x p u)) =
            fun u : ℝ ↦ hermSum A x + (u - x p) • gueHBasis N p := funext fun u ↦ by
          rw [hermSum_update A x p u]; ext i j; simp [Complex.real_smul]
        rw [hrew]; exact contDiff_const.add ((contDiff_id.sub contDiff_const).smul contDiff_const)
      exact hcd_vs.comp hlin.contDiffOn hupd_norm
    have hCp_u (u : ℝ) : ∏ q ∈ Finset.univ.erase p,
        4 * R * gaussianHeatKernel s N (Function.update x p u q) * η (Function.update x p u q) =
        Cp :=
      Finset.prod_congr rfl fun q hq ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hq)]
    have hd2_w (u : ℝ) : iteratedDeriv 2 w u = iteratedDeriv 2 (fun ε : ℝ ↦
        contourDet L φ N (t - s) (hermSum A (Function.update x p u) + (ε : ℂ) • gueHBasis N p))
        0 := by
      have hrew : w = fun y ↦ contourDet L φ N (t - s)
          (hermSum A (Function.update x p u) + ((y - u : ℝ) : ℂ) • gueHBasis N p) :=
        funext fun y ↦ by
          dsimp only [w]
          rw [← Function.update_idem (f := x) (a := p) (v := u) (w := y),
            hermSum_update A (Function.update x p u) p y, Function.update_self]
      rw [hrew, congr_fun (iteratedDeriv_comp_sub_const 2 u
        (f := fun ε : ℝ ↦ contourDet L φ N (t - s)
          (hermSum A (Function.update x p u) + (ε : ℂ) • gueHBasis N p))) u]
      simp only [sub_self]
    have hbox {f g : ℝ → ℝ} (hfg : ∀ u, f u = 4 * R * Cp * g u) :
        ∫ u, f u ∂unifBox R = Cp * ∫ u in (-(2 * R))..(2 * R), g u := by
      rw [integral_unifBox hR0, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      rw [hfg u]; field_simp [show (4 * R) ≠ 0 by positivity]
    have h1 : (∫ u, (4 * R * hkD2 N s (Function.update x p u p) * η (Function.update x p u p) *
          ∏ q ∈ Finset.univ.erase p, 4 * R * gaussianHeatKernel s N (Function.update x p u q) *
            η (Function.update x p u q)) *
          contourDet L φ N (t - s) (hermSum A (Function.update x p u)) ∂unifBox R) =
        Cp * ∫ u in (-(2 * R))..(2 * R), η u * w u * hkD2 N s u :=
      hbox fun u ↦ by rw [Function.update_self, hCp_u u]; dsimp only [w]; ring
    have h2 : (∫ u, (∏ q, 4 * R * gaussianHeatKernel s N (Function.update x p u q) *
          η (Function.update x p u q)) * iteratedDeriv 2 (fun ε : ℝ ↦ contourDet L φ N (t - s)
            (hermSum A (Function.update x p u) + (ε : ℂ) • gueHBasis N p)) 0 ∂unifBox R) =
        Cp * ∫ u in (-(2 * R))..(2 * R), η u * iteratedDeriv 2 w u * gaussianHeatKernel s N u :=
      hbox fun u ↦ by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ p), Function.update_self, hCp_u u, hd2_w u]
        ring
    have h3 : (∫ u, (4 * R * (iteratedDeriv 2 η (Function.update x p u p) *
          gaussianHeatKernel s N (Function.update x p u p) +
          2 * deriv η (Function.update x p u p) * hkD1 N s (Function.update x p u p)) *
          ∏ q ∈ Finset.univ.erase p, 4 * R * gaussianHeatKernel s N (Function.update x p u q) *
            η (Function.update x p u q)) *
          contourDet L φ N (t - s) (hermSum A (Function.update x p u)) ∂unifBox R) =
        Cp * ∫ u in (-(2 * R))..(2 * R),
          (iteratedDeriv 2 η u * gaussianHeatKernel s N u + 2 * deriv η u * hkD1 N s u) * w u :=
      hbox fun u ↦ by rw [Function.update_self, hCp_u u]; dsimp only [w]; ring
    rw [h1, h2, h3, ← mul_sub]; dsimp only [hkD1, hkD2]
    rw [intervalIntegral_eta_mul_h_deriv2 hR0 hη_cd hη_supp hw_cd
      (fun u ↦ (hasDerivAt_gaussianHeatKernel hN hs0 u).1)
      (fun u ↦ (hasDerivAt_gaussianHeatKernel hN hs0 u).2.1) hK2_c]
  · exact ((TauCeti.measurePreserving_update_prod_pi (fun _ ↦ unifBox R)
      p).integrable_comp_of_integrable hint2).integral_prod_left
  · exact ((TauCeti.measurePreserving_update_prod_pi (fun _ ↦ unifBox R)
      p).integrable_comp_of_integrable hinterr).integral_prod_left

private lemma norm_error_cutoffStep_coord_le {N : ℕ} (hN : 0 < N) {t : ℝ}
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hsupp : HasCompactSupport φ)
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    {C B₁ B₂ s₁ s R : ℝ} (hC_nn : 0 ≤ C) (hC_bd : ∀ u a, |hgDetExt φ N u a| ≤ C)
    (hB₁_nn : 0 ≤ B₁) (hB₁ : ∀ y, |deriv (bumpUnit : ℝ → ℝ) y| ≤ B₁)
    (hB₂_nn : 0 ≤ B₂) (hB₂ : ∀ y, |iteratedDeriv 2 (bumpUnit : ℝ → ℝ) y| ≤ B₂)
    (hs₁ : 0 < s₁) (hs1 : s₁ ≤ s) (hst : s < t) (hR : 1 ≤ R) (p : Fin N × Fin N) :
    |∫ x, (4 * R * (iteratedDeriv 2 (fun u ↦ bumpUnit (u / R)) (x p) *
            gaussianHeatKernel s N (x p) +
          2 * deriv (fun u ↦ bumpUnit (u / R)) (x p) * hkD1 N s (x p)) *
        ∏ q ∈ Finset.univ.erase p, 4 * R * gaussianHeatKernel s N (x q) * bumpUnit (x q / R)) *
        contourDet (boxRadius A R) φ N (t - s) (hermSum A x) ∂unifBoxPi N R| ≤
      ((B₂ + 3 * N / s₁ * B₁) * C / R) *
        (Real.sqrt t * ∫ w : ℝ, |w| ∂gaussianReal 0 1) := by
  have hR0 : 0 < R := by linarith
  have hs0 : 0 < s := lt_of_lt_of_le hs₁ hs1
  have hL : 0 < boxRadius A R := boxRadius_pos A hR0
  have hprob := isProbabilityMeasure_unifBox hR0
  let L : ℝ := boxRadius A R
  let η : ℝ → ℝ := fun u ↦ bumpUnit (u / R)
  have hnorm_B (x : Fin N × Fin N → ℝ) (hx : x ∈ boxSet N R) : ‖hermSum A x‖ < L :=
    norm_hermSum_lt A hR0 fun q ↦ by linarith [abs_le.mpr (hx q (Set.mem_univ q))]
  have hinterr := (integrable_cutoffTerms hN hφ hsupp A hR hst p).2.2
  have hpt : ∀ᵐ x ∂unifBoxPi N R,
      |(4 * R * (iteratedDeriv 2 η (x p) * gaussianHeatKernel s N (x p) +
          2 * deriv η (x p) * hkD1 N s (x p)) *
        ∏ q ∈ Finset.univ.erase p, 4 * R * gaussianHeatKernel s N (x q) * η (x q)) *
        contourDet L φ N (t - s) (hermSum A x)| ≤
      ((B₂ + 3 * N / s₁ * B₁) * C / R) *
        ∏ q : Fin N × Fin N,
          (if q = p then |x q| else 1) * (4 * R * gaussianHeatKernel s N (x q)) := by
    filter_upwards [ae_mem_boxSet hR0] with x hx
    have hpr_pos : 0 ≤ ∏ q : Fin N × Fin N,
        (if q = p then |x q| else 1) * (4 * R * gaussianHeatKernel s N (x q)) :=
      Finset.prod_nonneg fun q _ ↦ mul_nonneg (by split_ifs <;> positivity)
        (mul_nonneg (by positivity) (gaussianHeatKernel_nonneg s N _))
    have hd1_eq : deriv η (x p) = R⁻¹ * deriv (bumpUnit : ℝ → ℝ) (x p / R) := by
      rw [((contDiff_bumpUnit.differentiable (by simp) (x p / R)).hasDerivAt.comp (x p)
        ((hasDerivAt_id (x p)).mul_const R⁻¹) |>.congr_of_eventuallyEq
          (Eventually.of_forall fun u ↦ by simp [η, div_eq_mul_inv])).deriv]
      ring
    have hd2_eq :
        iteratedDeriv 2 η (x p) = R⁻¹ ^ 2 * iteratedDeriv 2 (bumpUnit : ℝ → ℝ) (x p / R) := by
      have hrew : η = fun u ↦ bumpUnit (R⁻¹ * u) := funext fun u ↦ by simp [η, div_eq_inv_mul]
      rw [hrew, congr_fun (iteratedDeriv_comp_const_mul
        (contDiff_bumpUnit.of_le (by simp)) R⁻¹) (x p)]
      simp [div_eq_inv_mul]
    by_cases h1 : |x p| < R
    · have hlt1 : |x p / R| < 1 := by rw [abs_div, abs_of_pos hR0, div_lt_one hR0]; exact h1
      rw [hd1_eq, hd2_eq, (bumpUnit_deriv_zero_in hlt1).1, (bumpUnit_deriv_zero_in hlt1).2]
      simp only [mul_zero, zero_mul, add_zero, abs_zero]; positivity
    · by_cases h2 : 3 / 2 * R < |x p|
      · have hgt : 3 / 2 < |x p / R| := by
          rw [abs_div, abs_of_pos hR0, lt_div_iff₀ hR0]; exact h2
        rw [hd1_eq, hd2_eq, (bumpUnit_deriv_zero_out hgt).1, (bumpUnit_deriv_zero_out hgt).2]
        simp only [mul_zero, zero_mul, add_zero, abs_zero]; positivity
      · push Not at h1 h2
        have hv_bd : |contourDet L φ N (t - s) (hermSum A x)| ≤ C := by
          rw [contourDet_eq_hgDet hL hφ hsupp hN (sub_pos.mpr hst)
            (isHermitian_hermSum hA x) (hnorm_B x hx),
            ← hgDetExt_of_pos hφ hsupp hN (sub_pos.mpr hst)]
          exact hC_bd _ _
        have hcomb : |iteratedDeriv 2 η (x p) - 2 * (N * x p / s) * deriv η (x p)| ≤
            B₂ + 3 * N / s₁ * B₁ := by
          rw [hd1_eq, hd2_eq]
          have hRinv : R⁻¹ ^ 2 ≤ 1 := by
            nlinarith [inv_le_one_of_one_le₀ hR, inv_nonneg.mpr hR0.le]
          have ha : |R⁻¹ ^ 2 * iteratedDeriv 2 (bumpUnit : ℝ → ℝ) (x p / R)| ≤ B₂ := by
            rw [abs_mul, abs_of_nonneg (sq_nonneg R⁻¹)]
            exact (mul_le_mul hRinv (hB₂ _) (abs_nonneg _) zero_le_one).trans_eq (one_mul B₂)
          have hb : |2 * (N * x p / s) * (R⁻¹ * deriv (bumpUnit : ℝ → ℝ) (x p / R))| ≤
              3 * N / s₁ * B₁ := by
            simp only [abs_mul, abs_div, abs_of_pos hs0, abs_of_pos (inv_pos.mpr hR0),
              abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            have hxs : 2 * (N * |x p| / s) * R⁻¹ ≤ 3 * N / s₁ := by
              have h1' : |x p| * R⁻¹ ≤ 3 / 2 := (mul_inv_le_iff₀ hR0).mpr h2
              have h2' : s⁻¹ ≤ s₁⁻¹ := inv_anti₀ hs₁ hs1
              have h3' : 2 * (N : ℝ) * (|x p| * R⁻¹) ≤ 3 * N := by
                nlinarith [Nat.cast_nonneg (α := ℝ) N]
              rw [show 2 * (N * |x p| / s) * R⁻¹ = 2 * N * (|x p| * R⁻¹) * s⁻¹ by ring,
                div_eq_mul_inv]
              exact mul_le_mul h3' h2' (inv_nonneg.mpr hs0.le) (by positivity)
            rw [← mul_assoc]
            exact mul_le_mul hxs (hB₁ _) (abs_nonneg _) (by positivity)
          exact (abs_sub _ _).trans (add_le_add ha hb)
        have hfac_eq : iteratedDeriv 2 η (x p) * gaussianHeatKernel s N (x p) +
            2 * deriv η (x p) * hkD1 N s (x p) =
            (iteratedDeriv 2 η (x p) - 2 * (N * x p / s) * deriv η (x p)) *
              gaussianHeatKernel s N (x p) := by dsimp only [hkD1]; ring
        have hprod_eq : ∏ q : Fin N × Fin N,
              (if q = p then |x q| else 1) * (4 * R * gaussianHeatKernel s N (x q)) =
            |x p| * (4 * R * gaussianHeatKernel s N (x p)) *
              ∏ q ∈ Finset.univ.erase p, 4 * R * gaussianHeatKernel s N (x q) := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ p)]
          simp only [↓reduceIte]; congr 1
          exact Finset.prod_congr rfl fun q hq ↦ by
            simp only [Finset.ne_of_mem_erase hq, ↓reduceIte, one_mul]
        have her_bd :
            |∏ q ∈ Finset.univ.erase p, 4 * R * gaussianHeatKernel s N (x q) * η (x q)| ≤
            ∏ q ∈ Finset.univ.erase p, 4 * R * gaussianHeatKernel s N (x q) := by
          rw [Finset.abs_prod]
          refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun q _ ↦ ?_
          have hnn := mul_nonneg (by positivity : (0 : ℝ) ≤ 4 * R)
            (gaussianHeatKernel_nonneg s N (x q))
          rw [abs_mul, abs_of_nonneg hnn, abs_of_nonneg bumpUnit.nonneg]
          exact mul_le_of_le_one_right hnn bumpUnit.le_one
        rw [hfac_eq, hprod_eq]
        simp only [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4), abs_of_pos hR0,
          abs_of_nonneg (gaussianHeatKernel_nonneg s N _)]
        have hrat : 1 ≤ |x p| / R := (one_le_div hR0).mpr h1
        have h4g : 0 ≤ 4 * R * gaussianHeatKernel s N (x p) :=
          mul_nonneg (by positivity) (gaussianHeatKernel_nonneg s N _)
        have hnn1 : 0 ≤ (4 * R * gaussianHeatKernel s N (x p)) *
            ∏ q ∈ Finset.univ.erase p, 4 * R * gaussianHeatKernel s N (x q) :=
          mul_nonneg h4g (Finset.prod_nonneg fun _ _ ↦
            mul_nonneg (by positivity) (gaussianHeatKernel_nonneg s N _))
        have hstep1 : |iteratedDeriv 2 η (x p) - 2 * (N * x p / s) * deriv η (x p)| *
            (4 * R * gaussianHeatKernel s N (x p)) *
            |∏ q ∈ Finset.univ.erase p, 4 * R * gaussianHeatKernel s N (x q) * η (x q)| *
            |contourDet L φ N (t - s) (hermSum A x)| ≤
            (B₂ + 3 * N / s₁ * B₁) * (4 * R * gaussianHeatKernel s N (x p)) *
            (∏ q ∈ Finset.univ.erase p, 4 * R * gaussianHeatKernel s N (x q)) * C := by
          gcongr
          exact mul_nonneg (mul_nonneg (by positivity) h4g) (Finset.prod_nonneg fun _ _ ↦
            mul_nonneg (by positivity) (gaussianHeatKernel_nonneg s N _))
        have hstep2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrat
          (by positivity : 0 ≤ (B₂ + 3 * N / s₁ * B₁) * C)) hnn1
        calc 4 * R * (|iteratedDeriv 2 η (x p) - 2 * (N * x p / s) * deriv η (x p)| *
                gaussianHeatKernel s N (x p)) *
                |∏ q ∈ Finset.univ.erase p, 4 * R * gaussianHeatKernel s N (x q) * η (x q)| *
                |contourDet L φ N (t - s) (hermSum A x)|
            = |iteratedDeriv 2 η (x p) - 2 * (N * x p / s) * deriv η (x p)| *
                (4 * R * gaussianHeatKernel s N (x p)) *
                |∏ q ∈ Finset.univ.erase p, 4 * R * gaussianHeatKernel s N (x q) * η (x q)| *
                |contourDet L φ N (t - s) (hermSum A x)| := by ring
          _ ≤ (B₂ + 3 * N / s₁ * B₁) * (4 * R * gaussianHeatKernel s N (x p)) *
                (∏ q ∈ Finset.univ.erase p, 4 * R * gaussianHeatKernel s N (x q)) * C := hstep1
          _ = (B₂ + 3 * N / s₁ * B₁) * C * 1 * ((4 * R * gaussianHeatKernel s N (x p)) *
                ∏ q ∈ Finset.univ.erase p, 4 * R * gaussianHeatKernel s N (x q)) := by ring
          _ ≤ (B₂ + 3 * N / s₁ * B₁) * C * (|x p| / R) * ((4 * R * gaussianHeatKernel s N (x p)) *
                ∏ q ∈ Finset.univ.erase p, 4 * R * gaussianHeatKernel s N (x q)) := hstep2
          _ = ((B₂ + 3 * N / s₁ * B₁) * C / R) * (|x p| * (4 * R * gaussianHeatKernel s N (x p)) *
                ∏ q ∈ Finset.univ.erase p, 4 * R * gaussianHeatKernel s N (x q)) := by ring
  have hint_rhs : Integrable (fun x ↦ ((B₂ + 3 * N / s₁ * B₁) * C / R) *
      ∏ q : Fin N × Fin N, (if q = p then |x q| else 1) *
        (4 * R * gaussianHeatKernel s N (x q))) (unifBoxPi N R) := by
    refine (integrable_of_continuousOn_boxSet hR0
      (continuous_finsetProd _ fun q _ ↦ ?_).continuousOn).const_mul _
    by_cases hq : q = p
    · simp only [hq, ↓reduceIte]
      exact (continuous_abs.comp (continuous_apply p)).mul
        (continuous_const.mul ((continuous_gaussianHeatKernel s N).comp (continuous_apply p)))
    · simp only [hq, ↓reduceIte]
      exact continuous_const.mul
        (continuous_const.mul ((continuous_gaussianHeatKernel s N).comp (continuous_apply q)))
  have h1d_one : ∫ u, 4 * R * gaussianHeatKernel s N u ∂unifBox R ≤ 1 := by
    rw [integral_unifBox hR0, ← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le (by linarith),
      show (fun u ↦ (4 * R)⁻¹ * (4 * R * gaussianHeatKernel s N u)) = gaussianHeatKernel s N from
        funext fun u ↦ by rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul],
      ← integral_gaussianHeatKernel hs0 hN]
    refine setIntegral_le_integral ?_ (ae_of_all _ fun u ↦ gaussianHeatKernel_nonneg s N u)
    rw [show gaussianHeatKernel s N =
        gaussianPDFReal 0 ⟨s / N, div_nonneg hs0.le (Nat.cast_nonneg N)⟩ from
      funext fun u ↦ gaussianHeatKernel_eq_gaussianPDFReal hs0 hN u]
    exact integrable_gaussianPDFReal 0 _
  have h1d_abs : ∫ u, |u| * (4 * R * gaussianHeatKernel s N u) ∂unifBox R ≤
      Real.sqrt t * ∫ w : ℝ, |w| ∂gaussianReal 0 1 := by
    rw [integral_unifBox hR0, ← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le (by linarith),
      show (fun u ↦ (4 * R)⁻¹ * (|u| * (4 * R * gaussianHeatKernel s N u))) =
        fun u ↦ |u| * gaussianHeatKernel s N u from
        funext fun u ↦ by field_simp [show (4 * R) ≠ 0 by positivity]]
    let v : ℝ≥0 := ⟨s / N, div_nonneg hs0.le (Nat.cast_nonneg N)⟩
    have hv : v ≠ 0 :=
      fun h0 ↦ (div_pos hs0 (Nat.cast_pos.mpr hN)).ne' (congr_arg NNReal.toReal h0)
    have hint_abs : Integrable (fun u : ℝ ↦ |u| * gaussianHeatKernel s N u) volume :=
      (integrable_gaussianHeatKernel_mul_one_add_abs_pow hs0 hN 1).mono'
        (continuous_abs.mul (continuous_gaussianHeatKernel s N)).aestronglyMeasurable
        (ae_of_all _ fun u ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (gaussianHeatKernel_nonneg s N u),
            pow_one]; nlinarith [gaussianHeatKernel_nonneg s N u])
    have hle1 : ∫ u in Set.Ioc (-(2 * R)) (2 * R), |u| * gaussianHeatKernel s N u ≤
        ∫ u : ℝ, |u| * gaussianHeatKernel s N u :=
      setIntegral_le_integral hint_abs (ae_of_all _ fun u ↦
        mul_nonneg (abs_nonneg u) (gaussianHeatKernel_nonneg s N u))
    have hmap : (gaussianReal 0 1).map (Real.sqrt (s / N) * ·) = gaussianReal 0 v := by
      rw [gaussianReal_map_const_mul, mul_zero, mul_one]; congr 1
      exact NNReal.eq (Real.sq_sqrt (div_nonneg hs0.le (Nat.cast_nonneg N)))
    have heq_int : ∫ u : ℝ, |u| * gaussianHeatKernel s N u =
        Real.sqrt (s / N) * ∫ w : ℝ, |w| ∂gaussianReal 0 1 := by
      rw [show (fun u : ℝ ↦ |u| * gaussianHeatKernel s N u) = fun u ↦ gaussianPDFReal 0 v u • |u|
            from funext fun u ↦ by
              rw [gaussianHeatKernel_eq_gaussianPDFReal hs0 hN, smul_eq_mul, mul_comm]; rfl,
        ← integral_gaussianReal_eq_integral_smul hv, ← hmap,
        integral_map (by fun_prop) continuous_abs.aestronglyMeasurable, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun w ↦ by
        dsimp only; rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)])
    rw [heq_int] at hle1
    exact hle1.trans (mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt ((div_le_self hs0.le (by exact_mod_cast hN)).trans hst.le))
      (integral_nonneg fun _ ↦ abs_nonneg _))
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono_ae hinterr.norm hint_rhs hpt).trans ?_)
  rw [integral_const_mul, unifBoxPi]
  have hprod_int : ∫ a : Fin N × Fin N → ℝ,
        ∏ q, (if q = p then |a q| else 1) * (4 * R * gaussianHeatKernel s N (a q))
        ∂Measure.pi (fun _ : Fin N × Fin N ↦ unifBox R) =
      ∏ q : Fin N × Fin N, ∫ u, (if q = p then |u| else 1) *
        (4 * R * gaussianHeatKernel s N u) ∂unifBox R :=
    MeasureTheory.integral_fintype_prod_eq_prod
      (f := fun q u ↦ (if q = p then |u| else 1) * (4 * R * gaussianHeatKernel s N u))
  rw [hprod_int]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ p)]
  simp only [↓reduceIte]
  have hrest : ∏ q ∈ Finset.univ.erase p,
      ∫ u, (if q = p then |u| else 1) * (4 * R * gaussianHeatKernel s N u) ∂unifBox R ≤ 1 :=
    Finset.prod_le_one₀ (fun q _ ↦ integral_nonneg fun u ↦ mul_nonneg
      (by split_ifs <;> positivity) (mul_nonneg (by positivity) (gaussianHeatKernel_nonneg s N u)))
      fun q hq ↦ by simpa [Finset.ne_of_mem_erase hq] using h1d_one
  exact (mul_le_of_le_one_right (integral_nonneg fun u ↦
    mul_nonneg (abs_nonneg u) (mul_nonneg (by positivity) (gaussianHeatKernel_nonneg s N u)))
    hrest).trans h1d_abs

private lemma cutoffFlow_eq_of_mem_Ioo {N : ℕ} (hN : 0 < N) {t : ℝ}
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hsupp : HasCompactSupport φ)
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₁₂ : s₁ ≤ s₂) (hs₂ : s₂ < t) :
    ∫ g, hgDetExt φ N (t - s₁) (eigSorted (isHermitian_perturbedGUE hA s₁ g))
        ∂gaussianMatrixMeasure N =
      ∫ g, hgDetExt φ N (t - s₂) (eigSorted (isHermitian_perturbedGUE hA s₂ g))
        ∂gaussianMatrixMeasure N := by
  obtain ⟨⟨C, hC_nn, hC_bd⟩, hhg_cont⟩ := bound_and_continuous_hgDetExt hφ hsupp N
  obtain ⟨B₁, hB₁_nn, hB₁⟩ := exists_bound_of_continuous_zero_outside
    (contDiff_bumpUnit.continuous_deriv (by simp)) fun _ hy ↦ (bumpUnit_deriv_zero_out hy).1
  obtain ⟨B₂, hB₂_nn, hB₂⟩ := exists_bound_of_continuous_zero_outside
    (contDiff_iteratedDeriv_top contDiff_bumpUnit 2).continuous fun _ hy ↦
      (bumpUnit_deriv_zero_out hy).2
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  let F : ℝ → ℝ := fun s ↦
    ∫ g, hgDetExt φ N (t - s) (eigSorted (isHermitian_perturbedGUE hA s g)) ∂gaussianMatrixMeasure N
  have hstep_lim (s : ℝ) (hs0 : 0 < s) (hst : s < t) :
      Tendsto (fun n : ℕ ↦ cutoffStep φ A t ((n : ℝ) + 1) s) atTop (𝓝 (F s)) := by
    have hrew : (fun n : ℕ ↦ cutoffStep φ A t ((n : ℝ) + 1) s) = fun n : ℕ ↦
        ∫ g, (∏ p, bumpUnit (Real.sqrt (s / N) * g p / ((n : ℝ) + 1))) *
          hgDetExt φ N (t - s) (eigSorted (isHermitian_perturbedGUE hA s g))
          ∂gaussianMatrixMeasure N :=
      funext fun n ↦ cutoffStep_eq_integral_gaussian hN hφ hsupp hA
        (hR := by linarith [Nat.cast_nonneg (α := ℝ) n]) hs0 hst
    rw [hrew]
    have hcont_hg := hhg_cont.comp ((continuous_const (y := t - s)).prodMk
      (continuous_eigSorted_comp (continuous_perturbedGUE A s) (isHermitian_perturbedGUE hA s)))
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ C)
      (fun n ↦ ((continuous_finsetProd _ fun p _ ↦ contDiff_bumpUnit.continuous.comp
        ((continuous_const.mul (continuous_apply p)).div_const _)).mul
          hcont_hg).aestronglyMeasurable)
      (integrable_const C) (fun n ↦ ae_of_all _ fun g ↦ ?_) (ae_of_all _ fun g ↦ ?_)
    · rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
      have hpr : ∏ p : Fin N × Fin N, |bumpUnit (Real.sqrt (s / N) * g p / ((n : ℝ) + 1))| ≤ 1 :=
        Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun p _ ↦ by
          rw [abs_of_nonneg bumpUnit.nonneg]; exact bumpUnit.le_one
      exact (mul_le_mul hpr (hC_bd _ _) (abs_nonneg _) zero_le_one).trans_eq (one_mul C)
    · have h1 : Tendsto (fun n : ℕ ↦ ∏ p, bumpUnit (Real.sqrt (s / N) * g p / ((n : ℝ) + 1)))
          atTop (𝓝 1) := by
        refine tendsto_const_nhds.congr' ?_
        obtain ⟨M, hM⟩ := exists_nat_gt (∑ p : Fin N × Fin N, |Real.sqrt (s / N) * g p|)
        filter_upwards [Filter.eventually_ge_atTop M] with n hn
        symm; refine Finset.prod_eq_one fun p _ ↦ bumpUnit.one_of_mem_closedBall ?_
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_div,
          abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
        dsimp only [bumpUnit]
        rw [div_le_one (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
        have hle := Finset.single_le_sum (f := fun q ↦ |Real.sqrt (s / N) * g q|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ p)
        have hMn : (M : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.le_succ_of_le hn
        linarith
      simpa using h1.mul_const _
  let K_bd : ℝ := (2 * (N : ℝ))⁻¹ * (N : ℝ) ^ 2 * ((B₂ + 3 * N / s₁ * B₁) * C) *
      (Real.sqrt t * ∫ w : ℝ, |w| ∂gaussianReal 0 1)
  have hstep_diff (R : ℝ) (hR : 1 ≤ R) :
      |cutoffStep φ A t R s₂ - cutoffStep φ A t R s₁| ≤ K_bd / R * |s₂ - s₁| := by
    have hR0 : 0 < R := by linarith
    have hL : 0 < boxRadius A R := boxRadius_pos A hR0
    let L : ℝ := boxRadius A R
    let η : ℝ → ℝ := fun u ↦ bumpUnit (u / R)
    have hη_c : Continuous η := contDiff_bumpUnit.continuous.comp (continuous_id.div_const R)
    have hΦ_cd := contDiffOn_contourDet hL hφ hsupp hN
    have hW_open : IsOpen (Set.Ioi (0 : ℝ) ×ˢ {X : Matrix (Fin N) (Fin N) ℂ | ‖X‖ < L}) :=
      isOpen_Ioi.prod (isOpen_lt continuous_norm continuous_const)
    have hnorm_B (x : Fin N × Fin N → ℝ) (hx : x ∈ boxSet N R) : ‖hermSum A x‖ < L :=
      norm_hermSum_lt A hR0 fun q ↦ by linarith [abs_le.mpr (hx q (Set.mem_univ q))]
    have hderiv_bd (s : ℝ) (hs : s ∈ Set.Icc s₁ s₂) :
        ∃ d : ℝ, HasDerivAt (cutoffStep φ A t R) d s ∧ |d| ≤ K_bd / R := by
      have hs0 : 0 < s := lt_of_lt_of_le hs₁ hs.1
      have hst : s < t := lt_of_le_of_lt hs.2 hs₂
      refine ⟨_, hasDerivAt_cutoffStep hN hφ hsupp hR hs0 hst, ?_⟩
      have hint_dt : Integrable (fun x ↦ (∏ p, 4 * R * gaussianHeatKernel s N (x p) * η (x p)) *
          (-deriv (fun τ ↦ contourDet L φ N τ (hermSum A x)) (t - s))) (unifBoxPi N R) :=
        integrable_of_continuousOn_boxSet hR0 ((continuous_finsetProd _ fun p _ ↦
          (continuous_const.mul ((continuous_gaussianHeatKernel s N).comp
            (continuous_apply p))).mul (hη_c.comp (continuous_apply p))).continuousOn.mul
          (((hΦ_cd.continuousOn_fderiv_of_isOpen hW_open (by norm_num)).comp
            (continuousOn_const.prodMk (continuous_hermSum A).continuousOn)
            fun x hx ↦ ⟨sub_pos.mpr hst, hnorm_B x hx⟩).clm_apply
              (continuousOn_const (c := ((1 : ℝ), (0 : Matrix (Fin N) (Fin N) ℂ)))) |>.neg.congr
          fun x hx ↦ by
            have hmem : (t - s, hermSum A x) ∈
                Set.Ioi (0 : ℝ) ×ˢ {X : Matrix (Fin N) (Fin N) ℂ | ‖X‖ < L} :=
              ⟨sub_pos.mpr hst, hnorm_B x hx⟩
            have hfd := ((hΦ_cd.contDiffAt (hW_open.mem_nhds hmem)).differentiableAt
              (by norm_num)).hasFDerivAt
            have hcomp := HasFDerivAt.comp_hasDerivAt (t - s) hfd
              (HasDerivAt.prodMk (hasDerivAt_id (t - s)) (hasDerivAt_const (t - s) (hermSum A x)))
            exact congr_arg Neg.neg hcomp.deriv))
      have hint_t1 (p : Fin N × Fin N) := (integrable_cutoffTerms hN hφ hsupp A hR hst p).1
      have hint_t2 (p : Fin N × Fin N) := (integrable_cutoffTerms hN hφ hsupp A hR hst p).2.1
      have heq : (∫ x, ((∏ p, 4 * R * gaussianHeatKernel s N (x p) * η (x p)) *
            (-deriv (fun τ ↦ contourDet L φ N τ (hermSum A x)) (t - s)) +
            (2 * (N : ℝ))⁻¹ * ∑ p, (4 * R * hkD2 N s (x p) * η (x p) *
              ∏ q ∈ Finset.univ.erase p, 4 * R * gaussianHeatKernel s N (x q) * η (x q)) *
              contourDet L φ N (t - s) (hermSum A x)) ∂unifBoxPi N R) =
          -(2 * (N : ℝ))⁻¹ * ∑ p, ∫ x, (4 * R * (iteratedDeriv 2 η (x p) *
            gaussianHeatKernel s N (x p) + 2 * deriv η (x p) * hkD1 N s (x p)) *
            ∏ q ∈ Finset.univ.erase p, 4 * R * gaussianHeatKernel s N (x q) * η (x q)) *
            contourDet L φ N (t - s) (hermSum A x) ∂unifBoxPi N R := by
        rw [integral_add hint_dt ((integrable_finsetSum _ fun p _ ↦ hint_t1 p).const_mul _),
          integral_const_mul, integral_finsetSum _ fun p _ ↦ hint_t1 p]
        simp_rw [ibp_cutoffStep_coord hN hφ hsupp hR hs0 hst]
        rw [Finset.sum_sub_distrib, mul_sub]
        have hpde0 : (∫ x, (∏ p, 4 * R * gaussianHeatKernel s N (x p) * η (x p)) *
              (-deriv (fun τ ↦ contourDet L φ N τ (hermSum A x)) (t - s)) ∂unifBoxPi N R) +
            (2 * (N : ℝ))⁻¹ * ∑ p, ∫ x, (∏ q, 4 * R * gaussianHeatKernel s N (x q) * η (x q)) *
              iteratedDeriv 2 (fun ε : ℝ ↦ contourDet L φ N (t - s)
                (hermSum A x + (ε : ℂ) • gueHBasis N p)) 0 ∂unifBoxPi N R = 0 := by
          rw [← integral_finsetSum _ fun p _ ↦ hint_t2 p, ← integral_const_mul,
            ← integral_add hint_dt ((integrable_finsetSum _ fun p _ ↦ hint_t2 p).const_mul _)]
          refine integral_eq_zero_of_ae ?_
          filter_upwards [ae_mem_boxSet hR0] with x hx
          have hpde := contourDet_heat_pde hL hφ hsupp hN (sub_pos.mpr hst)
            (isHermitian_hermSum hA x) (hnorm_B x hx)
          dsimp only [η, L, Pi.zero_apply]
          rw [← Finset.mul_sum, hpde]; field_simp [hN0]; ring
        linarith
      rw [heq, abs_mul, abs_neg, abs_of_pos (inv_pos.mpr (by positivity))]
      have hsum_le : |∑ p : Fin N × Fin N, ∫ x, (4 * R * (iteratedDeriv 2 η (x p) *
            gaussianHeatKernel s N (x p) + 2 * deriv η (x p) * hkD1 N s (x p)) *
            ∏ q ∈ Finset.univ.erase p, 4 * R * gaussianHeatKernel s N (x q) * η (x q)) *
            contourDet L φ N (t - s) (hermSum A x) ∂unifBoxPi N R| ≤
          (N : ℝ) ^ 2 * (((B₂ + 3 * N / s₁ * B₁) * C / R) *
            (Real.sqrt t * ∫ w : ℝ, |w| ∂gaussianReal 0 1)) :=
        (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun p _ ↦
          norm_error_cutoffStep_coord_le hN hφ hsupp hA hC_nn hC_bd hB₁_nn hB₁ hB₂_nn hB₂
            hs₁ hs.1 hst hR p).trans_eq (by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_mul]; ring))
      exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq
        (by dsimp only [K_bd]; ring)
    simpa only [Real.norm_eq_abs] using
      (convex_Icc s₁ s₂).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := cutoffStep φ A t R) (f' := fun s ↦ deriv (cutoffStep φ A t R) s) (C := K_bd / R)
        (fun s hs ↦ by
          obtain ⟨d, hd, _⟩ := hderiv_bd s hs; rw [hd.deriv]; exact hd.hasDerivWithinAt)
        (fun s hs ↦ by
          obtain ⟨d, hd, hb⟩ := hderiv_bd s hs; rw [hd.deriv, Real.norm_eq_abs]; exact hb)
        (Set.left_mem_Icc.mpr hs₁₂) (Set.right_mem_Icc.mpr hs₁₂)
  have hdiff_lim : Tendsto (fun n : ℕ ↦
      |cutoffStep φ A t ((n : ℝ) + 1) s₂ - cutoffStep φ A t ((n : ℝ) + 1) s₁|)
      atTop (𝓝 |F s₂ - F s₁|) :=
    ((hstep_lim s₂ (lt_of_lt_of_le hs₁ hs₁₂) hs₂).sub
      (hstep_lim s₁ hs₁ (lt_of_le_of_lt hs₁₂ hs₂))).abs
  have hzero_lim : Tendsto (fun n : ℕ ↦ K_bd / ((n : ℝ) + 1) * |s₂ - s₁|) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).mul_const |s₂ - s₁|
  have hle0 : |F s₂ - F s₁| ≤ 0 := le_of_tendsto_of_tendsto hdiff_lim hzero_lim
    (Eventually.of_forall fun n ↦
      hstep_diff ((n : ℝ) + 1) (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  exact (sub_eq_zero.mp (abs_nonpos_iff.mp hle0)).symm

/-! ### Part 4: Exact Multiplicative Eigenvalue Expectation -/

/-- **Exact multiplicative eigenvalue expectation for deformed GUE**: for every `N > 0`, `t > 0`,
smooth compactly supported `φ : ℝ → ℝ`, and Hermitian `A`, the expectation of
`∏ i, φ(λ_i(A + √t GUE(N)))` equals the Hermite--Genocchi divided-difference determinant
`hgDet φ N t hA.eigenvalues`. -/
theorem integral_prod_eigenvalues_perturbedGUE_eq_hgDet
    {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : 0 < t)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hsupp : HasCompactSupport φ)
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) :
    ∫ g, (∏ i : Fin N, φ ((isHermitian_perturbedGUE hA t g).eigenvalues i))
      ∂gaussianMatrixMeasure N = hgDet φ N t hA.eigenvalues := by
  obtain ⟨⟨C, _, hC_bd⟩, hhg_cont⟩ := bound_and_continuous_hgDetExt hφ hsupp N
  let F : ℝ → ℝ := fun s ↦
    ∫ g, hgDetExt φ N (t - s) (eigSorted (isHermitian_perturbedGUE hA s g)) ∂gaussianMatrixMeasure N
  have hF_cont : Continuous F := by
    have hcont_g (g : Fin N × Fin N → ℝ) : Continuous (fun s : ℝ ↦
        hgDetExt φ N (t - s) (eigSorted (isHermitian_perturbedGUE hA s g))) := by
      have hX : Continuous (fun s : ℝ ↦ perturbedGUE A s g) := by
        simp_rw [perturbedGUE_def]
        exact continuous_const.add
          ((Complex.continuous_ofReal.comp Real.continuous_sqrt).smul continuous_const)
      exact hhg_cont.comp ((continuous_const.sub continuous_id).prodMk
        (continuous_eigSorted_comp hX fun s ↦ isHermitian_perturbedGUE hA s g))
    have hmeas_s (s : ℝ) : AEStronglyMeasurable (fun g : Fin N × Fin N → ℝ ↦
        hgDetExt φ N (t - s) (eigSorted (isHermitian_perturbedGUE hA s g)))
        (gaussianMatrixMeasure N) :=
      (hhg_cont.comp (continuous_const.prodMk (continuous_eigSorted_comp
        (continuous_perturbedGUE A s) (isHermitian_perturbedGUE hA s)))).aestronglyMeasurable
    exact continuous_of_dominated (bound := fun _ ↦ C) hmeas_s
      (fun s ↦ ae_of_all _ fun g ↦ by simpa [Real.norm_eq_abs] using hC_bd _ _)
      (integrable_const C) (ae_of_all _ hcont_g)
  have hF0 : F 0 = hgDet φ N t hA.eigenvalues := by
    have heig0 (g : Fin N × Fin N → ℝ) :
        eigSorted (isHermitian_perturbedGUE hA 0 g) = eigSorted hA := by
      rw [← dist_eq_zero]; exact le_antisymm ((dist_eigSorted_le _ _).trans
        (by rw [show perturbedGUE A 0 g = A by simp [perturbedGUE_def], sub_self, norm_zero]))
        dist_nonneg
    have hrew : F 0 = ∫ _ : Fin N × Fin N → ℝ, hgDet φ N t (eigSorted hA)
        ∂gaussianMatrixMeasure N :=
      integral_congr_ae (ae_of_all _ fun g ↦ by
        dsimp only; rw [sub_zero, heig0 g, hgDetExt_of_pos hφ hsupp hN ht])
    obtain ⟨σ, hσ⟩ := eigenvalues_eq_eigSorted_comp hA
    rw [hrew, integral_const, probReal_univ, one_smul, hσ, hgDet_comp_perm hφ.continuous hsupp]
  have hFt : F t = ∫ g, (∏ i : Fin N, φ ((isHermitian_perturbedGUE hA t g).eigenvalues i))
      ∂gaussianMatrixMeasure N :=
    integral_congr_ae (ae_of_all _ fun g ↦ by
      dsimp only; rw [sub_self, hgDetExt_zero hφ hsupp]
      obtain ⟨σ, hσ⟩ := eigenvalues_eq_eigSorted_comp (isHermitian_perturbedGUE hA t g)
      rw [hσ]; exact (Fintype.prod_equiv σ _ _ fun _ ↦ rfl).symm)
  have hconst_mid (s : ℝ) (hs0 : 0 < s) (hst : s < t) : F s = F (t / 2) := by
    rcases le_total s (t / 2) with hle | hge
    · exact cutoffFlow_eq_of_mem_Ioo hN hφ hsupp hA hs0 hle (by linarith)
    · exact (cutoffFlow_eq_of_mem_Ioo hN hφ hsupp hA (half_pos ht) hge hst).symm
  have h0_eq : F 0 = F (t / 2) := by
    have hlim : Tendsto (fun n : ℕ ↦ F (t / ((n : ℝ) + 3))) atTop (𝓝 (F 0)) :=
      hF_cont.continuousAt.tendsto.comp
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    have hval : (fun n : ℕ ↦ F (t / ((n : ℝ) + 3))) = fun _ ↦ F (t / 2) := funext fun n ↦
      hconst_mid _ (div_pos ht (by positivity))
        ((div_lt_iff₀ (by positivity)).mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) n]))
    rw [hval] at hlim; exact tendsto_nhds_unique hlim tendsto_const_nhds
  have ht_eq : F t = F (t / 2) := by
    have hseq : Tendsto (fun n : ℕ ↦ t - t / ((n : ℝ) + 3)) atTop (𝓝 t) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := t)).sub (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    have hlim : Tendsto (fun n : ℕ ↦ F (t - t / ((n : ℝ) + 3))) atTop (𝓝 (F t)) :=
      hF_cont.continuousAt.tendsto.comp hseq
    have hval : (fun n : ℕ ↦ F (t - t / ((n : ℝ) + 3))) = fun _ ↦ F (t / 2) := funext fun n ↦
      hconst_mid _ (sub_pos.mpr ((div_lt_iff₀ (by positivity)).mpr
        (by nlinarith [Nat.cast_nonneg (α := ℝ) n])))
        (sub_lt_self t (div_pos ht (by positivity)))
    rw [hval] at hlim; exact tendsto_nhds_unique hlim tendsto_const_nhds
  rw [← hFt, ← hF0, ht_eq, h0_eq]

/-! ### Part 5: Determinantal Ratio and Finite-`N` Fredholm Expansion for Top Eigenvalue CDF -/

/-- For a Hermitian matrix `A` with pairwise distinct eigenvalues, the multiplicative eigenvalue
expectation of a smooth compactly supported test function `φ` equals the determinant ratio of
Gaussian heat moments divided by the Vandermonde determinant. -/
theorem integral_prod_eigenvalues_perturbedGUE_eq_det_div_vandermonde
    {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : 0 < t)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hsupp : HasCompactSupport φ)
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (hinj : Function.Injective hA.eigenvalues) :
    ∫ g, (∏ i : Fin N, φ ((isHermitian_perturbedGUE hA t g).eigenvalues i))
      ∂gaussianMatrixMeasure N =
      (Matrix.of fun k j : Fin N ↦
          ∫ x : ℝ, x ^ (k : ℕ) * φ x * gaussianHeatKernel t N (x - hA.eigenvalues j)).det /
        (Matrix.vandermonde hA.eigenvalues).det := by
  rw [integral_prod_eigenvalues_perturbedGUE_eq_hgDet hN ht hφ hsupp hA,
    hgDet_eq_det_div_vandermonde hφ.continuous hsupp t hinj]
  congr 2; ext k j
  simp only [Matrix.of_apply, heatMoment_ofReal, Complex.ofReal_re]

private lemma exists_smooth_approx_indicator_Iic (r : ℝ) :
    ∃ φ : ℕ → ℝ → ℝ,
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n)) ∧
      (∀ n, HasCompactSupport (φ n)) ∧
      (∀ n x, 0 ≤ φ n x ∧ φ n x ≤ 1) ∧
      (∀ x, Tendsto (fun n ↦ φ n x) atTop (𝓝 ((Set.Iic r).indicator (fun _ ↦ (1 : ℝ)) x))) := by
  let b : ℕ → ContDiffBump (0 : ℝ) := fun n ↦
    ⟨(n : ℝ) + 1, (n : ℝ) + 1 + ((n : ℝ) + 1)⁻¹, by positivity,
      by linarith [inv_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 1)]⟩
  refine ⟨fun n x ↦ b n (x - (r - ((n : ℝ) + 1))),
    fun n ↦ (b n).contDiff.comp (contDiff_id.sub contDiff_const),
    fun n ↦ (b n).hasCompactSupport.comp_homeomorph (Homeomorph.subRight _),
    fun n x ↦ ⟨(b n).nonneg, (b n).le_one⟩, fun x ↦ ?_⟩
  by_cases hx : x ≤ r
  · rw [Set.indicator_of_mem hx]
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨M, hM⟩ := exists_nat_gt ((r - x) / 2)
    filter_upwards [Filter.eventually_ge_atTop M] with n hn
    symm; refine (b n).one_of_mem_closedBall ?_
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le]
    have hMn : (M : ℝ) ≤ n := Nat.cast_le.mpr hn
    exact ⟨by dsimp only [b]; linarith, by dsimp only [b]; linarith⟩
  · rw [Set.indicator_of_notMem hx]; push Not at hx
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨M, hM⟩ := exists_nat_gt (x - r)⁻¹
    filter_upwards [Filter.eventually_ge_atTop M] with n hn
    symm; by_contra hne
    have hmem : x - (r - ((n : ℝ) + 1)) ∈ Function.support (b n : ℝ → ℝ) := hne
    rw [(b n).support_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at hmem
    have hMn : (M : ℝ) ≤ n := Nat.cast_le.mpr hn
    have hn0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hinv : ((n : ℝ) + 1)⁻¹ < x - r := by
      rw [inv_lt_comm₀ hn0 (sub_pos.mpr hx)]; linarith
    have habs := lt_of_le_of_lt (le_abs_self _) hmem
    dsimp only [b] at habs; linarith

/-- Dominated-convergence extension of the multiplicative eigenvalue determinant-ratio formula
from smooth compactly supported test functions to the half-line indicator `Set.Iic r`. -/
theorem integral_prod_indicator_Iic_perturbedGUE_eq_det_div_vandermonde
    {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : 0 < t)
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (hinj : Function.Injective hA.eigenvalues) (r : ℝ) :
    ∫ g, (∏ i : Fin N,
        (Set.Iic r).indicator (fun _ ↦ (1 : ℝ)) ((isHermitian_perturbedGUE hA t g).eigenvalues i))
      ∂gaussianMatrixMeasure N =
      (Matrix.of fun k j : Fin N ↦
          ∫ x : ℝ, x ^ (k : ℕ) * (Set.Iic r).indicator (fun _ ↦ (1 : ℝ)) x *
            gaussianHeatKernel t N (x - hA.eigenvalues j)).det /
        (Matrix.vandermonde hA.eigenvalues).det := by
  obtain ⟨φ, hφ_cd, hφ_supp, hφ_bd, hφ_lim⟩ := exists_smooth_approx_indicator_Iic r
  have heig_c := continuous_eigSorted_comp (continuous_perturbedGUE A t)
    (isHermitian_perturbedGUE hA t)
  have hlhs : Tendsto (fun n : ℕ ↦
      ∫ g, (∏ i : Fin N, φ n ((isHermitian_perturbedGUE hA t g).eigenvalues i))
        ∂gaussianMatrixMeasure N) atTop
      (𝓝 (∫ g, (∏ i : Fin N, (Set.Iic r).indicator (fun _ ↦ (1 : ℝ))
        ((isHermitian_perturbedGUE hA t g).eigenvalues i)) ∂gaussianMatrixMeasure N)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) (fun n ↦ ?_)
      (integrable_const 1) (fun n ↦ ae_of_all _ fun g ↦ ?_) (ae_of_all _ fun g ↦ ?_)
    · have hrew : (fun g ↦ ∏ i : Fin N, φ n ((isHermitian_perturbedGUE hA t g).eigenvalues i)) =
          fun g ↦ ∏ i : Fin N, φ n (eigSorted (isHermitian_perturbedGUE hA t g) i) := by
        ext g; obtain ⟨σ, hσ⟩ := eigenvalues_eq_eigSorted_comp (isHermitian_perturbedGUE hA t g)
        rw [hσ]; exact Fintype.prod_equiv σ _ _ fun _ ↦ rfl
      rw [hrew]
      exact (continuous_finsetProd _ fun i _ ↦ (hφ_cd n).continuous.comp
        ((continuous_apply i).comp heig_c)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ by
        rw [abs_of_nonneg (hφ_bd n _).1]; exact (hφ_bd n _).2
    · exact tendsto_finsetProd _ fun i _ ↦ hφ_lim _
  have hentry (k j : Fin N) : Tendsto (fun n : ℕ ↦
      ∫ x : ℝ, x ^ (k : ℕ) * φ n x * gaussianHeatKernel t N (x - hA.eigenvalues j)) atTop
      (𝓝 (∫ x : ℝ, x ^ (k : ℕ) * (Set.Iic r).indicator (fun _ ↦ (1 : ℝ)) x *
        gaussianHeatKernel t N (x - hA.eigenvalues j))) := by
    let a := hA.eigenvalues j
    let B : ℝ → ℝ := fun x ↦ (1 + |x - a|) ^ (k : ℕ) * (1 + |a|) ^ (k : ℕ) *
      gaussianHeatKernel t N (x - a)
    have hB_int : Integrable B volume :=
      (((integrable_gaussianHeatKernel_mul_one_add_abs_pow ht hN (k : ℕ)).const_mul
        ((1 + |a|) ^ (k : ℕ))).comp_sub_right a).congr
        (ae_of_all _ fun x ↦ by dsimp only [B, Function.comp_apply]; ring)
    refine tendsto_integral_of_dominated_convergence B (fun n ↦
      (((continuous_id.pow (k : ℕ)).mul (hφ_cd n).continuous).mul
        ((continuous_gaussianHeatKernel t N).comp
          (continuous_id.sub continuous_const))).aestronglyMeasurable)
      hB_int (fun n ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_nonneg (hφ_bd n x).1,
        abs_of_nonneg (gaussianHeatKernel_nonneg t N _)]
      have hx_le : |x| ≤ (1 + |x - a|) * (1 + |a|) := by
        have htri : |x| ≤ |x - a| + |a| := by simpa [sub_add_cancel] using abs_add_le (x - a) a
        nlinarith [abs_nonneg (x - a), abs_nonneg a]
      have hpow : |x| ^ (k : ℕ) ≤ (1 + |x - a|) ^ (k : ℕ) * (1 + |a|) ^ (k : ℕ) := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hx_le _
      exact mul_le_mul_of_nonneg_right
        ((mul_le_of_le_one_right (pow_nonneg (abs_nonneg _) _) (hφ_bd n x).2).trans hpow)
        (gaussianHeatKernel_nonneg t N _)
    · exact ((tendsto_const_nhds.mul (hφ_lim x)).mul_const _)
  have hdet_lim : Tendsto (fun n : ℕ ↦ (Matrix.of fun k j : Fin N ↦
        ∫ x : ℝ, x ^ (k : ℕ) * φ n x * gaussianHeatKernel t N (x - hA.eigenvalues j)).det /
      (Matrix.vandermonde hA.eigenvalues).det) atTop
      (𝓝 ((Matrix.of fun k j : Fin N ↦
        ∫ x : ℝ, x ^ (k : ℕ) * (Set.Iic r).indicator (fun _ ↦ (1 : ℝ)) x *
          gaussianHeatKernel t N (x - hA.eigenvalues j)).det /
        (Matrix.vandermonde hA.eigenvalues).det)) := by
    refine Tendsto.div_const ?_ _
    simp_rw [Matrix.det_apply', Matrix.of_apply]
    exact tendsto_finsetSum _ fun σ _ ↦
      tendsto_const_nhds.mul (tendsto_finsetProd _ fun j _ ↦ hentry (σ j) j)
  exact tendsto_nhds_unique hlhs (hdet_lim.congr fun n ↦
    (integral_prod_eigenvalues_perturbedGUE_eq_det_div_vandermonde hN ht
      (hφ_cd n) (hφ_supp n) hA hinj).symm)

/-- **Exact determinant-ratio CDF of the top eigenvalue of deformed GUE**: for every `N > 0`,
`t > 0`, Hermitian `A` with pairwise distinct eigenvalues, and real threshold `r`, the
probability `P(λ_max(A + √t GUE(N)) ≤ r)` equals the determinant of `Set.Iic r`-truncated
Gaussian heat moments divided by the Vandermonde determinant. -/
theorem measureReal_eigenvalues₀_zero_le_perturbedGUE_eq_det_div_vandermonde
    {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : 0 < t)
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (hinj : Function.Injective hA.eigenvalues) (r : ℝ) :
    (gaussianMatrixMeasure N).real
      {g | (isHermitian_perturbedGUE hA t g).eigenvalues₀ ⟨0, by simpa using hN⟩ ≤ r} =
    (Matrix.of fun k j : Fin N ↦
        ∫ x : ℝ, x ^ (k : ℕ) * (Set.Iic r).indicator (fun _ ↦ (1 : ℝ)) x *
          gaussianHeatKernel t N (x - hA.eigenvalues j)).det /
      (Matrix.vandermonde hA.eigenvalues).det := by
  let S : Set (Fin N × Fin N → ℝ) :=
    {g | (isHermitian_perturbedGUE hA t g).eigenvalues₀ ⟨0, by simpa using hN⟩ ≤ r}
  have htop_c : Continuous (fun g ↦
      (isHermitian_perturbedGUE hA t g).eigenvalues₀ ⟨0, by simpa using hN⟩) := by
    have hrew : (fun g ↦ (isHermitian_perturbedGUE hA t g).eigenvalues₀ ⟨0, by simpa using hN⟩) =
        fun g ↦ eigSorted (isHermitian_perturbedGUE hA t g) ⟨0, hN⟩ := funext fun _ ↦ rfl
    rw [hrew]
    exact (continuous_apply ⟨0, hN⟩).comp (continuous_eigSorted_comp
      (continuous_perturbedGUE A t) (isHermitian_perturbedGUE hA t))
  have hS_meas : MeasurableSet S := (isClosed_le htop_c continuous_const).measurableSet
  have hind_eq (g : Fin N × Fin N → ℝ) : S.indicator (fun _ ↦ (1 : ℝ)) g =
      ∏ i : Fin N, (Set.Iic r).indicator (fun _ ↦ (1 : ℝ))
        ((isHermitian_perturbedGUE hA t g).eigenvalues i) := by
    obtain ⟨σ, hσ⟩ := eigenvalues_eq_eigSorted_comp (isHermitian_perturbedGUE hA t g)
    by_cases hmem : g ∈ S
    · rw [Set.indicator_of_mem hmem]
      symm; refine Finset.prod_eq_one fun i _ ↦ Set.indicator_of_mem ?_ _
      rw [Set.mem_Iic, hσ, Function.comp_apply, eigSorted]
      exact ((isHermitian_perturbedGUE hA t g).eigenvalues₀_antitone
        (Fin.mk_le_mk.mpr (Nat.zero_le _))).trans hmem
    · rw [Set.indicator_of_notMem hmem]
      symm; refine Finset.prod_eq_zero (Finset.mem_univ (σ.symm ⟨0, hN⟩)) ?_
      refine Set.indicator_of_notMem ?_ _
      rw [Set.mem_Iic, hσ, Function.comp_apply, Equiv.apply_symm_apply, eigSorted]
      exact hmem
  rw [← integral_indicator_one hS_meas]
  change ∫ g, S.indicator (fun _ ↦ (1 : ℝ)) g ∂gaussianMatrixMeasure N = _
  rw [integral_congr_ae (ae_of_all _ fun g ↦ hind_eq g),
    integral_prod_indicator_Iic_perturbedGUE_eq_det_div_vandermonde hN ht hA hinj r]

/-- **Exact finite-`N` Fredholm determinant expansion for deformed GUE**: for every `N > 0`,
`t > 0`, Hermitian `A` with pairwise distinct eigenvalues, and real threshold `r`, the
top-eigenvalue CDF `P(λ_max(A + √t GUE(N)) ≤ r)` equals the finite-`N` Fredholm expansion
in terms of the Johansson / Brézin--Hikami kernel `johanssonKernel`. -/
theorem measureReal_eigenvalues₀_zero_le_perturbedGUE_eq_fredholm
    {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : 0 < t)
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (hinj : Function.Injective hA.eigenvalues) (r : ℝ) :
    (gaussianMatrixMeasure N).real
      {g | (isHermitian_perturbedGUE hA t g).eigenvalues₀ ⟨0, by simpa using hN⟩ ≤ r} =
    ∑ k ∈ Finset.range (N + 1), ((-1 : ℝ) ^ k / (Nat.factorial k : ℝ)) *
      ∫ x : Fin k → ℝ,
        (∏ i : Fin k, (Set.Ioi r).indicator (fun _ ↦ (1 : ℝ)) (x i)) *
        (Matrix.of fun i j : Fin k ↦ johanssonKernel t hA.eigenvalues (x i) (x j)).det := by
  rw [measureReal_eigenvalues₀_zero_le_perturbedGUE_eq_det_div_vandermonde hN ht hA hinj r,
    det_indicator_Iic_div_vandermonde_eq_fredholm hN ht hinj r]

end ProbabilityTheory
