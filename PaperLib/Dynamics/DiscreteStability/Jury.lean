module

public import PaperLib.Dynamics.DiscreteStability.Basic
public import PaperLib.Dynamics.DifferenceEquation.Stability

import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import TauCeti.Analysis.Matrix.QuadraticBounds
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# 2D Jury Criterion, Schur Linearization Bridge, and Instability via Repelling Spectra

Building on `PaperLib.Dynamics.DiscreteStability.Basic` and
`PaperLib.Dynamics.DifferenceEquation.Stability`, this module bridges complexified Jacobian
spectra with Schur stability, establishes the exact two-dimensional Jury criterion, and proves
nonlinear Lyapunov instability at discrete-time repelling fixed points:

1. **Schur stability and attracting fixed points
   (`Dynamics.complexifiedSpectrum_toLin'_eq_spectrum_map`,
   `Dynamics.isDiscreteAttracting_toLin'_iff_isSchurStable`,
   `Dynamics.IsDiscreteAttractingPt.isDiscreteLocallyAsymptoticallyStable`)**: identification of the
   complexified matrix spectrum with `spectrum ℂ (A.map Complex.ofRealHom)`, equivalence between
   `Dynamics.IsDiscreteAttracting (Matrix.toLin' A)` and `A.IsSchurStable`, and nonlinear local
   asymptotic stability for any discrete-time attracting fixed point on a finite-dimensional real
   normed space.
2. **Two-dimensional Jury criterion (`Dynamics.twoD_quadratic_roots_norm_lt_one_iff`,
   `Dynamics.twoD_isDiscreteAttracting_iff_jury`, `Dynamics.twoD_isSchurStable_iff_jury`,
   `Dynamics.twoD_isDiscreteAttractingPt_of_hasFDerivAt_jury`,
   `Dynamics.twoD_isDiscreteLocallyAsymptoticallyStable_of_hasFDerivAt_jury`)**: exact `iff`
   characterization of roots in the open unit disk via `1 + B + C > 0`, `1 - B + C > 0`, and
   `C < 1`, applied to `2 × 2` real Jacobians.
3. **Repelling fixed points, 1D criteria, and invariant-graph reduction
   (`Dynamics.twoD_isDiscreteRepelling_of_det_gt_one`,
   `Dynamics.IsDiscreteRepellingPt.not_isDiscreteLyapunovStable`,
   `Dynamics.oneD_isDiscreteAttractingPt_iff_hasDerivAt`,
   `Dynamics.oneD_isDiscreteRepellingPt_iff_hasDerivAt`,
   `Dynamics.oneD_isDiscreteLocallyAsymptoticallyStable_of_hasDerivAt`,
   `Dynamics.oneD_not_isDiscreteLyapunovStable_of_hasDerivAt`,
   `Dynamics.not_isDiscreteLyapunovStable_pair_of_invariant_graph`)**: Stein quadratic Lyapunov
   expansion for `J⁻¹` when `J` is repelling, 1D derivative stability and instability criteria,
   and descent of instability along invariant graphs.
4. **Planar and scalar witnesses (`Dynamics.isDiscreteAttracting_rotQuarterShrinkMat`,
   `Dynamics.not_isDiscreteLyapunovStable_rotExpand`,
   `Dynamics.isDiscreteLocallyAsymptoticallyStable_oneDHalf`,
   `Dynamics.not_isDiscreteLyapunovStable_oneDNegTwo`)**: complex-conjugate attracting and
   repelling planar maps plus 1D witnesses.

## Main declarations

* `Dynamics.complexifiedSpectrum_toLin'_eq_spectrum_map`,
  `Dynamics.isDiscreteAttracting_toLin'_iff_isSchurStable`,
  `Dynamics.IsDiscreteAttractingPt.isDiscreteLocallyAsymptoticallyStable`,
  `Dynamics.IsDiscreteAttractingPt.isDiscreteLyapunovStable`.
* `Dynamics.twoD_quadratic_roots_norm_lt_one_iff`,
  `Dynamics.twoD_isDiscreteAttracting_iff_jury`, `Dynamics.twoD_isSchurStable_iff_jury`,
  `Dynamics.twoD_isDiscreteAttractingPt_of_hasFDerivAt_jury`,
  `Dynamics.twoD_isDiscreteLocallyAsymptoticallyStable_of_hasFDerivAt_jury`.
* `Dynamics.twoD_isDiscreteRepelling_of_det_gt_one`,
  `Dynamics.isSchurStable_inv_of_isDiscreteRepelling`,
  `Dynamics.IsDiscreteRepellingPt.not_isDiscreteLyapunovStable`,
  `Dynamics.oneD_isDiscreteAttractingPt_iff_hasDerivAt`,
  `Dynamics.oneD_isDiscreteRepellingPt_iff_hasDerivAt`,
  `Dynamics.oneD_isDiscreteLocallyAsymptoticallyStable_of_hasDerivAt`,
  `Dynamics.oneD_not_isDiscreteLyapunovStable_of_hasDerivAt`,
  `Dynamics.not_isDiscreteLyapunovStable_pair_of_invariant_graph`.
* `Dynamics.isDiscreteAttracting_rotQuarterShrinkMat`,
  `Dynamics.not_isDiscreteLyapunovStable_rotExpand`,
  `Dynamics.isDiscreteLocallyAsymptoticallyStable_oneDHalf`,
  `Dynamics.not_isDiscreteLyapunovStable_oneDNegTwo`.

## References

* Xiaoliang Li, Li Su, *Stability of Cournot duopoly games with isoelastic demands and quadratic
  costs*, arXiv:2112.05948 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Dynamics

open Filter
open scoped Topology Matrix

/-! ### Section 1: Matrix spectrum bridge and finite-dimensional Schur linearization -/

section SpectrumAndSchurBridge

/-- The complexified spectrum of `Matrix.toLin' A` equals `spectrum ℂ (A.map Complex.ofRealHom)`.
-/
theorem complexifiedSpectrum_toLin'_eq_spectrum_map {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℝ) :
    complexifiedSpectrum (Matrix.toLin' A) = spectrum ℂ (A.map Complex.ofRealHom) := by
  ext z
  rw [mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly, ← Matrix.spectrum_mulVecLin,
    Module.End.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_mulVecLin, Matrix.charpoly_map,
    Polynomial.IsRoot.def, Polynomial.eval_map, Polynomial.aeval_def]
  rfl

/-- A real square matrix `A` induces a discrete-time attracting linear map `Matrix.toLin' A` if
and only if `A` is Schur stable (`A.IsSchurStable`). -/
theorem isDiscreteAttracting_toLin'_iff_isSchurStable {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℝ) :
    IsDiscreteAttracting (Matrix.toLin' A) ↔ A.IsSchurStable := by
  rw [isDiscreteAttracting_iff, complexifiedSpectrum_toLin'_eq_spectrum_map,
    Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one]

private lemma complexifiedSpectrum_conj_equiv {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    (e : E ≃ₗ[ℝ] F) (L : E →ₗ[ℝ] E) :
    complexifiedSpectrum (e.conj L) = complexifiedSpectrum L := by
  ext z
  simp only [mem_complexifiedSpectrum_iff_aeval_charpoly, LinearEquiv.charpoly_conj]

private lemma hasFDerivAt_conj_equiv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F) {f : E → E} {p : E}
    (hf : DifferentiableAt ℝ f p) :
    HasFDerivAt (e ∘ f ∘ e.symm)
      (e.toContinuousLinearMap.comp ((fderiv ℝ f p).comp e.symm.toContinuousLinearMap))
      (e p) := by
  have h1 : HasFDerivAt e.symm e.symm.toContinuousLinearMap (e p) := e.symm.hasFDerivAt
  have h2 : HasFDerivAt f (fderiv ℝ f p) (e.symm (e p)) := by
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hf.hasFDerivAt
  have h3 : HasFDerivAt e e.toContinuousLinearMap (f (e.symm (e p))) := e.hasFDerivAt
  exact h3.comp (e p) (h2.comp (e p) h1)

private lemma fderiv_conj_equiv_toLinearMap {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F) {f : E → E} {p : E}
    (hf : DifferentiableAt ℝ f p) :
    (fderiv ℝ (e ∘ f ∘ e.symm) (e p)).toLinearMap =
      e.toLinearEquiv.conj (fderiv ℝ f p).toLinearMap := by
  rw [(hasFDerivAt_conj_equiv e hf).fderiv]
  ext x
  simp [LinearEquiv.conj_apply]

/-- Every discrete-time attracting fixed point on a finite-dimensional real normed space is
discrete-time locally asymptotically stable. -/
theorem IsDiscreteAttractingPt.isDiscreteLocallyAsymptoticallyStable {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {f : E → E} {p : E}
    (h : IsDiscreteAttractingPt f p) :
    IsDiscreteLocallyAsymptoticallyStable f p := by
  let n : ℕ := Module.finrank ℝ E
  let e : E ≃L[ℝ] (Fin n → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ (n := n)).symm
  let g : (Fin n → ℝ) → (Fin n → ℝ) := e ∘ f ∘ e.symm
  have hsemi : Function.Semiconj e f g := fun x ↦ by simp [g]
  have hg_fix : g (e p) = e p := by simp [g, h.isFixedPt.eq]
  have hg_deriv : HasFDerivAt g
      (e.toContinuousLinearMap.comp ((fderiv ℝ f p).comp e.symm.toContinuousLinearMap)) (e p) :=
    hasFDerivAt_conj_equiv e h.differentiableAt
  let L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
    e.toContinuousLinearMap.comp ((fderiv ℝ f p).comp e.symm.toContinuousLinearMap)
  have hL_att : IsDiscreteAttracting L.toLinearMap := by
    have hconj : L.toLinearMap = e.toLinearEquiv.conj (fderiv ℝ f p).toLinearMap := by
      ext x; simp [L, LinearEquiv.conj_apply]
    intro z hz
    rw [hconj, complexifiedSpectrum_conj_equiv] at hz
    exact h.isDiscreteAttracting z hz
  let J : Matrix (Fin n) (Fin n) ℝ := LinearMap.toMatrix' L.toLinearMap
  have hJ_att : IsDiscreteAttracting (Matrix.toLin' J) := by
    dsimp only [J]
    rwa [Matrix.toLin'_apply', LinearMap.mulVecLin_toMatrix']
  have hJ_schur : J.IsSchurStable := (isDiscreteAttracting_toLin'_iff_isSchurStable J).mp hJ_att
  have hg_stab : IsDiscreteLocallyAsymptoticallyStable g (e p) :=
    isDiscreteLocallyAsymptoticallyStable_of_isSchurStable_toMatrix' hg_fix hg_deriv hJ_schur
  exact (isDiscreteLocallyAsymptoticallyStable_homeomorph_iff e.toHomeomorph hsemi).mp hg_stab

/-- Every discrete-time attracting fixed point on a finite-dimensional real normed space is
discrete-time Lyapunov stable. -/
theorem IsDiscreteAttractingPt.isDiscreteLyapunovStable {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {f : E → E} {p : E}
    (h : IsDiscreteAttractingPt f p) :
    IsDiscreteLyapunovStable f p :=
  h.isDiscreteLocallyAsymptoticallyStable.isDiscreteLyapunovStable

end SpectrumAndSchurBridge

/-! ### Section 2: Two-dimensional Jury stability criterion -/

section TwoDJuryCriterion

private lemma twoD_charpoly_eq (A : Matrix (Fin 2) (Fin 2) ℝ) :
    A.charpoly = Polynomial.X ^ 2 - Polynomial.C A.trace * Polynomial.X + Polynomial.C A.det := by
  refine Polynomial.funext fun t ↦ ?_
  rw [Matrix.eval_charpoly, Matrix.det_fin_two, Matrix.trace_fin_two]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
    Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply_eq,
    Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
    Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0), zero_sub]
  rw [Matrix.det_fin_two]; ring

/-- **Quadratic Jury Criterion.** Every complex root of $z^2 + B z + C = 0$ ($B, C \in \mathbb{R}$)
has modulus strictly less than $1$ if and only if $1 + B + C > 0$, $1 - B + C > 0$, and $C < 1$. -/
theorem twoD_quadratic_roots_norm_lt_one_iff (B C : ℝ) :
    (∀ z : ℂ, z ^ 2 + (B : ℂ) * z + (C : ℂ) = 0 → ‖z‖ < 1) ↔
      0 < 1 + B + C ∧ 0 < 1 - B + C ∧ C < 1 := by
  constructor
  · intro hz
    obtain ⟨w, hw⟩ := IsAlgClosed.isSquare ((B : ℂ) ^ 2 - 4 * (C : ℂ))
    let z₁ : ℂ := (-(B : ℂ) + w) / 2
    let z₂ : ℂ := (-(B : ℂ) - w) / 2
    have hz₁ : z₁ ^ 2 + (B : ℂ) * z₁ + (C : ℂ) = 0 := by
      calc z₁ ^ 2 + (B : ℂ) * z₁ + (C : ℂ)
          = ((w * w) - ((B : ℂ) ^ 2 - 4 * (C : ℂ))) / 4 := by dsimp [z₁]; ring
        _ = 0 := by rw [← hw]; ring
    have hz₂ : z₂ ^ 2 + (B : ℂ) * z₂ + (C : ℂ) = 0 := by
      calc z₂ ^ 2 + (B : ℂ) * z₂ + (C : ℂ)
          = ((w * w) - ((B : ℂ) ^ 2 - 4 * (C : ℂ))) / 4 := by dsimp [z₂]; ring
        _ = 0 := by rw [← hw]; ring
    have hprod : z₁ * z₂ = (C : ℂ) := by
      calc z₁ * z₂ = ((B : ℂ) ^ 2 - w * w) / 4 := by dsimp [z₁, z₂]; ring
        _ = (C : ℂ) := by rw [← hw]; ring
    have hC_lt : C < 1 := by
      have hnorm : ‖(C : ℂ)‖ < 1 := by
        rw [← hprod, norm_mul]
        calc ‖z₁‖ * ‖z₂‖
            ≤ ‖z₁‖ * 1 := mul_le_mul_of_nonneg_left (hz z₂ hz₂).le (norm_nonneg z₁)
          _ < 1 * 1 := by linarith [hz z₁ hz₁]
          _ = 1 := one_mul 1
      rw [Complex.norm_real, Real.norm_eq_abs] at hnorm
      exact (le_abs_self C).trans_lt hnorm
    have h1_pos : 0 < 1 + B + C := by
      by_contra hle
      have h1le : 1 + B + C ≤ 0 := not_lt.mp hle
      have hΔ : 0 ≤ B ^ 2 - 4 * C := by nlinarith [sq_nonneg (B + 2)]
      let d : ℝ := Real.sqrt (B ^ 2 - 4 * C)
      have hd_nn : 0 ≤ d := Real.sqrt_nonneg _
      have hd_sq : d ^ 2 = B ^ 2 - 4 * C := Real.sq_sqrt hΔ
      let r : ℝ := (-B + d) / 2
      have hr_root : (r : ℂ) ^ 2 + (B : ℂ) * (r : ℂ) + (C : ℂ) = 0 := by
        exact_mod_cast show r ^ 2 + B * r + C = 0 by
          dsimp [r]; linear_combination (1 / 4 : ℝ) * hd_sq
      have hr_lt : |r| < 1 := by
        simpa [Complex.norm_real, Real.norm_eq_abs] using hz (r : ℂ) hr_root
      have hBd : B + 2 ≤ d := by
        by_cases hB : B + 2 ≤ 0
        · exact hB.trans hd_nn
        · have hBpos : 0 < B + 2 := not_le.mp hB
          have hsq : (B + 2) ^ 2 ≤ d ^ 2 := by rw [hd_sq]; linarith
          nlinarith
      have hr_ge : 1 ≤ r := by dsimp [r]; linarith
      linarith [(abs_lt.mp hr_lt).2]
    have hm1_pos : 0 < 1 - B + C := by
      by_contra hle
      have hm1le : 1 - B + C ≤ 0 := not_lt.mp hle
      have hΔ : 0 ≤ B ^ 2 - 4 * C := by nlinarith [sq_nonneg (B - 2)]
      let d : ℝ := Real.sqrt (B ^ 2 - 4 * C)
      have hd_nn : 0 ≤ d := Real.sqrt_nonneg _
      have hd_sq : d ^ 2 = B ^ 2 - 4 * C := Real.sq_sqrt hΔ
      let r : ℝ := (-B - d) / 2
      have hr_root : (r : ℂ) ^ 2 + (B : ℂ) * (r : ℂ) + (C : ℂ) = 0 := by
        exact_mod_cast show r ^ 2 + B * r + C = 0 by
          dsimp [r]; linear_combination (1 / 4 : ℝ) * hd_sq
      have hr_lt : |r| < 1 := by
        simpa [Complex.norm_real, Real.norm_eq_abs] using hz (r : ℂ) hr_root
      have hBd : 2 - B ≤ d := by
        by_cases hB : 2 - B ≤ 0
        · exact hB.trans hd_nn
        · have hBpos : 0 < 2 - B := not_le.mp hB
          have hsq : (2 - B) ^ 2 ≤ d ^ 2 := by rw [hd_sq]; linarith
          nlinarith
      have hr_le : r ≤ -1 := by dsimp [r]; linarith
      linarith [(abs_lt.mp hr_lt).1]
    exact ⟨h1_pos, hm1_pos, hC_lt⟩
  · rintro ⟨h1, hm1, hC⟩ z hz
    have hre : z.re ^ 2 - z.im ^ 2 + B * z.re + C = 0 := by
      have := congrArg Complex.re hz
      simpa [sq] using this
    have him : (2 * z.re + B) * z.im = 0 := by
      have := congrArg Complex.im hz
      simp only [sq, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, Complex.zero_im] at this
      linarith
    by_cases him0 : z.im = 0
    · have hr0 : z.re ^ 2 + B * z.re + C = 0 := by rw [him0] at hre; linarith
      have hlt1 : z.re < 1 := by
        by_contra hge
        have hr_ge : 1 ≤ z.re := not_lt.mp hge
        have hid : z.re ^ 2 + B * z.re + C = (z.re - 1) * (z.re + 1 + B) + (1 + B + C) := by
          ring
        have hpos : 0 < z.re + 1 + B := by linarith
        nlinarith [mul_nonneg (sub_nonneg.mpr hr_ge) hpos.le]
      have hgt1 : -1 < z.re := by
        by_contra hle
        have hr_le : z.re ≤ -1 := not_lt.mp hle
        have hid :
            z.re ^ 2 + B * z.re + C = (-z.re - 1) * (-z.re + 1 - B) + (1 - B + C) := by
          ring
        have hpos : 0 < -z.re + 1 - B := by linarith
        nlinarith [mul_nonneg (by linarith : 0 ≤ -z.re - 1) hpos.le]
      have hz_real : z = (z.re : ℂ) := Complex.ext rfl him0
      have hnorm : ‖z‖ = |z.re| := calc
        ‖z‖ = ‖(z.re : ℂ)‖ := congrArg norm hz_real
        _ = |z.re| := by rw [Complex.norm_real, Real.norm_eq_abs]
      rw [hnorm, abs_lt]
      exact ⟨hgt1, hlt1⟩
    · have hB_eq : 2 * z.re + B = 0 := (mul_eq_zero.mp him).resolve_right him0
      have hnsq : Complex.normSq z = C := by
        calc Complex.normSq z = z.re ^ 2 + z.im ^ 2 := by simp [Complex.normSq_apply, sq]
          _ = z.re * (2 * z.re + B) + C := by linarith
          _ = C := by rw [hB_eq]; ring
      rw [Complex.norm_def, hnsq]
      calc Real.sqrt C < Real.sqrt 1 := Real.sqrt_lt_sqrt (Complex.normSq_nonneg z |>.trans_eq hnsq)
            hC
        _ = 1 := Real.sqrt_one

/-- **Two-dimensional Jury Criterion.** A `2 × 2` real matrix `A` induces a discrete-time
attracting linear map `Matrix.toLin' A` if and only if
`0 < 1 + A.trace + A.det ∧ 0 < 1 - A.trace + A.det ∧ A.det < 1`. -/
theorem twoD_isDiscreteAttracting_iff_jury (A : Matrix (Fin 2) (Fin 2) ℝ) :
    IsDiscreteAttracting (Matrix.toLin' A) ↔
      0 < 1 + A.trace + A.det ∧ 0 < 1 - A.trace + A.det ∧ A.det < 1 := by
  have hchar := twoD_charpoly_eq A
  have hmem : ∀ z : ℂ, z ∈ complexifiedSpectrum (Matrix.toLin' A) ↔
      z ^ 2 + ((-A.trace : ℝ) : ℂ) * z + (A.det : ℂ) = 0 := fun z ↦ by
    rw [mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly, hchar]
    simp only [map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      Complex.coe_algebraMap, Complex.ofReal_neg]
    ring_nf
  have hiff := twoD_quadratic_roots_norm_lt_one_iff (-A.trace) A.det
  rw [isDiscreteAttracting_iff]
  simp_rw [hmem]
  rw [hiff]
  constructor <;> rintro ⟨a, b, c⟩ <;> exact ⟨by linarith, by linarith, c⟩

/-- A `2 × 2` real matrix `A` is Schur stable (`A.IsSchurStable`) if and only if
`0 < 1 + A.trace + A.det ∧ 0 < 1 - A.trace + A.det ∧ A.det < 1`. -/
theorem twoD_isSchurStable_iff_jury (A : Matrix (Fin 2) (Fin 2) ℝ) :
    A.IsSchurStable ↔
      0 < 1 + A.trace + A.det ∧ 0 < 1 - A.trace + A.det ∧ A.det < 1 := by
  rw [← isDiscreteAttracting_toLin'_iff_isSchurStable, twoD_isDiscreteAttracting_iff_jury]

/-- If `p` is a fixed point of `F : (Fin 2 → ℝ) → (Fin 2 → ℝ)` with Fréchet derivative
`Matrix.toLin' J` satisfying the Jury inequalities `0 < 1 + J.trace + J.det`,
`0 < 1 - J.trace + J.det`, and `J.det < 1`, then `p` is discrete-time attracting. -/
theorem twoD_isDiscreteAttractingPt_of_hasFDerivAt_jury {F : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    {p : Fin 2 → ℝ} {J : Matrix (Fin 2) (Fin 2) ℝ}
    (hfp : Function.IsFixedPt F p)
    (hf : HasFDerivAt F (Matrix.toLin' J).toContinuousLinearMap p)
    (h1 : 0 < 1 + J.trace + J.det) (h2 : 0 < 1 - J.trace + J.det) (h3 : J.det < 1) :
    IsDiscreteAttractingPt F p := by
  refine ⟨hfp, hf.differentiableAt, ?_⟩
  rw [hf.fderiv]
  exact (twoD_isDiscreteAttracting_iff_jury J).mpr ⟨h1, h2, h3⟩

/-- If `p` is a fixed point of `F : (Fin 2 → ℝ) → (Fin 2 → ℝ)` with Fréchet derivative
`Matrix.toLin' J` satisfying the Jury inequalities, then `p` is discrete-time locally
asymptotically stable. -/
theorem twoD_isDiscreteLocallyAsymptoticallyStable_of_hasFDerivAt_jury
    {F : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {p : Fin 2 → ℝ} {J : Matrix (Fin 2) (Fin 2) ℝ}
    (hfp : Function.IsFixedPt F p)
    (hf : HasFDerivAt F (Matrix.toLin' J).toContinuousLinearMap p)
    (h1 : 0 < 1 + J.trace + J.det) (h2 : 0 < 1 - J.trace + J.det) (h3 : J.det < 1) :
    IsDiscreteLocallyAsymptoticallyStable F p :=
  (twoD_isDiscreteAttractingPt_of_hasFDerivAt_jury hfp hf h1 h2
    h3).isDiscreteLocallyAsymptoticallyStable

end TwoDJuryCriterion

/-! ### Section 3: Repelling fixed-point instability, 1D criteria, and invariant graphs -/

section RepellingAndOneDim

/-- A `2 × 2` real matrix `A` satisfying `0 < 1 + A.trace + A.det`, `0 < 1 - A.trace + A.det`,
and `1 < A.det` is discrete-time repelling. -/
theorem twoD_isDiscreteRepelling_of_det_gt_one (A : Matrix (Fin 2) (Fin 2) ℝ)
    (h1 : 0 < 1 + A.trace + A.det) (h2 : 0 < 1 - A.trace + A.det) (h3 : 1 < A.det) :
    IsDiscreteRepelling (Matrix.toLin' A) := by
  have hchar := twoD_charpoly_eq A
  intro z hz
  rw [mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly, hchar] at hz
  have hq : z ^ 2 - (A.trace : ℂ) * z + (A.det : ℂ) = 0 := by
    simpa only [map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      Complex.coe_algebraMap] using hz
  have hre : z.re ^ 2 - z.im ^ 2 - A.trace * z.re + A.det = 0 := by
    have := congrArg Complex.re hq
    simpa [sq] using this
  have him : (2 * z.re - A.trace) * z.im = 0 := by
    have := congrArg Complex.im hq
    simp only [sq, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, Complex.zero_im] at this
    linarith
  by_cases him0 : z.im = 0
  · have hr0 : z.re ^ 2 - A.trace * z.re + A.det = 0 := by rw [him0] at hre; linarith
    have hgt1 : 1 < |z.re| := by
      by_contra hle
      have habs : |z.re| ≤ 1 := not_lt.mp hle
      rcases abs_le.mp habs with ⟨hl, hu⟩
      have hne0 : z.re ≠ 0 := fun h0 ↦ by rw [h0] at hr0; linarith
      let s : ℝ := A.trace - z.re
      have hrs : z.re * s = A.det := by dsimp [s]; linarith
      rcases lt_or_gt_of_ne hne0 with hneg | hpos
      · have hs_lt : s < -1 := by nlinarith
        have hfact : (1 + z.re) * (1 + s) = 1 + A.trace + A.det := by dsimp [s]; linarith
        nlinarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 1 + z.re)
          (by linarith : 1 + s ≤ 0)]
      · have hs_gt : 1 < s := by nlinarith
        have hfact : (1 - z.re) * (1 - s) = 1 - A.trace + A.det := by dsimp [s]; linarith
        nlinarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 1 - z.re)
          (by linarith : 1 - s ≤ 0)]
    have hz_real : z = (z.re : ℂ) := Complex.ext rfl him0
    have hnorm : ‖z‖ = |z.re| := calc
      ‖z‖ = ‖(z.re : ℂ)‖ := congrArg norm hz_real
      _ = |z.re| := by rw [Complex.norm_real, Real.norm_eq_abs]
    linarith
  · have htr_eq : 2 * z.re - A.trace = 0 := (mul_eq_zero.mp him).resolve_right him0
    have hnsq : Complex.normSq z = A.det := by
      calc Complex.normSq z = z.re ^ 2 + z.im ^ 2 := by simp [Complex.normSq_apply, sq]
        _ = z.re * (2 * z.re - A.trace) + A.det := by linarith
        _ = A.det := by rw [htr_eq]; ring
    rw [Complex.norm_def, hnsq]
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt A.det := Real.sqrt_lt_sqrt zero_le_one h3

/-- If a real square matrix `J` is discrete-time repelling, then `J.det` is a unit and `J⁻¹` is
Schur stable. -/
theorem isSchurStable_inv_of_isDiscreteRepelling {ι : Type*} [Fintype ι] [DecidableEq ι]
    {J : Matrix ι ι ℝ} (hrep : IsDiscreteRepelling (Matrix.toLin' J)) :
    IsUnit J.det ∧ J⁻¹.IsSchurStable := by
  have hker : ∀ v : ι → ℝ, J *ᵥ v = 0 → v = 0 := by
    intro v hv
    by_contra hne
    have h0mem : (0 : ℂ) ∈ complexifiedSpectrum (Matrix.toLin' J) :=
      (real_mem_complexifiedSpectrum_toLin'_iff_exists_mulVec J 0).mpr
        ⟨v, hne, by simpa using hv⟩
    have h1lt := hrep 0 h0mem
    rw [norm_zero] at h1lt
    exact zero_lt_one.not_gt h1lt
  have hdet_ne : J.det ≠ 0 := by
    intro hdet0
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    exact hv_ne (hker v hv0)
  have hunit : IsUnit J.det := Ne.isUnit hdet_ne
  refine ⟨hunit, Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one.mpr fun μ hμ ↦ ?_⟩
  rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul] at hμ
  obtain ⟨v, hv_ne, hv_eq⟩ := hμ
  let Jℂ : Matrix ι ι ℂ := J.map Complex.ofRealHom
  let Jinvℂ : Matrix ι ι ℂ := J⁻¹.map Complex.ofRealHom
  have hmulℂ : Jℂ * Jinvℂ = 1 := by
    simpa [Jℂ, Jinvℂ] using
      congrArg Complex.ofRealHom.mapMatrix (Matrix.mul_nonsing_inv J hunit)
  have hJv : Jℂ *ᵥ (Jinvℂ *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec, hmulℂ, Matrix.one_mulVec]
  have hv_eq' : Jinvℂ *ᵥ v = μ • v := hv_eq
  have hμ_ne : μ ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hv_eq'
    rw [hv_eq', Matrix.mulVec_zero] at hJv
    exact hv_ne hJv.symm
  have hJv_smul : Jℂ *ᵥ v = μ⁻¹ • v := by
    have h1 : Jℂ *ᵥ (μ • v) = v := by rwa [← hv_eq']
    rw [Matrix.mulVec_smul] at h1
    have h2 : μ⁻¹ • (μ • (Jℂ *ᵥ v)) = μ⁻¹ • v := congrArg (μ⁻¹ • ·) h1
    rwa [smul_smul, inv_mul_cancel₀ hμ_ne, one_smul] at h2
  have hinv_mem : μ⁻¹ ∈ complexifiedSpectrum (Matrix.toLin' J) := by
    rw [complexifiedSpectrum_toLin'_eq_spectrum_map, Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
    exact ⟨v, hv_ne, hJv_smul⟩
  have h1lt : 1 < ‖μ⁻¹‖ := hrep μ⁻¹ hinv_mem
  rw [norm_inv] at h1lt
  have hlt := inv_lt_one_of_one_lt₀ h1lt
  rwa [inv_inv] at hlt

private lemma dotProduct_le_card_mul_norm_sq {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    x ⬝ᵥ x ≤ (Fintype.card ι : ℝ) * ‖x‖ ^ 2 := by
  calc x ⬝ᵥ x = ∑ i : ι, x i * x i := rfl
    _ ≤ ∑ _i : ι, ‖x‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        have hxi : |x i| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i
        calc x i * x i = |x i| * |x i| := (abs_mul_abs_self (x i)).symm
          _ ≤ ‖x‖ * ‖x‖ := mul_le_mul hxi hxi (abs_nonneg _) (norm_nonneg _)
          _ = ‖x‖ ^ 2 := (sq _).symm
    _ = (Fintype.card ι : ℝ) * ‖x‖ ^ 2 := by simp [Finset.sum_const]

private lemma pi_norm_sq_le_dotProduct {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    ‖x‖ ^ 2 ≤ x ⬝ᵥ x := by
  have hx_nn : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (x j)
  have hle_sqrt : ‖x‖ ≤ √(x ⬝ᵥ x) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i ↦ ?_
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt ?_
    simp only [dotProduct, sq]
    exact Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (x j)) (Finset.mem_univ i)
  calc ‖x‖ ^ 2 ≤ (√(x ⬝ᵥ x)) ^ 2 := sq_le_sq' (by linarith [norm_nonneg x]) hle_sqrt
    _ = x ⬝ᵥ x := Real.sq_sqrt hx_nn

private lemma quad_add_ge_of_posSemidef {ι : Type*} [Fintype ι] {P : Matrix ι ι ℝ}
    (hPs : P.IsSymm) (hP : P.PosSemidef) {η : ℝ} (hη : 0 < η) (u r : ι → ℝ) :
    (1 - η) * (u ⬝ᵥ (P *ᵥ u)) - η⁻¹ * (r ⬝ᵥ (P *ᵥ r)) ≤ (u + r) ⬝ᵥ (P *ᵥ (u + r)) := by
  have hsymm : r ⬝ᵥ (P *ᵥ u) = u ⬝ᵥ (P *ᵥ r) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hPs.eq, dotProduct_comm]
  have hexp : (u + r) ⬝ᵥ (P *ᵥ (u + r)) =
      u ⬝ᵥ (P *ᵥ u) + 2 * (u ⬝ᵥ (P *ᵥ r)) + r ⬝ᵥ (P *ᵥ r) := by
    rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hsymm]
    ring
  have hadd_nn : 0 ≤ (η • u + r) ⬝ᵥ (P *ᵥ (η • u + r)) := by
    simpa using hP.dotProduct_mulVec_nonneg (η • u + r)
  have hadd_exp : (η • u + r) ⬝ᵥ (P *ᵥ (η • u + r)) =
      η ^ 2 * (u ⬝ᵥ (P *ᵥ u)) + 2 * η * (u ⬝ᵥ (P *ᵥ r)) + r ⬝ᵥ (P *ᵥ r) := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, smul_dotProduct, dotProduct_add,
      dotProduct_add, dotProduct_smul, dotProduct_smul]
    simp only [smul_eq_mul, hsymm]
    ring
  rw [hadd_exp] at hadd_nn
  have hmul : 0 ≤ η⁻¹ * (η ^ 2 * (u ⬝ᵥ (P *ᵥ u)) + 2 * η * (u ⬝ᵥ (P *ᵥ r)) + r ⬝ᵥ (P *ᵥ r)) :=
    mul_nonneg (inv_nonneg.mpr hη.le) hadd_nn
  have hsimp : η⁻¹ * (η ^ 2 * (u ⬝ᵥ (P *ᵥ u)) + 2 * η * (u ⬝ᵥ (P *ᵥ r)) + r ⬝ᵥ (P *ᵥ r)) =
      η * (u ⬝ᵥ (P *ᵥ u)) + 2 * (u ⬝ᵥ (P *ᵥ r)) + η⁻¹ * (r ⬝ᵥ (P *ᵥ r)) := by
    field_simp [hη.ne']
  rw [hsimp] at hmul
  have hr_nn : 0 ≤ r ⬝ᵥ (P *ᵥ r) := by simpa using hP.dotProduct_mulVec_nonneg r
  linarith

private lemma not_isDiscreteLyapunovStable_pi_of_isDiscreteRepellingPt {n : ℕ} [NeZero n]
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {p : Fin n → ℝ} (hrep : IsDiscreteRepellingPt f p) :
    ¬ IsDiscreteLyapunovStable f p := by
  let J : Matrix (Fin n) (Fin n) ℝ := jacobianMatrix f p
  have hf_deriv : HasFDerivAt f (Matrix.toLin' J).toContinuousLinearMap p := by
    have h0 := hrep.differentiableAt.hasFDerivAt
    have hL : fderiv ℝ f p = (Matrix.toLin' J).toContinuousLinearMap := by
      ext v i
      have := congrArg (fun (L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) ↦ L v i)
        (toLin'_jacobianMatrix f p)
      simpa [J] using this.symm
    rwa [hL] at h0
  have hJ_rep : IsDiscreteRepelling (Matrix.toLin' J) := by
    have h := hrep.isDiscreteRepelling
    rwa [← toLin'_jacobianMatrix f p] at h
  obtain ⟨hJ_unit, hinv_schur⟩ := isSchurStable_inv_of_isDiscreteRepelling hJ_rep
  have hinv_mul : J⁻¹ * J = 1 := Matrix.nonsing_inv_mul J hJ_unit
  let P : Matrix (Fin n) (Fin n) ℝ := Matrix.steinSeries J⁻¹ 1
  have hP_posDef : P.PosDef := hinv_schur.posDef_steinSeries Matrix.PosDef.one
  have hP_symm : P.IsSymm := hinv_schur.isSymm_steinSeries Matrix.isSymm_one
  have hP_stein : Matrix.steinLinearMap J⁻¹ P = 1 := hinv_schur.steinLinearMap_steinSeries 1
  have hJTJ_posDef : (Jᵀ * J).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx ↦ ?_⟩
    · simp [Matrix.IsHermitian]
    · have hJx_ne : J *ᵥ x ≠ 0 := by
        intro h0
        have hx0 : x = 0 := by
          calc x = (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x := (Matrix.one_mulVec x).symm
            _ = (J⁻¹ * J) *ᵥ x := by rw [hinv_mul]
            _ = J⁻¹ *ᵥ (J *ᵥ x) := (Matrix.mulVec_mulVec _ _ _).symm
            _ = 0 := by rw [h0, Matrix.mulVec_zero]
        exact hx hx0
      have hdot : star x ⬝ᵥ ((Jᵀ * J) *ᵥ x) = (J *ᵥ x) ⬝ᵥ (J *ᵥ x) := by
        rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      rw [hdot]
      exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg _) (by
        obtain ⟨i, hi⟩ := Function.ne_iff.mp hJx_ne
        exact ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩)
  obtain ⟨α, β, hα_pos, hβ_pos, hP_bds⟩ := TauCeti.exists_uniform_quadratic_bounds
    (X := Unit) (fun _ ↦ P) continuous_const fun _ ↦ hP_posDef
  obtain ⟨γ₀, _, hγ₀_pos, _, hJ_bds⟩ :=
    TauCeti.exists_uniform_quadratic_bounds (X := Unit) (fun _ ↦ Jᵀ * J) continuous_const
      fun _ ↦ hJTJ_posDef
  let V : (Fin n → ℝ) → ℝ := fun z ↦ z ⬝ᵥ (P *ᵥ z)
  have hV_lo : ∀ z : Fin n → ℝ, α * (z ⬝ᵥ z) ≤ V z := fun z ↦ by
    have hE := (hP_bds () (WithLp.toLp 2 z)).1
    rw [EuclideanSpace.real_norm_sq_eq] at hE
    simpa [V, Matrix.toQuadraticForm'_apply, dotProduct, sq] using hE
  have hV_hi : ∀ z : Fin n → ℝ, V z ≤ β * (z ⬝ᵥ z) := fun z ↦ by
    have hE := (hP_bds () (WithLp.toLp 2 z)).2
    rw [EuclideanSpace.real_norm_sq_eq] at hE
    simpa [V, Matrix.toQuadraticForm'_apply, dotProduct, sq] using hE
  have hJ_lo : ∀ z : Fin n → ℝ, γ₀ * (z ⬝ᵥ z) ≤ (J *ᵥ z) ⬝ᵥ (J *ᵥ z) := fun z ↦ by
    have h1 := (hJ_bds () (WithLp.toLp 2 z)).1
    rw [EuclideanSpace.real_norm_sq_eq] at h1
    have h2 : Matrix.toQuadraticForm' (Jᵀ * J) (WithLp.toLp 2 z) = (J *ᵥ z) ⬝ᵥ (J *ᵥ z) := by
      simp [Matrix.toQuadraticForm'_apply, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose]
    simpa [h2, dotProduct, sq] using h1
  have hV_lin : ∀ z : Fin n → ℝ, V (J *ᵥ z) = V z + (J *ᵥ z) ⬝ᵥ (J *ᵥ z) := fun z ↦ by
    have hst := Matrix.dotProduct_steinLinearMap_mulVec J⁻¹ P (J *ᵥ z)
    have hinv_Jz : J⁻¹ *ᵥ (J *ᵥ z) = z := by
      rw [Matrix.mulVec_mulVec, hinv_mul, Matrix.one_mulVec]
    rw [hP_stein, Matrix.one_mulVec, hinv_Jz] at hst
    dsimp only [V]
    linarith
  let c : ℝ := γ₀ / β
  have hc_pos : 0 < c := div_pos hγ₀_pos hβ_pos
  have hV_expand : ∀ z : Fin n → ℝ, (1 + c) * V z ≤ V (J *ᵥ z) := fun z ↦ by
    have h1 : c * V z ≤ (J *ᵥ z) ⬝ᵥ (J *ᵥ z) := by
      calc c * V z ≤ (γ₀ / β) * (β * (z ⬝ᵥ z)) :=
            mul_le_mul_of_nonneg_left (hV_hi z) hc_pos.le
        _ = γ₀ * (z ⬝ᵥ z) := by field_simp [hβ_pos.ne']
        _ ≤ (J *ᵥ z) ⬝ᵥ (J *ᵥ z) := hJ_lo z
    rw [hV_lin z]
    linarith
  let η : ℝ := min (1 / 2) (c / (4 * (1 + c)))
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_le : η ≤ c / (4 * (1 + c)) := min_le_right _ _
  have hη_prod : (1 + c) * η ≤ c / 4 := by
    have h1 : (1 + c) * η ≤ (1 + c) * (c / (4 * (1 + c))) :=
      mul_le_mul_of_nonneg_left hη_le (by positivity)
    have h2 : (1 + c) * (c / (4 * (1 + c))) = c / 4 := by field_simp [(by positivity : 1 + c ≠ 0)]
    linarith
  let N_card : ℝ := (Fintype.card (Fin n) : ℝ)
  have hN_pos : 0 < N_card := by positivity
  let K : ℝ := η⁻¹ * β * N_card / α
  have hK_pos : 0 < K := by positivity
  let ε_r : ℝ := Real.sqrt (c / (4 * K))
  have hε_r_pos : 0 < ε_r := Real.sqrt_pos.mpr (by positivity)
  have hK_ε_sq : K * ε_r ^ 2 = c / 4 := by
    rw [Real.sq_sqrt (by positivity)]
    field_simp [hK_pos.ne']
  obtain ⟨δ₀, hδ₀_pos, hrem⟩ := Metric.eventually_nhds_iff.mp (hf_deriv.isLittleO.bound hε_r_pos)
  let q : ℝ := 1 + c / 2
  have hq_gt_one : 1 < q := by dsimp [q]; linarith
  have hstep : ∀ x : Fin n → ℝ, ‖x - p‖ < δ₀ → q * V (x - p) ≤ V (f x - p) := by
    intro x hx
    let z : Fin n → ℝ := x - p
    let r : Fin n → ℝ := f x - f p - (Matrix.toLin' J).toContinuousLinearMap z
    have hdecomp : f x - p = J *ᵥ z + r := by
      dsimp only [r, z]
      rw [hrep.isFixedPt.eq]
      change f x - p = J *ᵥ (x - p) + (f x - p - J *ᵥ (x - p))
      abel
    have hr_norm : ‖r‖ ≤ ε_r * ‖z‖ := by
      have hdist : dist x p < δ₀ := by rwa [dist_eq_norm]
      exact hrem hdist
    have hquad := quad_add_ge_of_posSemidef hP_symm hP_posDef.posSemidef hη_pos (J *ᵥ z) r
    rw [← hdecomp] at hquad
    have hterm1 : (1 + 3 * c / 4) * V z ≤ (1 - η) * V (J *ᵥ z) := by
      have h1mη_nn : 0 ≤ 1 - η := by linarith [min_le_left (1 / 2 : ℝ) (c / (4 * (1 + c)))]
      calc (1 + 3 * c / 4) * V z = ((1 + c) - c / 4) * V z := by ring
        _ ≤ ((1 + c) - (1 + c) * η) * V z :=
            mul_le_mul_of_nonneg_right (by linarith) ((mul_nonneg hα_pos.le (Finset.sum_nonneg
              fun _ _ ↦ mul_self_nonneg _)).trans (hV_lo z))
        _ = (1 - η) * ((1 + c) * V z) := by ring
        _ ≤ (1 - η) * V (J *ᵥ z) := mul_le_mul_of_nonneg_left (hV_expand z) h1mη_nn
    have hterm2 : η⁻¹ * V r ≤ (c / 4) * V z := by
      have hz_sq_le : ‖z‖ ^ 2 ≤ α⁻¹ * V z := by
        have h1 : α * ‖z‖ ^ 2 ≤ V z := (mul_le_mul_of_nonneg_left (pi_norm_sq_le_dotProduct z)
          hα_pos.le).trans (hV_lo z)
        have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hα_pos.le)
        rwa [← mul_assoc, inv_mul_cancel₀ hα_pos.ne', one_mul] at h2
      have hr_sq_le : ‖r‖ ^ 2 ≤ ε_r ^ 2 * (α⁻¹ * V z) := by
        have hsq : ‖r‖ ^ 2 ≤ ε_r ^ 2 * ‖z‖ ^ 2 := by
          have := mul_le_mul hr_norm hr_norm (norm_nonneg r) (by positivity)
          simpa [sq, mul_mul_mul_comm] using this
        exact hsq.trans (mul_le_mul_of_nonneg_left hz_sq_le (sq_nonneg _))
      calc η⁻¹ * V r ≤ η⁻¹ * (β * (r ⬝ᵥ r)) :=
            mul_le_mul_of_nonneg_left (hV_hi r) (inv_nonneg.mpr hη_pos.le)
        _ ≤ η⁻¹ * (β * (N_card * ‖r‖ ^ 2)) := by
            gcongr; exact dotProduct_le_card_mul_norm_sq r
        _ ≤ η⁻¹ * (β * (N_card * (ε_r ^ 2 * (α⁻¹ * V z)))) := by gcongr
        _ = (K * ε_r ^ 2) * V z := by dsimp [K]; ring
        _ = (c / 4) * V z := by rw [hK_ε_sq]
    dsimp only [V, q] at hquad hterm1 hterm2 ⊢
    linarith
  intro hstab
  obtain ⟨δ, hδ_pos, hδ⟩ := (isDiscreteLyapunovStable_iff_norm.mp hstab) δ₀ hδ₀_pos
  let i₀ : Fin n := 0
  let d₀ : ℝ := min δ δ₀ / 2
  have hd₀_pos : 0 < d₀ := by dsimp [d₀]; positivity
  let x₀ : Fin n → ℝ := p + d₀ • Pi.single i₀ 1
  have hx₀_ne : x₀ - p ≠ 0 := by
    intro h0
    have := congr_fun h0 i₀
    simp only [x₀, add_sub_cancel_left, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one,
      Pi.zero_apply] at this
    exact hd₀_pos.ne' this
  have hx₀_norm : ‖x₀ - p‖ < δ := by
    have hn : ‖x₀ - p‖ = d₀ := by
      rw [show x₀ - p = d₀ • (Pi.single i₀ (1 : ℝ) : Fin n → ℝ) by simp [x₀], norm_smul,
        Real.norm_of_nonneg hd₀_pos.le, Pi.norm_single, norm_one, mul_one]
    rw [hn]
    dsimp [d₀]
    linarith [min_le_left δ δ₀]
  have hVx₀_pos : 0 < V (x₀ - p) := by
    have hdot_pos : 0 < (x₀ - p) ⬝ᵥ (x₀ - p) := by
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hx₀_ne
      exact Finset.sum_pos' (fun _ _ ↦ mul_self_nonneg _)
        ⟨j, Finset.mem_univ j, mul_self_pos.mpr hj⟩
    exact (mul_pos hα_pos hdot_pos).trans_le (hV_lo (x₀ - p))
  have horbit : ∀ m : ℕ, q ^ m * V (x₀ - p) ≤ V (f^[m] x₀ - p) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hfn_lt : ‖f^[m] x₀ - p‖ < δ₀ := hδ x₀ hx₀_norm m
      rw [Function.iterate_succ_apply', pow_succ']
      calc q * q ^ m * V (x₀ - p) = q * (q ^ m * V (x₀ - p)) := mul_assoc _ _ _
        _ ≤ q * V (f^[m] x₀ - p) := mul_le_mul_of_nonneg_left ih (by positivity)
        _ ≤ V (f (f^[m] x₀) - p) := hstep (f^[m] x₀) hfn_lt
  have hbound : ∀ m : ℕ, V (f^[m] x₀ - p) ≤ β * N_card * δ₀ ^ 2 := fun m ↦ by
    have hfn_lt : ‖f^[m] x₀ - p‖ < δ₀ := hδ x₀ hx₀_norm m
    calc V (f^[m] x₀ - p) ≤ β * ((f^[m] x₀ - p) ⬝ᵥ (f^[m] x₀ - p)) := hV_hi _
      _ ≤ β * (N_card * ‖f^[m] x₀ - p‖ ^ 2) := by
          gcongr; exact dotProduct_le_card_mul_norm_sq _
      _ ≤ β * (N_card * δ₀ ^ 2) := by gcongr
      _ = β * N_card * δ₀ ^ 2 := by ring
  obtain ⟨N, hN⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hq_gt_one).eventually_gt_atTop
    ((β * N_card * δ₀ ^ 2) / V (x₀ - p))).exists
  have hlt := (div_lt_iff₀ hVx₀_pos).mp hN
  linarith [horbit N, hbound N]

/-- Every discrete-time repelling fixed point on a nontrivial finite-dimensional real normed space
is not discrete-time Lyapunov stable. -/
theorem IsDiscreteRepellingPt.not_isDiscreteLyapunovStable {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] {f : E → E} {p : E}
    (h : IsDiscreteRepellingPt f p) :
    ¬ IsDiscreteLyapunovStable f p := by
  let n : ℕ := Module.finrank ℝ E
  have hn_pos : 0 < n := Module.finrank_pos
  have : NeZero n := ⟨hn_pos.ne'⟩
  let e : E ≃L[ℝ] (Fin n → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ (n := n)).symm
  let g : (Fin n → ℝ) → (Fin n → ℝ) := e ∘ f ∘ e.symm
  have hsemi : Function.Semiconj e f g := fun x ↦ by simp [g]
  have hg_fix : g (e p) = e p := by simp [g, h.isFixedPt.eq]
  have hg_deriv : HasFDerivAt g
      (e.toContinuousLinearMap.comp ((fderiv ℝ f p).comp e.symm.toContinuousLinearMap)) (e p) :=
    hasFDerivAt_conj_equiv e h.differentiableAt
  have hg_rep : IsDiscreteRepellingPt g (e p) := by
    refine ⟨hg_fix, hg_deriv.differentiableAt, ?_⟩
    have hlin := fderiv_conj_equiv_toLinearMap e h.differentiableAt
    intro z hz
    change z ∈ complexifiedSpectrum (fderiv ℝ g (e p)).toLinearMap at hz
    rw [hlin, complexifiedSpectrum_conj_equiv] at hz
    exact h.isDiscreteRepelling z hz
  intro hstab
  exact not_isDiscreteLyapunovStable_pi_of_isDiscreteRepellingPt hg_rep
    ((isDiscreteLyapunovStable_homeomorph_iff e.toHomeomorph hsemi).mpr hstab)

private lemma complexifiedSpectrum_toSpanSingleton_real (d : ℝ) :
    complexifiedSpectrum (ContinuousLinearMap.toSpanSingleton ℝ d).toLinearMap = {(d : ℂ)} := by
  let e : ℝ ≃ₗ[ℝ] (Fin 1 → ℝ) :=
    { toFun := fun x _ ↦ x
      invFun := fun v ↦ v 0
      left_inv := fun _ ↦ rfl
      right_inv := fun v ↦ funext fun i ↦ by fin_cases i; rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let D : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal fun _ ↦ d
  have hconj :
      e.conj (ContinuousLinearMap.toSpanSingleton ℝ d).toLinearMap = Matrix.toLin' D := by
    ext x i
    fin_cases i
    simp [e, D, LinearEquiv.conj_apply, Matrix.mulVec_diagonal, mul_comm]
  rw [← complexifiedSpectrum_conj_equiv e, hconj]
  ext z
  rw [mem_complexifiedSpectrum_toLin'_diagonal_iff]
  simp [eq_comm]

/-- A differentiable fixed point `x₀` of `g : ℝ → ℝ` with `HasDerivAt g d x₀` is discrete-time
attracting if and only if `|d| < 1`. -/
theorem oneD_isDiscreteAttractingPt_iff_hasDerivAt {g : ℝ → ℝ} {d x₀ : ℝ}
    (hfp : Function.IsFixedPt g x₀) (hg : HasDerivAt g d x₀) :
    IsDiscreteAttractingPt g x₀ ↔ |d| < 1 := by
  have hf : HasFDerivAt g (ContinuousLinearMap.toSpanSingleton ℝ d) x₀ :=
    hasDerivAt_iff_hasFDerivAt.mp hg
  simp only [isDiscreteAttractingPt_iff, hfp, hf.differentiableAt, true_and, hf.fderiv,
    isDiscreteAttracting_iff, complexifiedSpectrum_toSpanSingleton_real, Set.mem_singleton_iff,
    forall_eq, Complex.norm_real, Real.norm_eq_abs]

/-- A differentiable fixed point `x₀` of `g : ℝ → ℝ` with `HasDerivAt g d x₀` is discrete-time
repelling if and only if `1 < |d|`. -/
theorem oneD_isDiscreteRepellingPt_iff_hasDerivAt {g : ℝ → ℝ} {d x₀ : ℝ}
    (hfp : Function.IsFixedPt g x₀) (hg : HasDerivAt g d x₀) :
    IsDiscreteRepellingPt g x₀ ↔ 1 < |d| := by
  have hf : HasFDerivAt g (ContinuousLinearMap.toSpanSingleton ℝ d) x₀ :=
    hasDerivAt_iff_hasFDerivAt.mp hg
  simp only [isDiscreteRepellingPt_iff, hfp, hf.differentiableAt, true_and, hf.fderiv,
    isDiscreteRepelling_iff, complexifiedSpectrum_toSpanSingleton_real, Set.mem_singleton_iff,
    forall_eq, Complex.norm_real, Real.norm_eq_abs]

/-- A differentiable fixed point `x₀` of `g : ℝ → ℝ` with `HasDerivAt g d x₀` and `|d| < 1` is
discrete-time locally asymptotically stable. -/
theorem oneD_isDiscreteLocallyAsymptoticallyStable_of_hasDerivAt {g : ℝ → ℝ} {d x₀ : ℝ}
    (hfp : Function.IsFixedPt g x₀) (hg : HasDerivAt g d x₀) (hd : |d| < 1) :
    IsDiscreteLocallyAsymptoticallyStable g x₀ :=
  ((oneD_isDiscreteAttractingPt_iff_hasDerivAt hfp hg).mpr hd).isDiscreteLocallyAsymptoticallyStable

/-- A differentiable fixed point `x₀` of `g : ℝ → ℝ` with `HasDerivAt g d x₀` and `1 < |d|` is
not discrete-time Lyapunov stable. -/
theorem oneD_not_isDiscreteLyapunovStable_of_hasDerivAt {g : ℝ → ℝ} {d x₀ : ℝ}
    (hfp : Function.IsFixedPt g x₀) (hg : HasDerivAt g d x₀) (hd : 1 < |d|) :
    ¬ IsDiscreteLyapunovStable g x₀ :=
  ((oneD_isDiscreteRepellingPt_iff_hasDerivAt hfp hg).mpr hd).not_isDiscreteLyapunovStable

/-- **Invariant-graph instability descent**: if `M : (Fin 2 → ℝ) → (Fin 2 → ℝ)` leaves the graph
`x ↦ ![x, h x]` invariant and acts on it by `g : ℝ → ℝ`, `h` is continuous at `p₁`, and `p₁` is
not discrete-time Lyapunov stable under `g`, then `![p₁, h p₁]` is not discrete-time Lyapunov
stable under `M`. -/
theorem not_isDiscreteLyapunovStable_pair_of_invariant_graph
    {M : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {g h : ℝ → ℝ} {p₁ : ℝ}
    (hinv : ∀ x : ℝ, M ![x, h x] = ![g x, h (g x)])
    (hcont : ContinuousAt h p₁) (hunstab : ¬ IsDiscreteLyapunovStable g p₁) :
    ¬ IsDiscreteLyapunovStable M ![p₁, h p₁] := by
  intro hstab
  apply hunstab
  rw [isDiscreteLyapunovStable_iff_norm]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := (isDiscreteLyapunovStable_iff_norm.mp hstab) ε hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hcont δ hδ_pos
  refine ⟨min δ δ₁, lt_min hδ_pos hδ₁_pos, fun x hx n ↦ ?_⟩
  have hnorm_in : ‖![x, h x] - ![p₁, h p₁]‖ < δ := by
    refine (pi_norm_lt_iff hδ_pos).mpr fun i ↦ ?_
    fin_cases i
    · simpa [Real.norm_eq_abs] using hx.trans_le (min_le_left _ _)
    · have hdx : dist x p₁ < δ₁ := by
        simpa [Real.dist_eq] using hx.trans_le (min_le_right _ _)
      simpa [Real.dist_eq, Real.norm_eq_abs] using hδ₁ hdx
  have horb : ∀ k : ℕ, M^[k] ![x, h x] = ![g^[k] x, h (g^[k] x)] := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hinv]
  have hbound := hδ ![x, h x] hnorm_in n
  rw [horb n] at hbound
  have h0 : ‖(![g^[n] x, h (g^[n] x)] - ![p₁, h p₁]) 0‖ ≤
      ‖![g^[n] x, h (g^[n] x)] - ![p₁, h p₁]‖ :=
    norm_le_pi_norm _ 0
  simpa using h0.trans_lt hbound

end RepellingAndOneDim

/-! ### Section 4: Concrete planar and scalar Jury witnesses -/

section JuryWitnesses

/-- Attracting planar matrix with non-real complex conjugate eigenvalues (`trace = 1/2`,
`det = 5/16 < 1`). -/
theorem isDiscreteAttracting_rotQuarterShrinkMat :
    IsDiscreteAttracting
      (Matrix.toLin' (Matrix.of ![![(1 / 4 : ℝ), 1 / 2], ![-1 / 2, 1 / 4]])) := by
  rw [twoD_isDiscreteAttracting_iff_jury]
  simp [Matrix.trace_fin_two, Matrix.det_fin_two]
  norm_num

/-- Expanding planar rotation `x ↦ [[0, 5/4], [-5/4, 0]] *ᵥ x` is not Lyapunov stable at `0`,
witnessed via `det = 25/16 > 1` and `twoD_isDiscreteRepelling_of_det_gt_one`. -/
theorem not_isDiscreteLyapunovStable_rotExpand :
    ¬ IsDiscreteLyapunovStable
      (fun x : Fin 2 → ℝ ↦ Matrix.of ![![(0 : ℝ), 5 / 4], ![-5 / 4, 0]] *ᵥ x) 0 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 5 / 4], ![-5 / 4, 0]]
  have hA_rep : IsDiscreteRepelling (Matrix.toLin' A) := by
    refine twoD_isDiscreteRepelling_of_det_gt_one A ?_ ?_ ?_ <;>
      · simp [A, Matrix.trace_fin_two, Matrix.det_fin_two]; norm_num
  have hL : HasFDerivAt (fun x : Fin 2 → ℝ ↦ A *ᵥ x) (Matrix.toLin' A).toContinuousLinearMap 0 := by
    have heq : (fun x : Fin 2 → ℝ ↦ A *ᵥ x) = (Matrix.toLin' A).toContinuousLinearMap := by
      ext x i; simp
    rw [heq]
    exact (Matrix.toLin' A).toContinuousLinearMap.hasFDerivAt
  have hpt : IsDiscreteRepellingPt (fun x : Fin 2 → ℝ ↦ A *ᵥ x) 0 := by
    refine ⟨by simp [Function.IsFixedPt], hL.differentiableAt, ?_⟩
    rwa [hL.fderiv]
  exact hpt.not_isDiscreteLyapunovStable

/-- Scalar witness: `x ↦ (1 / 2 : ℝ) * x` is locally asymptotically stable at `0`. -/
theorem isDiscreteLocallyAsymptoticallyStable_oneDHalf :
    IsDiscreteLocallyAsymptoticallyStable (fun x : ℝ ↦ (1 / 2 : ℝ) * x) 0 :=
  oneD_isDiscreteLocallyAsymptoticallyStable_of_hasDerivAt (by simp [Function.IsFixedPt])
    (hasDerivAt_const_mul (1 / 2 : ℝ)) (by norm_num)

/-- Scalar witness: `x ↦ (-2 : ℝ) * x` is not Lyapunov stable at `0`. -/
theorem not_isDiscreteLyapunovStable_oneDNegTwo :
    ¬ IsDiscreteLyapunovStable (fun x : ℝ ↦ (-2 : ℝ) * x) 0 :=
  oneD_not_isDiscreteLyapunovStable_of_hasDerivAt (by simp [Function.IsFixedPt])
    (hasDerivAt_const_mul (-2 : ℝ)) (by norm_num)

end JuryWitnesses

end Dynamics
