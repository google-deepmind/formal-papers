module

public import PaperLib.NumberTheory.ClassFieldHecke.BruinierOnoSeed
public import Mathlib.NumberTheory.Modular

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Maass–Poincaré Series PDE, Uniform Bounds, and Hyperbolic Maximum Principle

This module develops general analytic tools on the upper half-plane `ℍ` for $s = 2$, weight-$0$
Maass–Poincaré series and eigenfunctions of the hyperbolic Laplacian $\Delta_{\mathbb{H}} f = 2 f$:

1. **Slice eigenfunction PDE (`SatisfiesSlicePDE`)**: horizontal and vertical 1D slice second
   derivatives satisfying $\partial_x^2 f + \partial_y^2 f = (2 / y^2) f$, together with linearity
   and the exact identity for Möbius translates $\tau \mapsto \psi(M \cdot \tau)$ of the
   elementary Maass seed `PaperLib.NumberTheory.ClassFieldHecke.poincareSeed` for any
   $M \in \mathrm{GL}_2^+(\mathbb{R})$.
2. **Uniform bounds and termwise differentiation (`maassPoincareSeries`)**: locally uniform
   $O((c^2 + d^2)^{-2})$ bounds on compact rectangles in $\mathbb{H}$ for general families
   $M : \iota \to \mathrm{SL}_2(\mathbb{R})$ (with a uniform lower bound $0 < c_0 \le c^2 + d^2$)
   and $g \in \mathrm{GL}_2^+(\mathbb{R})$, yielding continuity and termwise slice-PDE
   satisfaction whenever $\sum_i (c_i^2 + d_i^2)^{-2} < \infty$ (with specialized wrappers for
   `SL(2, ℤ)` families via `sl2_int_bot_row_normSq_ge_one` and injective bottom-row summability).
3. **Maass raising operator (`maassRaise0`)**: continuity and `SatisfiesSlicePDE` for
   $\tau \mapsto \frac{i}{2\pi} G'(\tau) - \frac{1}{2\pi y} G(\tau)$ attached to any holomorphic
   function $G$ on $\mathbb{H}$.
4. **Hyperbolic maximum principle and strip reduction**: any solution to `SatisfiesSlicePDE` whose
   modulus attains a global maximum vanishes identically, with corollaries for solutions decaying
   at $i\infty$ that reduce to a vertical half-strip $[0, 1] \times [y_0, \infty)$ or fundamental
   domain cusp translates.

## Main declarations

- `PaperLib.MaassPoincare.SatisfiesSlicePDE`, `PaperLib.MaassPoincare.satisfiesSlicePDE_add`,
  `PaperLib.MaassPoincare.satisfiesSlicePDE_sub`, `PaperLib.MaassPoincare.satisfiesSlicePDE_neg`,
  `PaperLib.MaassPoincare.satisfiesSlicePDE_const_mul`
- `PaperLib.MaassPoincare.mobius_slice_derivs`, `PaperLib.MaassPoincare.mobius_slice_pde_sum`,
  `PaperLib.MaassPoincare.poincareSeed_smul_satisfiesSlicePDE`,
  `PaperLib.MaassPoincare.continuous_poincareSeed`
- `PaperLib.MaassPoincare.maassPoincareSeries`, `PaperLib.MaassPoincare.maassPoincareSeriesInt`,
  `PaperLib.MaassPoincare.sl2_int_bot_row_normSq_ge_one`,
  `PaperLib.MaassPoincare.summable_bot_row_inv_normSq_sq_of_inj`,
  `PaperLib.MaassPoincare.maassPoincareSeries_uniform_bounds`,
  `PaperLib.MaassPoincare.continuous_maassPoincareSeries`,
  `PaperLib.MaassPoincare.maassPoincareSeries_satisfiesSlicePDE`,
  `PaperLib.MaassPoincare.continuous_maassPoincareSeriesInt`,
  `PaperLib.MaassPoincare.maassPoincareSeriesInt_satisfiesSlicePDE`
- `PaperLib.MaassPoincare.maassRaise0`, `PaperLib.MaassPoincare.continuous_maassRaise0`,
  `PaperLib.MaassPoincare.maassRaise0_satisfiesSlicePDE`
- `PaperLib.MaassPoincare.second_deriv_nonpos_of_isLocalMax`,
  `PaperLib.MaassPoincare.eq_zero_of_satisfiesSlicePDE_of_norm_le`,
  `PaperLib.MaassPoincare.eq_zero_of_satisfiesSlicePDE_of_strip_reduction`,
  `PaperLib.MaassPoincare.sqrt_three_div_two_le_im_of_mem_fd`,
  `PaperLib.MaassPoincare.eq_zero_of_satisfiesSlicePDE_of_fd_cusps`

## References

- K. Bringmann, A. Folsom, K. Ono, and L. Rolen, *Harmonic Maass Forms and Mock Modular Forms:
  Theory and Applications*, AMS Colloquium Publications **64**, 2017, `doi:10.1090/coll/064`.
- H. Iwaniec, *Spectral Methods of Automorphic Forms*, 2nd ed., Graduate Studies in Mathematics
  **53**, AMS, 2002, `doi:10.1090/gsm/053`.
- T. M. Apostol, *Modular Functions and Dirichlet Series in Number Theory*, 2nd ed., Springer,
  1990, `doi:10.1007/978-1-4612-0999-7`.
-/

open Complex Filter Finset Real Set Topology UpperHalfPlane
open scoped BigOperators MatrixGroups Modular UpperHalfPlane

namespace PaperLib.MaassPoincare

open PaperLib.NumberTheory.ClassFieldHecke

/-! ### 1. Slice Hyperbolic Eigenfunction PDE and Möbius Seed Derivatives -/

/-- A function $f : \mathbb{H} \to \mathbb{C}$ satisfies the 1D slice hyperbolic eigenfunction PDE
$\partial_x^2 f + \partial_y^2 f = (2/y^2) f$ at $\tau_0 = x_0 + i y_0$. -/
@[expose] public def SatisfiesSlicePDE (f : ℍ → ℂ) (τ₀ : ℍ) : Prop :=
  ∃ (fx fy : ℝ → ℂ) (fxx fyy : ℂ),
    (∀ t ∈ Ioo (-τ₀.im / 2) (τ₀.im / 2),
      HasDerivAt (fun s : ℝ ↦ f (UpperHalfPlane.ofComplex ((τ₀ : ℂ) + (s : ℂ)))) (fx t) t) ∧
    HasDerivAt fx fxx 0 ∧
    (∀ t ∈ Ioo (-τ₀.im / 2) (τ₀.im / 2),
      HasDerivAt (fun s : ℝ ↦ f (UpperHalfPlane.ofComplex ((τ₀ : ℂ) + Complex.I * (s : ℂ))))
        (fy t) t) ∧
    HasDerivAt fy fyy 0 ∧
    fxx + fyy = (2 / ((τ₀.im : ℂ) ^ 2)) * f τ₀

/-- Sum of two solutions to `SatisfiesSlicePDE` at `τ₀` satisfies `SatisfiesSlicePDE` at `τ₀`. -/
public theorem satisfiesSlicePDE_add {f g : ℍ → ℂ} {τ₀ : ℍ}
    (hf : SatisfiesSlicePDE f τ₀) (hg : SatisfiesSlicePDE g τ₀) :
    SatisfiesSlicePDE (fun τ ↦ f τ + g τ) τ₀ := by
  rcases hf with ⟨fx, fy, fxx, fyy, hfx, hfxx, hfy, hfyy, hpde⟩
  rcases hg with ⟨gx, gy, gxx, gyy, hgx, hgxx, hgy, hgyy, hpdeg⟩
  refine ⟨fun t ↦ fx t + gx t, fun t ↦ fy t + gy t, fxx + gxx, fyy + gyy,
    fun t ht ↦ (hfx t ht).add (hgx t ht), hfxx.add hgxx,
    fun t ht ↦ (hfy t ht).add (hgy t ht), hfyy.add hgyy, ?_⟩
  linear_combination hpde + hpdeg

/-- Difference of two solutions to `SatisfiesSlicePDE` at `τ₀` satisfies `SatisfiesSlicePDE`. -/
public theorem satisfiesSlicePDE_sub {f g : ℍ → ℂ} {τ₀ : ℍ}
    (hf : SatisfiesSlicePDE f τ₀) (hg : SatisfiesSlicePDE g τ₀) :
    SatisfiesSlicePDE (fun τ ↦ f τ - g τ) τ₀ := by
  rcases hf with ⟨fx, fy, fxx, fyy, hfx, hfxx, hfy, hfyy, hpde⟩
  rcases hg with ⟨gx, gy, gxx, gyy, hgx, hgxx, hgy, hgyy, hpdeg⟩
  refine ⟨fun t ↦ fx t - gx t, fun t ↦ fy t - gy t, fxx - gxx, fyy - gyy,
    fun t ht ↦ (hfx t ht).sub (hgx t ht), hfxx.sub hgxx,
    fun t ht ↦ (hfy t ht).sub (hgy t ht), hfyy.sub hgyy, ?_⟩
  linear_combination hpde - hpdeg

/-- Negation of a solution to `SatisfiesSlicePDE` at `τ₀` satisfies `SatisfiesSlicePDE`. -/
public theorem satisfiesSlicePDE_neg {f : ℍ → ℂ} {τ₀ : ℍ}
    (hf : SatisfiesSlicePDE f τ₀) :
    SatisfiesSlicePDE (fun τ ↦ -f τ) τ₀ := by
  rcases hf with ⟨fx, fy, fxx, fyy, hfx, hfxx, hfy, hfyy, hpde⟩
  refine ⟨fun t ↦ -fx t, fun t ↦ -fy t, -fxx, -fyy,
    fun t ht ↦ (hfx t ht).neg, hfxx.neg,
    fun t ht ↦ (hfy t ht).neg, hfyy.neg, ?_⟩
  linear_combination -hpde

/-- Scalar multiple of a solution to `SatisfiesSlicePDE` at `τ₀` satisfies `SatisfiesSlicePDE`. -/
public theorem satisfiesSlicePDE_const_mul {f : ℍ → ℂ} {τ₀ : ℍ} (c : ℂ)
    (hf : SatisfiesSlicePDE f τ₀) :
    SatisfiesSlicePDE (fun τ ↦ c * f τ) τ₀ := by
  rcases hf with ⟨fx, fy, fxx, fyy, hfx, hfxx, hfy, hfyy, hpde⟩
  refine ⟨fun t ↦ c * fx t, fun t ↦ c * fy t, c * fxx, c * fyy,
    fun t ht ↦ (hfx t ht).const_mul c, hfxx.const_mul c,
    fun t ht ↦ (hfy t ht).const_mul c, hfyy.const_mul c, ?_⟩
  linear_combination c * hpde

/-- Imaginary part of `τ₀ + ω * t` is positive for `ω ∈ {1, I}` and `|t| < τ₀.im / 2`. -/
public theorem im_add_dir_pos (τ₀ : ℍ) {ω : ℂ} (hω : ω = 1 ∨ ω = Complex.I)
    {t : ℝ} (ht : t ∈ Ioo (-τ₀.im / 2) (τ₀.im / 2)) :
    0 < ((τ₀ : ℂ) + ω * (t : ℂ)).im := by
  rcases hω with rfl | rfl
  · simpa using τ₀.im_pos
  · simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.ofReal_im, mul_zero,
      Complex.I_im, Complex.ofReal_re, one_mul, zero_add]
    have h1 := ht.1
    change τ₀.im + t > 0
    linarith [τ₀.im_pos]

/-- Explicit first and second 1D slice derivatives of $\tau \mapsto \psi(M \cdot \tau)$ for any
$M \in \mathrm{GL}_2^+(\mathbb{R})$ and coordinate direction $\omega \in \{1, i\}$. -/
public theorem mobius_slice_derivs (M : GL (Fin 2) ℝ) (hM : 0 < M.val.det)
    (τ₀ : ℍ) {ω : ℂ} (hω : ω = 1 ∨ ω = Complex.I)
    {t : ℝ} (ht : t ∈ Ioo (-τ₀.im / 2) (τ₀.im / 2)) :
    let z : ℂ := (τ₀ : ℂ) + ω * (t : ℂ)
    let hz : 0 < z.im := im_add_dir_pos τ₀ hω ht
    let w : ℍ := M • ⟨z, hz⟩
    let d : ℂ := (M 1 0 : ℂ) * z + (M 1 1 : ℂ)
    let w1 : ℂ := ω * (M.val.det : ℂ) / d ^ 2
    let w2 : ℂ := -2 * ω ^ 2 * (M 1 0 : ℂ) * (M.val.det : ℂ) / d ^ 3
    let u1 : ℝ := w1.re
    let v1 : ℝ := w1.im
    let u2 : ℝ := w2.re
    let v2 : ℝ := w2.im
    let e : ℂ := Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (w.re : ℂ))
    let H1 : ℂ := ((2 * Real.pi * maassPhiDeriv (2 * Real.pi * w.im) * v1 : ℝ) -
        2 * (Real.pi : ℂ) * Complex.I * (maassPhi (2 * Real.pi * w.im) : ℂ) * (u1 : ℂ)) * e
    let H2 : ℂ :=
      (((2 * Real.pi) ^ 2 *
          ((1 + 2 / (2 * Real.pi * w.im) ^ 2) * maassPhi (2 * Real.pi * w.im)) * v1 ^ 2 +
          2 * Real.pi * maassPhiDeriv (2 * Real.pi * w.im) * v2 -
          (2 * Real.pi) ^ 2 * maassPhi (2 * Real.pi * w.im) * u1 ^ 2 : ℝ) -
        Complex.I * ((2 * (2 * Real.pi) ^ 2 * maassPhiDeriv (2 * Real.pi * w.im) * u1 * v1 +
          2 * Real.pi * maassPhi (2 * Real.pi * w.im) * u2 : ℝ))) * e
    HasDerivAt
      (fun s : ℝ ↦ poincareSeed (M • UpperHalfPlane.ofComplex ((τ₀ : ℂ) + ω * (s : ℂ)))) H1 t ∧
    HasDerivAt
      (fun s : ℝ ↦
        let zs : ℂ := (τ₀ : ℂ) + ω * (s : ℂ)
        let ws : ℍ := M • UpperHalfPlane.ofComplex zs
        let ds : ℂ := (M 1 0 : ℂ) * zs + (M 1 1 : ℂ)
        let w1s : ℂ := ω * (M.val.det : ℂ) / ds ^ 2
        ((2 * Real.pi * maassPhiDeriv (2 * Real.pi * ws.im) * w1s.im : ℝ) -
          2 * (Real.pi : ℂ) * Complex.I * (maassPhi (2 * Real.pi * ws.im) : ℂ) *
            (w1s.re : ℂ)) *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (ws.re : ℂ))) H2 t := by
  intro z hz w d w1 w2 u1 v1 u2 v2 e H1 H2
  have hMdet : 0 < (M.det : ℝ) := by rwa [Matrix.GeneralLinearGroup.val_det_apply]
  have hd_ne : d ≠ 0 := by
    have := UpperHalfPlane.denom_ne_zero M ⟨z, hz⟩
    simpa [d, UpperHalfPlane.denom] using this
  have hopen : Ioo (-τ₀.im / 2) (τ₀.im / 2) ∈ 𝓝 t := isOpen_Ioo.mem_nhds ht
  have hz_deriv : HasDerivAt (fun s : ℝ ↦ (τ₀ : ℂ) + ω * (s : ℂ)) ω t := by
    have h1 := ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul ω).const_add (τ₀ : ℂ)
    simpa using h1
  let F : ℝ → ℂ := fun s ↦ ((M 0 0 : ℂ) * ((τ₀ : ℂ) + ω * (s : ℂ)) + (M 0 1 : ℂ)) /
      ((M 1 0 : ℂ) * ((τ₀ : ℂ) + ω * (s : ℂ)) + (M 1 1 : ℂ))
  have hFeq : ∀ s ∈ Ioo (-τ₀.im / 2) (τ₀.im / 2),
      ((M • UpperHalfPlane.ofComplex ((τ₀ : ℂ) + ω * (s : ℂ)) : ℍ) : ℂ) = F s := by
    intro s hs
    have him := im_add_dir_pos τ₀ hω hs
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos him, UpperHalfPlane.coe_smul_of_det_pos hMdet]
    simp [F, UpperHalfPlane.num, UpperHalfPlane.denom]
  have hF_deriv : HasDerivAt F w1 t := by
    have hnum : HasDerivAt (fun s : ℝ ↦ (M 0 0 : ℂ) * ((τ₀ : ℂ) + ω * (s : ℂ)) + (M 0 1 : ℂ))
        ((M 0 0 : ℂ) * ω) t := (hz_deriv.const_mul _).add_const _
    have hden : HasDerivAt (fun s : ℝ ↦ (M 1 0 : ℂ) * ((τ₀ : ℂ) + ω * (s : ℂ)) + (M 1 1 : ℂ))
        ((M 1 0 : ℂ) * ω) t := (hz_deriv.const_mul _).add_const _
    refine (hnum.div hden hd_ne).congr_deriv ?_
    have hdetM : (M.val.det : ℂ) = (M 0 0 : ℂ) * (M 1 1 : ℂ) - (M 0 1 : ℂ) * (M 1 0 : ℂ) := by
      rw [Matrix.det_fin_two]; push_cast; rfl
    simp only [w1, d, z, hdetM]
    field_simp [hd_ne]; ring
  have hw1_deriv : HasDerivAt
      (fun s : ℝ ↦
        ω * (M.val.det : ℂ) / ((M 1 0 : ℂ) * ((τ₀ : ℂ) + ω * (s : ℂ)) + (M 1 1 : ℂ)) ^ 2)
      w2 t := by
    have hden : HasDerivAt (fun s : ℝ ↦ (M 1 0 : ℂ) * ((τ₀ : ℂ) + ω * (s : ℂ)) + (M 1 1 : ℂ))
        ((M 1 0 : ℂ) * ω) t := (hz_deriv.const_mul _).add_const _
    have hden2 : HasDerivAt
        (fun s : ℝ ↦ ((M 1 0 : ℂ) * ((τ₀ : ℂ) + ω * (s : ℂ)) + (M 1 1 : ℂ)) ^ 2)
        (2 * d * ((M 1 0 : ℂ) * ω)) t := by
      have hp := hden.pow 2
      refine hp.congr_deriv ?_
      simp only [d, z, Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]
    refine ((hasDerivAt_const t (ω * (M.val.det : ℂ))).div hden2
      (pow_ne_zero 2 hd_ne)).congr_deriv ?_
    simp only [w2, d, z]
    field_simp [hd_ne]; ring
  have hu_deriv : HasDerivAt (fun s : ℝ ↦ (F s).re) u1 t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hF_deriv
  have hv_deriv : HasDerivAt (fun s : ℝ ↦ (F s).im) v1 t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hF_deriv
  have hu1_deriv : HasDerivAt
      (fun s : ℝ ↦ (ω * (M.val.det : ℂ) /
        ((M 1 0 : ℂ) * ((τ₀ : ℂ) + ω * (s : ℂ)) + (M 1 1 : ℂ)) ^ 2).re) u2 t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hw1_deriv
  have hv1_deriv : HasDerivAt
      (fun s : ℝ ↦ (ω * (M.val.det : ℂ) /
        ((M 1 0 : ℂ) * ((τ₀ : ℂ) + ω * (s : ℂ)) + (M 1 1 : ℂ)) ^ 2).im) v2 t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hw1_deriv
  have hFw : F t = (w : ℂ) := (hFeq t ht).symm.trans (by
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hz])
  have hF_re : (F t).re = w.re := by rw [hFw]; rfl
  have hF_im : (F t).im = w.im := by rw [hFw]; rfl
  have h2piv_ne : 2 * Real.pi * w.im ≠ 0 := by positivity [Real.pi_pos, w.im_pos]
  have hphi_deriv : HasDerivAt (fun s : ℝ ↦ maassPhi (2 * Real.pi * (F s).im))
      (maassPhiDeriv (2 * Real.pi * w.im) * (2 * Real.pi * v1)) t := by
    have h1 := (hasDerivAt_maassPhi (u := 2 * Real.pi * (F t).im) (by rwa [hF_im])).comp t
      (hv_deriv.const_mul (2 * Real.pi))
    exact h1.congr_deriv (by rw [hF_im])
  have hphi1_deriv : HasDerivAt (fun s : ℝ ↦ maassPhiDeriv (2 * Real.pi * (F s).im))
      (((1 + 2 / (2 * Real.pi * w.im) ^ 2) * maassPhi (2 * Real.pi * w.im)) *
        (2 * Real.pi * v1)) t := by
    have h1 := (hasDerivAt_maassPhiDeriv (u := 2 * Real.pi * (F t).im) (by rwa [hF_im])).comp t
      (hv_deriv.const_mul (2 * Real.pi))
    exact h1.congr_deriv (by rw [hF_im])
  have hexp_deriv : HasDerivAt
      (fun s : ℝ ↦ Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((F s).re : ℂ)))
      ((-2 * (Real.pi : ℂ) * Complex.I * (u1 : ℂ)) * e) t := by
    have harg : HasDerivAt (fun s : ℝ ↦ -2 * (Real.pi : ℂ) * Complex.I * ((F s).re : ℂ))
        (-2 * (Real.pi : ℂ) * Complex.I * (u1 : ℂ)) t :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hu_deriv).const_mul _
    exact harg.cexp.congr_deriv (by simp only [e, hF_re]; ring)
  constructor
  · have hprod := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hphi_deriv).mul hexp_deriv
    refine (hprod.congr_of_eventuallyEq
      (Filter.eventually_of_mem hopen fun s hs ↦ ?_)).congr_deriv ?_
    · dsimp only [Pi.mul_apply, Function.comp_apply, Complex.ofRealCLM_apply]
      rw [poincareSeed_def,
        show (M • UpperHalfPlane.ofComplex ((τ₀ : ℂ) + ω * (s : ℂ))).re = (F s).re
          from congrArg Complex.re (hFeq s hs),
        show (M • UpperHalfPlane.ofComplex ((τ₀ : ℂ) + ω * (s : ℂ))).im = (F s).im
          from congrArg Complex.im (hFeq s hs)]
    · simp only [H1, e, hF_re, hF_im, u1, v1, Function.comp_apply, Complex.ofRealCLM_apply]
      push_cast; ring
  · have hA_deriv : HasDerivAt
        (fun s : ℝ ↦ 2 * Real.pi * maassPhiDeriv (2 * Real.pi * (F s).im) *
          (ω * (M.val.det : ℂ) /
            ((M 1 0 : ℂ) * ((τ₀ : ℂ) + ω * (s : ℂ)) + (M 1 1 : ℂ)) ^ 2).im)
        (2 * Real.pi * (((1 + 2 / (2 * Real.pi * w.im) ^ 2) * maassPhi (2 * Real.pi * w.im)) *
          (2 * Real.pi * v1)) * v1 +
          2 * Real.pi * maassPhiDeriv (2 * Real.pi * w.im) * v2) t := by
      have h1 := (hphi1_deriv.const_mul (2 * Real.pi)).mul hv1_deriv
      exact h1.congr_deriv (by simp only [hF_im, v1, w1, d, z])
    have hB_deriv : HasDerivAt
        (fun s : ℝ ↦ maassPhi (2 * Real.pi * (F s).im) *
          (ω * (M.val.det : ℂ) /
            ((M 1 0 : ℂ) * ((τ₀ : ℂ) + ω * (s : ℂ)) + (M 1 1 : ℂ)) ^ 2).re)
        ((maassPhiDeriv (2 * Real.pi * w.im) * (2 * Real.pi * v1)) * u1 +
          maassPhi (2 * Real.pi * w.im) * u2) t := by
      have h1 := hphi_deriv.mul hu1_deriv
      exact h1.congr_deriv (by simp only [hF_im, u1, w1, d, z])
    have hcoeff_deriv : HasDerivAt
        (fun s : ℝ ↦
          ((2 * Real.pi * maassPhiDeriv (2 * Real.pi * (F s).im) *
            (ω * (M.val.det : ℂ) /
              ((M 1 0 : ℂ) * ((τ₀ : ℂ) + ω * (s : ℂ)) + (M 1 1 : ℂ)) ^ 2).im : ℝ) : ℂ) -
          2 * (Real.pi : ℂ) * Complex.I *
            ((maassPhi (2 * Real.pi * (F s).im) *
              (ω * (M.val.det : ℂ) /
                ((M 1 0 : ℂ) * ((τ₀ : ℂ) + ω * (s : ℂ)) + (M 1 1 : ℂ)) ^ 2).re : ℝ) : ℂ))
        (((2 * Real.pi * (((1 + 2 / (2 * Real.pi * w.im) ^ 2) * maassPhi (2 * Real.pi * w.im)) *
            (2 * Real.pi * v1)) * v1 +
            2 * Real.pi * maassPhiDeriv (2 * Real.pi * w.im) * v2 : ℝ) : ℂ) -
          2 * (Real.pi : ℂ) * Complex.I *
            (((maassPhiDeriv (2 * Real.pi * w.im) * (2 * Real.pi * v1)) * u1 +
              maassPhi (2 * Real.pi * w.im) * u2 : ℝ) : ℂ)) t :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hA_deriv).sub
        ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hB_deriv).const_mul _)
    have hprod := hcoeff_deriv.mul hexp_deriv
    refine (hprod.congr_of_eventuallyEq
      (Filter.eventually_of_mem hopen fun s hs ↦ ?_)).congr_deriv ?_
    · dsimp only [Pi.mul_apply, Pi.sub_apply, Function.comp_apply, Complex.ofRealCLM_apply]
      have hre_s : (M • UpperHalfPlane.ofComplex ((τ₀ : ℂ) + ω * (s : ℂ))).re = (F s).re :=
        congrArg Complex.re (hFeq s hs)
      have him_s : (M • UpperHalfPlane.ofComplex ((τ₀ : ℂ) + ω * (s : ℂ))).im = (F s).im :=
        congrArg Complex.im (hFeq s hs)
      simp only [hre_s, him_s, Complex.ofReal_mul]
      ring
    · simp only [H2, e, hF_re, hF_im, u1, v1, u2, v2, w1, w2, d, z]
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring

/-- Pointwise hyperbolic Laplacian identity for the second slice derivatives of
$\tau \mapsto \psi(M \cdot \tau)$ for any $M \in \mathrm{GL}_2^+(\mathbb{R})$. -/
public theorem mobius_slice_pde_sum (M : GL (Fin 2) ℝ) (hM : 0 < M.val.det) (τ₀ : ℍ) :
    let w : ℍ := M • τ₀
    let d : ℂ := (M 1 0 : ℂ) * (τ₀ : ℂ) + (M 1 1 : ℂ)
    let w1x : ℂ := (1 : ℂ) * (M.val.det : ℂ) / d ^ 2
    let w2x : ℂ := -2 * (1 : ℂ) ^ 2 * (M 1 0 : ℂ) * (M.val.det : ℂ) / d ^ 3
    let w1y : ℂ := Complex.I * (M.val.det : ℂ) / d ^ 2
    let w2y : ℂ := -2 * Complex.I ^ 2 * (M 1 0 : ℂ) * (M.val.det : ℂ) / d ^ 3
    let e : ℂ := Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (w.re : ℂ))
    let H2x : ℂ :=
      (((2 * Real.pi) ^ 2 *
          ((1 + 2 / (2 * Real.pi * w.im) ^ 2) * maassPhi (2 * Real.pi * w.im)) * w1x.im ^ 2 +
          2 * Real.pi * maassPhiDeriv (2 * Real.pi * w.im) * w2x.im -
          (2 * Real.pi) ^ 2 * maassPhi (2 * Real.pi * w.im) * w1x.re ^ 2 : ℝ) -
        Complex.I * ((2 * (2 * Real.pi) ^ 2 * maassPhiDeriv (2 * Real.pi * w.im) *
          w1x.re * w1x.im + 2 * Real.pi * maassPhi (2 * Real.pi * w.im) * w2x.re : ℝ))) * e
    let H2y : ℂ :=
      (((2 * Real.pi) ^ 2 *
          ((1 + 2 / (2 * Real.pi * w.im) ^ 2) * maassPhi (2 * Real.pi * w.im)) * w1y.im ^ 2 +
          2 * Real.pi * maassPhiDeriv (2 * Real.pi * w.im) * w2y.im -
          (2 * Real.pi) ^ 2 * maassPhi (2 * Real.pi * w.im) * w1y.re ^ 2 : ℝ) -
        Complex.I * ((2 * (2 * Real.pi) ^ 2 * maassPhiDeriv (2 * Real.pi * w.im) *
          w1y.re * w1y.im + 2 * Real.pi * maassPhi (2 * Real.pi * w.im) * w2y.re : ℝ))) * e
    H2x + H2y = (2 / ((τ₀.im : ℂ) ^ 2)) * poincareSeed w := by
  intro w d w1x w2x w1y w2y e H2x H2y
  have hw1y : w1y = Complex.I * w1x := by simp [w1x, w1y]; ring
  have hw2y : w2y = -w2x := by simp only [w2x, w2y, Complex.I_sq]; ring
  have hre1 : w1y.re = -w1x.im := by rw [hw1y, Complex.I_mul_re]
  have him1 : w1y.im = w1x.re := by rw [hw1y, Complex.I_mul_im]
  have hre2 : w2y.re = -w2x.re := by rw [hw2y, Complex.neg_re]
  have him2 : w2y.im = -w2x.im := by rw [hw2y, Complex.neg_im]
  have hnorm_w1x : w1x.re ^ 2 + w1x.im ^ 2 = (w.im / τ₀.im) ^ 2 := by
    have hns : Complex.normSq w1x = w1x.re ^ 2 + w1x.im ^ 2 := by
      simp [Complex.normSq_apply, sq]
    rw [← hns]
    have him_w : w.im = M.val.det * τ₀.im / Complex.normSq d := by
      have h := UpperHalfPlane.im_smul_eq_div_normSq M τ₀
      rw [Matrix.GeneralLinearGroup.val_det_apply, abs_of_pos hM] at h
      simpa [w, d, UpperHalfPlane.denom] using h
    rw [him_w]
    have hd_ne : Complex.normSq d ≠ 0 := (Complex.normSq_pos.mpr (by
      simpa [d, UpperHalfPlane.denom] using UpperHalfPlane.denom_ne_zero M τ₀)).ne'
    have hns1 : Complex.normSq w1x = M.val.det ^ 2 / Complex.normSq d ^ 2 := by
      simp [w1x, map_div₀, Complex.normSq_ofReal, sq]
    rw [hns1]
    field_simp [τ₀.im_pos.ne', hd_ne]
  have hsum : H2x + H2y =
      ((2 / (w.im ^ 2)) * (w1x.re ^ 2 + w1x.im ^ 2) * maassPhi (2 * Real.pi * w.im) : ℝ) * e := by
    have h2piw : (2 * Real.pi * w.im : ℝ) ≠ 0 := by positivity [Real.pi_pos, w.im_pos]
    simp only [H2x, H2y, hre1, him1, hre2, him2]
    rw [← add_mul]
    congr 1
    push_cast
    have hreal :
        (2 * Real.pi) ^ 2 * ((1 + 2 / (2 * Real.pi * w.im) ^ 2) * maassPhi (2 * Real.pi * w.im)) *
          (w1x.im ^ 2 + w1x.re ^ 2) -
        (2 * Real.pi) ^ 2 * maassPhi (2 * Real.pi * w.im) * (w1x.re ^ 2 + w1x.im ^ 2) =
        (2 / w.im ^ 2) * (w1x.re ^ 2 + w1x.im ^ 2) * maassPhi (2 * Real.pi * w.im) := by
      field_simp [h2piw, w.im_pos.ne', Real.pi_ne_zero]
      ring
    have hrealC : ((2 * (Real.pi : ℂ)) ^ 2 *
        ((1 + 2 / (2 * (Real.pi : ℂ) * (w.im : ℂ)) ^ 2) * (maassPhi (2 * Real.pi * w.im) : ℂ)) *
        ((w1x.im : ℂ) ^ 2 + (w1x.re : ℂ) ^ 2) -
        (2 * (Real.pi : ℂ)) ^ 2 * (maassPhi (2 * Real.pi * w.im) : ℂ) *
        ((w1x.re : ℂ) ^ 2 + (w1x.im : ℂ) ^ 2)) =
        ((2 / (w.im : ℂ) ^ 2) * ((w1x.re : ℂ) ^ 2 + (w1x.im : ℂ) ^ 2) *
          (maassPhi (2 * Real.pi * w.im) : ℂ)) := by exact_mod_cast hreal
    linear_combination hrealC
  rw [hsum, hnorm_w1x, poincareSeed_def]
  have hcancel : (2 / w.im ^ 2) * (w.im / τ₀.im) ^ 2 = 2 / τ₀.im ^ 2 := by
    field_simp [w.im_pos.ne', τ₀.im_pos.ne']
  rw [hcancel]
  push_cast; ring

/-- Every Möbius translate $\tau \mapsto \psi(M \cdot \tau)$ ($M \in \mathrm{GL}_2^+(\mathbb{R})$)
satisfies `SatisfiesSlicePDE` at every $\tau_0 \in \mathbb{H}$. -/
public theorem poincareSeed_smul_satisfiesSlicePDE (M : GL (Fin 2) ℝ) (hM : 0 < M.val.det)
    (τ₀ : ℍ) :
    SatisfiesSlicePDE (fun τ ↦ poincareSeed (M • τ)) τ₀ := by
  let dx : ℝ → ℂ := fun s ↦
    let zs : ℂ := (τ₀ : ℂ) + (1 : ℂ) * (s : ℂ)
    let ws : ℍ := M • UpperHalfPlane.ofComplex zs
    let ds : ℂ := (M 1 0 : ℂ) * zs + (M 1 1 : ℂ)
    let w1s : ℂ := (1 : ℂ) * (M.val.det : ℂ) / ds ^ 2
    ((2 * Real.pi * maassPhiDeriv (2 * Real.pi * ws.im) * w1s.im : ℝ) -
      2 * (Real.pi : ℂ) * Complex.I * (maassPhi (2 * Real.pi * ws.im) : ℂ) * (w1s.re : ℂ)) *
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (ws.re : ℂ))
  let dy : ℝ → ℂ := fun s ↦
    let zs : ℂ := (τ₀ : ℂ) + Complex.I * (s : ℂ)
    let ws : ℍ := M • UpperHalfPlane.ofComplex zs
    let ds : ℂ := (M 1 0 : ℂ) * zs + (M 1 1 : ℂ)
    let w1s : ℂ := Complex.I * (M.val.det : ℂ) / ds ^ 2
    ((2 * Real.pi * maassPhiDeriv (2 * Real.pi * ws.im) * w1s.im : ℝ) -
      2 * (Real.pi : ℂ) * Complex.I * (maassPhi (2 * Real.pi * ws.im) : ℂ) * (w1s.re : ℂ)) *
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (ws.re : ℂ))
  have h0mem : (0 : ℝ) ∈ Ioo (-τ₀.im / 2) (τ₀.im / 2) :=
    ⟨by linarith [τ₀.im_pos], by linarith [τ₀.im_pos]⟩
  have hdx0 := (mobius_slice_derivs M hM τ₀ (Or.inl rfl) h0mem).2
  have hdy0 := (mobius_slice_derivs M hM τ₀ (Or.inr rfl) h0mem).2
  refine ⟨dx, dy, _, _, fun t ht ↦ ?_, hdx0, fun t ht ↦ ?_, hdy0, ?_⟩
  · have h1 := (mobius_slice_derivs M hM τ₀ (Or.inl rfl) ht).1
    have h2 : (fun s : ℝ ↦ poincareSeed (M • UpperHalfPlane.ofComplex ((τ₀ : ℂ) + (s : ℂ)))) =
        fun s : ℝ ↦ poincareSeed (M • UpperHalfPlane.ofComplex ((τ₀ : ℂ) + 1 * (s : ℂ))) :=
      funext fun s ↦ by rw [one_mul]
    rw [h2]
    exact h1.congr_deriv (by
      simp only [dx,
        UpperHalfPlane.ofComplex_apply_of_im_pos (im_add_dir_pos τ₀ (Or.inl rfl) ht)])
  · have h1 := (mobius_slice_derivs M hM τ₀ (Or.inr rfl) ht).1
    exact h1.congr_deriv (by
      simp only [dy,
        UpperHalfPlane.ofComplex_apply_of_im_pos (im_add_dir_pos τ₀ (Or.inr rfl) ht)])
  · have hp := mobius_slice_pde_sum M hM τ₀
    simpa only [Complex.ofReal_zero, mul_zero, add_zero, UpperHalfPlane.ofComplex_apply] using hp

/-- Continuity of the elementary $s = 2$ Maass–Poincaré seed `poincareSeed` on `ℍ`. -/
public theorem continuous_poincareSeed : Continuous poincareSeed := by
  rw [continuous_iff_continuousAt]
  intro τ
  have heq : poincareSeed = fun z : ℍ ↦ (maassPhi (2 * Real.pi * z.im) : ℂ) *
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (z.re : ℂ)) := funext poincareSeed_def
  rw [heq]
  have hphi : ContinuousAt (fun z : ℍ ↦ maassPhi (2 * Real.pi * z.im)) τ :=
    (hasDerivAt_maassPhi (by positivity [Real.pi_pos, τ.im_pos])).continuousAt.comp
      ((continuous_const.mul UpperHalfPlane.continuous_im).continuousAt)
  exact (Complex.continuous_ofReal.continuousAt.comp hphi).mul
    ((Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp UpperHalfPlane.continuous_re))).continuousAt)

/-! ### 2. General Maass–Poincaré Series, Uniform Bounds, and Termwise Differentiation -/

/-- General twisted $s = 2$ Maass–Poincaré series
$\sum_{i \in \iota} \psi((M_i g) \cdot \tau)$ for $M : \iota \to \mathrm{SL}_2(\mathbb{R})$
and $g \in \mathrm{GL}_2^+(\mathbb{R})$. -/
@[expose] public noncomputable def maassPoincareSeries {ι : Type*} (M : ι → SL(2, ℝ))
    (g : GL (Fin 2) ℝ) (τ : ℍ) : ℂ :=
  ∑' i : ι, poincareSeed ((Matrix.SpecialLinearGroup.mapGL ℝ (M i) * g) • τ)

/-- Unfolding of `maassPoincareSeries`. -/
public theorem maassPoincareSeries_def {ι : Type*} (M : ι → SL(2, ℝ))
    (g : GL (Fin 2) ℝ) (τ : ℍ) :
    maassPoincareSeries M g τ =
      ∑' i : ι, poincareSeed ((Matrix.SpecialLinearGroup.mapGL ℝ (M i) * g) • τ) := rfl

/-- General twisted $s = 2$ Maass–Poincaré series over an integer matrix family
$\gamma : \iota \to \mathrm{SL}_2(\mathbb{Z})$. -/
@[expose] public noncomputable def maassPoincareSeriesInt {ι : Type*} (γ : ι → SL(2, ℤ))
    (g : GL (Fin 2) ℝ) (τ : ℍ) : ℂ :=
  ∑' i : ι, poincareSeed ((Matrix.SpecialLinearGroup.mapGL ℝ (γ i) * g) • τ)

/-- Unfolding of `maassPoincareSeriesInt`. -/
public theorem maassPoincareSeriesInt_def {ι : Type*} (γ : ι → SL(2, ℤ))
    (g : GL (Fin 2) ℝ) (τ : ℍ) :
    maassPoincareSeriesInt γ g τ =
      ∑' i : ι, poincareSeed ((Matrix.SpecialLinearGroup.mapGL ℝ (γ i) * g) • τ) := rfl

private lemma int_one_le_sq_of_ne_zero {a : ℤ} (ha : a ≠ 0) : (1 : ℤ) ≤ a ^ 2 := by
  rcases Int.lt_trichotomy a 0 with h | rfl | h
  · nlinarith
  · exact absurd rfl ha
  · nlinarith

/-- Every matrix $\gamma \in \mathrm{SL}_2(\mathbb{Z})$ has bottom-row Euclidean norm squared at
least $1$. -/
public theorem sl2_int_bot_row_normSq_ge_one (γ : SL(2, ℤ)) :
    (1 : ℝ) ≤ (γ 1 0 : ℝ) ^ 2 + (γ 1 1 : ℝ) ^ 2 := by
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have h := γ.prop
    rwa [Matrix.det_fin_two] at h
  have hne : γ 1 0 ≠ 0 ∨ γ 1 1 ≠ 0 := by
    by_contra h
    push Not at h
    rw [h.1, h.2] at hdet
    omega
  have hZ : (1 : ℤ) ≤ (γ 1 0) ^ 2 + (γ 1 1) ^ 2 := by
    rcases hne with h10 | h11
    · have := int_one_le_sq_of_ne_zero h10
      nlinarith [sq_nonneg (γ 1 1)]
    · have := int_one_le_sq_of_ne_zero h11
      nlinarith [sq_nonneg (γ 1 0)]
  exact_mod_cast hZ

/-- Any family $\gamma : \iota \to \mathrm{SL}_2(\mathbb{Z})$ with injective bottom row
$i \mapsto (\gamma_i(1,0), \gamma_i(1,1))$ satisfies $\sum_i (c_i^2 + d_i^2)^{-2} < \infty$. -/
public theorem summable_bot_row_inv_normSq_sq_of_inj {ι : Type*} (γ : ι → SL(2, ℤ))
    (hinj : Function.Injective fun i : ι ↦ (γ i 1 0, γ i 1 1)) :
    Summable fun i : ι ↦ (((γ i 1 0 : ℝ) ^ 2 + (γ i 1 1 : ℝ) ^ 2) ^ 2)⁻¹ := by
  have h2 : Summable fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹ :=
    Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)
  have hsum_nat_succ : Summable fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ 2 + 1)⁻¹ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      (h2.comp_injective Nat.succ_injective)
    exact inv_anti₀ (by positivity) (by linarith)
  have hsum_nat : Summable fun n : ℕ ↦ ((n : ℝ) ^ 2 + 1)⁻¹ :=
    (summable_nat_add_iff 1).mp (by simpa using hsum_nat_succ)
  have hsum_int : Summable fun c : ℤ ↦ ((c : ℝ) ^ 2 + 1)⁻¹ := by
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨hsum_nat, by simpa using hsum_nat⟩
  have hprod : Summable fun q : ℤ × ℤ ↦
      2 * (((q.1 : ℝ) ^ 2 + 1)⁻¹ * ((q.2 : ℝ) ^ 2 + 1)⁻¹) :=
    (hsum_int.mul_of_nonneg hsum_int (fun _ ↦ by positivity) (fun _ ↦ by positivity)).mul_left 2
  have hpair : Summable fun q : ℤ × ℤ ↦
      if q.1 = 0 ∧ q.2 = 0 then (0 : ℝ)
      else (((q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2) ^ 2)⁻¹ := by
    refine Summable.of_nonneg_of_le
      (fun q ↦ by split_ifs <;> positivity) (fun q ↦ ?_) hprod
    by_cases h0 : q.1 = 0 ∧ q.2 = 0
    · simp only [h0]; positivity
    · simp only [h0, ↓reduceIte]
      have hprod_le :
          ((q.1 : ℝ) ^ 2 + 1) * ((q.2 : ℝ) ^ 2 + 1) ≤
            2 * ((q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2) ^ 2 := by
        by_cases hc : q.1 = 0 <;> by_cases hd : q.2 = 0
        · exact absurd ⟨hc, hd⟩ h0
        · have hb : (1 : ℝ) ≤ (q.2 : ℝ) ^ 2 := by exact_mod_cast int_one_le_sq_of_ne_zero hd
          simp only [hc, Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
            zero_add, one_mul]
          nlinarith
        · have ha : (1 : ℝ) ≤ (q.1 : ℝ) ^ 2 := by exact_mod_cast int_one_le_sq_of_ne_zero hc
          simp only [hd, Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
            zero_add, mul_one, add_zero]
          nlinarith
        · have ha : (1 : ℝ) ≤ (q.1 : ℝ) ^ 2 := by exact_mod_cast int_one_le_sq_of_ne_zero hc
          have hb : (1 : ℝ) ≤ (q.2 : ℝ) ^ 2 := by exact_mod_cast int_one_le_sq_of_ne_zero hd
          nlinarith [sq_nonneg ((q.1 : ℝ) ^ 2 - (q.2 : ℝ) ^ 2)]
      have hpos_lhs : 0 < ((q.1 : ℝ) ^ 2 + 1) * ((q.2 : ℝ) ^ 2 + 1) := by positivity
      calc (((q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2) ^ 2)⁻¹
          ≤ ((((q.1 : ℝ) ^ 2 + 1) * ((q.2 : ℝ) ^ 2 + 1)) / 2)⁻¹ :=
            inv_anti₀ (by positivity) (by linarith)
        _ = 2 * (((q.1 : ℝ) ^ 2 + 1)⁻¹ * ((q.2 : ℝ) ^ 2 + 1)⁻¹) := by field_simp
  refine (hpair.comp_injective hinj).congr fun i ↦ ?_
  have hne : ¬(γ i 1 0 = 0 ∧ γ i 1 1 = 0) := by
    intro ⟨h10, h11⟩
    have hdet : (γ i).val 0 0 * (γ i).val 1 1 - (γ i).val 0 1 * (γ i).val 1 0 = 1 := by
      have h := (γ i).property
      rwa [Matrix.det_fin_two] at h
    have h10' : (γ i).val 1 0 = 0 := h10
    have h11' : (γ i).val 1 1 = 0 := h11
    rw [h10', h11'] at hdet
    omega
  simp only [Function.comp_apply, hne, ↓reduceIte]

/-- Any $g \in \mathrm{GL}_2(\mathbb{R})$ satisfies a uniform positive lower bound on the norm
squared of linear combinations $(c, d) g$. -/
private lemma row_normSq_ge_of_GL2 (g : GL (Fin 2) ℝ) :
    ∃ β : ℝ, 0 < β ∧ ∀ c d : ℝ,
      β * (c ^ 2 + d ^ 2) ≤ (c * g 0 0 + d * g 1 0) ^ 2 + (c * g 0 1 + d * g 1 1) ^ 2 := by
  let F : ℝ := g⁻¹ 0 0 ^ 2 + g⁻¹ 0 1 ^ 2 + g⁻¹ 1 0 ^ 2 + g⁻¹ 1 1 ^ 2
  have hF_pos : 0 < F := by
    have hdet : g⁻¹ 0 0 * g⁻¹ 1 1 - g⁻¹ 0 1 * g⁻¹ 1 0 ≠ 0 := by
      have := (Matrix.GeneralLinearGroup.det g⁻¹).ne_zero
      rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two] at this
      exact this
    by_contra hle
    push Not at hle
    have h00 : g⁻¹ 0 0 = 0 := by
      have hsq : g⁻¹ 0 0 ^ 2 ≤ 0 := by
        nlinarith [sq_nonneg (g⁻¹ 0 1), sq_nonneg (g⁻¹ 1 0), sq_nonneg (g⁻¹ 1 1)]
      exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
    have h01 : g⁻¹ 0 1 = 0 := by
      have hsq : g⁻¹ 0 1 ^ 2 ≤ 0 := by
        nlinarith [sq_nonneg (g⁻¹ 0 0), sq_nonneg (g⁻¹ 1 0), sq_nonneg (g⁻¹ 1 1)]
      exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
    simp [h00, h01] at hdet
  refine ⟨1 / F, by positivity, fun c d ↦ ?_⟩
  set C := c * g 0 0 + d * g 1 0
  set D := c * g 0 1 + d * g 1 1
  have hmul : (g : Matrix (Fin 2) (Fin 2) ℝ) * (g⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
    simp
  have hc_eq : c = C * g⁻¹ 0 0 + D * g⁻¹ 1 0 := by
    have h00 : g 0 0 * g⁻¹ 0 0 + g 0 1 * g⁻¹ 1 0 = 1 := by
      have := congrFun (congrFun hmul 0) 0
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
    have h10 : g 1 0 * g⁻¹ 0 0 + g 1 1 * g⁻¹ 1 0 = 0 := by
      have := congrFun (congrFun hmul 1) 0
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
    simp only [C, D]; linear_combination -c * h00 - d * h10
  have hd_eq : d = C * g⁻¹ 0 1 + D * g⁻¹ 1 1 := by
    have h01 : g 0 0 * g⁻¹ 0 1 + g 0 1 * g⁻¹ 1 1 = 0 := by
      have := congrFun (congrFun hmul 0) 1
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
    have h11 : g 1 0 * g⁻¹ 0 1 + g 1 1 * g⁻¹ 1 1 = 1 := by
      have := congrFun (congrFun hmul 1) 1
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
    simp only [C, D]; linear_combination -c * h01 - d * h11
  have hcs1 : c ^ 2 ≤ (C ^ 2 + D ^ 2) * (g⁻¹ 0 0 ^ 2 + g⁻¹ 1 0 ^ 2) := by
    rw [hc_eq]; nlinarith [sq_nonneg (C * g⁻¹ 1 0 - D * g⁻¹ 0 0)]
  have hcs2 : d ^ 2 ≤ (C ^ 2 + D ^ 2) * (g⁻¹ 0 1 ^ 2 + g⁻¹ 1 1 ^ 2) := by
    rw [hd_eq]; nlinarith [sq_nonneg (C * g⁻¹ 1 1 - D * g⁻¹ 0 1)]
  rw [one_div, inv_mul_le_iff₀ hF_pos]
  nlinarith [sq_nonneg C, sq_nonneg D]

private lemma norm_second_deriv_combo_le {a1 a2 a3 a4 a5 B1 B2 B3 B4 B5 : ℝ} {e : ℂ}
    (he : ‖e‖ = 1) (h1 : |a1| ≤ B1) (h2 : |a2| ≤ B2) (h3 : |a3| ≤ B3)
    (h4 : |a4| ≤ B4) (h5 : |a5| ≤ B5) :
    ‖(((a1 + a2 - a3 : ℝ) : ℂ) - Complex.I * ((a4 + a5 : ℝ) : ℂ)) * e‖ ≤
      B1 + B2 + B3 + B4 + B5 := by
  rw [norm_mul, he, mul_one]
  have hre : ‖((a1 + a2 - a3 : ℝ) : ℂ)‖ ≤ B1 + B2 + B3 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    linarith [abs_sub (a1 + a2) a3, abs_add_le a1 a2]
  have him : ‖Complex.I * ((a4 + a5 : ℝ) : ℂ)‖ ≤ B4 + B5 := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    linarith [abs_add_le a4 a5]
  linarith [norm_sub_le ((a1 + a2 - a3 : ℝ) : ℂ) (Complex.I * ((a4 + a5 : ℝ) : ℂ))]

private lemma poincareSeries_second_deriv_bound
    {V ch R1 R2 c₀ Q Φ Φ1 Φ2 w1re w1im w2re w2im : ℝ} {e : ℂ}
    (hV : 0 < V) (hch : 0 < ch) (hR1 : 0 < R1) (hR2 : 0 < R2) (hc₀ : 0 < c₀) (hc₀Q : c₀ ≤ Q)
    (he : ‖e‖ = 1)
    (hΦ : |Φ| ≤ (2 / 3) * (2 * Real.pi * V) ^ 2 * ch / Q ^ 2)
    (hΦ1 : |Φ1| ≤ (8 / 3) * (2 * Real.pi * V) * ch / Q)
    (hΦ2 : |Φ2| ≤ (2 / 3) * ((2 * Real.pi * (V / c₀)) ^ 2 + 2) * ch)
    (hw1r : |w1re| ≤ R1 / Q) (hw1i : |w1im| ≤ R1 / Q)
    (hw2r : |w2re| ≤ R2 / Q) (hw2i : |w2im| ≤ R2 / Q) :
    ‖((((2 * Real.pi) ^ 2 * Φ2 * w1im ^ 2 + 2 * Real.pi * Φ1 * w2im -
        (2 * Real.pi) ^ 2 * Φ * w1re ^ 2 : ℝ) : ℂ) -
      Complex.I * ((2 * (2 * Real.pi) ^ 2 * Φ1 * w1re * w1im +
        2 * Real.pi * Φ * w2re : ℝ) : ℂ)) * e‖ ≤
      ((2 * Real.pi) ^ 2 * ((2 / 3) * ((2 * Real.pi * (V / c₀)) ^ 2 + 2) * ch) * R1 ^ 2 +
        2 * Real.pi * ((8 / 3) * (2 * Real.pi * V) * ch) * R2 +
        (2 * Real.pi) ^ 2 * ((2 / 3) * (2 * Real.pi * V) ^ 2 * ch) * R1 ^ 2 / c₀ ^ 2 +
        2 * (2 * Real.pi) ^ 2 * ((8 / 3) * (2 * Real.pi * V) * ch) * R1 ^ 2 / c₀ +
        2 * Real.pi * ((2 / 3) * (2 * Real.pi * V) ^ 2 * ch) * R2 / c₀) * (Q ^ 2)⁻¹ := by
  have hQpos : 0 < Q := lt_of_lt_of_le hc₀ hc₀Q
  have hsq_re : w1re ^ 2 ≤ R1 ^ 2 / Q ^ 2 := by
    rw [← sq_abs w1re]; calc |w1re| ^ 2 ≤ (R1 / Q) ^ 2 := by gcongr
      _ = R1 ^ 2 / Q ^ 2 := div_pow R1 Q 2
  have hsq_im : w1im ^ 2 ≤ R1 ^ 2 / Q ^ 2 := by
    rw [← sq_abs w1im]; calc |w1im| ^ 2 ≤ (R1 / Q) ^ 2 := by gcongr
      _ = R1 ^ 2 / Q ^ 2 := div_pow R1 Q 2
  set A1 : ℝ := (2 * Real.pi) ^ 2 * ((2 / 3) * ((2 * Real.pi * (V / c₀)) ^ 2 + 2) * ch) * R1 ^ 2
  set A2 : ℝ := 2 * Real.pi * ((8 / 3) * (2 * Real.pi * V) * ch) * R2
  set A3 : ℝ := (2 * Real.pi) ^ 2 * ((2 / 3) * (2 * Real.pi * V) ^ 2 * ch) * R1 ^ 2
  set A4 : ℝ := 2 * (2 * Real.pi) ^ 2 * ((8 / 3) * (2 * Real.pi * V) * ch) * R1 ^ 2
  set A5 : ℝ := 2 * Real.pi * ((2 / 3) * (2 * Real.pi * V) ^ 2 * ch) * R2
  have h1 : |(2 * Real.pi) ^ 2 * Φ2 * w1im ^ 2| ≤ A1 / Q ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < (2 * Real.pi) ^ 2),
      abs_of_nonneg (sq_nonneg w1im)]
    calc (2 * Real.pi) ^ 2 * |Φ2| * w1im ^ 2
        ≤ (2 * Real.pi) ^ 2 * ((2 / 3) * ((2 * Real.pi * (V / c₀)) ^ 2 + 2) * ch) *
            (R1 ^ 2 / Q ^ 2) := by gcongr
      _ = A1 / Q ^ 2 := by simp only [A1]; ring
  have h2 : |2 * Real.pi * Φ1 * w2im| ≤ A2 / Q ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    calc 2 * Real.pi * |Φ1| * |w2im|
        ≤ 2 * Real.pi * ((8 / 3) * (2 * Real.pi * V) * ch / Q) * (R2 / Q) := by gcongr
      _ = A2 / Q ^ 2 := by simp only [A2]; ring
  have h3 : |(2 * Real.pi) ^ 2 * Φ * w1re ^ 2| ≤ (A3 / c₀ ^ 2) / Q ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < (2 * Real.pi) ^ 2),
      abs_of_nonneg (sq_nonneg w1re)]
    calc (2 * Real.pi) ^ 2 * |Φ| * w1re ^ 2
        ≤ (2 * Real.pi) ^ 2 * ((2 / 3) * (2 * Real.pi * V) ^ 2 * ch / Q ^ 2) *
            (R1 ^ 2 / Q ^ 2) := by gcongr
      _ = (A3 / Q ^ 2) / Q ^ 2 := by simp only [A3]; ring
      _ ≤ (A3 / c₀ ^ 2) / Q ^ 2 := by gcongr
  have h4 : |2 * (2 * Real.pi) ^ 2 * Φ1 * w1re * w1im| ≤ (A4 / c₀) / Q ^ 2 := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * (2 * Real.pi) ^ 2)]
    calc 2 * (2 * Real.pi) ^ 2 * |Φ1| * |w1re| * |w1im|
        ≤ 2 * (2 * Real.pi) ^ 2 * ((8 / 3) * (2 * Real.pi * V) * ch / Q) *
            (R1 / Q) * (R1 / Q) := by gcongr
      _ = (A4 / Q) / Q ^ 2 := by simp only [A4]; ring
      _ ≤ (A4 / c₀) / Q ^ 2 := by gcongr
  have h5 : |2 * Real.pi * Φ * w2re| ≤ (A5 / c₀) / Q ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    calc 2 * Real.pi * |Φ| * |w2re|
        ≤ 2 * Real.pi * ((2 / 3) * (2 * Real.pi * V) ^ 2 * ch / Q ^ 2) * (R2 / Q) := by gcongr
      _ = (A5 / Q) / Q ^ 2 := by simp only [A5]; ring
      _ ≤ (A5 / c₀) / Q ^ 2 := by gcongr
  refine (norm_second_deriv_combo_le he h1 h2 h3 h4 h5).trans_eq ?_
  simp only [A1, A2, A3, A4, A5]; ring

private lemma poincareSeries_first_deriv_bound
    {V ch R1 c₀ Q Φ Φ1 w1re w1im : ℝ} {e : ℂ}
    (hV : 0 < V) (hch : 0 < ch) (hR1 : 0 < R1) (hc₀ : 0 < c₀) (hc₀Q : c₀ ≤ Q) (he : ‖e‖ = 1)
    (hΦ : |Φ| ≤ (2 / 3) * (2 * Real.pi * V) ^ 2 * ch / Q ^ 2)
    (hΦ1 : |Φ1| ≤ (8 / 3) * (2 * Real.pi * V) * ch / Q)
    (hw1r : |w1re| ≤ R1 / Q) (hw1i : |w1im| ≤ R1 / Q) :
    ‖((2 * Real.pi * Φ1 * w1im : ℝ) -
        2 * (Real.pi : ℂ) * Complex.I * (Φ : ℂ) * (w1re : ℂ)) * e‖ ≤
      ((8 / 3) * (2 * Real.pi) ^ 2 * ch * V +
        (2 / 3) * (2 * Real.pi) ^ 3 * ch * V ^ 2 / c₀) * R1 * (Q ^ 2)⁻¹ := by
  have hQpos : 0 < Q := lt_of_lt_of_le hc₀ hc₀Q
  rw [norm_mul, he, mul_one]
  have ht1 : ‖((2 * Real.pi * Φ1 * w1im : ℝ) : ℂ)‖ ≤
      (8 / 3) * (2 * Real.pi) ^ 2 * ch * V * R1 / Q ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    calc 2 * Real.pi * |Φ1| * |w1im|
        ≤ 2 * Real.pi * ((8 / 3) * (2 * Real.pi * V) * ch / Q) * (R1 / Q) := by gcongr
      _ = (8 / 3) * (2 * Real.pi) ^ 2 * ch * V * R1 / Q ^ 2 := by ring
  have ht2 : ‖2 * (Real.pi : ℂ) * Complex.I * (Φ : ℂ) * (w1re : ℂ)‖ ≤
      (2 / 3) * (2 * Real.pi) ^ 3 * ch * V ^ 2 * R1 / c₀ / Q ^ 2 := by
    simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
    calc 2 * Real.pi * |Φ| * |w1re|
        ≤ 2 * Real.pi * ((2 / 3) * (2 * Real.pi * V) ^ 2 * ch / Q ^ 2) * (R1 / Q) := by gcongr
      _ = ((2 / 3) * (2 * Real.pi) ^ 3 * ch * V ^ 2 * R1 / Q) / Q ^ 2 := by ring
      _ ≤ ((2 / 3) * (2 * Real.pi) ^ 3 * ch * V ^ 2 * R1 / c₀) / Q ^ 2 :=
          div_le_div_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) hc₀ hc₀Q)
            (by positivity)
  calc ‖((2 * Real.pi * Φ1 * w1im : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (Φ : ℂ) *
          (w1re : ℂ)‖
      ≤ _ := norm_sub_le _ _
    _ ≤ _ := add_le_add ht1 ht2
    _ = ((8 / 3) * (2 * Real.pi) ^ 2 * ch * V +
          (2 / 3) * (2 * Real.pi) ^ 3 * ch * V ^ 2 / c₀) * R1 * (Q ^ 2)⁻¹ := by ring

/-- Uniform box bounds on the Maass–Poincaré summands and their first and second 1D slice
derivatives for any family $M : \iota \to \mathrm{SL}_2(\mathbb{R})$ with a uniform positive
lower bound $c_0 \le M_i(1, 0)^2 + M_i(1, 1)^2$ and any $g \in \mathrm{GL}_2^+(\mathbb{R})$. -/
public theorem maassPoincareSeries_uniform_bounds {ι : Type*} (M : ι → SL(2, ℝ))
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hbot : ∀ i : ι, c₀ ≤ (M i 1 0) ^ 2 + (M i 1 1) ^ 2)
    (g : GL (Fin 2) ℝ) (hg : 0 < g.val.det)
    {B y₀ y₁ : ℝ} (hy₀ : 0 < y₀) (hy₀₁ : y₀ ≤ y₁) :
    ∃ (K₀ K₁ K₂ : ℝ), 0 ≤ K₀ ∧ 0 ≤ K₁ ∧ 0 ≤ K₂ ∧
      ∀ (i : ι) (z : ℍ),
        |z.re| ≤ B → y₀ ≤ z.im → z.im ≤ y₁ →
        let Mg := Matrix.SpecialLinearGroup.mapGL ℝ (M i) * g
        let d : ℂ := (Mg 1 0 : ℂ) * (z : ℂ) + (Mg 1 1 : ℂ)
        let w : ℍ := Mg • z
        let invQ : ℝ := (((M i 1 0) ^ 2 + (M i 1 1) ^ 2) ^ 2)⁻¹
        ‖poincareSeed w‖ ≤ K₀ * invQ ∧
        ∀ (ω : ℂ), (ω = 1 ∨ ω = Complex.I) →
          let w1 : ℂ := ω * (Mg.val.det : ℂ) / d ^ 2
          let w2 : ℂ := -2 * ω ^ 2 * (Mg 1 0 : ℂ) * (Mg.val.det : ℂ) / d ^ 3
          let e : ℂ := Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (w.re : ℂ))
          ‖((2 * Real.pi * maassPhiDeriv (2 * Real.pi * w.im) * w1.im : ℝ) -
            2 * (Real.pi : ℂ) * Complex.I * (maassPhi (2 * Real.pi * w.im) : ℂ) *
              (w1.re : ℂ)) * e‖ ≤ K₁ * invQ ∧
          ‖(((2 * Real.pi) ^ 2 *
              ((1 + 2 / (2 * Real.pi * w.im) ^ 2) * maassPhi (2 * Real.pi * w.im)) *
              w1.im ^ 2 + 2 * Real.pi * maassPhiDeriv (2 * Real.pi * w.im) * w2.im -
              (2 * Real.pi) ^ 2 * maassPhi (2 * Real.pi * w.im) * w1.re ^ 2 : ℝ) -
            Complex.I * ((2 * (2 * Real.pi) ^ 2 * maassPhiDeriv (2 * Real.pi * w.im) *
              w1.re * w1.im +
              2 * Real.pi * maassPhi (2 * Real.pi * w.im) * w2.re : ℝ))) * e‖ ≤ K₂ * invQ := by
  obtain ⟨β, hβ, hrow⟩ := row_normSq_ge_of_GL2 g
  set α : ℝ := y₀ ^ 2 / (2 * (y₀ ^ 2 + 2 * B ^ 2 + 2))
  have hα : 0 < α := by positivity
  set D : ℝ := g.val.det
  have hD : 0 < D := hg
  have hy₁ : 0 < y₁ := lt_of_lt_of_le hy₀ hy₀₁
  set V : ℝ := D * y₁ / (α * β)
  have hV : 0 < V := by positivity
  set ch : ℝ := Real.cosh (2 * Real.pi * (V / c₀))
  have hch : 0 < ch := Real.cosh_pos _
  set R1 : ℝ := D / (α * β)
  set R2 : ℝ := 2 * D / (Real.sqrt α * α * β)
  have hR1 : 0 < R1 := by positivity
  have hR2 : 0 < R2 := by positivity
  set c_bound0 : ℝ := (2 / 3) * (2 * Real.pi) ^ 2 * ch * V ^ 2
  set c_bound1 : ℝ := ((8 / 3) * (2 * Real.pi) ^ 2 * ch * V +
      (2 / 3) * (2 * Real.pi) ^ 3 * ch * V ^ 2 / c₀) * R1
  set c_bound2 : ℝ := (2 * Real.pi) ^ 2 * ((2 / 3) * ((2 * Real.pi * (V / c₀)) ^ 2 + 2) * ch) *
        R1 ^ 2 +
      2 * Real.pi * ((8 / 3) * (2 * Real.pi * V) * ch) * R2 +
      (2 * Real.pi) ^ 2 * ((2 / 3) * (2 * Real.pi * V) ^ 2 * ch) * R1 ^ 2 / c₀ ^ 2 +
      2 * (2 * Real.pi) ^ 2 * ((8 / 3) * (2 * Real.pi * V) * ch) * R1 ^ 2 / c₀ +
      2 * Real.pi * ((2 / 3) * (2 * Real.pi * V) ^ 2 * ch) * R2 / c₀
  refine ⟨c_bound0, c_bound1, c_bound2, by positivity, by positivity, by positivity, ?_⟩
  intro i z hx hy0 hy1 Mg d w invQ
  have hMi_det : ((Matrix.SpecialLinearGroup.mapGL ℝ (M i) : GL (Fin 2) ℝ).val).det = 1 :=
    (M i).prop
  have hMg_det : Mg.val.det = D := by
    rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.det_mul, hMi_det, one_mul]
  have hMg_bot0 : Mg 1 0 = M i 1 0 * g 0 0 + M i 1 1 * g 1 0 := by
    simp [Mg, Matrix.mul_apply, Fin.sum_univ_two]
  have hMg_bot1 : Mg 1 1 = M i 1 0 * g 0 1 + M i 1 1 * g 1 1 := by
    simp [Mg, Matrix.mul_apply, Fin.sum_univ_two]
  set Q : ℝ := (M i 1 0) ^ 2 + (M i 1 1) ^ 2
  have hc₀Q : c₀ ≤ Q := hbot i
  have hQpos : 0 < Q := lt_of_lt_of_le hc₀ hc₀Q
  have hd_ns : Complex.normSq d = (Mg 1 0 * z.re + Mg 1 1) ^ 2 + (Mg 1 0) ^ 2 * z.im ^ 2 := by
    have hd_re : d.re = Mg 1 0 * z.re + Mg 1 1 := by
      simp only [d, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]; rfl
    have hd_im : d.im = Mg 1 0 * z.im := by
      simp only [d, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero]; rfl
    rw [Complex.normSq_apply, hd_re, hd_im]; ring
  have hd_lb1 : α * (Mg 1 0 ^ 2 + Mg 1 1 ^ 2) ≤ Complex.normSq d := by
    rw [hd_ns]; exact normSq_linear_ge hx hy0 hy₀ (Mg 1 0) (Mg 1 1)
  have hd_lb2 : β * Q ≤ Mg 1 0 ^ 2 + Mg 1 1 ^ 2 := by
    rw [hMg_bot0, hMg_bot1]; exact hrow (M i 1 0) (M i 1 1)
  have hd_lb : α * β * Q ≤ Complex.normSq d := by
    have h1 := (mul_le_mul_of_nonneg_left hd_lb2 hα.le).trans hd_lb1
    rwa [← mul_assoc] at h1
  have hd_ns_pos : 0 < Complex.normSq d := lt_of_lt_of_le (by positivity) hd_lb
  have hw_im : w.im = D * z.im / Complex.normSq d := by
    have h := UpperHalfPlane.im_smul_eq_div_normSq Mg z
    rw [Matrix.GeneralLinearGroup.val_det_apply, hMg_det, abs_of_pos hD] at h
    simpa [w, d, UpperHalfPlane.denom] using h
  have hw_im_le : w.im ≤ V / Q := by
    rw [hw_im]
    calc D * z.im / Complex.normSq d
        ≤ D * y₁ / (α * β * Q) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hy1 hD.le) (by positivity) hd_lb
      _ = V / Q := by simp only [V]; rw [div_div]
  have hw_im_leVc : w.im ≤ V / c₀ := hw_im_le.trans (div_le_div_of_nonneg_left hV.le hc₀ hc₀Q)
  have hphi_pos : 0 < 2 * Real.pi * w.im := by positivity [Real.pi_pos, w.im_pos]
  have hcosh_le : Real.cosh (2 * Real.pi * w.im) ≤ ch := by
    rw [Real.cosh_le_cosh, abs_of_pos hphi_pos,
      abs_of_pos (by positivity : 0 < 2 * Real.pi * (V / c₀))]
    exact mul_le_mul_of_nonneg_left hw_im_leVc (by positivity)
  have hphi_le : |maassPhi (2 * Real.pi * w.im)| ≤
      (2 / 3) * (2 * Real.pi * V) ^ 2 * ch / Q ^ 2 := by
    calc |maassPhi (2 * Real.pi * w.im)|
        ≤ (2 / 3) * (2 * Real.pi * w.im) ^ 2 * Real.cosh (2 * Real.pi * w.im) :=
          abs_maassPhi_le hphi_pos
      _ ≤ (2 / 3) * (2 * Real.pi * (V / Q)) ^ 2 * ch := by
          gcongr
      _ = (2 / 3) * (2 * Real.pi * V) ^ 2 * ch / Q ^ 2 := by rw [mul_div_assoc', div_pow]; ring
  have hphi1_le : |maassPhiDeriv (2 * Real.pi * w.im)| ≤ (8 / 3) * (2 * Real.pi * V) * ch / Q := by
    calc |maassPhiDeriv (2 * Real.pi * w.im)|
        ≤ (8 / 3) * (2 * Real.pi * w.im) * Real.cosh (2 * Real.pi * w.im) :=
          abs_maassPhiDeriv_le hphi_pos
      _ ≤ (8 / 3) * (2 * Real.pi * (V / Q)) * ch := by gcongr
      _ = (8 / 3) * (2 * Real.pi * V) * ch / Q := by ring
  have hphi2_le : |(1 + 2 / (2 * Real.pi * w.im) ^ 2) * maassPhi (2 * Real.pi * w.im)| ≤
      (2 / 3) * ((2 * Real.pi * (V / c₀)) ^ 2 + 2) * ch := by
    calc |(1 + 2 / (2 * Real.pi * w.im) ^ 2) * maassPhi (2 * Real.pi * w.im)|
        ≤ (2 / 3) * ((2 * Real.pi * w.im) ^ 2 + 2) * Real.cosh (2 * Real.pi * w.im) :=
          abs_maassPhiSecond_le hphi_pos
      _ ≤ (2 / 3) * ((2 * Real.pi * (V / c₀)) ^ 2 + 2) * ch := by gcongr
  have he_norm : ∀ x : ℝ, ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))‖ = 1 := fun x ↦ by
    rw [show -2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) =
      ((-2 * Real.pi * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  constructor
  · rw [poincareSeed_def, norm_mul, Complex.norm_real, Real.norm_eq_abs, he_norm, mul_one]
    refine hphi_le.trans_eq ?_
    simp only [c_bound0, invQ, Q, div_eq_mul_inv, mul_pow]
    ring
  · intro ω hω w1 w2 e
    have hω_norm : ‖ω‖ = 1 := by rcases hω with rfl | rfl <;> simp
    have hd_norm_sq : ‖d‖ ^ 2 = Complex.normSq d := Complex.sq_norm d
    have hw1_norm : ‖w1‖ ≤ R1 / Q := by
      have : ‖w1‖ = D / Complex.normSq d := by
        simp only [w1, norm_div, norm_mul, hω_norm, one_mul, hMg_det, Complex.norm_real,
          Real.norm_of_nonneg hD.le, norm_pow, hd_norm_sq]
      rw [this]
      calc D / Complex.normSq d
          ≤ D / (α * β * Q) := div_le_div_of_nonneg_left hD.le (by positivity) hd_lb
        _ = R1 / Q := by simp only [R1]; rw [div_div]
    have hw1_re : |w1.re| ≤ R1 / Q := (Complex.abs_re_le_norm w1).trans hw1_norm
    have hw1_im : |w1.im| ≤ R1 / Q := (Complex.abs_im_le_norm w1).trans hw1_norm
    have hM10_le : |Mg 1 0| ≤ ‖d‖ / Real.sqrt α := by
      have hsq : α * (Mg 1 0) ^ 2 ≤ ‖d‖ ^ 2 := by
        rw [hd_norm_sq]; nlinarith [hd_lb1, sq_nonneg (Mg 1 1)]
      have h1 : Real.sqrt α * |Mg 1 0| ≤ ‖d‖ := by
        rw [← Real.sqrt_sq (abs_nonneg (Mg 1 0)), ← Real.sqrt_mul hα.le, sq_abs]
        exact Real.sqrt_le_iff.mpr ⟨norm_nonneg d, hsq⟩
      exact (le_div_iff₀ (Real.sqrt_pos.mpr hα)).mpr (by linarith)
    have hw2_norm : ‖w2‖ ≤ R2 / Q := by
      have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr (Complex.normSq_pos.mp hd_ns_pos)
      have h2eq : ‖w2‖ = 2 * |Mg 1 0| * D / ‖d‖ ^ 3 := by
        simp only [w2, norm_div, norm_mul, norm_neg, Complex.norm_ofNat, norm_pow, hω_norm,
          one_pow, mul_one, hMg_det, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hD]
      rw [h2eq]
      calc 2 * |Mg 1 0| * D / ‖d‖ ^ 3
          ≤ 2 * (‖d‖ / Real.sqrt α) * D / ‖d‖ ^ 3 := by gcongr
        _ = 2 * D / (Real.sqrt α * Complex.normSq d) := by
            rw [← hd_norm_sq]; field_simp [hd_pos.ne', (Real.sqrt_pos.mpr hα).ne']
        _ ≤ 2 * D / (Real.sqrt α * (α * β * Q)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity)
              (mul_le_mul_of_nonneg_left hd_lb (Real.sqrt_nonneg α))
        _ = R2 / Q := by simp only [R2]; rw [div_div]; simp only [mul_assoc]
    have hw2_re : |w2.re| ≤ R2 / Q := (Complex.abs_re_le_norm w2).trans hw2_norm
    have hw2_im : |w2.im| ≤ R2 / Q := (Complex.abs_im_le_norm w2).trans hw2_norm
    have he1 : ‖e‖ = 1 := he_norm w.re
    exact ⟨poincareSeries_first_deriv_bound hV hch hR1 hc₀ hc₀Q he1
        hphi_le hphi1_le hw1_re hw1_im,
      poincareSeries_second_deriv_bound hV hch hR1 hR2 hc₀ hc₀Q he1
        hphi_le hphi1_le hphi2_le hw1_re hw1_im hw2_re hw2_im⟩

/-- Continuity of the general Maass–Poincaré series `maassPoincareSeries M g` on `ℍ`. -/
public theorem continuous_maassPoincareSeries {ι : Type*} (M : ι → SL(2, ℝ))
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hbot : ∀ i : ι, c₀ ≤ (M i 1 0) ^ 2 + (M i 1 1) ^ 2)
    (hsum : Summable fun i : ι ↦ (((M i 1 0) ^ 2 + (M i 1 1) ^ 2) ^ 2)⁻¹)
    (g : GL (Fin 2) ℝ) (hg : 0 < g.val.det) :
    Continuous (maassPoincareSeries M g) := by
  rw [continuous_iff_continuousAt]
  intro τ₀
  set U : Set ℍ := {z : ℍ | |z.re| < |τ₀.re| + 1 ∧ τ₀.im / 2 < z.im ∧ z.im < 2 * τ₀.im}
  have hU_open : IsOpen U := by
    refine IsOpen.inter (isOpen_lt (continuous_abs.comp UpperHalfPlane.continuous_re)
      continuous_const) (IsOpen.inter
        (isOpen_lt continuous_const UpperHalfPlane.continuous_im)
        (isOpen_lt UpperHalfPlane.continuous_im continuous_const))
  have hτ₀_mem : τ₀ ∈ U := ⟨by linarith, by linarith [τ₀.im_pos], by linarith [τ₀.im_pos]⟩
  obtain ⟨K₀, _, _, _, _, _, hbd⟩ :=
    maassPoincareSeries_uniform_bounds M hc₀ hbot g hg (B := |τ₀.re| + 1) (y₀ := τ₀.im / 2)
      (y₁ := 2 * τ₀.im) (by linarith [τ₀.im_pos]) (by linarith [τ₀.im_pos])
  have hcontOn : ContinuousOn (maassPoincareSeries M g) U :=
    continuousOn_tsum
      (fun i ↦ (continuous_poincareSeed.comp (continuous_const_smul _)).continuousOn)
      (hsum.mul_left K₀)
      (fun i z hz ↦ (hbd i z hz.1.le hz.2.1.le hz.2.2.le).1)
  exact hcontOn.continuousAt (hU_open.mem_nhds hτ₀_mem)

/-- The general Maass–Poincaré series `maassPoincareSeries M g` satisfies `SatisfiesSlicePDE` at
every $\tau_0 \in \mathbb{H}$. -/
public theorem maassPoincareSeries_satisfiesSlicePDE {ι : Type*} (M : ι → SL(2, ℝ))
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hbot : ∀ i : ι, c₀ ≤ (M i 1 0) ^ 2 + (M i 1 1) ^ 2)
    (hsum : Summable fun i : ι ↦ (((M i 1 0) ^ 2 + (M i 1 1) ^ 2) ^ 2)⁻¹)
    (g : GL (Fin 2) ℝ) (hg : 0 < g.val.det) (τ₀ : ℍ) :
    SatisfiesSlicePDE (maassPoincareSeries M g) τ₀ := by
  set I := Ioo (-τ₀.im / 2) (τ₀.im / 2)
  have hI_open : IsOpen I := isOpen_Ioo
  have hI_conn : IsPreconnected I := (convex_Ioo _ _).isPreconnected
  have h0_mem : (0 : ℝ) ∈ I := ⟨by linarith [τ₀.im_pos], by linarith [τ₀.im_pos]⟩
  obtain ⟨K₀, K₁, K₂, _, _, _, hbd⟩ :=
    maassPoincareSeries_uniform_bounds M hc₀ hbot g hg (B := |τ₀.re| + τ₀.im / 2)
      (y₀ := τ₀.im / 2) (y₁ := 3 / 2 * τ₀.im) (by linarith [τ₀.im_pos])
      (by linarith [τ₀.im_pos])
  have hrect : ∀ (ω : ℂ), (ω = 1 ∨ ω = Complex.I) → ∀ t ∈ I,
      let z : ℍ := UpperHalfPlane.ofComplex ((τ₀ : ℂ) + ω * (t : ℂ))
      |z.re| ≤ |τ₀.re| + τ₀.im / 2 ∧ τ₀.im / 2 ≤ z.im ∧ z.im ≤ 3 / 2 * τ₀.im := by
    intro ω hω t ht
    have him := im_add_dir_pos τ₀ hω ht
    have hz : UpperHalfPlane.ofComplex ((τ₀ : ℂ) + ω * (t : ℂ)) = ⟨(τ₀ : ℂ) + ω * (t : ℂ), him⟩ :=
      UpperHalfPlane.ofComplex_apply_of_im_pos him
    rcases hω with rfl | rfl
    · have hre : (UpperHalfPlane.ofComplex ((τ₀ : ℂ) + 1 * (t : ℂ))).re = τ₀.re + t := by
        rw [hz]; change ((τ₀ : ℂ) + 1 * (t : ℂ)).re = τ₀.re + t
        simp only [one_mul, Complex.add_re, Complex.ofReal_re]; rfl
      have him' : (UpperHalfPlane.ofComplex ((τ₀ : ℂ) + 1 * (t : ℂ))).im = τ₀.im := by
        rw [hz]; change ((τ₀ : ℂ) + 1 * (t : ℂ)).im = τ₀.im
        simp only [one_mul, Complex.add_im, Complex.ofReal_im, add_zero]; rfl
      dsimp only; rw [hre, him']
      refine ⟨(abs_add_le τ₀.re t).trans (by
        have habs : |t| < τ₀.im / 2 := abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
        linarith), by linarith [τ₀.im_pos], by linarith [τ₀.im_pos]⟩
    · have hre : (UpperHalfPlane.ofComplex ((τ₀ : ℂ) + Complex.I * (t : ℂ))).re = τ₀.re := by
        rw [hz]; change ((τ₀ : ℂ) + Complex.I * (t : ℂ)).re = τ₀.re
        simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, mul_zero, sub_self, add_zero]; rfl
      have him' : (UpperHalfPlane.ofComplex ((τ₀ : ℂ) + Complex.I * (t : ℂ))).im = τ₀.im + t := by
        rw [hz]; change ((τ₀ : ℂ) + Complex.I * (t : ℂ)).im = τ₀.im + t
        simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, one_mul, zero_add]; rfl
      dsimp only; rw [hre, him']
      refine ⟨by linarith [τ₀.im_pos], by linarith [ht.1], by linarith [ht.2]⟩
  let Mg : ι → GL (Fin 2) ℝ := fun i ↦ Matrix.SpecialLinearGroup.mapGL ℝ (M i) * g
  have hMg_det : ∀ i, 0 < (Mg i).val.det := fun i ↦ by
    have hMi : ((Matrix.SpecialLinearGroup.mapGL ℝ (M i) : GL (Fin 2) ℝ).val).det = 1 :=
      (M i).prop
    rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.det_mul, hMi, one_mul]
    exact hg
  let H1 : ℂ → ι → ℝ → ℂ := fun ω i s ↦
    let zs : ℂ := (τ₀ : ℂ) + ω * (s : ℂ)
    let ws : ℍ := Mg i • UpperHalfPlane.ofComplex zs
    let ds : ℂ := (Mg i 1 0 : ℂ) * zs + (Mg i 1 1 : ℂ)
    let w1s : ℂ := ω * ((Mg i).val.det : ℂ) / ds ^ 2
    ((2 * Real.pi * maassPhiDeriv (2 * Real.pi * ws.im) * w1s.im : ℝ) -
      2 * (Real.pi : ℂ) * Complex.I * (maassPhi (2 * Real.pi * ws.im) : ℂ) * (w1s.re : ℂ)) *
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (ws.re : ℂ))
  let H2 : ℂ → ι → ℝ → ℂ := fun ω i s ↦
    let zs : ℂ := (τ₀ : ℂ) + ω * (s : ℂ)
    let ws : ℍ := Mg i • UpperHalfPlane.ofComplex zs
    let ds : ℂ := (Mg i 1 0 : ℂ) * zs + (Mg i 1 1 : ℂ)
    let w1s : ℂ := ω * ((Mg i).val.det : ℂ) / ds ^ 2
    let w2s : ℂ := -2 * ω ^ 2 * (Mg i 1 0 : ℂ) * ((Mg i).val.det : ℂ) / ds ^ 3
    (((2 * Real.pi) ^ 2 * ((1 + 2 / (2 * Real.pi * ws.im) ^ 2) * maassPhi (2 * Real.pi * ws.im)) *
        w1s.im ^ 2 + 2 * Real.pi * maassPhiDeriv (2 * Real.pi * ws.im) * w2s.im -
        (2 * Real.pi) ^ 2 * maassPhi (2 * Real.pi * ws.im) * w1s.re ^ 2 : ℝ) -
      Complex.I * ((2 * (2 * Real.pi) ^ 2 * maassPhiDeriv (2 * Real.pi * ws.im) * w1s.re * w1s.im +
        2 * Real.pi * maassPhi (2 * Real.pi * ws.im) * w2s.re : ℝ))) *
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (ws.re : ℂ))
  have hderiv_dir : ∀ (ω : ℂ) (hω : ω = 1 ∨ ω = Complex.I),
      (∀ t ∈ I, HasDerivAt
        (fun s : ℝ ↦ ∑' i, poincareSeed (Mg i • UpperHalfPlane.ofComplex ((τ₀ : ℂ) + ω * (s : ℂ))))
        (∑' i, H1 ω i t) t) ∧
      HasDerivAt (fun s : ℝ ↦ ∑' i, H1 ω i s) (∑' i, H2 ω i 0) 0 ∧
      Summable (fun i ↦ H2 ω i 0) := by
    intro ω hω
    have hterm_bd : ∀ i (t : ℝ), t ∈ I →
        ‖poincareSeed (Mg i • UpperHalfPlane.ofComplex ((τ₀ : ℂ) + ω * (t : ℂ)))‖ ≤
          K₀ * (((M i 1 0) ^ 2 + (M i 1 1) ^ 2) ^ 2)⁻¹ ∧
        ‖H1 ω i t‖ ≤ K₁ * (((M i 1 0) ^ 2 + (M i 1 1) ^ 2) ^ 2)⁻¹ ∧
        ‖H2 ω i t‖ ≤ K₂ * (((M i 1 0) ^ 2 + (M i 1 1) ^ 2) ^ 2)⁻¹ := by
      intro i t ht
      obtain ⟨hre, hy0, hy1⟩ := hrect ω hω t ht
      have h1 := hbd i (UpperHalfPlane.ofComplex ((τ₀ : ℂ) + ω * (t : ℂ))) hre hy0 hy1
      have hcoe : (UpperHalfPlane.ofComplex ((τ₀ : ℂ) + ω * (t : ℂ)) : ℂ) =
          (τ₀ : ℂ) + ω * (t : ℂ) := by
        rw [UpperHalfPlane.ofComplex_apply_of_im_pos (im_add_dir_pos τ₀ hω ht)]
      refine ⟨h1.1, ?_, ?_⟩
      · simpa only [H1, Mg, hcoe] using (h1.2 ω hω).1
      · simpa only [H2, Mg, hcoe] using (h1.2 ω hω).2
    have hsum0 : Summable fun i ↦
        poincareSeed (Mg i • UpperHalfPlane.ofComplex ((τ₀ : ℂ) + ω * (0 : ℂ))) :=
      Summable.of_norm_bounded (hsum.mul_left K₀) fun i ↦ (hterm_bd i 0 h0_mem).1
    have hsum1 : Summable fun i ↦ H1 ω i 0 :=
      Summable.of_norm_bounded (hsum.mul_left K₁) fun i ↦ (hterm_bd i 0 h0_mem).2.1
    have hsum2 : Summable fun i ↦ H2 ω i 0 :=
      Summable.of_norm_bounded (hsum.mul_left K₂) fun i ↦ (hterm_bd i 0 h0_mem).2.2
    refine ⟨fun t ht ↦ ?_, ?_, hsum2⟩
    · refine hasDerivAt_tsum_of_isPreconnected (hsum.mul_left K₁)
        hI_open hI_conn (fun i s hs ↦ ?_) (fun i s hs ↦ (hterm_bd i s hs).2.1) h0_mem hsum0 ht
      have hd := (mobius_slice_derivs (Mg i) (hMg_det i) τ₀ hω hs).1
      exact hd.congr_deriv (by
        simp only [H1, UpperHalfPlane.ofComplex_apply_of_im_pos (im_add_dir_pos τ₀ hω hs)])
    · refine hasDerivAt_tsum_of_isPreconnected (hsum.mul_left K₂)
        hI_open hI_conn (fun i s hs ↦ ?_) (fun i s hs ↦ (hterm_bd i s hs).2.2) h0_mem hsum1 h0_mem
      have hd := (mobius_slice_derivs (Mg i) (hMg_det i) τ₀ hω hs).2
      exact hd.congr_deriv (by
        simp only [H2, UpperHalfPlane.ofComplex_apply_of_im_pos (im_add_dir_pos τ₀ hω hs)])
  obtain ⟨hdx, hdxx, hs2x⟩ := hderiv_dir 1 (Or.inl rfl)
  obtain ⟨hdy, hdyy, hs2y⟩ := hderiv_dir Complex.I (Or.inr rfl)
  refine ⟨fun t ↦ ∑' i, H1 1 i t, fun t ↦ ∑' i, H1 Complex.I i t,
    ∑' i, H2 1 i 0, ∑' i, H2 Complex.I i 0, ?_, hdxx, hdy, hdyy, ?_⟩
  · intro t ht; simpa only [maassPoincareSeries, Mg, one_mul] using hdx t ht
  · rw [← hs2x.tsum_add hs2y, maassPoincareSeries_def, ← tsum_mul_left]
    refine tsum_congr fun i ↦ ?_
    have hp := mobius_slice_pde_sum (Mg i) (hMg_det i) τ₀
    simpa only [H2, Complex.ofReal_zero, mul_zero, add_zero,
      UpperHalfPlane.ofComplex_apply] using hp

private lemma mapGL_int_cast_eq {γ : SL(2, ℤ)} :
    Matrix.SpecialLinearGroup.mapGL ℝ (γ.map (Int.castRingHom ℝ)) =
      Matrix.SpecialLinearGroup.mapGL ℝ γ := by
  ext i j
  simp

/-- Continuity of `maassPoincareSeriesInt γ g` for any `SL(2, ℤ)` family with summable
$(c_i^2 + d_i^2)^{-2}$. -/
public theorem continuous_maassPoincareSeriesInt {ι : Type*} (γ : ι → SL(2, ℤ))
    (hsum : Summable fun i : ι ↦ (((γ i 1 0 : ℝ) ^ 2 + (γ i 1 1 : ℝ) ^ 2) ^ 2)⁻¹)
    (g : GL (Fin 2) ℝ) (hg : 0 < g.val.det) :
    Continuous (maassPoincareSeriesInt γ g) := by
  let M : ι → SL(2, ℝ) := fun i ↦ (γ i).map (Int.castRingHom ℝ)
  have heq : maassPoincareSeriesInt γ g = maassPoincareSeries M g := by
    funext τ
    simp only [maassPoincareSeriesInt, maassPoincareSeries, M, mapGL_int_cast_eq]
  rw [heq]
  exact continuous_maassPoincareSeries M zero_lt_one
    (fun i ↦ by simpa [M] using sl2_int_bot_row_normSq_ge_one (γ i))
    (by simpa [M] using hsum) g hg

/-- Every integer Maass–Poincaré series `maassPoincareSeriesInt γ g` with summable
$(c_i^2 + d_i^2)^{-2}$ satisfies `SatisfiesSlicePDE` at every $\tau_0 \in \mathbb{H}$. -/
public theorem maassPoincareSeriesInt_satisfiesSlicePDE {ι : Type*} (γ : ι → SL(2, ℤ))
    (hsum : Summable fun i : ι ↦ (((γ i 1 0 : ℝ) ^ 2 + (γ i 1 1 : ℝ) ^ 2) ^ 2)⁻¹)
    (g : GL (Fin 2) ℝ) (hg : 0 < g.val.det) (τ₀ : ℍ) :
    SatisfiesSlicePDE (maassPoincareSeriesInt γ g) τ₀ := by
  let M : ι → SL(2, ℝ) := fun i ↦ (γ i).map (Int.castRingHom ℝ)
  have heq : maassPoincareSeriesInt γ g = maassPoincareSeries M g := by
    funext τ
    simp only [maassPoincareSeriesInt, maassPoincareSeries, M, mapGL_int_cast_eq]
  rw [heq]
  exact maassPoincareSeries_satisfiesSlicePDE M zero_lt_one
    (fun i ↦ by simpa [M] using sl2_int_bot_row_normSq_ge_one (γ i))
    (by simpa [M] using hsum) g hg τ₀

/-! ### 3. General Maass Raising Operator on Holomorphic Functions -/

/-- The weight-$-2 \to 0$ Maass raising operator
$\tau \mapsto \frac{i}{2\pi} G'(\tau) - \frac{1}{2\pi y} G(\tau)$ on `ℍ`. -/
@[expose] public noncomputable def maassRaise0 (G : ℍ → ℂ) (τ : ℍ) : ℂ :=
  (Complex.I / (2 * (Real.pi : ℂ))) *
      deriv (fun z : ℂ ↦ G (UpperHalfPlane.ofComplex z)) (τ : ℂ) -
    G τ / (2 * (Real.pi : ℂ) * (τ.im : ℂ))

/-- Unfolding of `maassRaise0`. -/
public theorem maassRaise0_def (G : ℍ → ℂ) (τ : ℍ) :
    maassRaise0 G τ =
      (Complex.I / (2 * (Real.pi : ℂ))) *
          deriv (fun z : ℂ ↦ G (UpperHalfPlane.ofComplex z)) (τ : ℂ) -
        G τ / (2 * (Real.pi : ℂ) * (τ.im : ℂ)) := rfl

/-- Continuity of `maassRaise0 G` on `ℍ` whenever `G` is holomorphic on the upper half-plane. -/
public theorem continuous_maassRaise0 {G : ℍ → ℂ}
    (hG : DifferentiableOn ℂ (fun z : ℂ ↦ G (UpperHalfPlane.ofComplex z))
      UpperHalfPlane.upperHalfPlaneSet) :
    Continuous (maassRaise0 G) := by
  let F : ℂ → ℂ := fun z ↦ G (UpperHalfPlane.ofComplex z)
  have hF'_diff : DifferentiableOn ℂ (deriv F) UpperHalfPlane.upperHalfPlaneSet :=
    hG.deriv UpperHalfPlane.isOpen_upperHalfPlaneSet
  have hF_cont : Continuous (fun τ : ℍ ↦ F (τ : ℂ)) :=
    hG.continuousOn.comp_continuous UpperHalfPlane.continuous_coe fun τ ↦ τ.im_pos
  have hF'_cont : Continuous (fun τ : ℍ ↦ deriv F (τ : ℂ)) :=
    hF'_diff.continuousOn.comp_continuous UpperHalfPlane.continuous_coe fun τ ↦ τ.im_pos
  have heq : maassRaise0 G = fun τ : ℍ ↦
      (Complex.I / (2 * (Real.pi : ℂ))) * deriv F (τ : ℂ) -
        F (τ : ℂ) / (2 * (Real.pi : ℂ) * (τ.im : ℂ)) := by
    funext τ
    rw [maassRaise0_def]
    simp only [F, UpperHalfPlane.ofComplex_apply]
  rw [heq]
  exact (continuous_const.mul hF'_cont).sub
    (hF_cont.div
      (continuous_const.mul (Complex.continuous_ofReal.comp UpperHalfPlane.continuous_im))
      fun τ ↦ mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        (Complex.ofReal_ne_zero.mpr τ.im_pos.ne'))

/-- For any holomorphic function `G` on `ℍ`, `maassRaise0 G` satisfies `SatisfiesSlicePDE` at
every $\tau_0 \in \mathbb{H}$. -/
public theorem maassRaise0_satisfiesSlicePDE {G : ℍ → ℂ}
    (hG : DifferentiableOn ℂ (fun z : ℂ ↦ G (UpperHalfPlane.ofComplex z))
      UpperHalfPlane.upperHalfPlaneSet)
    (τ₀ : ℍ) :
    SatisfiesSlicePDE (maassRaise0 G) τ₀ := by
  let F : ℂ → ℂ := fun z ↦ G (UpperHalfPlane.ofComplex z)
  have hopen := UpperHalfPlane.isOpen_upperHalfPlaneSet
  have hF0 : DifferentiableOn ℂ F UpperHalfPlane.upperHalfPlaneSet := hG
  have hF1 : DifferentiableOn ℂ (deriv F) UpperHalfPlane.upperHalfPlaneSet := hF0.deriv hopen
  have hF2 : DifferentiableOn ℂ (deriv (deriv F)) UpperHalfPlane.upperHalfPlaneSet :=
    hF1.deriv hopen
  have hC0 : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, HasDerivAt F (deriv F z) z :=
    fun z hz ↦ (hF0.differentiableAt (hopen.mem_nhds hz)).hasDerivAt
  have hC1 : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, HasDerivAt (deriv F) (deriv (deriv F) z) z :=
    fun z hz ↦ (hF1.differentiableAt (hopen.mem_nhds hz)).hasDerivAt
  have hC2 : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
      HasDerivAt (deriv (deriv F)) (deriv (deriv (deriv F)) z) z :=
    fun z hz ↦ (hF2.differentiableAt (hopen.mem_nhds hz)).hasDerivAt
  have hcomp : ∀ (H : ℂ → ℂ) (H' : ℂ → ℂ),
      (∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, HasDerivAt H (H' z) z) →
      ∀ (ω : ℂ), (ω = 1 ∨ ω = Complex.I) → ∀ t ∈ Ioo (-τ₀.im / 2) (τ₀.im / 2),
        HasDerivAt (fun s : ℝ ↦ H ((τ₀ : ℂ) + ω * (s : ℂ)))
          (H' ((τ₀ : ℂ) + ω * (t : ℂ)) * ω) t := by
    intro H H' hH ω hω t ht
    have hz : HasDerivAt (fun s : ℝ ↦ (τ₀ : ℂ) + ω * (s : ℂ)) ω t := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul ω).const_add (τ₀ : ℂ)
    exact (hH _ (im_add_dir_pos τ₀ hω ht)).comp t hz
  set c : ℂ := Complex.I / (2 * (Real.pi : ℂ))
  set c' : ℂ := 1 / (2 * (Real.pi : ℂ))
  have h0_mem : (0 : ℝ) ∈ Ioo (-τ₀.im / 2) (τ₀.im / 2) :=
    ⟨by linarith [τ₀.im_pos], by linarith [τ₀.im_pos]⟩
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hy0 : (τ₀.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr τ₀.im_pos.ne'
  let fx : ℝ → ℂ := fun t ↦
    c * deriv (deriv F) ((τ₀ : ℂ) + (t : ℂ)) - c' * (deriv F ((τ₀ : ℂ) + (t : ℂ)) / (τ₀.im : ℂ))
  let fxx : ℂ :=
    c * deriv (deriv (deriv F)) (τ₀ : ℂ) - c' * (deriv (deriv F) (τ₀ : ℂ) / (τ₀.im : ℂ))
  let fy : ℝ → ℂ := fun t ↦
    c * (deriv (deriv F) ((τ₀ : ℂ) + Complex.I * (t : ℂ)) * Complex.I) -
      c' * ((deriv F ((τ₀ : ℂ) + Complex.I * (t : ℂ)) * Complex.I * ((τ₀.im : ℂ) + (t : ℂ)) -
        F ((τ₀ : ℂ) + Complex.I * (t : ℂ))) / ((τ₀.im : ℂ) + (t : ℂ)) ^ 2)
  let fyy : ℂ :=
    c * (deriv (deriv (deriv F)) (τ₀ : ℂ) * Complex.I * Complex.I) -
      c' * ((((deriv (deriv F) (τ₀ : ℂ) * Complex.I * Complex.I * (τ₀.im : ℂ) +
          deriv F (τ₀ : ℂ) * Complex.I) - deriv F (τ₀ : ℂ) * Complex.I) * (τ₀.im : ℂ) ^ 2 -
        (deriv F (τ₀ : ℂ) * Complex.I * (τ₀.im : ℂ) - F (τ₀ : ℂ)) * (2 * (τ₀.im : ℂ))) /
          ((τ₀.im : ℂ) ^ 2) ^ 2)
  refine ⟨fx, fy, fxx, fyy, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    have h1 : HasDerivAt (fun s : ℝ ↦ deriv F ((τ₀ : ℂ) + (s : ℂ)))
        (deriv (deriv F) ((τ₀ : ℂ) + (t : ℂ))) t := by
      simpa only [one_mul, mul_one] using hcomp _ _ hC1 1 (Or.inl rfl) t ht
    have h0 : HasDerivAt (fun s : ℝ ↦ F ((τ₀ : ℂ) + (s : ℂ)))
        (deriv F ((τ₀ : ℂ) + (t : ℂ))) t := by
      simpa only [one_mul, mul_one] using hcomp _ _ hC0 1 (Or.inl rfl) t ht
    have hd := (h1.const_mul c).sub ((h0.div_const (τ₀.im : ℂ)).const_mul c')
    refine hd.congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦ ?_)
    have him : 0 < ((τ₀ : ℂ) + (s : ℂ)).im := by
      simpa only [one_mul] using im_add_dir_pos τ₀ (Or.inl rfl) hs
    have him_eq : (UpperHalfPlane.ofComplex ((τ₀ : ℂ) + (s : ℂ))).im = τ₀.im := by
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos him]
      change ((τ₀ : ℂ) + (s : ℂ)).im = τ₀.im
      simp only [Complex.add_im, Complex.ofReal_im, add_zero]; rfl
    dsimp only [Pi.sub_apply]
    rw [maassRaise0_def, him_eq]
    simp only [c, c', F, UpperHalfPlane.ofComplex_apply_of_im_pos him]
    ring
  · have h2 : HasDerivAt (fun s : ℝ ↦ deriv (deriv F) ((τ₀ : ℂ) + (s : ℂ)))
        (deriv (deriv (deriv F)) (τ₀ : ℂ)) 0 := by
      simpa only [one_mul, mul_one, Complex.ofReal_zero, add_zero] using
        hcomp _ _ hC2 1 (Or.inl rfl) 0 h0_mem
    have h1 : HasDerivAt (fun s : ℝ ↦ deriv F ((τ₀ : ℂ) + (s : ℂ)))
        (deriv (deriv F) (τ₀ : ℂ)) 0 := by
      simpa only [one_mul, mul_one, Complex.ofReal_zero, add_zero] using
        hcomp _ _ hC1 1 (Or.inl rfl) 0 h0_mem
    exact (h2.const_mul c).sub ((h1.div_const (τ₀.im : ℂ)).const_mul c')
  · intro t ht
    have h1 := hcomp _ _ hC1 Complex.I (Or.inr rfl) t ht
    have h0 := hcomp _ _ hC0 Complex.I (Or.inr rfl) t ht
    have hyt : HasDerivAt (fun s : ℝ ↦ (τ₀.im : ℂ) + (s : ℂ)) 1 t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_add (τ₀.im : ℂ)
    have hyt_ne : (τ₀.im : ℂ) + (t : ℂ) ≠ 0 := by
      have hpos : 0 < τ₀.im + t := by linarith [ht.1, τ₀.im_pos]
      exact_mod_cast hpos.ne'
    have hq := h0.div hyt hyt_ne
    have hd := (h1.const_mul c).sub (hq.const_mul c')
    refine (hd.congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦ ?_)).congr_deriv ?_
    · have him := im_add_dir_pos τ₀ (Or.inr rfl) hs
      have him_eq : ((UpperHalfPlane.ofComplex ((τ₀ : ℂ) + Complex.I * (s : ℂ))).im : ℂ) =
          (τ₀.im : ℂ) + (s : ℂ) := by
        rw [UpperHalfPlane.ofComplex_apply_of_im_pos him]
        have hR : ((τ₀ : ℂ) + Complex.I * (s : ℂ)).im = τ₀.im + s := by
          simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, zero_add]; rfl
        exact_mod_cast hR
      dsimp only [Pi.sub_apply, Pi.div_apply]
      rw [maassRaise0_def, him_eq]
      simp only [c, c', F, UpperHalfPlane.ofComplex_apply_of_im_pos him]
      have hys : (τ₀.im : ℂ) + (s : ℂ) ≠ 0 := by
        exact_mod_cast (show 0 < τ₀.im + s by linarith [hs.1, τ₀.im_pos]).ne'
      field_simp [hpi, hys]
    · simp only [fy, mul_one]
  · have h2 : HasDerivAt (fun s : ℝ ↦ deriv (deriv F) ((τ₀ : ℂ) + Complex.I * (s : ℂ)))
        (deriv (deriv (deriv F)) (τ₀ : ℂ) * Complex.I) 0 := by
      simpa only [Complex.ofReal_zero, mul_zero, add_zero] using
        hcomp _ _ hC2 Complex.I (Or.inr rfl) 0 h0_mem
    have h1 : HasDerivAt (fun s : ℝ ↦ deriv F ((τ₀ : ℂ) + Complex.I * (s : ℂ)))
        (deriv (deriv F) (τ₀ : ℂ) * Complex.I) 0 := by
      simpa only [Complex.ofReal_zero, mul_zero, add_zero] using
        hcomp _ _ hC1 Complex.I (Or.inr rfl) 0 h0_mem
    have h0 : HasDerivAt (fun s : ℝ ↦ F ((τ₀ : ℂ) + Complex.I * (s : ℂ)))
        (deriv F (τ₀ : ℂ) * Complex.I) 0 := by
      simpa only [Complex.ofReal_zero, mul_zero, add_zero] using
        hcomp _ _ hC0 Complex.I (Or.inr rfl) 0 h0_mem
    have hy_lin : HasDerivAt (fun s : ℝ ↦ (τ₀.im : ℂ) + (s : ℂ)) 1 0 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add (τ₀.im : ℂ)
    have hnum : HasDerivAt
        (fun s : ℝ ↦ deriv F ((τ₀ : ℂ) + Complex.I * (s : ℂ)) * Complex.I *
          ((τ₀.im : ℂ) + (s : ℂ)) - F ((τ₀ : ℂ) + Complex.I * (s : ℂ)))
        ((deriv (deriv F) (τ₀ : ℂ) * Complex.I * Complex.I * (τ₀.im : ℂ) +
          deriv F (τ₀ : ℂ) * Complex.I) - deriv F (τ₀ : ℂ) * Complex.I) 0 := by
      have hm := ((h1.mul_const Complex.I).mul hy_lin).sub h0
      exact hm.congr_deriv (by simp only [Complex.ofReal_zero, mul_zero, add_zero, mul_one])
    have hden : HasDerivAt (fun s : ℝ ↦ ((τ₀.im : ℂ) + (s : ℂ)) ^ 2) (2 * (τ₀.im : ℂ)) 0 := by
      have hp := hy_lin.pow 2
      exact hp.congr_deriv (by
        simp only [Complex.ofReal_zero, add_zero, Nat.add_one_sub_one, pow_one, mul_one,
          Nat.cast_ofNat])
    have hq := hnum.div hden (by simp only [Complex.ofReal_zero, add_zero]; exact pow_ne_zero 2 hy0)
    have hd := ((h2.mul_const Complex.I).const_mul c).sub (hq.const_mul c')
    exact hd.congr_deriv (by simp only [fyy, Complex.ofReal_zero, mul_zero, add_zero])
  · rw [maassRaise0_def]
    simp only [fxx, fyy, c, c', F, UpperHalfPlane.ofComplex_apply]
    field_simp [hpi, hy0]
    ring_nf
    rw [show Complex.I ^ 3 = -Complex.I by rw [pow_succ, Complex.I_sq]; ring, Complex.I_sq]
    ring

/-! ### 4. Elliptic Maximum Principle and Fundamental-Domain Strip Reduction -/

/-- Second-derivative test at a local maximum on a symmetric open interval around $0$. -/
public theorem second_deriv_nonpos_of_isLocalMax {f f' : ℝ → ℝ} {f'' r : ℝ} (hr : 0 < r)
    (hmax : IsLocalMax f 0) (hf : ∀ t ∈ Ioo (-r) r, HasDerivAt f (f' t) t)
    (hf' : HasDerivAt f' f'' 0) : f'' ≤ 0 := by
  by_contra hpos
  push Not at hpos
  have hf'0 : f' 0 = 0 := hmax.hasDerivAt_eq_zero (hf 0 ⟨by linarith, hr⟩)
  have hlim : Tendsto (fun t : ℝ ↦ (f' t - f' 0) / t) (𝓝[>] 0) (𝓝 f'') := by
    have h1 := hasDerivAt_iff_tendsto_slope.mp hf'
    have h2 : Tendsto (slope f' 0) (𝓝[>] 0) (𝓝 f'') :=
      h1.mono_left (nhdsWithin_mono 0 fun x hx ↦ ne_of_gt hx)
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    simp [slope_def_field]
  have hev1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < f' t := by
    have hpos_ev := hlim.eventually (Ioi_mem_nhds hpos)
    filter_upwards [hpos_ev, self_mem_nhdsWithin] with t ht1 ht0
    rw [hf'0, sub_zero] at ht1
    exact (div_pos_iff_of_pos_right ht0).mp ht1
  have hev2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ≤ f 0 :=
    hmax.filter_mono nhdsWithin_le_nhds
  obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
    Metric.mem_nhdsWithin_iff.mp (Filter.inter_mem hev1 (Filter.inter_mem hev2
      (nhdsWithin_le_nhds ((isOpen_Ioo (a := -r) (b := r)).mem_nhds ⟨by linarith, hr⟩))))
  set b : ℝ := δ / 2
  have hb_pos : 0 < b := by positivity
  have hb_lt : b < δ := by simp only [b]; linarith
  have hb_mem : b ∈ Metric.ball (0 : ℝ) δ ∩ Ioi 0 :=
    ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hb_pos]; exact hb_lt, hb_pos⟩
  have hb_le : f b ≤ f 0 := (hδ_sub hb_mem).2.1
  have hcont : ContinuousOn f (Icc 0 b) := fun x hx ↦
    (hf x (by
      have hb_in : b ∈ Ioo (-r) r := (hδ_sub hb_mem).2.2
      exact ⟨by linarith [hx.1], lt_of_le_of_lt hx.2 hb_in.2⟩)).continuousAt.continuousWithinAt
  have hdiff : ∀ x ∈ Ioo 0 b, HasDerivAt f (f' x) x := fun x hx ↦
    hf x ⟨by linarith [hx.1], lt_of_lt_of_le hx.2 ((hδ_sub hb_mem).2.2).2.le⟩
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hb_pos hcont hdiff
  have hc_mem : c ∈ Metric.ball (0 : ℝ) δ ∩ Ioi 0 :=
    ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hc.1]; linarith [hc.2], hc.1⟩
  have hfc_pos : 0 < f' c := (hδ_sub hc_mem).1
  rw [hslope] at hfc_pos
  have : 0 < f b - f 0 := (div_pos_iff_of_pos_right (by linarith)).mp hfc_pos
  linarith

/-- **Hyperbolic maximum principle**: any solution `f : ℍ → ℂ` to `SatisfiesSlicePDE` whose
modulus attains a global maximum at some point $\tau_0 \in \mathbb{H}$ vanishes identically. -/
public theorem eq_zero_of_satisfiesSlicePDE_of_norm_le {f : ℍ → ℂ}
    (hpde : ∀ τ₀ : ℍ, SatisfiesSlicePDE f τ₀)
    {τ₀ : ℍ} (hmax : ∀ z : ℍ, ‖f z‖ ≤ ‖f τ₀‖) :
    ∀ z : ℍ, f z = 0 := by
  have hτ₀_zero : f τ₀ = 0 := by
    by_contra hne
    have hτ₀_pos : 0 < ‖f τ₀‖ := norm_pos_iff.mpr hne
    set α : ℂ := starRingEnd ℂ (f τ₀)
    have hmul : α * f τ₀ = ((‖f τ₀‖ ^ 2 : ℝ) : ℂ) := by
      rw [show α = starRingEnd ℂ (f τ₀) from rfl, Complex.conj_mul']; push_cast; rfl
    obtain ⟨fx, fy, fxx, fyy, hfx, hfxx, hfy, hfyy, hpde0⟩ :=
      satisfiesSlicePDE_const_mul α (hpde τ₀)
    have hu_max : ∀ z : ℍ, (α * f z).re ≤ (α * f τ₀).re := fun z ↦ by
      have h0 : (α * f τ₀).re = ‖f τ₀‖ ^ 2 := by rw [hmul, Complex.ofReal_re]
      rw [h0]
      calc (α * f z).re ≤ |((α * f z).re)| := le_abs_self _
        _ ≤ ‖α * f z‖ := Complex.abs_re_le_norm _
        _ = ‖f τ₀‖ * ‖f z‖ := by simp [α]
        _ ≤ ‖f τ₀‖ * ‖f τ₀‖ := mul_le_mul_of_nonneg_left (hmax z) (norm_nonneg _)
        _ = ‖f τ₀‖ ^ 2 := (sq _).symm
    have hre_fxx : fxx.re ≤ 0 := by
      refine second_deriv_nonpos_of_isLocalMax (by linarith [τ₀.im_pos] : 0 < τ₀.im / 2)
        (Filter.Eventually.of_forall fun s ↦ by
          dsimp only [Function.comp_apply, Complex.reCLM_apply]
          simpa only [Complex.ofReal_zero, add_zero, UpperHalfPlane.ofComplex_apply] using
            hu_max (UpperHalfPlane.ofComplex ((τ₀ : ℂ) + (s : ℂ))))
        (fun t ht ↦ Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
          (hfx t ⟨by linarith [ht.1], ht.2⟩))
        (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hfxx)
    have hre_fyy : fyy.re ≤ 0 := by
      refine second_deriv_nonpos_of_isLocalMax (by linarith [τ₀.im_pos] : 0 < τ₀.im / 2)
        (Filter.Eventually.of_forall fun s ↦ by
          dsimp only [Function.comp_apply, Complex.reCLM_apply]
          simpa only [Complex.ofReal_zero, mul_zero, add_zero, UpperHalfPlane.ofComplex_apply] using
            hu_max (UpperHalfPlane.ofComplex ((τ₀ : ℂ) + Complex.I * (s : ℂ))))
        (fun t ht ↦ Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
          (hfy t ⟨by linarith [ht.1], ht.2⟩))
        (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hfyy)
    have hpde_re := congrArg Complex.re hpde0
    have hreal_rhs : ((2 / ((τ₀.im : ℂ) ^ 2)) * (α * f τ₀)).re = (2 / τ₀.im ^ 2) * ‖f τ₀‖ ^ 2 := by
      rw [hmul, show (2 : ℂ) / ((τ₀.im : ℂ) ^ 2) = (((2 : ℝ) / τ₀.im ^ 2 : ℝ) : ℂ) by
        push_cast; rfl, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [Complex.add_re, hreal_rhs] at hpde_re
    have hpos_rhs : 0 < (2 / τ₀.im ^ 2) * ‖f τ₀‖ ^ 2 := by positivity
    linarith
  intro z
  have hz_le : ‖f z‖ ≤ 0 := (hmax z).trans (by rw [hτ₀_zero, norm_zero])
  exact norm_le_zero_iff.mp hz_le

/-- A continuous solution `f : ℍ → ℂ` to `SatisfiesSlicePDE` that decays to $0$ as
$\mathrm{Im}\,\tau \to \infty$ and whose modulus reduces everywhere to a vertical half-strip
$[0, 1] \times [y_0, \infty)$ ($y_0 > 0$) vanishes identically on `ℍ`. -/
public theorem eq_zero_of_satisfiesSlicePDE_of_strip_reduction {f : ℍ → ℂ}
    (hcont : Continuous f) (hpde : ∀ τ₀ : ℍ, SatisfiesSlicePDE f τ₀)
    (htend : Tendsto f atImInfty (𝓝 0)) {y₀ : ℝ} (hy₀ : 0 < y₀)
    (hbox : ∀ τ : ℍ, ∃ w : ℍ, 0 ≤ w.re ∧ w.re ≤ 1 ∧ y₀ ≤ w.im ∧ ‖f τ‖ ≤ ‖f w‖) :
    ∀ τ : ℍ, f τ = 0 := by
  intro τ
  by_contra hne
  set ε : ℝ := ‖f τ‖ / 2
  have hε : 0 < ε := by positivity [norm_pos_iff.mpr hne]
  have hev : {x : ℍ | dist (f x) 0 < ε} ∈ atImInfty :=
    htend.eventually (Metric.ball_mem_nhds (0 : ℂ) hε)
  rw [UpperHalfPlane.atImInfty_mem] at hev
  obtain ⟨Y₀, hY₀⟩ := hev
  set Y : ℝ := max Y₀ y₀
  have hy₀Y : y₀ ≤ Y := le_max_right _ _
  have hY_im : ∀ w : ℍ, Y ≤ w.im → ‖f w‖ < ε := fun w hw ↦ by
    have := hY₀ w (le_trans (le_max_left _ _) hw)
    simpa [Metric.mem_ball, dist_zero_right] using this
  let boxMap : ℝ × ℝ → ℍ := fun p ↦ UpperHalfPlane.ofComplex ((p.1 : ℂ) + Complex.I * (p.2 : ℂ))
  set R : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc y₀ Y
  have hR_compact : IsCompact R := isCompact_Icc.prod isCompact_Icc
  have hR_nonempty : R.Nonempty := ⟨(0, y₀), ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, hy₀Y⟩⟩
  have hbox_cont : ContinuousOn boxMap R := by
    rw [UpperHalfPlane.isOpenEmbedding_coe.isInducing.continuousOn_iff]
    refine (Continuous.continuousOn (by fun_prop :
      Continuous fun p : ℝ × ℝ ↦ (p.1 : ℂ) + Complex.I * (p.2 : ℂ))).congr fun p hp ↦ ?_
    have him : 0 < ((p.1 : ℂ) + Complex.I * (p.2 : ℂ)).im := by
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, zero_mul, one_mul, zero_add]
      linarith [hp.2.1]
    change (UpperHalfPlane.ofComplex ((p.1 : ℂ) + Complex.I * (p.2 : ℂ)) : ℂ) =
      (p.1 : ℂ) + Complex.I * (p.2 : ℂ)
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos him]
  set K : Set ℍ := boxMap '' R
  have hK_compact : IsCompact K := hR_compact.image_of_continuousOn hbox_cont
  have hK_nonempty : K.Nonempty := hR_nonempty.image boxMap
  obtain ⟨τ₀, _, hτ₀_max⟩ := hK_compact.exists_isMaxOn hK_nonempty hcont.norm.continuousOn
  have hmemK : ∀ u : ℍ, 0 ≤ u.re → u.re ≤ 1 → y₀ ≤ u.im → u.im ≤ Y → u ∈ K :=
    fun u hu0 hu1 hu_im huY ↦ by
      refine ⟨(u.re, u.im), ⟨⟨hu0, hu1⟩, ⟨hu_im, huY⟩⟩, ?_⟩
      ext
      have him : 0 < ((u.re : ℂ) + Complex.I * (u.im : ℂ)).im := by
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, zero_mul, one_mul, zero_add]
        exact u.im_pos
      change (UpperHalfPlane.ofComplex ((u.re : ℂ) + Complex.I * (u.im : ℂ)) : ℂ) = (u : ℂ)
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos him]
      change (u.re : ℂ) + Complex.I * (u.im : ℂ) = (u : ℂ)
      rw [mul_comm Complex.I]
      exact Complex.re_add_im (u : ℂ)
  have hmax_all : ∀ z : ℍ, ‖f z‖ ≤ ‖f τ₀‖ := by
    intro z
    obtain ⟨w, hw0, hw1, hw_im, hw_norm⟩ := hbox z
    by_cases hwY : w.im ≤ Y
    · exact hw_norm.trans (hτ₀_max (hmemK w hw0 hw1 hw_im hwY))
    · have hw_lt : ‖f w‖ < ε := hY_im w (le_of_not_ge hwY)
      obtain ⟨w₁, hw₁0, hw₁1, hw₁_im, hw₁_norm⟩ := hbox τ
      have hw₁_le_Y : w₁.im ≤ Y := by
        by_contra hgt
        have hlt := hY_im w₁ (le_of_not_ge hgt)
        linarith [show ε = ‖f τ‖ / 2 from rfl]
      have hτ₀_ge : ‖f τ‖ ≤ ‖f τ₀‖ :=
        hw₁_norm.trans (hτ₀_max (hmemK w₁ hw₁0 hw₁1 hw₁_im hw₁_le_Y))
      linarith [show ε = ‖f τ‖ / 2 from rfl]
  exact hne (eq_zero_of_satisfiesSlicePDE_of_norm_le hpde hmax_all τ)

/-- Every point in the standard $\mathrm{SL}_2(\mathbb{Z})$ fundamental domain satisfies
$\mathrm{Im}\,z \ge \sqrt{3}/2$. -/
public theorem sqrt_three_div_two_le_im_of_mem_fd {z : ℍ} (hz : z ∈ ModularGroup.fd) :
    Real.sqrt 3 / 2 ≤ z.im := by
  have hns : 1 ≤ Complex.normSq (z : ℂ) := hz.1
  have hre : |z.re| ≤ 1 / 2 := hz.2
  have hre2 : z.re ^ 2 ≤ 1 / 4 := by rw [← sq_abs]; nlinarith [abs_nonneg z.re]
  have him2 : 3 / 4 ≤ z.im ^ 2 := by
    rw [Complex.normSq_apply] at hns
    change 1 ≤ z.re * z.re + z.im * z.im at hns
    nlinarith
  have hsq : (Real.sqrt 3 / 2) ^ 2 ≤ z.im ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num; exact him2
  nlinarith [z.im_pos, Real.sqrt_nonneg 3]

/-- Vanishing criterion for continuous $T$-invariant solutions to `SatisfiesSlicePDE` decaying at
$i\infty$ whose modulus on every $\mathrm{SL}_2(\mathbb{Z})$-translate of the standard fundamental
domain reduces to height $\ge y_0 > 0$. -/
public theorem eq_zero_of_satisfiesSlicePDE_of_fd_cusps {f : ℍ → ℂ}
    (hcont : Continuous f) (hpde : ∀ τ₀ : ℍ, SatisfiesSlicePDE f τ₀)
    (htend : Tendsto f atImInfty (𝓝 0))
    (hT : ∀ (k : ℤ) (τ : ℍ), ‖f (ModularGroup.T ^ k • τ)‖ = ‖f τ‖)
    {y₀ : ℝ} (hy₀ : 0 < y₀)
    (hred : ∀ (g : SL(2, ℤ)) (z : ℍ), Real.sqrt 3 / 2 ≤ z.im →
      ∃ w₀ : ℍ, y₀ ≤ w₀.im ∧ ‖f (g • z)‖ = ‖f w₀‖) :
    ∀ τ : ℍ, f τ = 0 := by
  refine eq_zero_of_satisfiesSlicePDE_of_strip_reduction hcont hpde htend hy₀ fun τ ↦ ?_
  obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd τ
  set z : ℍ := g • τ
  have hτ_eq : τ = g⁻¹ • z := (inv_smul_smul g τ).symm
  obtain ⟨w₀, hw₀_im, hw₀_norm⟩ := hred g⁻¹ z (sqrt_three_div_two_le_im_of_mem_fd hg)
  rw [← hτ_eq] at hw₀_norm
  set k : ℤ := -Int.floor w₀.re
  set w : ℍ := ModularGroup.T ^ k • w₀
  have hw_coe : (w : ℂ) = (k : ℝ) + (w₀ : ℂ) := by
    change ((ModularGroup.T ^ k • w₀ : ℍ) : ℂ) = (k : ℝ) + (w₀ : ℂ)
    rw [UpperHalfPlane.modular_T_zpow_smul, UpperHalfPlane.coe_vadd]
  have hw_re : w.re = w₀.re - (Int.floor w₀.re : ℝ) := by
    have hre := congrArg Complex.re hw_coe
    change w.re = ((k : ℝ) : ℂ).re + w₀.re at hre
    rw [Complex.ofReal_re] at hre
    simp only [k, Int.cast_neg] at hre; linarith
  have hw_im : w.im = w₀.im := by
    have him := congrArg Complex.im hw_coe
    change w.im = ((k : ℝ) : ℂ).im + w₀.im at him
    rw [Complex.ofReal_im, zero_add] at him; exact him
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · rw [hw_re]; linarith [Int.floor_le w₀.re]
  · rw [hw_re]; linarith [Int.lt_floor_add_one w₀.re]
  · rw [hw_im]; exact hw₀_im
  · rw [hw₀_norm, ← hT k w₀]

end PaperLib.MaassPoincare
