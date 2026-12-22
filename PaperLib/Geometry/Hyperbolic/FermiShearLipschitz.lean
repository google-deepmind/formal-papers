module

public import PaperLib.Topology.SurfaceMappingClass.BoundaryHalfPlanes
public import PaperLib.Topology.SurfaceMappingClass.BoundaryOrientation
public import PaperLib.Topology.SurfaceMappingClass.HyperbolicCollar

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Between
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Action

/-!
# Fermi Collar Shears, Local-to-Global Lipschitz Bounds, and Boundary Orientation

This module develops explicit hyperbolic metric formulas in Fermi coordinates on the upper half
plane `ℍ`, constructs a symmetric piecewise-linear collar shear homeomorphism `fermiCollarShear`
interpolating between the identity on one side of a geodesic and a hyperbolic twist shear on the
other, proves a local-to-global Lipschitz criterion on `ℍ`, establishes real-part monotonicity of
right-half-plane twist shears, and proves an orientation-preserving criterion for boundary
homeomorphisms of `OnePoint ℝ` fixing `0` and `∞`.

All results are proved under standard Lean axioms.

## References

* Greg McShane, *Geodesic intersections and isoxial Fuchsian groups*, arXiv:1709.08958 (2017)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped UpperHalfPlane Real Topology MatrixGroups
open Matrix.SpecialLinearGroup OnePoint UpperHalfPlane

namespace PaperLib.UpperHalfPlane

/-! ### 1. Fermi coordinate formulas and hyperbolic distances -/

private theorem fermiCoord_mul_left_aux (k h : PSL(2, ℝ)) (t r : ℝ) :
    TauCeti.UpperHalfPlane.fermiCoord (k * h) (t, r) =
      k • TauCeti.UpperHalfPlane.fermiCoord h (t, r) := by
  rw [TauCeti.UpperHalfPlane.fermiCoord_apply, TauCeti.UpperHalfPlane.fermiCoord_apply, mul_smul]

private theorem fermiCoord_mul_dilation_aux (h : PSL(2, ℝ)) (τ t r : ℝ) :
    TauCeti.UpperHalfPlane.fermiCoord (h * ↑(Matrix.SpecialLinearGroup.dilation τ)) (t, r) =
      TauCeti.UpperHalfPlane.fermiCoord h (t + τ, r) := by
  rw [TauCeti.UpperHalfPlane.fermiCoord_add_fst, TauCeti.UpperHalfPlane.fermiCoord_apply,
    TauCeti.UpperHalfPlane.fermiCoord_apply, mul_assoc, mul_smul, mul_smul, mul_smul,
    inv_smul_smul]

private theorem fermiImag_normSq_and_im (t r : ℝ) :
    Complex.normSq ((TauCeti.UpperHalfPlane.fermiImag (t, r) : ℍ) : ℂ) = Real.exp (2 * t) ∧
      (TauCeti.UpperHalfPlane.fermiImag (t, r)).im = Real.exp t / Real.cosh r := by
  set z := TauCeti.UpperHalfPlane.fermiImag (t, r)
  have hy : 0 < z.im := UpperHalfPlane.im_pos z
  have hN_pos : 0 < Complex.normSq (z : ℂ) := by
    rw [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]; nlinarith
  have hcosh_eq : ∀ s : ℝ,
      Real.cosh (t - s) * Real.cosh r =
        (Complex.normSq (z : ℂ) + Real.exp (2 * s)) / (2 * z.im * Real.exp s) := by
    intro s
    have h1 := TauCeti.UpperHalfPlane.cosh_dist_fermiCoord_geodesicLine 1 t r s
    rw [TauCeti.UpperHalfPlane.fermiCoord_apply, one_smul] at h1
    change Real.cosh (dist z (TauCeti.UpperHalfPlane.geodesicLine 1 s)) = _ at h1
    have hg_re : (TauCeti.UpperHalfPlane.geodesicLine 1 s).re = 0 := by
      rw [TauCeti.UpperHalfPlane.geodesicLine_one_apply]; rfl
    have hg_im : (TauCeti.UpperHalfPlane.geodesicLine 1 s).im = Real.exp s := by
      rw [TauCeti.UpperHalfPlane.geodesicLine_one_apply]; rfl
    rw [← h1, UpperHalfPlane.cosh_dist, Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im,
      hg_re, hg_im, sub_zero]
    have h2s : Real.exp (2 * s) = Real.exp s * Real.exp s := by
      rw [show (2 : ℝ) * s = s + s by ring, Real.exp_add]
    have hN : Complex.normSq (z : ℂ) = z.re * z.re + z.im * z.im := by
      rw [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
    rw [h2s, hN]
    field_simp [hy.ne', (Real.exp_pos s).ne']
    ring
  set s₀ : ℝ := Real.log (Complex.normSq (z : ℂ)) / 2
  have hexp2s₀ : Real.exp (2 * s₀) = Complex.normSq (z : ℂ) := by
    rw [show 2 * s₀ = Real.log (Complex.normSq (z : ℂ)) by dsimp [s₀]; ring,
      Real.exp_log hN_pos]
  have hrewrite : ∀ s : ℝ,
      Real.cosh (t - s) * Real.cosh r = (Real.exp s₀ / z.im) * Real.cosh (s₀ - s) := by
    intro s
    rw [hcosh_eq s, ← hexp2s₀, Real.cosh_eq, Real.exp_sub,
      show -(s₀ - s) = s - s₀ by ring, Real.exp_sub,
      show (2 : ℝ) * s₀ = s₀ + s₀ by ring, Real.exp_add,
      show (2 : ℝ) * s = s + s by ring, Real.exp_add]
    have hs₀ : Real.exp s₀ ≠ 0 := (Real.exp_pos s₀).ne'
    have hs : Real.exp s ≠ 0 := (Real.exp_pos s).ne'
    field_simp [hy.ne', hs₀, hs]
  have hAtT : Real.cosh r = (Real.exp s₀ / z.im) * Real.cosh (s₀ - t) := by
    simpa [sub_self, Real.cosh_zero] using hrewrite t
  have hAtS₀ : Real.cosh (t - s₀) * Real.cosh r = Real.exp s₀ / z.im := by
    simpa [sub_self, Real.cosh_zero] using hrewrite s₀
  have hratio_le : Real.exp s₀ / z.im ≤ Real.cosh r := by
    have h1 : 1 ≤ Real.cosh (s₀ - t) := Real.one_le_cosh (s₀ - t)
    have hpos : 0 ≤ Real.exp s₀ / z.im := by positivity
    nlinarith
  have hcosh_le1 : Real.cosh (t - s₀) ≤ 1 := by
    have hcr : 0 < Real.cosh r := Real.cosh_pos r
    nlinarith
  have ht_eq : s₀ = t := by
    have habs : |t - s₀| ≤ 0 := by
      have := Real.cosh_le_cosh.mp (hcosh_le1.trans_eq Real.cosh_zero.symm)
      simpa using this
    linarith [abs_nonpos_iff.mp habs]
  refine ⟨?_, ?_⟩
  · rw [← hexp2s₀, ht_eq]
  · rw [ht_eq, sub_self, Real.cosh_zero, mul_one] at hAtT
    exact eq_div_of_mul_eq (Real.cosh_pos r).ne' (by
      rw [hAtT, mul_div_cancel₀ _ hy.ne'])

/-- Exact imaginary part of the standard Fermi coordinate `fermiImag (t, r)`. -/
theorem fermiImag_im (t r : ℝ) :
    (TauCeti.UpperHalfPlane.fermiImag (t, r)).im = Real.exp t / Real.cosh r :=
  (fermiImag_normSq_and_im t r).2

/-- Exact real part of the standard Fermi coordinate `fermiImag (t, r)`. -/
theorem fermiImag_re (t r : ℝ) :
    (TauCeti.UpperHalfPlane.fermiImag (t, r)).re = -Real.exp t * Real.tanh r := by
  set z := TauCeti.UpperHalfPlane.fermiImag (t, r)
  obtain ⟨hN, him⟩ := fermiImag_normSq_and_im t r
  have hsq : z.re ^ 2 = (Real.exp t * Real.tanh r) ^ 2 := by
    have hN' : z.re ^ 2 + z.im ^ 2 = Real.exp t ^ 2 := by
      simpa [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, sq,
        show (2 : ℝ) * t = t + t by ring, Real.exp_add] using hN
    have hch : Real.cosh r ≠ 0 := (Real.cosh_pos r).ne'
    have hcs := Real.cosh_sq_sub_sinh_sq r
    rw [Real.tanh_eq_sinh_div_cosh]
    have him' : z.im * Real.cosh r = Real.exp t := by
      rw [him, div_mul_cancel₀ _ hch]
    have him2 : z.im ^ 2 * Real.cosh r ^ 2 = Real.exp t ^ 2 := by
      calc z.im ^ 2 * Real.cosh r ^ 2 = (z.im * Real.cosh r) ^ 2 := by ring
        _ = Real.exp t ^ 2 := by rw [him']
    field_simp [hch]
    nlinarith
  rcases lt_trichotomy r 0 with hr_neg | rfl | hr_pos
  · have hnotleft : z ∉ TauCeti.UpperHalfPlane.leftHalfPlane 1 := by
      have hiff := TauCeti.UpperHalfPlane.fermiCoord_mem_leftHalfPlane_iff 1 t r
      rw [TauCeti.UpperHalfPlane.fermiCoord_apply, one_smul] at hiff
      intro hl
      linarith [hiff.mp hl]
    have hnotgeo : z ∉ Set.range (TauCeti.UpperHalfPlane.geodesicLine 1) := by
      intro hmem
      have hinf := TauCeti.UpperHalfPlane.infDist_fermiCoord_range_geodesicLine 1 t r
      rw [TauCeti.UpperHalfPlane.fermiCoord_apply, one_smul] at hinf
      have hzero : Metric.infDist z (Set.range (TauCeti.UpperHalfPlane.geodesicLine 1)) = 0 :=
        Metric.infDist_zero_of_mem hmem
      have : |r| = 0 := hinf.symm.trans hzero
      linarith [abs_eq_zero.mp this]
    have hright : z ∈ TauCeti.UpperHalfPlane.rightHalfPlane 1 := by
      have huniv :=
        TauCeti.UpperHalfPlane.rightHalfPlane_union_range_geodesicLine_union_leftHalfPlane 1
      have hmem : z ∈ TauCeti.UpperHalfPlane.rightHalfPlane 1 ∪
          Set.range (TauCeti.UpperHalfPlane.geodesicLine 1) ∪
          TauCeti.UpperHalfPlane.leftHalfPlane 1 := by rw [huniv]; trivial
      rcases hmem with (hr | hg) | hl
      · exact hr
      · exact (hnotgeo hg).elim
      · exact (hnotleft hl).elim
    rw [TauCeti.UpperHalfPlane.rightHalfPlane_one] at hright
    have hzre_pos : 0 < z.re := hright
    have htanh_neg : Real.tanh r < 0 := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_neg_of_neg_of_pos (Real.sinh_neg_iff.mpr hr_neg) (Real.cosh_pos r)
    have hrhs_pos : 0 < -Real.exp t * Real.tanh r :=
      mul_pos_of_neg_of_neg (neg_lt_zero.mpr (Real.exp_pos t)) htanh_neg
    nlinarith [sq_nonneg (z.re - (-Real.exp t * Real.tanh r))]
  · simp only [Real.tanh_zero, mul_zero] at hsq ⊢
    nlinarith
  · have hleft : z ∈ TauCeti.UpperHalfPlane.leftHalfPlane 1 := by
      have hiff := TauCeti.UpperHalfPlane.fermiCoord_mem_leftHalfPlane_iff 1 t r
      rw [TauCeti.UpperHalfPlane.fermiCoord_apply, one_smul] at hiff
      exact hiff.mpr hr_pos
    rw [TauCeti.UpperHalfPlane.leftHalfPlane_one] at hleft
    have hzre_neg : z.re < 0 := hleft
    have htanh_pos : 0 < Real.tanh r := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_pos (Real.sinh_pos_iff.mpr hr_pos) (Real.cosh_pos r)
    have hrhs_neg : -Real.exp t * Real.tanh r < 0 :=
      mul_neg_of_neg_of_pos (neg_lt_zero.mpr (Real.exp_pos t)) htanh_pos
    nlinarith [sq_nonneg (z.re - (-Real.exp t * Real.tanh r))]

private theorem pslS_smul_fermiImag (t r : ℝ) :
    TauCeti.pslS • TauCeti.UpperHalfPlane.fermiImag (t, r) =
      TauCeti.UpperHalfPlane.fermiImag (-t, -r) := by
  set z := TauCeti.UpperHalfPlane.fermiImag (t, r)
  have hN : Complex.normSq (z : ℂ) = Real.exp (2 * t) := (fermiImag_normSq_and_im t r).1
  have hexp2 : Real.exp (2 * t) = Real.exp t * Real.exp t := by
    rw [show (2 : ℝ) * t = t + t by ring, Real.exp_add]
  have hS : ((TauCeti.pslS • z : ℍ) : ℂ) = -(z : ℂ)⁻¹ := by
    rw [TauCeti.UpperHalfPlane.pslS_smul, UpperHalfPlane.modular_S_smul]
    simp only [inv_neg]
  apply UpperHalfPlane.ext
  apply Complex.ext
  · rw [UpperHalfPlane.coe_re, TauCeti.UpperHalfPlane.re_pslS_smul, hN, hexp2,
      UpperHalfPlane.coe_re, fermiImag_re, fermiImag_re, Real.tanh_neg, Real.exp_neg]
    have hpos : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
    field_simp [hpos]
  · have him : (TauCeti.pslS • z : ℍ).im = z.im / Complex.normSq (z : ℂ) := by
      rw [← UpperHalfPlane.coe_im, hS, Complex.neg_im, Complex.inv_im, neg_div, neg_neg,
        UpperHalfPlane.coe_im]
    rw [UpperHalfPlane.coe_im, him, hN, hexp2, UpperHalfPlane.coe_im, fermiImag_im, fermiImag_im,
      Real.cosh_neg, Real.exp_neg]
    have hpos : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
    have hch : Real.cosh r ≠ 0 := (Real.cosh_pos r).ne'
    field_simp [hpos, hch]

/-- Reversing the orientation of a geodesic axis by `pslS` negates both Fermi coordinates. -/
theorem fermiCoord_mul_pslS (h : PSL(2, ℝ)) (t r : ℝ) :
    TauCeti.UpperHalfPlane.fermiCoord (h * TauCeti.pslS) (t, r) =
      TauCeti.UpperHalfPlane.fermiCoord h (-t, -r) := by
  rw [TauCeti.UpperHalfPlane.fermiCoord_apply, mul_smul, pslS_smul_fermiImag,
    TauCeti.UpperHalfPlane.fermiCoord_apply]

/-- Hyperbolic cosine distance formula in standard Fermi coordinates. -/
theorem cosh_dist_fermiImag (u₁ s₁ u₂ s₂ : ℝ) :
    Real.cosh (dist (TauCeti.UpperHalfPlane.fermiImag (u₁, s₁))
        (TauCeti.UpperHalfPlane.fermiImag (u₂, s₂))) =
      Real.cosh (u₁ - u₂) * Real.cosh s₁ * Real.cosh s₂ -
        Real.sinh s₁ * Real.sinh s₂ := by
  set z₁ := TauCeti.UpperHalfPlane.fermiImag (u₁, s₁)
  set z₂ := TauCeti.UpperHalfPlane.fermiImag (u₂, s₂)
  rw [UpperHalfPlane.cosh_dist, Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
  have hy₁ : 0 < z₁.im := UpperHalfPlane.im_pos z₁
  have hy₂ : 0 < z₂.im := UpperHalfPlane.im_pos z₂
  have hN₁ : z₁.re * z₁.re + z₁.im * z₁.im = Real.exp u₁ * Real.exp u₁ := by
    have hN := (fermiImag_normSq_and_im u₁ s₁).1
    rw [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im,
      show (2 : ℝ) * u₁ = u₁ + u₁ by ring, Real.exp_add] at hN
    exact hN
  have hN₂ : z₂.re * z₂.re + z₂.im * z₂.im = Real.exp u₂ * Real.exp u₂ := by
    have hN := (fermiImag_normSq_and_im u₂ s₂).1
    rw [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im,
      show (2 : ℝ) * u₂ = u₂ + u₂ by ring, Real.exp_add] at hN
    exact hN
  have hre₁ : z₁.re = -Real.sinh s₁ * z₁.im := by
    rw [fermiImag_re, fermiImag_im, Real.tanh_eq_sinh_div_cosh]
    ring
  have hre₂ : z₂.re = -Real.sinh s₂ * z₂.im := by
    rw [fermiImag_re, fermiImag_im, Real.tanh_eq_sinh_div_cosh]
    ring
  have hstep :
      1 + ((z₁.re - z₂.re) * (z₁.re - z₂.re) + (z₁.im - z₂.im) * (z₁.im - z₂.im)) /
        (2 * z₁.im * z₂.im) =
      (Real.exp u₁ * Real.exp u₁ + Real.exp u₂ * Real.exp u₂) / (2 * z₁.im * z₂.im) -
        Real.sinh s₁ * Real.sinh s₂ := by
    have hden : 2 * z₁.im * z₂.im ≠ 0 := by positivity
    field_simp [hden]
    linear_combination hN₁ + hN₂ - 2 * z₂.re * hre₁ + 2 * Real.sinh s₁ * z₁.im * hre₂
  rw [hstep, fermiImag_im, fermiImag_im, Real.cosh_eq (u₁ - u₂), Real.exp_sub,
    show -(u₁ - u₂) = u₂ - u₁ by ring, Real.exp_sub]
  have he₁ : Real.exp u₁ ≠ 0 := (Real.exp_pos u₁).ne'
  have he₂ : Real.exp u₂ ≠ 0 := (Real.exp_pos u₂).ne'
  have hc₁ : Real.cosh s₁ ≠ 0 := (Real.cosh_pos s₁).ne'
  have hc₂ : Real.cosh s₂ ≠ 0 := (Real.cosh_pos s₂).ne'
  field_simp [he₁, he₂, hc₁, hc₂]

/-- The transverse Fermi coordinate is 1-Lipschitz with respect to hyperbolic distance. -/
theorem abs_sub_le_dist_fermiImag (u₁ s₁ u₂ s₂ : ℝ) :
    |s₁ - s₂| ≤ dist (TauCeti.UpperHalfPlane.fermiImag (u₁, s₁))
      (TauCeti.UpperHalfPlane.fermiImag (u₂, s₂)) := by
  have hle : Real.cosh (s₁ - s₂) ≤
      Real.cosh (dist (TauCeti.UpperHalfPlane.fermiImag (u₁, s₁))
        (TauCeti.UpperHalfPlane.fermiImag (u₂, s₂))) := by
    rw [cosh_dist_fermiImag, Real.cosh_sub]
    have h1 : 1 ≤ Real.cosh (u₁ - u₂) := Real.one_le_cosh (u₁ - u₂)
    have hpos : 0 ≤ Real.cosh s₁ * Real.cosh s₂ :=
      mul_nonneg (Real.cosh_pos s₁).le (Real.cosh_pos s₂).le
    nlinarith
  have habs := Real.cosh_le_cosh.mp hle
  rwa [abs_of_nonneg dist_nonneg] at habs

private theorem mul_sinh_le_sinh_mul {c x : ℝ} (hc : 1 ≤ c) (hx : 0 ≤ x) :
    c * Real.sinh x ≤ Real.sinh (c * x) := by
  let g : ℝ → ℝ := fun t ↦ Real.sinh (c * t) - c * Real.sinh t
  have hderiv : ∀ t : ℝ, HasDerivAt g (c * (Real.cosh (c * t) - Real.cosh t)) t := by
    intro t
    have hmul : HasDerivAt (fun u : ℝ ↦ c * u) c t := by
      simpa using (hasDerivAt_id t).const_mul c
    have h1 : HasDerivAt (fun u : ℝ ↦ Real.sinh (c * u)) (Real.cosh (c * t) * c) t :=
      (Real.hasDerivAt_sinh (c * t)).comp t hmul
    have h2 : HasDerivAt (fun u : ℝ ↦ c * Real.sinh u) (c * Real.cosh t) t :=
      (Real.hasDerivAt_sinh t).const_mul c
    convert h1.sub h2 using 1
    ring
  have hmono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    · exact ((Real.continuous_sinh.comp (continuous_const.mul continuous_id)).sub
        (continuous_const.mul Real.continuous_sinh)).continuousOn
    · intro t _
      exact (hderiv t).hasDerivWithinAt
    · intro t ht
      have ht0 : 0 ≤ t := (interior_subset ht : 0 ≤ t)
      have hct : t ≤ c * t := by nlinarith
      have hch : Real.cosh t ≤ Real.cosh (c * t) := by
        rw [Real.cosh_le_cosh, abs_of_nonneg ht0, abs_of_nonneg (by linarith)]
        exact hct
      exact mul_nonneg (by linarith) (sub_nonneg.mpr hch)
  have hg0 : g 0 ≤ g x := hmono (Set.mem_Ici.mpr le_rfl) hx hx
  dsimp only [g] at hg0
  simp only [mul_zero, Real.sinh_zero, sub_zero] at hg0
  linarith

/-- Hyperbolic distance bound along a constant-radius equidistant curve in Fermi coordinates. -/
theorem dist_fermiImag_same_snd_le (u₁ u₂ s : ℝ) :
    dist (TauCeti.UpperHalfPlane.fermiImag (u₁, s))
        (TauCeti.UpperHalfPlane.fermiImag (u₂, s)) ≤
      Real.cosh s * |u₁ - u₂| := by
  set d := dist (TauCeti.UpperHalfPlane.fermiImag (u₁, s))
    (TauCeti.UpperHalfPlane.fermiImag (u₂, s))
  have hd : 0 ≤ d := dist_nonneg
  have hcosh : Real.cosh d - 1 = (Real.cosh (u₁ - u₂) - 1) * Real.cosh s ^ 2 := by
    have h := cosh_dist_fermiImag u₁ s u₂ s
    change Real.cosh d = _ at h
    have hsq := Real.cosh_sq_sub_sinh_sq s
    nlinarith
  have hdouble : ∀ y : ℝ, Real.cosh y - 1 = 2 * Real.sinh (y / 2) ^ 2 := by
    intro y
    have h1 : Real.cosh y = Real.cosh (y / 2 + y / 2) := by ring_nf
    rw [h1, Real.cosh_add, ← sq, ← sq]
    have hsq := Real.cosh_sq_sub_sinh_sq (y / 2)
    linarith
  have hsinh_sq : Real.sinh (d / 2) ^ 2 = (Real.cosh s * Real.sinh (|u₁ - u₂| / 2)) ^ 2 := by
    have h1 := hdouble d
    have h2 := hdouble (u₁ - u₂)
    have habs : Real.sinh (|u₁ - u₂| / 2) ^ 2 = Real.sinh ((u₁ - u₂) / 2) ^ 2 := by
      rcases le_total 0 (u₁ - u₂) with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, neg_div, Real.sinh_neg, neg_sq]
    nlinarith
  have hnn1 : 0 ≤ Real.sinh (d / 2) := Real.sinh_nonneg_iff.mpr (by linarith)
  have hnn2 : 0 ≤ Real.cosh s * Real.sinh (|u₁ - u₂| / 2) :=
    mul_nonneg (Real.cosh_pos s).le (Real.sinh_nonneg_iff.mpr (by positivity))
  have hsinh_eq : Real.sinh (d / 2) = Real.cosh s * Real.sinh (|u₁ - u₂| / 2) := by
    nlinarith [sq_nonneg (Real.sinh (d / 2) - Real.cosh s * Real.sinh (|u₁ - u₂| / 2))]
  have hle : Real.sinh (d / 2) ≤ Real.sinh (Real.cosh s * (|u₁ - u₂| / 2)) := by
    rw [hsinh_eq]
    exact mul_sinh_le_sinh_mul (Real.one_le_cosh s) (by positivity)
  have hhalf : d / 2 ≤ Real.cosh s * (|u₁ - u₂| / 2) := Real.sinh_le_sinh.mp hle
  linarith

/-! ### 2. Symmetric transition cutoff and Fermi collar shear -/

/-- Symmetric piecewise-linear transition cutoff equal to `1` on `(-∞, -ε]`, `0` on `[ε, ∞)`,
and linearly decreasing across `[-ε, ε]`. -/
def symmTransitionCutoff (ε s : ℝ) : ℝ :=
  max 0 (min 1 ((ε - s) / (2 * ε)))

/-- Definitional unfolding of `symmTransitionCutoff`. -/
theorem symmTransitionCutoff_def (ε s : ℝ) :
    symmTransitionCutoff ε s = max 0 (min 1 ((ε - s) / (2 * ε))) := by rfl

/-- `symmTransitionCutoff ε` is continuous in the transverse coordinate. -/
theorem continuous_symmTransitionCutoff (ε : ℝ) :
    Continuous (symmTransitionCutoff ε) := by
  unfold symmTransitionCutoff
  fun_prop

/-- `symmTransitionCutoff ε s` takes values in `[0, 1]`. -/
theorem symmTransitionCutoff_mem_Icc (ε s : ℝ) :
    symmTransitionCutoff ε s ∈ Set.Icc (0 : ℝ) 1 := by
  rw [symmTransitionCutoff_def]
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- `symmTransitionCutoff ε s = 0` for `s ≥ ε`. -/
theorem symmTransitionCutoff_of_ge {ε s : ℝ} (hε : 0 < ε) (hs : ε ≤ s) :
    symmTransitionCutoff ε s = 0 := by
  rw [symmTransitionCutoff_def]
  have hnonpos : (ε - s) / (2 * ε) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  rw [min_eq_right (by linarith), max_eq_left hnonpos]

/-- `symmTransitionCutoff ε s = 1` for `s ≤ -ε`. -/
theorem symmTransitionCutoff_of_le_neg {ε s : ℝ} (hε : 0 < ε) (hs : s ≤ -ε) :
    symmTransitionCutoff ε s = 1 := by
  rw [symmTransitionCutoff_def]
  have hge1 : 1 ≤ (ε - s) / (2 * ε) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  rw [min_eq_left hge1, max_eq_right zero_le_one]

/-- Symmetry of `symmTransitionCutoff ε` under negating the transverse coordinate. -/
theorem symmTransitionCutoff_neg {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    symmTransitionCutoff ε (-s) = 1 - symmTransitionCutoff ε s := by
  rw [symmTransitionCutoff_def, symmTransitionCutoff_def]
  have hlin : (ε - -s) / (2 * ε) = 1 - (ε - s) / (2 * ε) := by
    field_simp [hε.ne']
    ring
  rw [hlin]
  set x := (ε - s) / (2 * ε)
  rcases le_total x 0 with hx0 | hx0
  · have h1 : min 1 x = x := min_eq_right (by linarith)
    have h2 : max 0 x = 0 := max_eq_left hx0
    have h3 : min 1 (1 - x) = 1 := min_eq_left (by linarith)
    have h4 : max (0 : ℝ) 1 = 1 := max_eq_right zero_le_one
    rw [h1, h2, h3, h4]
    ring
  · rcases le_total x 1 with hx1 | hx1
    · have h1 : min 1 x = x := min_eq_right hx1
      have h2 : max 0 x = x := max_eq_right hx0
      have h3 : min 1 (1 - x) = 1 - x := min_eq_right (by linarith)
      have h4 : max 0 (1 - x) = 1 - x := max_eq_right (by linarith)
      rw [h1, h2, h3, h4]
    · have h1 : min 1 x = 1 := min_eq_left hx1
      have h2 : max (0 : ℝ) 1 = 1 := max_eq_right zero_le_one
      have h3 : min 1 (1 - x) = 1 - x := min_eq_right (by linarith)
      have h4 : max 0 (1 - x) = 0 := max_eq_left (by linarith)
      rw [h1, h2, h3, h4]
      ring

private theorem abs_clamp01_sub_le (a b : ℝ) :
    |max 0 (min 1 a) - max 0 (min 1 b)| ≤ |a - b| := by
  have hle : ∀ x y : ℝ, max 0 (min 1 x) - max 0 (min 1 y) ≤ |x - y| := by
    intro x y
    rcases le_total x 0 with hx0 | hx0
    · rw [min_eq_right (by linarith), max_eq_left hx0]
      have hy0 : 0 ≤ max 0 (min 1 y) := le_max_left _ _
      linarith [abs_nonneg (x - y)]
    · rcases le_total x 1 with hx1 | hx1
      · rw [min_eq_right hx1, max_eq_right hx0]
        rcases le_total y 0 with hy0 | hy0
        · rw [min_eq_right (by linarith), max_eq_left hy0]
          have : x - 0 ≤ x - y := by linarith
          exact this.trans (le_abs_self _)
        · rcases le_total y 1 with hy1 | hy1
          · rw [min_eq_right hy1, max_eq_right hy0]
            exact le_abs_self _
          · rw [min_eq_left hy1, max_eq_right zero_le_one]
            linarith [abs_nonneg (x - y)]
      · rw [min_eq_left hx1, max_eq_right zero_le_one]
        rcases le_total y 0 with hy0 | hy0
        · rw [min_eq_right (by linarith), max_eq_left hy0]
          have : 1 - 0 ≤ x - y := by linarith
          exact this.trans (le_abs_self _)
        · rcases le_total y 1 with hy1 | hy1
          · rw [min_eq_right hy1, max_eq_right hy0]
            have : 1 - y ≤ x - y := by linarith
            exact this.trans (le_abs_self _)
          · rw [min_eq_left hy1, max_eq_right zero_le_one]
            linarith [abs_nonneg (x - y)]
  rw [abs_le]
  exact ⟨by have := hle b a; rw [abs_sub_comm] at this; linarith, hle a b⟩

/-- Lipschitz bound for `symmTransitionCutoff ε`. -/
theorem abs_symmTransitionCutoff_sub_le {ε : ℝ} (hε : 0 < ε) (s₁ s₂ : ℝ) :
    |symmTransitionCutoff ε s₁ - symmTransitionCutoff ε s₂| ≤ |s₁ - s₂| / (2 * ε) := by
  rw [symmTransitionCutoff_def, symmTransitionCutoff_def]
  calc |max 0 (min 1 ((ε - s₁) / (2 * ε))) - max 0 (min 1 ((ε - s₂) / (2 * ε)))|
      ≤ |(ε - s₁) / (2 * ε) - (ε - s₂) / (2 * ε)| := abs_clamp01_sub_le _ _
    _ = |-(s₁ - s₂) / (2 * ε)| := by ring_nf
    _ = |s₁ - s₂| / (2 * ε) := by
        rw [abs_div, abs_neg, abs_of_pos (by linarith : 0 < 2 * ε)]

/-- Symmetric Fermi collar shear of width `ε` and translation amount `t` along geodesic `h`.
It equals the identity at transverse distance `s ≥ ε` (inside `leftHalfPlane h`) and equals
`twistShear h t` at transverse distance `s ≤ -ε` (inside `rightHalfPlane h`). -/
def fermiCollarShear (h : PSL(2, ℝ)) (ε t : ℝ) : ℍ ≃ₜ ℍ :=
  (TauCeti.UpperHalfPlane.fermiCoord h).symm.trans
    ((TauCeti.UpperHalfPlane.stripShear (fun s ↦ t * symmTransitionCutoff ε s)
      (continuous_const.mul (continuous_symmTransitionCutoff ε))).trans
      (TauCeti.UpperHalfPlane.fermiCoord h))

/-- Action of `fermiCollarShear h ε t` in Fermi coordinates along `h`. -/
@[simp]
theorem fermiCollarShear_fermiCoord (h : PSL(2, ℝ)) (ε t u s : ℝ) :
    fermiCollarShear h ε t (TauCeti.UpperHalfPlane.fermiCoord h (u, s)) =
      TauCeti.UpperHalfPlane.fermiCoord h (u + t * symmTransitionCutoff ε s, s) := by
  simp [fermiCollarShear, TauCeti.UpperHalfPlane.stripShear_apply]

/-- The inverse of `fermiCollarShear h ε t` is `fermiCollarShear h ε (-t)`. -/
@[simp]
theorem fermiCollarShear_symm (h : PSL(2, ℝ)) (ε t : ℝ) :
    (fermiCollarShear h ε t).symm = fermiCollarShear h ε (-t) := by
  refine Homeomorph.ext fun z ↦ ?_
  rcases hp : (TauCeti.UpperHalfPlane.fermiCoord h).symm z with ⟨u, s⟩
  have hz : TauCeti.UpperHalfPlane.fermiCoord h (u, s) = z := by
    rw [← hp, Homeomorph.apply_symm_apply]
  apply (fermiCollarShear h ε t).injective
  rw [Homeomorph.apply_symm_apply, ← hz, fermiCollarShear_fermiCoord, fermiCollarShear_fermiCoord]
  congr 1
  exact Prod.ext (by ring) rfl

/-- Zero shear parameter gives the identity homeomorphism. -/
@[simp]
theorem fermiCollarShear_zero (h : PSL(2, ℝ)) (ε : ℝ) :
    fermiCollarShear h ε 0 = Homeomorph.refl ℍ := by
  refine Homeomorph.ext fun z ↦ ?_
  rcases hp : (TauCeti.UpperHalfPlane.fermiCoord h).symm z with ⟨u, s⟩
  have hz : TauCeti.UpperHalfPlane.fermiCoord h (u, s) = z := by
    rw [← hp, Homeomorph.apply_symm_apply]
  rw [← hz, fermiCollarShear_fermiCoord]
  simp

/-- Outside the collar on the left side (`s ≥ ε`), `fermiCollarShear` is the identity. -/
theorem fermiCollarShear_of_ge (h : PSL(2, ℝ)) {ε : ℝ} (hε : 0 < ε) (t u : ℝ) {s : ℝ}
    (hs : ε ≤ s) :
    fermiCollarShear h ε t (TauCeti.UpperHalfPlane.fermiCoord h (u, s)) =
      TauCeti.UpperHalfPlane.fermiCoord h (u, s) := by
  rw [fermiCollarShear_fermiCoord, symmTransitionCutoff_of_ge hε hs, mul_zero, add_zero]

/-- Outside the collar on the right side (`s ≤ -ε`), `fermiCollarShear` equals `twistShear h t`. -/
theorem fermiCollarShear_of_le_neg (h : PSL(2, ℝ)) {ε : ℝ} (hε : 0 < ε) (t u : ℝ) {s : ℝ}
    (hs : s ≤ -ε) :
    fermiCollarShear h ε t (TauCeti.UpperHalfPlane.fermiCoord h (u, s)) =
      Fuchsian.TeichmullerSpace.twistShear h t •
        TauCeti.UpperHalfPlane.fermiCoord h (u, s) := by
  rw [fermiCollarShear_fermiCoord, symmTransitionCutoff_of_le_neg hε hs, mul_one,
    TauCeti.UpperHalfPlane.fermiCoord_add_fst, Fuchsian.TeichmullerSpace.twistShear_def]

/-- `fermiCollarShear` depends only on the oriented geodesic axis, not its basepoint. -/
@[simp]
theorem fermiCollarShear_mul_dilation (h : PSL(2, ℝ)) (d ε t : ℝ) :
    fermiCollarShear (h * ↑(Matrix.SpecialLinearGroup.dilation d)) ε t =
      fermiCollarShear h ε t := by
  refine Homeomorph.ext fun z ↦ ?_
  rcases hp : (TauCeti.UpperHalfPlane.fermiCoord
      (h * ↑(Matrix.SpecialLinearGroup.dilation d))).symm z with ⟨u, s⟩
  have hz : TauCeti.UpperHalfPlane.fermiCoord
      (h * ↑(Matrix.SpecialLinearGroup.dilation d)) (u, s) = z := by
    rw [← hp, Homeomorph.apply_symm_apply]
  rw [← hz, fermiCollarShear_fermiCoord, fermiCoord_mul_dilation_aux,
    fermiCoord_mul_dilation_aux, fermiCollarShear_fermiCoord]
  congr 1
  exact Prod.ext (by ring) rfl

/-- Left `PSL(2, ℝ)` equivariance of `fermiCollarShear`. -/
theorem fermiCollarShear_mul_left (k h : PSL(2, ℝ)) (ε t : ℝ) (z : ℍ) :
    k • fermiCollarShear h ε t z = fermiCollarShear (k * h) ε t (k • z) := by
  rcases hp : (TauCeti.UpperHalfPlane.fermiCoord h).symm z with ⟨u, s⟩
  have hz : TauCeti.UpperHalfPlane.fermiCoord h (u, s) = z := by
    rw [← hp, Homeomorph.apply_symm_apply]
  rw [← hz, fermiCollarShear_fermiCoord, ← fermiCoord_mul_left_aux,
    ← fermiCoord_mul_left_aux, fermiCollarShear_fermiCoord]

/-- Reversing the axis orientation transforms `fermiCollarShear` by left-multiplication by
`twistShear h (-t)`. -/
theorem fermiCollarShear_mul_pslS (h : PSL(2, ℝ)) {ε : ℝ} (hε : 0 < ε) (t : ℝ) (z : ℍ) :
    fermiCollarShear (h * TauCeti.pslS) ε t z =
      Fuchsian.TeichmullerSpace.twistShear h (-t) • fermiCollarShear h ε t z := by
  rcases hp : (TauCeti.UpperHalfPlane.fermiCoord h).symm z with ⟨u, s⟩
  have hz : TauCeti.UpperHalfPlane.fermiCoord h (u, s) = z := by
    rw [← hp, Homeomorph.apply_symm_apply]
  have hzS : TauCeti.UpperHalfPlane.fermiCoord (h * TauCeti.pslS) (-u, -s) = z := by
    rw [fermiCoord_mul_pslS, neg_neg, neg_neg, hz]
  rw [← hzS, fermiCollarShear_fermiCoord, fermiCoord_mul_pslS, neg_neg,
    symmTransitionCutoff_neg hε, hzS, ← hz, fermiCollarShear_fermiCoord,
    Fuchsian.TeichmullerSpace.twistShear_def, ← TauCeti.UpperHalfPlane.fermiCoord_add_fst]
  congr 1
  exact Prod.ext (by ring) rfl

/-- `fermiCollarShear h ε t` preserves `leftHalfPlane h`. -/
theorem fermiCollarShear_mem_leftHalfPlane_iff (h : PSL(2, ℝ)) (ε t : ℝ) (z : ℍ) :
    fermiCollarShear h ε t z ∈ TauCeti.UpperHalfPlane.leftHalfPlane h ↔
      z ∈ TauCeti.UpperHalfPlane.leftHalfPlane h := by
  rcases hp : (TauCeti.UpperHalfPlane.fermiCoord h).symm z with ⟨u, s⟩
  have hz : TauCeti.UpperHalfPlane.fermiCoord h (u, s) = z := by
    rw [← hp, Homeomorph.apply_symm_apply]
  rw [← hz, fermiCollarShear_fermiCoord,
    TauCeti.UpperHalfPlane.fermiCoord_mem_leftHalfPlane_iff,
    TauCeti.UpperHalfPlane.fermiCoord_mem_leftHalfPlane_iff]

private theorem fermiCoord_mem_rightHalfPlane_iff (h : PSL(2, ℝ)) (u s : ℝ) :
    TauCeti.UpperHalfPlane.fermiCoord h (u, s) ∈ TauCeti.UpperHalfPlane.rightHalfPlane h ↔
      s < 0 := by
  rw [← TauCeti.UpperHalfPlane.leftHalfPlane_mul_pslS,
    show TauCeti.UpperHalfPlane.fermiCoord h (u, s) =
      TauCeti.UpperHalfPlane.fermiCoord (h * TauCeti.pslS) (-u, -s) by
        rw [fermiCoord_mul_pslS, neg_neg, neg_neg],
    TauCeti.UpperHalfPlane.fermiCoord_mem_leftHalfPlane_iff, Left.neg_pos_iff]

/-- `fermiCollarShear h ε t` preserves `rightHalfPlane h`. -/
theorem fermiCollarShear_mem_rightHalfPlane_iff (h : PSL(2, ℝ)) (ε t : ℝ) (z : ℍ) :
    fermiCollarShear h ε t z ∈ TauCeti.UpperHalfPlane.rightHalfPlane h ↔
      z ∈ TauCeti.UpperHalfPlane.rightHalfPlane h := by
  rcases hp : (TauCeti.UpperHalfPlane.fermiCoord h).symm z with ⟨u, s⟩
  have hz : TauCeti.UpperHalfPlane.fermiCoord h (u, s) = z := by
    rw [← hp, Homeomorph.apply_symm_apply]
  rw [← hz, fermiCollarShear_fermiCoord, fermiCoord_mem_rightHalfPlane_iff,
    fermiCoord_mem_rightHalfPlane_iff]

/-- `fermiCollarShear h ε t` preserves the geodesic line `Set.range (geodesicLine h)`. -/
theorem fermiCollarShear_mem_range_geodesicLine_iff (h : PSL(2, ℝ)) (ε t : ℝ) (z : ℍ) :
    fermiCollarShear h ε t z ∈ Set.range (TauCeti.UpperHalfPlane.geodesicLine h) ↔
      z ∈ Set.range (TauCeti.UpperHalfPlane.geodesicLine h) := by
  rcases hp : (TauCeti.UpperHalfPlane.fermiCoord h).symm z with ⟨u, s⟩
  have hz : TauCeti.UpperHalfPlane.fermiCoord h (u, s) = z := by
    rw [← hp, Homeomorph.apply_symm_apply]
  have hmem : ∀ u' : ℝ, TauCeti.UpperHalfPlane.fermiCoord h (u', s) ∈
      Set.range (TauCeti.UpperHalfPlane.geodesicLine h) ↔ s = 0 := by
    intro u'
    constructor
    · rintro ⟨w, hw⟩
      rw [← TauCeti.UpperHalfPlane.fermiCoord_zero_snd] at hw
      exact (Prod.mk.inj ((TauCeti.UpperHalfPlane.fermiCoord h).injective hw)).2.symm
    · rintro rfl
      exact ⟨u', (TauCeti.UpperHalfPlane.fermiCoord_zero_snd h u').symm⟩
  rw [← hz, fermiCollarShear_fermiCoord, hmem, hmem]

/-- `fermiCollarShear h ε t` preserves hyperbolic distance to the geodesic axis. -/
theorem infDist_fermiCollarShear (h : PSL(2, ℝ)) (ε t : ℝ) (z : ℍ) :
    Metric.infDist (fermiCollarShear h ε t z)
        (Set.range (TauCeti.UpperHalfPlane.geodesicLine h)) =
      Metric.infDist z (Set.range (TauCeti.UpperHalfPlane.geodesicLine h)) := by
  rcases hp : (TauCeti.UpperHalfPlane.fermiCoord h).symm z with ⟨u, s⟩
  have hz : TauCeti.UpperHalfPlane.fermiCoord h (u, s) = z := by
    rw [← hp, Homeomorph.apply_symm_apply]
  rw [← hz, fermiCollarShear_fermiCoord,
    TauCeti.UpperHalfPlane.infDist_fermiCoord_range_geodesicLine,
    TauCeti.UpperHalfPlane.infDist_fermiCoord_range_geodesicLine]

private theorem dist_psl_smul (g : PSL(2, ℝ)) (z w : ℍ) :
    dist (g • z) (g • w) = dist z w := by
  induction g using QuotientGroup.induction_on with | H A => ?_
  rw [UpperHalfPlane.pslMk_smul, UpperHalfPlane.pslMk_smul]
  exact (isometry_smul ℍ A).dist_eq z w

private theorem dist_fermiImag_shift_fst (τ u₁ s₁ u₂ s₂ : ℝ) :
    dist (TauCeti.UpperHalfPlane.fermiImag (u₁ + τ, s₁))
        (TauCeti.UpperHalfPlane.fermiImag (u₂ + τ, s₂)) =
      dist (TauCeti.UpperHalfPlane.fermiImag (u₁, s₁))
        (TauCeti.UpperHalfPlane.fermiImag (u₂, s₂)) := by
  have h1 : TauCeti.UpperHalfPlane.fermiImag (u₁ + τ, s₁) =
      (↑(dilation τ) : PSL(2, ℝ)) • TauCeti.UpperHalfPlane.fermiImag (u₁, s₁) := by
    have h := TauCeti.UpperHalfPlane.fermiCoord_add_fst 1 u₁ τ s₁
    simpa [TauCeti.UpperHalfPlane.fermiCoord_apply] using h
  have h2 : TauCeti.UpperHalfPlane.fermiImag (u₂ + τ, s₂) =
      (↑(dilation τ) : PSL(2, ℝ)) • TauCeti.UpperHalfPlane.fermiImag (u₂, s₂) := by
    have h := TauCeti.UpperHalfPlane.fermiCoord_add_fst 1 u₂ τ s₂
    simpa [TauCeti.UpperHalfPlane.fermiCoord_apply] using h
  rw [h1, h2, dist_psl_smul]

private theorem dist_fermiCollarShear_one_le_of_abs_snd_le {ε : ℝ} (hε : 0 < ε) (t : ℝ)
    (u₁ s₁ u₂ s₂ : ℝ) (hs₂ : |s₂| ≤ ε) :
    dist (fermiCollarShear 1 ε t (TauCeti.UpperHalfPlane.fermiImag (u₁, s₁)))
        (fermiCollarShear 1 ε t (TauCeti.UpperHalfPlane.fermiImag (u₂, s₂))) ≤
      (1 + |t| * Real.cosh ε / (2 * ε)) *
        dist (TauCeti.UpperHalfPlane.fermiImag (u₁, s₁))
          (TauCeti.UpperHalfPlane.fermiImag (u₂, s₂)) := by
  have hfc : ∀ u s : ℝ, TauCeti.UpperHalfPlane.fermiCoord 1 (u, s) =
      TauCeti.UpperHalfPlane.fermiImag (u, s) := fun u s ↦ by
    rw [TauCeti.UpperHalfPlane.fermiCoord_apply, one_smul]
  rw [← hfc u₁ s₁, ← hfc u₂ s₂, fermiCollarShear_fermiCoord, fermiCollarShear_fermiCoord,
    hfc, hfc, hfc, hfc]
  set z₁ := TauCeti.UpperHalfPlane.fermiImag (u₁, s₁)
  set z₂ := TauCeti.UpperHalfPlane.fermiImag (u₂, s₂)
  set w := TauCeti.UpperHalfPlane.fermiImag (u₂ + t * symmTransitionCutoff ε s₁, s₂)
  have htri := dist_triangle
    (TauCeti.UpperHalfPlane.fermiImag (u₁ + t * symmTransitionCutoff ε s₁, s₁))
    w
    (TauCeti.UpperHalfPlane.fermiImag (u₂ + t * symmTransitionCutoff ε s₂, s₂))
  have h1 : dist (TauCeti.UpperHalfPlane.fermiImag (u₁ + t * symmTransitionCutoff ε s₁, s₁)) w =
      dist z₁ z₂ := dist_fermiImag_shift_fst (t * symmTransitionCutoff ε s₁) u₁ s₁ u₂ s₂
  have h2 : dist w (TauCeti.UpperHalfPlane.fermiImag (u₂ + t * symmTransitionCutoff ε s₂, s₂)) ≤
      |t| * Real.cosh ε / (2 * ε) * dist z₁ z₂ := by
    calc dist w (TauCeti.UpperHalfPlane.fermiImag (u₂ + t * symmTransitionCutoff ε s₂, s₂))
        ≤ Real.cosh s₂ *
            |(u₂ + t * symmTransitionCutoff ε s₁) - (u₂ + t * symmTransitionCutoff ε s₂)| :=
          dist_fermiImag_same_snd_le _ _ s₂
      _ = Real.cosh s₂ * (|t| * |symmTransitionCutoff ε s₁ - symmTransitionCutoff ε s₂|) := by
          rw [show (u₂ + t * symmTransitionCutoff ε s₁) - (u₂ + t * symmTransitionCutoff ε s₂) =
            t * (symmTransitionCutoff ε s₁ - symmTransitionCutoff ε s₂) by ring, abs_mul]
      _ ≤ Real.cosh ε * (|t| * (|s₁ - s₂| / (2 * ε))) := by
          have hch : Real.cosh s₂ ≤ Real.cosh ε := by
            rw [Real.cosh_le_cosh, abs_of_pos hε]
            exact hs₂
          have hlip := abs_symmTransitionCutoff_sub_le hε s₁ s₂
          have hnn : 0 ≤ |t| * |symmTransitionCutoff ε s₁ - symmTransitionCutoff ε s₂| := by
            positivity
          calc Real.cosh s₂ * (|t| * |symmTransitionCutoff ε s₁ - symmTransitionCutoff ε s₂|)
              ≤ Real.cosh ε * (|t| * |symmTransitionCutoff ε s₁ - symmTransitionCutoff ε s₂|) :=
                mul_le_mul_of_nonneg_right hch hnn
            _ ≤ Real.cosh ε * (|t| * (|s₁ - s₂| / (2 * ε))) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hlip (abs_nonneg t)) (Real.cosh_pos ε).le
      _ ≤ Real.cosh ε * (|t| * (dist z₁ z₂ / (2 * ε))) := by
          have hsdist : |s₁ - s₂| ≤ dist z₁ z₂ := abs_sub_le_dist_fermiImag u₁ s₁ u₂ s₂
          have hdiv : |s₁ - s₂| / (2 * ε) ≤ dist z₁ z₂ / (2 * ε) :=
            div_le_div_of_nonneg_right hsdist (by linarith)
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hdiv (abs_nonneg t)) (Real.cosh_pos ε).le
      _ = |t| * Real.cosh ε / (2 * ε) * dist z₁ z₂ := by ring
  linarith

/-- Local Lipschitz estimate for `fermiCollarShear h ε t` on pairs at distance `< ε`. -/
theorem dist_fermiCollarShear_le (h : PSL(2, ℝ)) {ε : ℝ} (hε : 0 < ε) (t : ℝ) {z₁ z₂ : ℍ}
    (hdist : dist z₁ z₂ < ε) :
    dist (fermiCollarShear h ε t z₁) (fermiCollarShear h ε t z₂) ≤
      (1 + |t| * Real.cosh ε / (2 * ε)) * dist z₁ z₂ := by
  have hred : ∀ w₁ w₂ : ℍ, dist w₁ w₂ < ε →
      dist (fermiCollarShear 1 ε t w₁) (fermiCollarShear 1 ε t w₂) ≤
        (1 + |t| * Real.cosh ε / (2 * ε)) * dist w₁ w₂ := by
    intro w₁ w₂ hw
    rcases hp₁ : TauCeti.UpperHalfPlane.fermiImag.symm w₁ with ⟨u₁, s₁⟩
    rcases hp₂ : TauCeti.UpperHalfPlane.fermiImag.symm w₂ with ⟨u₂, s₂⟩
    have hw₁ : TauCeti.UpperHalfPlane.fermiImag (u₁, s₁) = w₁ := by
      rw [← hp₁, Homeomorph.apply_symm_apply]
    have hw₂ : TauCeti.UpperHalfPlane.fermiImag (u₂, s₂) = w₂ := by
      rw [← hp₂, Homeomorph.apply_symm_apply]
    rw [← hw₁, ← hw₂] at hw ⊢
    by_cases hs₂ : |s₂| ≤ ε
    · exact dist_fermiCollarShear_one_le_of_abs_snd_le hε t u₁ s₁ u₂ s₂ hs₂
    · by_cases hs₁ : |s₁| ≤ ε
      · rw [dist_comm, dist_comm (TauCeti.UpperHalfPlane.fermiImag (u₁, s₁))]
        exact dist_fermiCollarShear_one_le_of_abs_snd_le hε t u₂ s₂ u₁ s₁ hs₁
      · push Not at hs₁ hs₂
        have hsdiff : |s₁ - s₂| < ε := lt_of_le_of_lt (abs_sub_le_dist_fermiImag u₁ s₁ u₂ s₂) hw
        have hcut : symmTransitionCutoff ε s₁ = symmTransitionCutoff ε s₂ := by
          rcases lt_or_gt_of_ne (show s₁ ≠ 0 by intro h0; subst h0; simp at hs₁; linarith) with
            h1neg | h1pos
          · have h1le : s₁ ≤ -ε := by rw [abs_of_neg h1neg] at hs₁; linarith
            have h2le : s₂ ≤ -ε := by
              rcases lt_or_gt_of_ne (show s₂ ≠ 0 by intro h0; subst h0; simp at hs₂; linarith) with
                h2neg | h2pos
              · rw [abs_of_neg h2neg] at hs₂; linarith
              · rw [abs_of_pos h2pos] at hs₂
                have : |s₁ - s₂| = s₂ - s₁ := by rw [abs_sub_comm, abs_of_pos (by linarith)]
                linarith
            rw [symmTransitionCutoff_of_le_neg hε h1le, symmTransitionCutoff_of_le_neg hε h2le]
          · have h1ge : ε ≤ s₁ := by rw [abs_of_pos h1pos] at hs₁; linarith
            have h2ge : ε ≤ s₂ := by
              rcases lt_or_gt_of_ne (show s₂ ≠ 0 by intro h0; subst h0; simp at hs₂; linarith) with
                h2neg | h2pos
              · rw [abs_of_neg h2neg] at hs₂
                have : |s₁ - s₂| = s₁ - s₂ := abs_of_pos (by linarith)
                linarith
              · rw [abs_of_pos h2pos] at hs₂; linarith
            rw [symmTransitionCutoff_of_ge hε h1ge, symmTransitionCutoff_of_ge hε h2ge]
        have hfc : ∀ u s : ℝ, TauCeti.UpperHalfPlane.fermiCoord 1 (u, s) =
            TauCeti.UpperHalfPlane.fermiImag (u, s) := fun u s ↦ by
          rw [TauCeti.UpperHalfPlane.fermiCoord_apply, one_smul]
        rw [← hfc u₁ s₁, ← hfc u₂ s₂, fermiCollarShear_fermiCoord, fermiCollarShear_fermiCoord,
          hfc, hfc, hfc, hfc, hcut, dist_fermiImag_shift_fst]
        have hfac : 0 ≤ |t| * Real.cosh ε / (2 * ε) := by positivity
        nlinarith [dist_nonneg (x := TauCeti.UpperHalfPlane.fermiImag (u₁, s₁))
          (y := TauCeti.UpperHalfPlane.fermiImag (u₂, s₂))]
  have h1 : fermiCollarShear h ε t z₁ = h • fermiCollarShear 1 ε t (h⁻¹ • z₁) := by
    rw [fermiCollarShear_mul_left, mul_one, smul_inv_smul]
  have h2 : fermiCollarShear h ε t z₂ = h • fermiCollarShear 1 ε t (h⁻¹ • z₂) := by
    rw [fermiCollarShear_mul_left, mul_one, smul_inv_smul]
  rw [h1, h2, dist_psl_smul]
  have hd' : dist (h⁻¹ • z₁) (h⁻¹ • z₂) < ε := by rwa [dist_psl_smul]
  simpa [dist_psl_smul] using hred (h⁻¹ • z₁) (h⁻¹ • z₂) hd'

/-- On `leftHalfPlane h`, `fermiCollarShear h ε t` moves points by at most `|t| * cosh ε`. -/
theorem dist_fermiCollarShear_self_le_of_mem_leftHalfPlane (h : PSL(2, ℝ)) {ε : ℝ} (hε : 0 < ε)
    (t : ℝ) {z : ℍ} (hz : z ∈ TauCeti.UpperHalfPlane.leftHalfPlane h) :
    dist (fermiCollarShear h ε t z) z ≤ |t| * Real.cosh ε := by
  rcases hp : (TauCeti.UpperHalfPlane.fermiCoord h).symm z with ⟨u, s⟩
  have hz_eq : TauCeti.UpperHalfPlane.fermiCoord h (u, s) = z := by
    rw [← hp, Homeomorph.apply_symm_apply]
  rw [← hz_eq] at hz ⊢
  have hs0 : 0 < s := (TauCeti.UpperHalfPlane.fermiCoord_mem_leftHalfPlane_iff h u s).mp hz
  by_cases hs : ε ≤ s
  · rw [fermiCollarShear_of_ge h hε t u hs, dist_self]
    positivity
  · push Not at hs
    rw [fermiCollarShear_fermiCoord, TauCeti.UpperHalfPlane.fermiCoord_apply,
      TauCeti.UpperHalfPlane.fermiCoord_apply, dist_psl_smul]
    calc dist (TauCeti.UpperHalfPlane.fermiImag (u + t * symmTransitionCutoff ε s, s))
            (TauCeti.UpperHalfPlane.fermiImag (u, s))
        ≤ Real.cosh s * |(u + t * symmTransitionCutoff ε s) - u| :=
          dist_fermiImag_same_snd_le _ _ s
      _ = Real.cosh s * (|t| * symmTransitionCutoff ε s) := by
          have hmem := symmTransitionCutoff_mem_Icc ε s
          rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hmem.1]
      _ ≤ Real.cosh ε * (|t| * 1) := by
          have hch : Real.cosh s ≤ Real.cosh ε := by
            rw [Real.cosh_le_cosh, abs_of_pos hs0, abs_of_pos hε]
            exact hs.le
          have hmem := symmTransitionCutoff_mem_Icc ε s
          calc Real.cosh s * (|t| * symmTransitionCutoff ε s)
              ≤ Real.cosh ε * (|t| * symmTransitionCutoff ε s) :=
                mul_le_mul_of_nonneg_right hch (mul_nonneg (abs_nonneg t) hmem.1)
            _ ≤ Real.cosh ε * (|t| * 1) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hmem.2 (abs_nonneg t)) (Real.cosh_pos ε).le
      _ = |t| * Real.cosh ε := by ring

/-- On `rightHalfPlane h`, `fermiCollarShear h ε t` stays within `|t| * cosh ε` of
`twistShear h t`. -/
theorem dist_fermiCollarShear_twistShear_le_of_mem_rightHalfPlane (h : PSL(2, ℝ)) {ε : ℝ}
    (hε : 0 < ε) (t : ℝ) {z : ℍ} (hz : z ∈ TauCeti.UpperHalfPlane.rightHalfPlane h) :
    dist (fermiCollarShear h ε t z) (Fuchsian.TeichmullerSpace.twistShear h t • z) ≤
      |t| * Real.cosh ε := by
  rcases hp : (TauCeti.UpperHalfPlane.fermiCoord h).symm z with ⟨u, s⟩
  have hz_eq : TauCeti.UpperHalfPlane.fermiCoord h (u, s) = z := by
    rw [← hp, Homeomorph.apply_symm_apply]
  rw [← hz_eq] at hz ⊢
  have hs0 : s < 0 := (fermiCoord_mem_rightHalfPlane_iff h u s).mp hz
  by_cases hs : s ≤ -ε
  · rw [fermiCollarShear_of_le_neg h hε t u hs, dist_self]
    positivity
  · push Not at hs
    rw [fermiCollarShear_fermiCoord, Fuchsian.TeichmullerSpace.twistShear_def,
      ← TauCeti.UpperHalfPlane.fermiCoord_add_fst, TauCeti.UpperHalfPlane.fermiCoord_apply,
      TauCeti.UpperHalfPlane.fermiCoord_apply, dist_psl_smul]
    have hmem := symmTransitionCutoff_mem_Icc ε s
    calc dist (TauCeti.UpperHalfPlane.fermiImag (u + t * symmTransitionCutoff ε s, s))
            (TauCeti.UpperHalfPlane.fermiImag (u + t, s))
        ≤ Real.cosh s * |(u + t * symmTransitionCutoff ε s) - (u + t)| :=
          dist_fermiImag_same_snd_le _ _ s
      _ = Real.cosh s * (|t| * (1 - symmTransitionCutoff ε s)) := by
          rw [show (u + t * symmTransitionCutoff ε s) - (u + t) =
            -(t * (1 - symmTransitionCutoff ε s)) by ring, abs_neg, abs_mul,
            abs_of_nonneg (sub_nonneg.mpr hmem.2)]
      _ ≤ Real.cosh ε * (|t| * 1) := by
          have hch : Real.cosh s ≤ Real.cosh ε := by
            rw [Real.cosh_le_cosh, abs_of_neg hs0, abs_of_pos hε]
            linarith
          calc Real.cosh s * (|t| * (1 - symmTransitionCutoff ε s))
              ≤ Real.cosh ε * (|t| * (1 - symmTransitionCutoff ε s)) :=
                mul_le_mul_of_nonneg_right hch
                  (mul_nonneg (abs_nonneg t) (sub_nonneg.mpr hmem.2))
            _ ≤ Real.cosh ε * (|t| * 1) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left (by linarith [hmem.1]) (abs_nonneg t))
                  (Real.cosh_pos ε).le
      _ = |t| * Real.cosh ε := by ring

/-! ### 3. Global Lipschitz from local Lipschitz on `ℍ` -/

/-- A locally `K`-Lipschitz map on the hyperbolic plane `ℍ` is globally `K`-Lipschitz,
by subdividing the connecting geodesic segment using the Lebesgue number lemma. -/
theorem dist_le_of_local_lipschitz {f : ℍ → ℍ} {K : ℝ} (hK : 0 ≤ K)
    (hloc : ∀ z : ℍ, ∃ r > 0, ∀ x ∈ Metric.ball z r, ∀ y ∈ Metric.ball z r,
      dist (f x) (f y) ≤ K * dist x y) (x y : ℍ) :
    dist (f x) (f y) ≤ K * dist x y := by
  by_cases hxy : x = y
  · subst hxy; simp
  set D := dist x y
  have hD : 0 < D := dist_pos.mpr hxy
  set γ : ℝ → ℍ := TauCeti.UpperHalfPlane.geodesicLine (TauCeti.UpperHalfPlane.geodesicBetween x y)
  have hγ_iso : Isometry γ := TauCeti.UpperHalfPlane.isometry_geodesicLine _
  have hγ0 : γ 0 = x := TauCeti.UpperHalfPlane.geodesicLine_geodesicBetween_zero x y
  have hγD : γ D = y := TauCeti.UpperHalfPlane.geodesicLine_geodesicBetween_dist x y
  choose r hr_pos hr_lip using fun s : ℝ ↦ hloc (γ s)
  have hcover : Set.Icc (0 : ℝ) D ⊆ ⋃ s : ℝ, Metric.ball s (r s) := by
    intro a _
    exact Set.mem_iUnion.mpr ⟨a, Metric.mem_ball_self (hr_pos a)⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := lebesgue_number_lemma_of_metric (isCompact_Icc (a := (0 : ℝ)) (b := D))
    (fun s ↦ Metric.isOpen_ball) hcover
  obtain ⟨N, hN⟩ := exists_nat_gt (D / δ)
  have hN_pos : (0 : ℝ) < N := lt_trans (div_pos hD hδ_pos) hN
  have hstep_lt : D / N < δ := (div_lt_iff₀ hN_pos).mpr ((div_lt_iff₀ hδ_pos).mp hN |>.trans_eq
    (mul_comm _ _))
  let t : ℕ → ℝ := fun i ↦ (i : ℝ) * (D / N)
  have hstep : ∀ i : ℕ, i < N → dist (f (γ (t i))) (f (γ (t (i + 1)))) ≤ K * (D / N) := by
    intro i hi
    have hti_mem : t i ∈ Set.Icc (0 : ℝ) D := by
      refine ⟨by dsimp [t]; positivity, ?_⟩
      dsimp [t]
      have hiN : (i : ℝ) ≤ N := by exact_mod_cast hi.le
      calc (i : ℝ) * (D / N) ≤ N * (D / N) := mul_le_mul_of_nonneg_right hiN (by positivity)
        _ = D := mul_div_cancel₀ D hN_pos.ne'
    obtain ⟨s, hs⟩ := hδ (t i) hti_mem
    have ha : t i ∈ Metric.ball s (r s) := hs (Metric.mem_ball_self hδ_pos)
    have hb : t (i + 1) ∈ Metric.ball s (r s) := by
      apply hs
      rw [Metric.mem_ball, Real.dist_eq]
      dsimp [t]
      rw [show ((i + 1 : ℕ) : ℝ) * (D / N) - (i : ℝ) * (D / N) = D / N by push_cast; ring,
        abs_of_pos (div_pos hD hN_pos)]
      exact hstep_lt
    have hγa : γ (t i) ∈ Metric.ball (γ s) (r s) := by
      rw [Metric.mem_ball, hγ_iso.dist_eq]; exact Metric.mem_ball.mp ha
    have hγb : γ (t (i + 1)) ∈ Metric.ball (γ s) (r s) := by
      rw [Metric.mem_ball, hγ_iso.dist_eq]; exact Metric.mem_ball.mp hb
    have hlip := hr_lip s (γ (t i)) hγa (γ (t (i + 1))) hγb
    have hdist_le : dist (γ (t i)) (γ (t (i + 1))) ≤ D / N := by
      rw [hγ_iso.dist_eq, Real.dist_eq]
      dsimp [t]
      rw [show (i : ℝ) * (D / N) - ((i + 1 : ℕ) : ℝ) * (D / N) = -(D / N) by push_cast; ring,
        abs_neg, abs_of_pos (div_pos hD hN_pos)]
    exact hlip.trans (mul_le_mul_of_nonneg_left hdist_le hK)
  have hind : ∀ n : ℕ, n ≤ N → dist (f (γ (t 0))) (f (γ (t n))) ≤ (n : ℝ) * (K * (D / N)) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hk_lt : k < N := Nat.lt_of_succ_le hk
      calc dist (f (γ (t 0))) (f (γ (t (k + 1))))
          ≤ dist (f (γ (t 0))) (f (γ (t k))) + dist (f (γ (t k))) (f (γ (t (k + 1)))) :=
            dist_triangle _ _ _
        _ ≤ (k : ℝ) * (K * (D / N)) + K * (D / N) := add_le_add (ih hk_lt.le) (hstep k hk_lt)
        _ = ((k + 1 : ℕ) : ℝ) * (K * (D / N)) := by push_cast; ring
  have hfinal := hind N le_rfl
  have ht0 : t 0 = 0 := by simp [t]
  have htN : t N = D := by dsimp [t]; exact mul_div_cancel₀ D hN_pos.ne'
  rw [ht0, htN, hγ0, hγD] at hfinal
  have hmul : (N : ℝ) * (K * (D / N)) = K * D := by
    field_simp [hN_pos.ne']
  exact hfinal.trans_eq hmul

/-! ### 4. Right-half-plane shear real-part monotonicity -/

private theorem exists_pos_of_mem_boundaryRightHalfPlane_one {ξ : OnePoint ℝ}
    (hξ : ξ ∈ Fuchsian.TeichmullerSpace.boundaryRightHalfPlane 1) :
    ∃ x : ℝ, 0 < x ∧ ξ = (x : OnePoint ℝ) := by
  rw [Fuchsian.TeichmullerSpace.boundaryRightHalfPlane_def, one_mul] at hξ
  cases ξ with
  | infty =>
    exfalso
    have hnot := TauCeti.UpperHalfPlane.smul_zero_notMem_boundaryLeftHalfPlane TauCeti.pslS
    rw [TauCeti.UpperHalfPlane.pslS_smul_zero] at hnot
    exact hnot hξ
  | coe x =>
    have hx := (TauCeti.UpperHalfPlane.coe_mem_boundaryLeftHalfPlane_iff TauCeti.pslS x).mp hξ
    rw [TauCeti.UpperHalfPlane.sideForm_pslS, Complex.ofReal_re] at hx
    exact ⟨x, by linarith, rfl⟩

private theorem twistShear_mul_dilation (h : PSL(2, ℝ)) (s t : ℝ) :
    Fuchsian.TeichmullerSpace.twistShear (h * ↑(dilation s)) t =
      Fuchsian.TeichmullerSpace.twistShear h t := by
  rw [Fuchsian.TeichmullerSpace.twistShear_def, Fuchsian.TeichmullerSpace.twistShear_def,
    mul_inv_rev]
  have hcomm : (↑(dilation s) : PSL(2, ℝ)) * ↑(dilation t) * (↑(dilation s) : PSL(2, ℝ))⁻¹ =
      ↑(dilation t) := by
    rw [← QuotientGroup.mk_mul, ← Matrix.SpecialLinearGroup.dilation_add, add_comm,
      Matrix.SpecialLinearGroup.dilation_add, QuotientGroup.mk_mul, mul_inv_cancel_right]
  calc h * ↑(dilation s) * ↑(dilation t) * ((↑(dilation s) : PSL(2, ℝ))⁻¹ * h⁻¹)
      = h * ((↑(dilation s) : PSL(2, ℝ)) * ↑(dilation t) * (↑(dilation s) : PSL(2,
        ℝ))⁻¹) * h⁻¹ := by
        group
    _ = h * ↑(dilation t) * h⁻¹ := by rw [hcomm]

/-- Monotonicity of the real part under a right-half-plane twist shear whose axis lies in the
right half plane `Re z > 0`. -/
theorem re_twistShear_smul_sub_mul_nonneg {h : PSL(2, ℝ)}
    (hR : TauCeti.UpperHalfPlane.rightHalfPlane h ⊆ TauCeti.UpperHalfPlane.rightHalfPlane 1)
    (h0 : h • ((0 : ℝ) : OnePoint ℝ) ∈ Fuchsian.TeichmullerSpace.boundaryRightHalfPlane 1)
    (hi : h • (∞ : OnePoint ℝ) ∈ Fuchsian.TeichmullerSpace.boundaryRightHalfPlane 1)
    {w : ℍ} (hw : w ∈ TauCeti.UpperHalfPlane.rightHalfPlane h) (t : ℝ) :
    0 ≤ t * ((Fuchsian.TeichmullerSpace.twistShear h t • w).re - w.re) := by
  obtain ⟨a, -, ha_eq⟩ := exists_pos_of_mem_boundaryRightHalfPlane_one h0
  obtain ⟨b, -, hb_eq⟩ := exists_pos_of_mem_boundaryRightHalfPlane_one hi
  have hab_ne : a ≠ b := by
    intro heq
    have hsmul : h • ((0 : ℝ) : OnePoint ℝ) = h • (∞ : OnePoint ℝ) := by
      rw [ha_eq, hb_eq, heq]
    have h0i : ((0 : ℝ) : OnePoint ℝ) = (∞ : OnePoint ℝ) := by
      simpa using congrArg (fun ξ : OnePoint ℝ ↦ h⁻¹ • ξ) hsmul
    exact OnePoint.coe_ne_infty 0 h0i
  have hab : a < b := by
    by_contra hnot
    have hba : b < a := lt_of_le_of_ne (not_lt.mp hnot) hab_ne.symm
    obtain ⟨κ, hκ, hsf⟩ :=
      TauCeti.UpperHalfPlane.exists_sideForm_eq_of_smul_zero_of_smul_infty ha_eq hb_eq
    set R : ℝ := |b - a| + 1
    have hR_pos : 0 < R := by positivity
    let z : ℍ := UpperHalfPlane.mk ⟨-1, R⟩ hR_pos
    have hnorm : ((b - a) / 2) ^ 2 < Complex.normSq ((z : ℂ) - ((a + b) / 2 : ℝ)) := by
      rw [Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero, z]
      have hR2 : ((b - a) / 2) ^ 2 < R * R := by
        have h1 : |(b - a) / 2| < R := by
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          dsimp [R]
          linarith [abs_nonneg (b - a)]
        nlinarith [abs_nonneg ((b - a) / 2), sq_abs ((b - a) / 2)]
      nlinarith [sq_nonneg (-1 - (a + b) / 2)]
    have hsf_pos : 0 < TauCeti.UpperHalfPlane.sideForm h z := by
      rw [hsf z]
      have hprod : 0 < (b - a) * (((b - a) / 2) ^ 2 - Complex.normSq ((z : ℂ) - ((a +
        b) / 2 : ℝ))) :=
        mul_pos_of_neg_of_neg (by linarith) (by linarith)
      have := mul_pos hκ hprod
      linarith
    have hz_mem : z ∈ TauCeti.UpperHalfPlane.rightHalfPlane h :=
      (TauCeti.UpperHalfPlane.mem_rightHalfPlane_iff_sideForm_pos h z).mpr hsf_pos
    have hz1 : z ∈ TauCeti.UpperHalfPlane.rightHalfPlane 1 := hR hz_mem
    rw [TauCeti.UpperHalfPlane.rightHalfPlane_one] at hz1
    change (0 : ℝ) < -1 at hz1
    linarith
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  set r : ℝ := √(b - a)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hba_pos
  have hr_sq : r * r = b - a := Real.mul_self_sqrt hba_pos.le
  let A₀ : SL(2, ℝ) := ⟨!![b / r, a / r; 1 / r, 1 / r], by
    rw [Matrix.det_fin_two_of]
    have hr0 : r ≠ 0 := hr_pos.ne'
    field_simp [hr0]
    rw [sq]
    exact hr_sq.symm⟩
  let h₀ : PSL(2, ℝ) := ↑A₀
  have hh₀_zero : h₀ • ((0 : ℝ) : OnePoint ℝ) = (a : OnePoint ℝ) := by
    rw [Matrix.ProjectiveSpecialLinearGroup.mk_smul_zero_eq_coe_iff]
    refine ⟨?_, ?_⟩
    · dsimp only [A₀]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact div_ne_zero one_ne_zero hr_pos.ne'
    · dsimp only [A₀]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      ring
  have hh₀_infty : h₀ • (∞ : OnePoint ℝ) = (b : OnePoint ℝ) := by
    rw [Matrix.ProjectiveSpecialLinearGroup.mk_smul_infty_eq_coe_iff]
    refine ⟨?_, ?_⟩
    · dsimp only [A₀]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      exact div_ne_zero one_ne_zero hr_pos.ne'
    · dsimp only [A₀]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      ring
  obtain ⟨s, hs⟩ := TauCeti.UpperHalfPlane.exists_eq_mul_dilation_of_smul_zero_eq_of_smul_infty_eq
    (hh₀_zero.trans ha_eq.symm) (hh₀_infty.trans hb_eq.symm)
  rw [hs, twistShear_mul_dilation]
  rw [hs, TauCeti.UpperHalfPlane.rightHalfPlane_mul_dilation] at hw
  set u : ℍ := h₀⁻¹ • w
  have hu_re : 0 < u.re := (TauCeti.UpperHalfPlane.mem_rightHalfPlane_iff h₀ w).mp hw
  have hw_eq : w = h₀ • u := by simp [u]
  have htw_eq : Fuchsian.TeichmullerSpace.twistShear h₀ t • w =
      h₀ • ((↑(dilation t) : PSL(2, ℝ)) • u) := by
    rw [hw_eq, Fuchsian.TeichmullerSpace.twistShear_def, mul_assoc, mul_smul, mul_smul,
      inv_smul_smul]
  have hA₀_re : ∀ z : ℍ, (h₀ • z : ℍ).re =
      b - (b - a) * (z.re + 1) / Complex.normSq ((z : ℂ) + 1) := by
    intro z
    have hcoe : ((h₀ • z : ℍ) : ℂ) = ((b : ℂ) * (z : ℂ) + a) / ((z : ℂ) + 1) := by
      dsimp only [h₀]
      rw [UpperHalfPlane.pslMk_smul, UpperHalfPlane.specialLinearGroup_apply]
      dsimp only [A₀, UpperHalfPlane.num, UpperHalfPlane.denom]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Algebra.algebraMap_self, RingHom.id_apply, Complex.ofReal_div,
        Complex.ofReal_one]
      have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
      have hz1 : (z : ℂ) + 1 ≠ 0 := by
        intro hzero
        have := congrArg Complex.im hzero
        simp only [Complex.add_im, UpperHalfPlane.coe_im, Complex.one_im, add_zero,
          Complex.zero_im] at this
        linarith [UpperHalfPlane.im_pos z]
      field_simp [hrC, hz1]
    have hsplit : ((b : ℂ) * (z : ℂ) + a) / ((z : ℂ) + 1) =
        (b : ℂ) - ((b - a : ℝ) : ℂ) / ((z : ℂ) + 1) := by
      have hz1 : (z : ℂ) + 1 ≠ 0 := by
        intro hzero
        have := congrArg Complex.im hzero
        simp only [Complex.add_im, UpperHalfPlane.coe_im, Complex.one_im, add_zero,
          Complex.zero_im] at this
        linarith [UpperHalfPlane.im_pos z]
      push_cast
      field_simp [hz1]
      ring
    rw [← UpperHalfPlane.coe_re, hcoe, hsplit, Complex.sub_re, Complex.ofReal_re, div_eq_mul_inv,
      Complex.re_ofReal_mul, Complex.inv_re, Complex.add_re, UpperHalfPlane.coe_re, Complex.one_re]
    ring
  rw [htw_eq, hw_eq, hA₀_re, hA₀_re]
  set E := Real.exp t
  have hE_pos : 0 < E := Real.exp_pos t
  have hdil_coe : (((↑(dilation t) : PSL(2, ℝ)) • u : ℍ) : ℂ) = (E : ℂ) * (u : ℂ) := by
    rw [UpperHalfPlane.pslMk_smul, TauCeti.UpperHalfPlane.coe_dilation_smul]
  have hdil_re : ((↑(dilation t) : PSL(2, ℝ)) • u : ℍ).re = E * u.re := by
    rw [← UpperHalfPlane.coe_re, hdil_coe, Complex.re_ofReal_mul, UpperHalfPlane.coe_re]
  have hN1_eq : Complex.normSq ((u : ℂ) + 1) = Complex.normSq (u : ℂ) + 2 * u.re + 1 := by
    rw [Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im,
      Complex.one_re, Complex.one_im, add_zero]
    ring
  have hN2_eq : Complex.normSq ((((↑(dilation t) : PSL(2, ℝ)) • u : ℍ) : ℂ) + 1) =
      E ^ 2 * Complex.normSq (u : ℂ) + 2 * E * u.re + 1 := by
    rw [hdil_coe, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
      UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, Complex.one_re, Complex.one_im, add_zero]
    ring
  have hNu_pos : 0 < Complex.normSq (u : ℂ) := by
    rw [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
    nlinarith [UpperHalfPlane.im_pos u]
  have hD1_pos : 0 < Complex.normSq ((u : ℂ) + 1) := by rw [hN1_eq]; positivity
  have hD2_pos : 0 < Complex.normSq ((((↑(dilation t) : PSL(2, ℝ)) • u : ℍ) : ℂ) + 1) := by
    rw [hN2_eq]; positivity
  have hdiff :
      (b - (b - a) * (((↑(dilation t) : PSL(2, ℝ)) • u : ℍ).re + 1) /
          Complex.normSq ((((↑(dilation t) : PSL(2, ℝ)) • u : ℍ) : ℂ) + 1)) -
        (b - (b - a) * (u.re + 1) / Complex.normSq ((u : ℂ) + 1)) =
      (b - a) * (E - 1) * ((E + 1) * Complex.normSq (u : ℂ) +
        (E * Complex.normSq (u : ℂ) + 1) * u.re) /
        (Complex.normSq ((u : ℂ) + 1) *
          Complex.normSq ((((↑(dilation t) : PSL(2, ℝ)) • u : ℍ) : ℂ) + 1)) := by
    rw [hdil_re]
    field_simp [hD1_pos.ne', hD2_pos.ne']
    rw [hN1_eq, hN2_eq]
    ring
  rw [hdiff]
  have htE : 0 ≤ t * (E - 1) := by
    rcases le_total 0 t with ht | ht
    · exact mul_nonneg ht (sub_nonneg.mpr (Real.one_le_exp ht))
    · exact mul_nonneg_of_nonpos_of_nonpos ht (sub_nonpos.mpr (Real.exp_le_one_iff.mpr ht))
  have hpos_fac : 0 ≤ (b - a) * ((E + 1) * Complex.normSq (u : ℂ) +
      (E * Complex.normSq (u : ℂ) + 1) * u.re) /
      (Complex.normSq ((u : ℂ) + 1) *
        Complex.normSq ((((↑(dilation t) : PSL(2, ℝ)) • u : ℍ) : ℂ) + 1)) := by positivity
  calc 0 ≤ (t * (E - 1)) * ((b - a) * ((E + 1) * Complex.normSq (u : ℂ) +
          (E * Complex.normSq (u : ℂ) + 1) * u.re) /
          (Complex.normSq ((u : ℂ) + 1) *
            Complex.normSq ((((↑(dilation t) : PSL(2, ℝ)) • u : ℍ) : ℂ) + 1))) :=
        mul_nonneg htE hpos_fac
    _ = t * ((b - a) * (E - 1) * ((E + 1) * Complex.normSq (u : ℂ) +
          (E * Complex.normSq (u : ℂ) + 1) * u.re) /
          (Complex.normSq ((u : ℂ) + 1) *
            Complex.normSq ((((↑(dilation t) : PSL(2, ℝ)) • u : ℍ) : ℂ) + 1))) := by ring

/-! ### 5. Orientation-preserving criterion on `OnePoint ℝ` -/

private def cayleyAngle (x : ℝ) : ℝ := π + 2 * Real.arctan x

private theorem cayleyAngle_mem_Ioo (x : ℝ) : cayleyAngle x ∈ Set.Ioo (0 : ℝ) (2 * π) := by
  dsimp only [cayleyAngle]
  exact ⟨by linarith [Real.neg_pi_div_two_lt_arctan x], by linarith [Real.arctan_lt_pi_div_two x]⟩

private theorem cayleyAngle_strictMono : StrictMono cayleyAngle := fun _ _ h ↦ by
  dsimp only [cayleyAngle]; linarith [Real.arctan_strictMono h]

private theorem circle_exp_cayleyAngle (x : ℝ) :
    Circle.exp (cayleyAngle x) = TauCeti.UpperHalfPlane.cayleyBoundary (x : OnePoint ℝ) := by
  apply Circle.coe_injective
  rw [Circle.coe_exp, TauCeti.UpperHalfPlane.cayleyBoundary_coe, TauCeti.coe_boundaryCayley]
  dsimp only [cayleyAngle]
  rw [show ((π + 2 * Real.arctan x : ℝ) : ℂ) * Complex.I =
      (π : ℂ) * Complex.I + 2 * ((Real.arctan x : ℂ) * Complex.I) by push_cast; ring,
    Complex.exp_add, Complex.exp_pi_mul_I, show 2 * ((Real.arctan x : ℂ) * Complex.I) =
      (2 : ℕ) * ((Real.arctan x : ℂ) * Complex.I) by push_cast; ring,
    Complex.exp_natCast_mul, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_arctan, Real.sin_arctan]
  have hsq : √(1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
  have hrt : (√(1 + x ^ 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'
  have hden : (x : ℂ) + Complex.I ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this
  have hsqC : (√(1 + x ^ 2) : ℂ) ^ 2 = 1 + (x : ℂ) ^ 2 := by exact_mod_cast hsq
  have h1x : (1 : ℂ) + (x : ℂ) ^ 2 ≠ 0 := by
    exact_mod_cast (by positivity : (0 : ℝ) < 1 + x ^ 2).ne'
  push_cast
  rw [add_sq, div_pow, mul_pow, div_pow, Complex.I_sq, hsqC]
  field_simp [hrt, h1x, hden]
  rw [hsqC]; ring_nf; rw [Complex.I_sq]; ring

/-- A homeomorphism `F : OnePoint ℝ ≃ₜ OnePoint ℝ` that fixes `0` and `∞` and maps `1` to a
positive real number is orientation-preserving. -/
theorem isOrientationPreservingBoundary_of_fix_zero_infty_pos {F : OnePoint ℝ ≃ₜ OnePoint ℝ}
    (h0 : F ((0 : ℝ) : OnePoint ℝ) = ((0 : ℝ) : OnePoint ℝ))
    (hi : F ∞ = ∞)
    (hpos : ∃ y : ℝ, 0 < y ∧ F ((1 : ℝ) : OnePoint ℝ) = (y : OnePoint ℝ)) :
    TauCeti.UpperHalfPlane.IsOrientationPreservingBoundary F := by
  rw [TauCeti.UpperHalfPlane.isOrientationPreservingBoundary_def]
  set h : Circle ≃ₜ Circle := TauCeti.UpperHalfPlane.boundaryToCircle F
  have hh_apply : ∀ ξ : OnePoint ℝ,
      h (TauCeti.UpperHalfPlane.cayleyBoundary ξ) =
        TauCeti.UpperHalfPlane.cayleyBoundary (F ξ) := fun ξ ↦ by
    simp [h, TauCeti.UpperHalfPlane.boundaryToCircle_def]
  have hh1 : h 1 = 1 := by
    rw [← TauCeti.UpperHalfPlane.cayleyBoundary_infty, hh_apply, hi]
  have hcb0 : TauCeti.UpperHalfPlane.cayleyBoundary ((0 : ℝ) : OnePoint ℝ) = Circle.exp π := by
    rw [← circle_exp_cayleyAngle 0]
    simp [cayleyAngle]
  have hh_neg1 : h (Circle.exp π) = Circle.exp π := by
    rw [← hcb0, hh_apply, h0]
  obtain ⟨L₀, hL₀⟩ := h.toContinuousMap.exists_isCircleLift
  have hL0_exp : Circle.exp (L₀ 0) = Circle.exp 0 := by
    rw [hL₀.exp_eq 0, Circle.exp_zero]
    exact hh1
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp hL0_exp
  let L : ℝ → ℝ := fun t ↦ L₀ t + (-m : ℤ) * (2 * π)
  have hL : h.toContinuousMap.IsCircleLift L := hL₀.add_int_mul_const (-m)
  have hL_zero : L 0 = 0 := by
    dsimp only [L]
    rw [hm, zero_add]
    push_cast
    ring
  rw [Homeomorph.circleOrientationHom_eq_one_iff_strictMono h hL]
  rcases Homeomorph.strictMono_or_strictAnti_of_isCircleLift h hL with hmono | hanti
  · exact hmono
  · exfalso
    have hdeg : h.toContinuousMap.circleDegree = -1 := by
      have hori : Homeomorph.circleOrientationHom h = -1 :=
        (Homeomorph.circleOrientationHom_eq_neg_one_iff_strictAnti h hL).mpr hanti
      rw [← Homeomorph.val_circleOrientationHom h, hori]
      rfl
    have hL2pi : L (2 * π) = -(2 * π) := by
      have hadd := hL.add_two_pi 0
      rw [zero_add, hL_zero, zero_add, hdeg] at hadd
      push_cast at hadd
      linarith
    have hLpi_lt : L π < 0 := by
      rw [← hL_zero]
      exact hanti Real.pi_pos
    have hLpi_gt : -(2 * π) < L π := by
      rw [← hL2pi]
      exact hanti (by linarith [Real.pi_pos])
    have hLpi_exp : Circle.exp (L π) = Circle.exp (-π) := by
      rw [hL.exp_eq π]
      change h (Circle.exp π) = Circle.exp (-π)
      rw [hh_neg1]
      rw [Circle.exp_eq_exp]
      exact ⟨1, by push_cast; ring⟩
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.mp hLpi_exp
    have hk0 : k = 0 := by
      have h1 : (-1 : ℝ) < (k : ℝ) := by
        have : -(2 * π) < -π + (k : ℝ) * (2 * π) := hk ▸ hLpi_gt
        nlinarith [Real.pi_pos]
      have h2 : (k : ℝ) < 1 := by
        have : -π + (k : ℝ) * (2 * π) < 0 := hk ▸ hLpi_lt
        nlinarith [Real.pi_pos]
      have hk1 : -1 < k := by exact_mod_cast h1
      have hk2 : k < 1 := by exact_mod_cast h2
      omega
    have hLpi : L π = -π := by
      rw [hk, hk0]
      simp
    have hca1 : cayleyAngle 1 = 3 * π / 2 := by
      dsimp only [cayleyAngle]
      rw [Real.arctan_one]
      ring
    have hL32_lt : L (3 * π / 2) < -π := by
      rw [← hLpi]
      exact hanti (by linarith [Real.pi_pos])
    have hL32_gt : -(2 * π) < L (3 * π / 2) := by
      rw [← hL2pi]
      exact hanti (by linarith [Real.pi_pos])
    obtain ⟨y, hy_pos, hy_eq⟩ := hpos
    have hcay_y_gt : π < cayleyAngle y := by
      have h0ca : cayleyAngle 0 = π := by simp [cayleyAngle]
      rw [← h0ca]
      exact cayleyAngle_strictMono hy_pos
    have hcay_y_lt : cayleyAngle y < 2 * π := (cayleyAngle_mem_Ioo y).2
    have hexp_eq : Circle.exp (L (3 * π / 2) + 2 * π) = Circle.exp (cayleyAngle y) := by
      rw [Circle.exp_add_two_pi, hL.exp_eq (3 * π / 2)]
      change h (Circle.exp (3 * π / 2)) = Circle.exp (cayleyAngle y)
      rw [← hca1, circle_exp_cayleyAngle 1, hh_apply, hy_eq, circle_exp_cayleyAngle y]
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.mp hexp_eq
    have hn_neg : (n : ℝ) < 0 := by
      have hlt : L (3 * π / 2) + 2 * π < π := by linarith
      nlinarith [Real.pi_pos]
    have hn_gt : (-1 : ℝ) < (n : ℝ) := by
      have hgt : 0 < L (3 * π / 2) + 2 * π := by linarith
      nlinarith [Real.pi_pos]
    have hn1 : n < 0 := by exact_mod_cast hn_neg
    have hn2 : -1 < n := by exact_mod_cast hn_gt
    omega

end PaperLib.UpperHalfPlane

end
