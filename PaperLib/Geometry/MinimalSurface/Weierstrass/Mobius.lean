module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Spherical Conformal Isometries and Area-Preserving Möbius Transformations

Spherical conformal isometry equation, general and $\mathrm{SU}(2)$ fractional linear
transformations, and algebraic classification of area-preserving Möbius transformations:

1. **Spherical conformal isometry equation (`IsSphericalIsometryOn`)**:
   conformal factor identity `‖deriv h w‖ = (1 + ‖h w‖²) / (1 + ‖w‖²)`, derivative positivity
   and nonvanishing, monotonicity, identity, and composition closure under `Set.MapsTo`.
2. **General and $\mathrm{SU}(2)$ spherical Möbius transformations (`mobiusMap`, `su2Mobius`)**:
   explicit complex derivatives, norm formulas, Pythagorean numerator identity
   `‖cw + star a‖² + ‖aw - star c‖² = (‖a‖² + ‖c‖²)(1 + ‖w‖²)`, spherical isometry
   verification away from poles, radial normalization to `‖a'‖² + ‖c'‖² = 1`, group
   composition and inversion, and basepoint-centering maps `su2CenterFromZero` and
   `su2CenterToZero`.
3. **Classification of area-preserving Möbius transformations**:
   for `ad - bc = 1`, any Möbius transformation satisfying `IsSphericalIsometryOn` on a nonempty
   open pole-free set satisfies `d = star a`, `b = -star c`, and `‖a‖² + ‖c‖² = 1`; general
   unnormalized corollary for `ad - bc ≠ 0`.

## Main declarations

- `WeierstrassMinimalSurface.IsSphericalIsometryOn`,
  `WeierstrassMinimalSurface.isSphericalIsometryOn_iff`,
  `WeierstrassMinimalSurface.IsSphericalIsometryOn.deriv_pos`,
  `WeierstrassMinimalSurface.IsSphericalIsometryOn.deriv_ne_zero`,
  `WeierstrassMinimalSurface.IsSphericalIsometryOn.mono`,
  `WeierstrassMinimalSurface.isSphericalIsometryOn_id`,
  `WeierstrassMinimalSurface.IsSphericalIsometryOn.comp`.
- `WeierstrassMinimalSurface.mobiusMap`, `WeierstrassMinimalSurface.hasDerivAt_mobiusMap`,
  `WeierstrassMinimalSurface.deriv_mobiusMap`,
  `WeierstrassMinimalSurface.differentiableOn_mobiusMap`.
- `WeierstrassMinimalSurface.su2Mobius`, `WeierstrassMinimalSurface.su2Mobius_eq_mobiusMap`,
  `WeierstrassMinimalSurface.hasDerivAt_su2Mobius`, `WeierstrassMinimalSurface.deriv_su2Mobius`,
  `WeierstrassMinimalSurface.norm_deriv_su2Mobius`,
  `WeierstrassMinimalSurface.norm_su2_denom_sq_add_num_sq`,
  `WeierstrassMinimalSurface.one_add_norm_su2Mobius_sq`,
  `WeierstrassMinimalSurface.isSphericalIsometryOn_su2Mobius`,
  `WeierstrassMinimalSurface.exists_normalized_su2Mobius`,
  `WeierstrassMinimalSurface.su2Mobius_comp`,
  `WeierstrassMinimalSurface.su2Mobius_inv_left`,
  `WeierstrassMinimalSurface.su2CenterFromZero`,
  `WeierstrassMinimalSurface.su2CenterToZero`.
- `WeierstrassMinimalSurface.eq_su2_of_normalized_mobius_sphericalIsometry`,
  `WeierstrassMinimalSurface.eq_su2_of_normalized_mobius_sphericalIsometry_compl`,
  `WeierstrassMinimalSurface.exists_su2Mobius_of_mobius_sphericalIsometry`.

## References

* Ande M. Sonnet, Epifanio G. Virga, *Neutral Deformation Modes of Minimal Surfaces*,
  arXiv:2510.12987 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Set Topology

noncomputable section

namespace WeierstrassMinimalSurface

private lemma norm_sq_eq_re_im (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

private lemma mul_star_self_eq_norm_sq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  simpa [Complex.star_def] using Complex.mul_conj' z

private lemma star_mul_self_eq_norm_sq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, mul_star_self_eq_norm_sq]

private lemma isOpen_linear_ne_zero (c d : ℂ) : IsOpen {z : ℂ | c * z + d ≠ 0} :=
  isOpen_ne_fun (continuous_const.mul continuous_id |>.add continuous_const) continuous_const

/-- Algebraic construction of a complex square root `s ^ 2 = Δ` for any `Δ : ℂ`. -/
private lemma exists_sq_eq_complex (Δ : ℂ) : ∃ s : ℂ, s ^ 2 = Δ := by
  set r : ℝ := ‖Δ‖
  by_cases him : Δ.im = 0
  · by_cases hre : 0 ≤ Δ.re
    · refine ⟨Real.sqrt Δ.re, Complex.ext ?_ ?_⟩
      · rw [sq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, ← sq,
          Real.sq_sqrt hre]
      · rw [sq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, add_zero,
          him]
    · push Not at hre
      have hneg : 0 ≤ -Δ.re := by linarith
      refine ⟨Real.sqrt (-Δ.re) * Complex.I, Complex.ext ?_ ?_⟩
      · simp only [sq, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_sub]
        linarith [Real.sq_sqrt hneg]
      · simp only [sq, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, sub_zero, add_zero, him]
  · set x : ℝ := Real.sqrt ((r + Δ.re) / 2)
    set y : ℝ := (if 0 ≤ Δ.im then 1 else -1) * Real.sqrt ((r - Δ.re) / 2)
    have hr_ge : |Δ.re| ≤ r := Complex.abs_re_le_norm Δ
    have hx_nn : 0 ≤ (r + Δ.re) / 2 := by linarith [neg_le_of_abs_le hr_ge]
    have hy_nn : 0 ≤ (r - Δ.re) / 2 := by linarith [le_of_abs_le hr_ge]
    have hxy_prod : 2 * (x * y) = Δ.im := by
      have hprod : Real.sqrt ((r + Δ.re) / 2) * Real.sqrt ((r - Δ.re) / 2) = |Δ.im| / 2 := by
        rw [← Real.sqrt_mul hx_nn,
          show ((r + Δ.re) / 2) * ((r - Δ.re) / 2) = (r ^ 2 - Δ.re ^ 2) / 4 by ring,
          norm_sq_eq_re_im Δ, add_sub_cancel_left,
          show Δ.im ^ 2 / 4 = (Δ.im / 2) ^ 2 by ring,
          Real.sqrt_sq_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      simp only [x, y]
      rw [show 2 * (Real.sqrt ((r + Δ.re) / 2) *
          ((if 0 ≤ Δ.im then 1 else -1) * Real.sqrt ((r - Δ.re) / 2))) =
          2 * (if 0 ≤ Δ.im then 1 else -1) *
            (Real.sqrt ((r + Δ.re) / 2) * Real.sqrt ((r - Δ.re) / 2)) by ring, hprod]
      split_ifs with hsign
      · rw [abs_of_nonneg hsign]; ring
      · push Not at hsign; rw [abs_of_neg hsign]; ring
    refine ⟨⟨x, y⟩, Complex.ext ?_ ?_⟩
    · rw [sq, Complex.mul_re]; dsimp only
      have hx2 : x * x = (r + Δ.re) / 2 := by simpa [x, sq] using Real.sq_sqrt hx_nn
      have hy2 : y * y = (r - Δ.re) / 2 := by
        have hs2 : (if 0 ≤ Δ.im then (1 : ℝ) else -1) ^ 2 = 1 := by split_ifs <;> norm_num
        calc y * y = (if 0 ≤ Δ.im then 1 else -1) ^ 2 *
              Real.sqrt ((r - Δ.re) / 2) ^ 2 := by dsimp only [y]; ring
          _ = (r - Δ.re) / 2 := by rw [hs2, one_mul, Real.sq_sqrt hy_nn]
      linarith
    · rw [sq, Complex.mul_im]; dsimp only; linarith

/-! ### 1. Spherical conformal isometry equation -/

/-- A complex function `h : ℂ → ℂ` is a **spherical conformal isometry** on `Ω ⊆ ℂ` if `h` is
complex-differentiable on `Ω` and preserves the spherical metric conformal factor
`2 / (1 + ‖w‖ ^ 2)`, i.e., `‖deriv h w‖ = (1 + ‖h w‖ ^ 2) / (1 + ‖w‖ ^ 2)` for every `w ∈ Ω`. -/
def IsSphericalIsometryOn (h : ℂ → ℂ) (Ω : Set ℂ) : Prop :=
  DifferentiableOn ℂ h Ω ∧ ∀ w ∈ Ω, ‖deriv h w‖ = (1 + ‖h w‖ ^ 2) / (1 + ‖w‖ ^ 2)

/-- Definitional unfolding of `IsSphericalIsometryOn`. -/
theorem isSphericalIsometryOn_def (h : ℂ → ℂ) (Ω : Set ℂ) :
    IsSphericalIsometryOn h Ω =
      (DifferentiableOn ℂ h Ω ∧ ∀ w ∈ Ω, ‖deriv h w‖ = (1 + ‖h w‖ ^ 2) / (1 + ‖w‖ ^ 2)) := rfl

@[simp, grind =]
theorem isSphericalIsometryOn_iff {h : ℂ → ℂ} {Ω : Set ℂ} :
    IsSphericalIsometryOn h Ω ↔
      DifferentiableOn ℂ h Ω ∧ ∀ w ∈ Ω, ‖deriv h w‖ = (1 + ‖h w‖ ^ 2) / (1 + ‖w‖ ^ 2) :=
  Iff.rfl

/-- At any point of `Ω`, the derivative norm of a spherical conformal isometry is strictly
positive. -/
theorem IsSphericalIsometryOn.deriv_pos {h : ℂ → ℂ} {Ω : Set ℂ}
    (hh : IsSphericalIsometryOn h Ω) {w : ℂ} (hw : w ∈ Ω) :
    0 < ‖deriv h w‖ := by rw [hh.2 w hw]; positivity

/-- At any point of `Ω`, the complex derivative of a spherical conformal isometry is nonzero. -/
theorem IsSphericalIsometryOn.deriv_ne_zero {h : ℂ → ℂ} {Ω : Set ℂ}
    (hh : IsSphericalIsometryOn h Ω) {w : ℂ} (hw : w ∈ Ω) :
    deriv h w ≠ 0 := norm_pos_iff.mp (hh.deriv_pos hw)

/-- Restricting a spherical conformal isometry to a subset preserves `IsSphericalIsometryOn`. -/
theorem IsSphericalIsometryOn.mono {h : ℂ → ℂ} {Ω₁ Ω₂ : Set ℂ}
    (hh : IsSphericalIsometryOn h Ω₂) (hsub : Ω₁ ⊆ Ω₂) :
    IsSphericalIsometryOn h Ω₁ :=
  ⟨hh.1.mono hsub, fun w hw ↦ hh.2 w (hsub hw)⟩

/-- The identity map on any domain `Ω ⊆ ℂ` is a spherical conformal isometry. -/
theorem isSphericalIsometryOn_id (Ω : Set ℂ) : IsSphericalIsometryOn id Ω :=
  ⟨differentiableOn_id, fun w _ ↦ by
    have hpos : (1 : ℝ) + ‖w‖ ^ 2 ≠ 0 := by positivity
    simp [div_self hpos]⟩

/-- Spherical conformal isometries are closed under composition along `Set.MapsTo`. -/
theorem IsSphericalIsometryOn.comp {g h : ℂ → ℂ} {Ω₁ Ω₂ : Set ℂ}
    (hg : IsSphericalIsometryOn g Ω₂) (hh : IsSphericalIsometryOn h Ω₁)
    (hmap : MapsTo h Ω₁ Ω₂) :
    IsSphericalIsometryOn (g ∘ h) Ω₁ := by
  refine ⟨hg.1.comp hh.1 hmap, fun w hw ↦ ?_⟩
  rw [deriv_comp w (differentiableAt_of_deriv_ne_zero (hg.deriv_ne_zero (hmap hw)))
    (differentiableAt_of_deriv_ne_zero (hh.deriv_ne_zero hw)),
    norm_mul, hg.2 (h w) (hmap hw), hh.2 w hw, Function.comp_apply]
  have h1 : (1 : ℝ) + ‖h w‖ ^ 2 ≠ 0 := by positivity
  have h2 : (1 : ℝ) + ‖w‖ ^ 2 ≠ 0 := by positivity
  field_simp [h1, h2]

/-! ### 2. General and $\mathrm{SU}(2)$ spherical Möbius transformations -/

/-- General planar fractional linear (Möbius) transformation `w ↦ (a * w + b) / (c * w + d)`. -/
def mobiusMap (a b c d w : ℂ) : ℂ := (a * w + b) / (c * w + d)

/-- Definitional unfolding of `mobiusMap`. -/
theorem mobiusMap_def (a b c d w : ℂ) : mobiusMap a b c d w = (a * w + b) / (c * w + d) := rfl

@[simp, grind =]
theorem mobiusMap_apply (a b c d w : ℂ) : mobiusMap a b c d w = (a * w + b) / (c * w + d) := rfl

/-- Complex derivative of `mobiusMap a b c d` at any point `w` with `c * w + d ≠ 0`. -/
theorem hasDerivAt_mobiusMap (a b c d w : ℂ) (hw : c * w + d ≠ 0) :
    HasDerivAt (mobiusMap a b c d) ((a * d - b * c) / (c * w + d) ^ 2) w := by
  have hnum : HasDerivAt (fun z ↦ a * z + b) a w := by
    simpa using (hasDerivAt_id w).const_mul a |>.add_const b
  have hden : HasDerivAt (fun z ↦ c * z + d) c w := by
    simpa using (hasDerivAt_id w).const_mul c |>.add_const d
  have hdiv : HasDerivAt (mobiusMap a b c d)
      ((a * (c * w + d) - (a * w + b) * c) / (c * w + d) ^ 2) w := hnum.div hden hw
  rwa [show (a * (c * w + d) - (a * w + b) * c) / (c * w + d) ^ 2 =
    (a * d - b * c) / (c * w + d) ^ 2 by ring] at hdiv

/-- Value of `deriv (mobiusMap a b c d) w` away from the pole `c * w + d = 0`. -/
theorem deriv_mobiusMap (a b c d w : ℂ) (hw : c * w + d ≠ 0) :
    deriv (mobiusMap a b c d) w = (a * d - b * c) / (c * w + d) ^ 2 :=
  (hasDerivAt_mobiusMap a b c d w hw).deriv

/-- `mobiusMap a b c d` is complex-differentiable on any set avoiding its pole locus. -/
theorem differentiableOn_mobiusMap (a b c d : ℂ) {Ω : Set ℂ} (hΩ : ∀ w ∈ Ω, c * w + d ≠ 0) :
    DifferentiableOn ℂ (mobiusMap a b c d) Ω :=
  fun w hw ↦ (hasDerivAt_mobiusMap a b c d w (hΩ w hw)).differentiableAt.differentiableWithinAt

/-- Special $\mathrm{SU}(2)$ (unitary/spherical) Möbius transformation
`w ↦ (a * w - star c) / (c * w + star a)`. -/
def su2Mobius (a c w : ℂ) : ℂ := (a * w - star c) / (c * w + star a)

/-- Definitional unfolding of `su2Mobius`. -/
theorem su2Mobius_def (a c w : ℂ) : su2Mobius a c w = (a * w - star c) / (c * w + star a) := rfl

@[simp, grind =]
theorem su2Mobius_apply (a c w : ℂ) : su2Mobius a c w = (a * w - star c) / (c * w + star a) := rfl

/-- `su2Mobius a c` is the specialization of `mobiusMap` to `b = -star c` and `d = star a`. -/
theorem su2Mobius_eq_mobiusMap (a c : ℂ) :
    su2Mobius a c = mobiusMap a (-star c) c (star a) := by ext w; simp [sub_eq_add_neg]

/-- At `(a, c) = (1, 0)`, `su2Mobius` is the identity map on `ℂ`. -/
@[grind =]
theorem su2Mobius_one_zero (w : ℂ) : su2Mobius 1 0 w = w := by simp

/-- Complex derivative of `su2Mobius a c` away from `c * w + star a = 0`. -/
theorem hasDerivAt_su2Mobius (a c w : ℂ) (hw : c * w + star a ≠ 0) :
    HasDerivAt (su2Mobius a c) (((‖a‖ ^ 2 + ‖c‖ ^ 2 : ℝ) : ℂ) / (c * w + star a) ^ 2) w := by
  rw [su2Mobius_eq_mobiusMap]
  convert hasDerivAt_mobiusMap a (-star c) c (star a) w hw using 2
  rw [neg_mul, sub_neg_eq_add, mul_star_self_eq_norm_sq, star_mul_self_eq_norm_sq]
  push_cast; ring

/-- Value of `deriv (su2Mobius a c) w` away from `c * w + star a = 0`. -/
theorem deriv_su2Mobius (a c w : ℂ) (hw : c * w + star a ≠ 0) :
    deriv (su2Mobius a c) w = ((‖a‖ ^ 2 + ‖c‖ ^ 2 : ℝ) : ℂ) / (c * w + star a) ^ 2 :=
  (hasDerivAt_su2Mobius a c w hw).deriv

/-- `su2Mobius a c` is complex-differentiable on any set avoiding `c * w + star a = 0`. -/
theorem differentiableOn_su2Mobius (a c : ℂ) {Ω : Set ℂ} (hΩ : ∀ w ∈ Ω, c * w + star a ≠ 0) :
    DifferentiableOn ℂ (su2Mobius a c) Ω :=
  fun w hw ↦ (hasDerivAt_su2Mobius a c w (hΩ w hw)).differentiableAt.differentiableWithinAt

/-- Norm of the derivative of `su2Mobius a c` away from `c * w + star a = 0`. -/
theorem norm_deriv_su2Mobius (a c w : ℂ) (hw : c * w + star a ≠ 0) :
    ‖deriv (su2Mobius a c) w‖ = (‖a‖ ^ 2 + ‖c‖ ^ 2) / ‖c * w + star a‖ ^ 2 := by
  rw [deriv_su2Mobius a c w hw, norm_div, Complex.norm_real, norm_pow,
    Real.norm_of_nonneg (by positivity)]

/-- Fundamental $\mathrm{SU}(2)$ Pythagorean numerator identity:
`‖c * w + star a‖ ^ 2 + ‖a * w - star c‖ ^ 2 = (‖a‖ ^ 2 + ‖c‖ ^ 2) * (1 + ‖w‖ ^ 2)`. -/
theorem norm_su2_denom_sq_add_num_sq (a c w : ℂ) :
    ‖c * w + star a‖ ^ 2 + ‖a * w - star c‖ ^ 2 = (‖a‖ ^ 2 + ‖c‖ ^ 2) * (1 + ‖w‖ ^ 2) := by
  simp only [norm_sq_eq_re_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring

/-- Spherical metric conformal factor identity for `su2Mobius a c`: away from the pole,
`1 + ‖su2Mobius a c w‖ ^ 2 = (‖a‖ ^ 2 + ‖c‖ ^ 2) * (1 + ‖w‖ ^ 2) / ‖c * w + star a‖ ^ 2`. -/
theorem one_add_norm_su2Mobius_sq (a c w : ℂ) (hw : c * w + star a ≠ 0) :
    1 + ‖su2Mobius a c w‖ ^ 2 =
      (‖a‖ ^ 2 + ‖c‖ ^ 2) * (1 + ‖w‖ ^ 2) / ‖c * w + star a‖ ^ 2 := by
  rw [su2Mobius_def, norm_div, div_pow,
    one_add_div (pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)), norm_su2_denom_sq_add_num_sq]

/-- Every non-trivial $\mathrm{SU}(2)$ Möbius transformation (`‖a‖ ^ 2 + ‖c‖ ^ 2 ≠ 0`, equivalently
`(a, c) ≠ (0, 0)`) is a spherical conformal isometry on any pole-free domain `Ω`. -/
theorem isSphericalIsometryOn_su2Mobius {a c : ℂ} (hac : ‖a‖ ^ 2 + ‖c‖ ^ 2 ≠ 0)
    {Ω : Set ℂ} (hΩ : ∀ w ∈ Ω, c * w + star a ≠ 0) :
    IsSphericalIsometryOn (su2Mobius a c) Ω := by
  refine ⟨differentiableOn_su2Mobius a c hΩ, fun w hw ↦ ?_⟩
  have h1w : (1 : ℝ) + ‖w‖ ^ 2 ≠ 0 := by positivity
  rw [norm_deriv_su2Mobius a c w (hΩ w hw), one_add_norm_su2Mobius_sq a c w (hΩ w hw)]
  field_simp [h1w]

/-- Rescaling `(a, c)` by a nonzero real scalar leaves `su2Mobius` unchanged. -/
theorem su2Mobius_scale_real (a c : ℂ) {r : ℝ} (hr : r ≠ 0) :
    su2Mobius ((r : ℂ) * a) ((r : ℂ) * c) = su2Mobius a c := by
  ext w
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  rw [su2Mobius_def, su2Mobius_def, show star ((r : ℂ) * c) = (r : ℂ) * star c by simp,
    show star ((r : ℂ) * a) = (r : ℂ) * star a by simp,
    show (r : ℂ) * a * w - (r : ℂ) * star c = (r : ℂ) * (a * w - star c) by ring,
    show (r : ℂ) * c * w + (r : ℂ) * star a = (r : ℂ) * (c * w + star a) by ring,
    mul_div_mul_left _ _ hrc]

/-- Explicit normalization of any nonzero pair `(a, c) ≠ (0, 0)` to `(a / √R, c / √R)` with
`R = ‖a‖ ^ 2 + ‖c‖ ^ 2`, achieving `‖a'‖ ^ 2 + ‖c'‖ ^ 2 = 1` and preserving `su2Mobius` and the
nonvanishing denominator condition. -/
theorem exists_normalized_su2Mobius {a c : ℂ} (hac : (a, c) ≠ (0, 0)) :
    let R : ℝ := ‖a‖ ^ 2 + ‖c‖ ^ 2
    let a' : ℂ := a / Real.sqrt R
    let c' : ℂ := c / Real.sqrt R
    0 < R ∧ ‖a'‖ ^ 2 + ‖c'‖ ^ 2 = 1 ∧ su2Mobius a c = su2Mobius a' c' ∧
      ∀ w : ℂ, (c' * w + star a' ≠ 0 ↔ c * w + star a ≠ 0) := by
  intro R a' c'
  have hR_pos : 0 < R := by
    by_contra! hle
    exact hac (Prod.ext (norm_eq_zero.mp (by nlinarith [sq_nonneg ‖a‖, sq_nonneg ‖c‖]))
      (norm_eq_zero.mp (by nlinarith [sq_nonneg ‖a‖, sq_nonneg ‖c‖])))
  have hsqrt_pos : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR_pos
  have hsqrt_c_ne : ((Real.sqrt R : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqrt_pos.ne'
  refine ⟨hR_pos, ?_, ?_, fun w ↦ ?_⟩
  · simp only [a', c', norm_div, Complex.norm_real, Real.norm_of_nonneg hsqrt_pos.le, div_pow,
      Real.sq_sqrt hR_pos.le]
    rw [← add_div, div_self hR_pos.ne']
  · rw [show a' = ((Real.sqrt R)⁻¹ : ℝ) * a by simp [a', div_eq_inv_mul],
      show c' = ((Real.sqrt R)⁻¹ : ℝ) * c by simp [c', div_eq_inv_mul],
      su2Mobius_scale_real a c (inv_ne_zero hsqrt_pos.ne')]
  · rw [show c' * w + star a' = (c * w + star a) / Real.sqrt R by
        simp only [a', c', Complex.star_def, map_div₀, Complex.conj_ofReal]; ring,
      ne_eq, div_eq_zero_iff, not_or]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hsqrt_c_ne⟩⟩

/-- Composition formula for $\mathrm{SU}(2)$ Möbius transformations: away from the intermediate
pole `c₁ * w + star a₁ = 0`, composing `su2Mobius a₂ c₂` with `su2Mobius a₁ c₁` yields
`su2Mobius (a₂ * a₁ - star c₂ * c₁) (c₂ * a₁ + star a₂ * c₁)`. -/
theorem su2Mobius_comp (a₂ c₂ a₁ c₁ w : ℂ) (hw : c₁ * w + star a₁ ≠ 0) :
    su2Mobius a₂ c₂ (su2Mobius a₁ c₁ w) =
      su2Mobius (a₂ * a₁ - star c₂ * c₁) (c₂ * a₁ + star a₂ * c₁) w := by
  simp only [su2Mobius_def, star_add, star_sub, star_mul, star_star]
  have hnum : a₂ * ((a₁ * w - star c₁) / (c₁ * w + star a₁)) - star c₂ =
      ((a₂ * a₁ - star c₂ * c₁) * w - (star a₁ * star c₂ + star c₁ * a₂)) /
        (c₁ * w + star a₁) := by
    rw [eq_div_iff hw, sub_mul, mul_div_assoc', div_mul_cancel₀ _ hw]; ring
  have hden : c₂ * ((a₁ * w - star c₁) / (c₁ * w + star a₁)) + star a₂ =
      ((c₂ * a₁ + star a₂ * c₁) * w + (star a₁ * star a₂ - star c₁ * c₂)) /
        (c₁ * w + star a₁) := by
    rw [eq_div_iff hw, add_mul, mul_div_assoc', div_mul_cancel₀ _ hw]; ring
  rw [hnum, hden, div_div_div_cancel_right₀ hw]

/-- Left-inverse formula for normalized $\mathrm{SU}(2)$ Möbius transformations
(`‖a‖ ^ 2 + ‖c‖ ^ 2 = 1`): `su2Mobius (star a) (-c)` inverts `su2Mobius a c` away from
`c * w + star a = 0`, and its denominator at `su2Mobius a c w` is automatically nonzero. -/
theorem su2Mobius_inv_left {a c : ℂ} (hac : ‖a‖ ^ 2 + ‖c‖ ^ 2 = 1) {w : ℂ}
    (hw : c * w + star a ≠ 0) :
    (-c) * su2Mobius a c w + star (star a) ≠ 0 ∧
      su2Mobius (star a) (-c) (su2Mobius a c w) = w := by
  have hac_c : star a * a + c * star c = 1 := by
    rw [star_mul_self_eq_norm_sq, mul_star_self_eq_norm_sq]; exact_mod_cast hac
  refine ⟨?_, ?_⟩
  · rw [su2Mobius_def, star_star,
      show -c * ((a * w - star c) / (c * w + star a)) + a = 1 / (c * w + star a) by
        field_simp [hw]; linear_combination hac_c]
    exact one_div_ne_zero hw
  · rw [su2Mobius_comp (star a) (-c) a c w hw,
      show star a * a - star (-c) * c = 1 by
        rw [star_neg, neg_mul, sub_neg_eq_add, star_mul_self_eq_norm_sq, star_mul_self_eq_norm_sq]
        exact_mod_cast hac,
      show (-c) * a + star (star a) * c = 0 by rw [star_star]; ring, su2Mobius_one_zero]

/-- Normalized $\mathrm{SU}(2)$ Möbius transformation mapping `0 ↦ w₀`:
`su2CenterFromZero w₀ z = su2Mobius ((√(1 + ‖w₀‖ ^ 2))⁻¹) (-star w₀ / √(1 + ‖w₀‖ ^ 2)) z`. -/
def su2CenterFromZero (w₀ z : ℂ) : ℂ :=
  su2Mobius (((Real.sqrt (1 + ‖w₀‖ ^ 2))⁻¹ : ℝ) : ℂ) (-(star w₀) / Real.sqrt (1 + ‖w₀‖ ^ 2)) z

/-- Definitional unfolding of `su2CenterFromZero`. -/
theorem su2CenterFromZero_def (w₀ z : ℂ) :
    su2CenterFromZero w₀ z =
      su2Mobius (((Real.sqrt (1 + ‖w₀‖ ^ 2))⁻¹ : ℝ) : ℂ)
        (-(star w₀) / Real.sqrt (1 + ‖w₀‖ ^ 2)) z := rfl

/-- Normalized $\mathrm{SU}(2)$ Möbius transformation mapping `z₀ ↦ 0`:
`su2CenterToZero z₀ z = su2Mobius ((√(1 + ‖z₀‖ ^ 2))⁻¹) (star z₀ / √(1 + ‖z₀‖ ^ 2)) z`. -/
def su2CenterToZero (z₀ z : ℂ) : ℂ :=
  su2Mobius (((Real.sqrt (1 + ‖z₀‖ ^ 2))⁻¹ : ℝ) : ℂ) (star z₀ / Real.sqrt (1 + ‖z₀‖ ^ 2)) z

/-- Definitional unfolding of `su2CenterToZero`. -/
theorem su2CenterToZero_def (z₀ z : ℂ) :
    su2CenterToZero z₀ z =
      su2Mobius (((Real.sqrt (1 + ‖z₀‖ ^ 2))⁻¹ : ℝ) : ℂ)
        (star z₀ / Real.sqrt (1 + ‖z₀‖ ^ 2)) z := rfl

/-- Normalization, basepoint evaluation `0 ↦ w₀`, and nonvanishing denominator at `0` for
`su2CenterFromZero w₀`. -/
theorem su2CenterFromZero_spec (w₀ : ℂ) :
    let s : ℝ := Real.sqrt (1 + ‖w₀‖ ^ 2)
    let a : ℂ := ((s⁻¹ : ℝ) : ℂ)
    let c : ℂ := -(star w₀) / s
    ‖a‖ ^ 2 + ‖c‖ ^ 2 = 1 ∧ c * 0 + star a ≠ 0 ∧ su2CenterFromZero w₀ 0 = w₀ := by
  intro s a c
  have h1 : 0 < 1 + ‖w₀‖ ^ 2 := by positivity
  have hs_pos : 0 < s := Real.sqrt_pos.mpr h1
  have hs_c_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
  have hs_sq : s ^ 2 = 1 + ‖w₀‖ ^ 2 := Real.sq_sqrt h1.le
  refine ⟨?_, ?_, ?_⟩
  · simp only [a, c, norm_inv, Complex.norm_real, norm_div, norm_neg, norm_star,
      Real.norm_of_nonneg hs_pos.le, inv_pow, div_pow, hs_sq]
    field_simp [h1.ne']
  · simp only [a, mul_zero, zero_add, Complex.star_def, Complex.conj_ofReal]
    exact Complex.ofReal_ne_zero.mpr (inv_ne_zero hs_pos.ne')
  · simp only [su2CenterFromZero_def, su2Mobius_def]
    change (a * 0 - star c) / (c * 0 + star a) = w₀
    have hsc : star c = -(w₀ / s) := by
      simp only [c, star_div₀, star_neg, star_star]
      rw [Complex.star_def, Complex.conj_ofReal, neg_div]
    rw [mul_zero, zero_sub, hsc, neg_neg,
      show c * 0 + star a = 1 / (s : ℂ) by simp [a, one_div],
      div_div_div_cancel_right₀ hs_c_ne, div_one]

@[simp, grind =]
theorem su2CenterFromZero_zero (w₀ : ℂ) : su2CenterFromZero w₀ 0 = w₀ :=
  (su2CenterFromZero_spec w₀).2.2

/-- Normalization, basepoint evaluation `z₀ ↦ 0`, nonvanishing denominator at `z₀`, and left
inverse identity `su2CenterFromZero z₀ (su2CenterToZero z₀ z) = z` away from the pole of
`su2CenterToZero z₀`. -/
theorem su2CenterToZero_spec (z₀ : ℂ) :
    let s : ℝ := Real.sqrt (1 + ‖z₀‖ ^ 2)
    let a : ℂ := ((s⁻¹ : ℝ) : ℂ)
    let c : ℂ := star z₀ / s
    ‖a‖ ^ 2 + ‖c‖ ^ 2 = 1 ∧ c * z₀ + star a ≠ 0 ∧ su2CenterToZero z₀ z₀ = 0 ∧
      ∀ z : ℂ, c * z + star a ≠ 0 → su2CenterFromZero z₀ (su2CenterToZero z₀ z) = z := by
  intro s a c
  have h1 : 0 < 1 + ‖z₀‖ ^ 2 := by positivity
  have hs_pos : 0 < s := Real.sqrt_pos.mpr h1
  have hs_c_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
  have hs_sq : s ^ 2 = 1 + ‖z₀‖ ^ 2 := Real.sq_sqrt h1.le
  have hnorm : ‖a‖ ^ 2 + ‖c‖ ^ 2 = 1 := by
    simp only [a, c, norm_inv, Complex.norm_real, norm_div, norm_star,
      Real.norm_of_nonneg hs_pos.le, inv_pow, div_pow, hs_sq]
    field_simp [h1.ne']
  have hden : c * z₀ + star a ≠ 0 := by
    have hval : c * z₀ + star a = (s : ℂ) := by
      rw [show star a = (s : ℂ)⁻¹ by simp [a]]
      change star z₀ / s * z₀ + (s : ℂ)⁻¹ = s
      rw [div_mul_eq_mul_div, star_mul_self_eq_norm_sq]
      field_simp [hs_c_ne]; norm_cast; linarith
    rwa [hval]
  refine ⟨hnorm, hden, ?_, fun z hz ↦ ?_⟩
  · simp only [su2CenterToZero_def, su2Mobius_def]
    change (a * z₀ - star c) / (c * z₀ + star a) = 0
    have hnum : a * z₀ - star c = 0 := by
      rw [show star c = z₀ / s by simp [c], show a = (s : ℂ)⁻¹ by simp [a],
        div_eq_inv_mul, sub_self]
    rw [hnum, zero_div]
  · have hfrom : su2CenterFromZero z₀ = su2Mobius (star a) (-c) := by
      ext ζ; change su2Mobius a (-(star z₀) / s) ζ = su2Mobius (star a) (-c) ζ
      rw [show star a = a by simp [a], show -c = -(star z₀) / s by simp [c, neg_div]]
    rw [hfrom]; exact (su2Mobius_inv_left hnorm hz).2

@[simp, grind =]
theorem su2CenterToZero_self (z₀ : ℂ) : su2CenterToZero z₀ z₀ = 0 :=
  (su2CenterToZero_spec z₀).2.2.1

/-! ### 3. Classification of area-preserving Möbius transformations -/

/-- Real-polynomial coefficient extraction on a nonempty open planar set: if
`A + B * ‖z‖ ^ 2 + 2 * (C * z).re = 0` for all `z` in a nonempty open set `U ⊆ ℂ`, then
`A = 0`, `B = 0`, and `C = 0`. -/
private lemma eq_zero_of_quad_eq_zero_on_open {A B : ℝ} {C : ℂ} {U : Set ℂ}
    (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    (hquad : ∀ z ∈ U, A + B * ‖z‖ ^ 2 + 2 * (C * z).re = 0) :
    A = 0 ∧ B = 0 ∧ C = 0 := by
  obtain ⟨z₀, hz₀⟩ := hU_ne
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU_open z₀ hz₀
  set δ : ℝ := r / 3
  have hδ_pos : 0 < δ := by positivity
  have hδ_ne : δ ≠ 0 := hδ_pos.ne'
  have h2δ_lt_r : 2 * δ < r := by dsimp only [δ]; linarith
  have hδ_le_2δ : δ ≤ 2 * δ := by linarith
  have heval : ∀ w : ℂ, ‖w‖ ≤ 2 * δ →
      A + B * (z₀.re ^ 2 + z₀.im ^ 2 + 2 * (z₀.re * w.re + z₀.im * w.im) +
        (w.re ^ 2 + w.im ^ 2)) +
        2 * (C.re * (z₀.re + w.re) - C.im * (z₀.im + w.im)) = 0 := fun w hw ↦ by
    have h := hquad (z₀ + w)
      (hr_sub (by rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; linarith))
    rw [norm_sq_eq_re_im] at h; simp only [Complex.add_re, Complex.add_im, Complex.mul_re] at h
    linarith
  have h0 := heval 0 (by simp [hδ_pos.le])
  have hp1 := heval δ (by rw [Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]; exact hδ_le_2δ)
  have hm1 := heval (-(δ : ℂ)) (by
    rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]; exact hδ_le_2δ)
  have hp2 := heval (((2 * δ : ℝ) : ℂ)) (by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)])
  have hpi := heval ((δ : ℂ) * Complex.I) (by
    rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg hδ_pos.le]
    exact hδ_le_2δ)
  have hmi := heval (-((δ : ℂ) * Complex.I)) (by
    rw [norm_neg, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_of_nonneg hδ_pos.le]; exact hδ_le_2δ)
  simp only [Complex.zero_re, Complex.zero_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im] at h0 hp1 hm1 hp2 hpi hmi
  have hB : B = 0 :=
    (mul_eq_zero.mp (show B * δ ^ 2 = 0 by linarith)).resolve_right (pow_ne_zero 2 hδ_ne)
  subst hB
  have hCre : C.re = 0 := (mul_eq_zero.mp (show C.re * δ = 0 by linarith)).resolve_right hδ_ne
  have hCim : C.im = 0 := (mul_eq_zero.mp (show C.im * δ = 0 by linarith)).resolve_right hδ_ne
  rw [hCre, hCim] at h0
  exact ⟨by linarith, rfl, Complex.ext hCre hCim⟩

/-- **Classification of normalized area-preserving Möbius transformations**: if `a * d - b * c = 1`
and `mobiusMap a b c d` satisfies `IsSphericalIsometryOn` on a nonempty open pole-free set
`U ⊆ ℂ`, then `d = star a`, `b = -star c`, `‖a‖ ^ 2 + ‖c‖ ^ 2 = 1`, and
`mobiusMap a b c d = su2Mobius a c`. -/
theorem eq_su2_of_normalized_mobius_sphericalIsometry {a b c d : ℂ}
    (hdet : a * d - b * c = 1) {U : Set ℂ} (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    (hpole : ∀ z ∈ U, c * z + d ≠ 0)
    (hiso : IsSphericalIsometryOn (mobiusMap a b c d) U) :
    d = star a ∧ b = -star c ∧ ‖a‖ ^ 2 + ‖c‖ ^ 2 = 1 ∧
      mobiusMap a b c d = su2Mobius a c := by
  have hpoly : ∀ z ∈ U,
      (‖b‖ ^ 2 + ‖d‖ ^ 2 - 1) + (‖a‖ ^ 2 + ‖c‖ ^ 2 - 1) * ‖z‖ ^ 2 +
        2 * ((a * star b + c * star d) * z).re = 0 := fun z hz ↦ by
    have hczd : c * z + d ≠ 0 := hpole z hz
    have hden_ne : ‖c * z + d‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hczd)
    have h1z_ne : (1 : ℝ) + ‖z‖ ^ 2 ≠ 0 := by positivity
    have heq := hiso.2 z hz
    rw [deriv_mobiusMap a b c d z hczd, hdet, norm_div, norm_one, norm_pow,
      mobiusMap_def, norm_div, div_pow, one_add_div hden_ne] at heq
    have h1 := (div_eq_div_iff hden_ne h1z_ne).mp heq
    rw [div_mul_cancel₀ _ hden_ne, one_mul] at h1
    have hexpand : ‖c * z + d‖ ^ 2 + ‖a * z + b‖ ^ 2 - (1 + ‖z‖ ^ 2) =
        (‖b‖ ^ 2 + ‖d‖ ^ 2 - 1) + (‖a‖ ^ 2 + ‖c‖ ^ 2 - 1) * ‖z‖ ^ 2 +
          2 * ((a * star b + c * star d) * z).re := by
      simp only [norm_sq_eq_re_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
    linarith
  obtain ⟨hbd, hac, _⟩ := eq_zero_of_quad_eq_zero_on_open hU_open hU_ne hpoly
  have hbd1 : ‖b‖ ^ 2 + ‖d‖ ^ 2 = 1 := by linarith
  have hac1 : ‖a‖ ^ 2 + ‖c‖ ^ 2 = 1 := by linarith
  have hdet_re : (a * d - b * c).re = 1 := by rw [hdet]; simp
  have hsum_sq : ‖a - star d‖ ^ 2 + ‖b + star c‖ ^ 2 = 0 := by
    rw [show ‖a - star d‖ ^ 2 + ‖b + star c‖ ^ 2 =
          (‖a‖ ^ 2 + ‖c‖ ^ 2) + (‖b‖ ^ 2 + ‖d‖ ^ 2) - 2 * (a * d - b * c).re by
        simp only [norm_sq_eq_re_im, Complex.sub_re, Complex.sub_im, Complex.add_re,
          Complex.add_im, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring,
      hac1, hbd1, hdet_re]; ring
  have had_zero : a - star d = 0 :=
    norm_eq_zero.mp (by nlinarith [sq_nonneg ‖a - star d‖, sq_nonneg ‖b + star c‖])
  have hd : d = star a := by simpa using congrArg star (sub_eq_zero.mp had_zero).symm
  have hb : b = -star c := eq_neg_of_add_eq_zero_left
    (norm_eq_zero.mp (by nlinarith [sq_nonneg ‖a - star d‖, sq_nonneg ‖b + star c‖]))
  exact ⟨hd, hb, hac1, by rw [su2Mobius_eq_mobiusMap, hb, hd]⟩

/-- Global pole-complement specialization of `eq_su2_of_normalized_mobius_sphericalIsometry` on
`{z : ℂ | c * z + d ≠ 0}`. -/
theorem eq_su2_of_normalized_mobius_sphericalIsometry_compl {a b c d : ℂ}
    (hdet : a * d - b * c = 1)
    (hiso : IsSphericalIsometryOn (mobiusMap a b c d) {z : ℂ | c * z + d ≠ 0}) :
    d = star a ∧ b = -star c ∧ ‖a‖ ^ 2 + ‖c‖ ^ 2 = 1 ∧
      mobiusMap a b c d = su2Mobius a c := by
  have hne : {z : ℂ | c * z + d ≠ 0}.Nonempty := by
    by_cases hc : c = 0
    · exact ⟨0, fun hd0 ↦ by rw [hc, zero_mul, zero_add] at hd0; simp [hc, hd0] at hdet⟩
    · exact ⟨(-d + 1) / c, by change c * ((-d + 1) / c) + d ≠ 0; rw [mul_div_cancel₀ _ hc]; simp⟩
  exact eq_su2_of_normalized_mobius_sphericalIsometry hdet (isOpen_linear_ne_zero c d) hne
    (fun _ hz ↦ hz) hiso

/-- Every unnormalized Möbius transformation (`a * d - b * c ≠ 0`) that is a spherical conformal
isometry on a nonempty open pole-free set `U ⊆ ℂ` equals `su2Mobius a' c'` for some normalized pair
`(a', c')` with `‖a'‖ ^ 2 + ‖c'‖ ^ 2 = 1` and nonvanishing denominator on `U`. -/
theorem exists_su2Mobius_of_mobius_sphericalIsometry {a b c d : ℂ}
    (hdet : a * d - b * c ≠ 0) {U : Set ℂ} (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    (hpole : ∀ z ∈ U, c * z + d ≠ 0)
    (hiso : IsSphericalIsometryOn (mobiusMap a b c d) U) :
    ∃ a' c' : ℂ, ‖a'‖ ^ 2 + ‖c'‖ ^ 2 = 1 ∧
      (∀ z ∈ U, c' * z + star a' ≠ 0) ∧ mobiusMap a b c d = su2Mobius a' c' := by
  obtain ⟨s, hs_sq⟩ := exists_sq_eq_complex (a * d - b * c)
  have hs_ne : s ≠ 0 := fun hs0 ↦
    hdet (by rw [hs0, zero_pow two_ne_zero] at hs_sq; exact hs_sq.symm)
  set a' := a / s; set b' := b / s; set c' := c / s; set d' := d / s
  have hdet' : a' * d' - b' * c' = 1 := by
    simp only [a', b', c', d']; field_simp [hs_ne]; exact hs_sq.symm
  have hmap_eq : mobiusMap a' b' c' d' = mobiusMap a b c d := by
    ext z; simp only [mobiusMap_def, a', b', c', d']; field_simp [hs_ne]
  have hpole' : ∀ z ∈ U, c' * z + d' ≠ 0 := fun z hz ↦ by
    rw [show c' * z + d' = (c * z + d) / s by simp [c', d']; ring]
    exact div_ne_zero (hpole z hz) hs_ne
  obtain ⟨hd', _, hac', hmob'⟩ :=
    eq_su2_of_normalized_mobius_sphericalIsometry hdet' hU_open hU_ne hpole' (hmap_eq.symm ▸ hiso)
  exact ⟨a', c', hac', fun z hz ↦ hd' ▸ hpole' z hz, hmap_eq.symm.trans hmob'⟩

end WeierstrassMinimalSurface
end
