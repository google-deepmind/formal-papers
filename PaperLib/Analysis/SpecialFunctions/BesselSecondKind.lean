module

public import PaperLib.Analysis.CylinderFunction.Hankel

/-!
# Bessel Functions of the Second Kind (Neumann–Weber Functions)

Real analytic theory of Bessel functions of the second kind (Neumann–Weber functions) `Real.besselY`
of arbitrary real order `ν : ℝ` at a real argument `x : ℝ`, bridging `Complex.besselY` from
`PaperLib.Analysis.CylinderFunction.Hankel` to `ℝ` via `besselY ν x = (Complex.besselY ν x).re`
(mirroring `Real.besselJ`):

* `Real.besselY`, `Real.besselY_def`, `Real.besselY_eq_re`, `Real.besselY_zero`,
  `Real.besselY_neg_int`, `Real.besselY_neg_natCast`, `Real.besselY_of_sin_ne_zero`,
  `Real.ofReal_besselY_of_pos`: real-part definition, totalization at `0`, integer-order reflection,
  non-integer sine-cosine formula, and real-complex compatibility on `(0, ∞)`.
* `Real.contDiffOn_besselY_Ioi`, `Real.two_mul_self_mul_besselY`, `Real.hasDerivAt_besselY_div`,
  `Real.hasDerivAt_besselY`, `Real.deriv_besselY_eq_sub_div`, `Real.deriv_besselY`,
  `Real.hasDerivAt_besselY0`, `Real.deriv_besselY0`, `Real.hasDerivAt_mul_besselY1`,
  `Real.hasDerivAt_besselY1`, `Real.deriv_besselY1`: `C^∞` smoothness on `(0, ∞)`, contiguous
  three-term recurrence, general-order derivative formulas, and order-`0` and order-`1` ladder
  derivatives.
* `Real.sq_mul_deriv_deriv_besselY_add`, `Real.sq_mul_deriv_deriv_besselY0_add`,
  `Real.besselJ_mul_besselY_sub`, `Real.besselY_one_half`, `Real.besselY_neg_one_half`: Bessel's
  differential equation on `(0, ∞)`, Lommel's cross-product Wronskian
  `J_ν(x) Y_{ν + 1}(x) - J_{ν + 1}(x) Y_ν(x) = -2 / (π x)`, and spherical closed forms at
  `ν = ±1 / 2`.

## Main declarations

* `Real.besselY`, `Real.besselY_def`, `Real.besselY_eq_re`, `Real.besselY_zero`,
  `Real.besselY_neg_int`, `Real.besselY_neg_natCast`, `Real.besselY_of_sin_ne_zero`,
  `Real.ofReal_besselY_of_pos`
* `Real.contDiffOn_besselY_Ioi`, `Real.two_mul_self_mul_besselY`, `Real.hasDerivAt_besselY_div`,
  `Real.hasDerivAt_besselY`, `Real.deriv_besselY_eq_sub_div`, `Real.deriv_besselY`,
  `Real.hasDerivAt_besselY0`, `Real.deriv_besselY0`, `Real.hasDerivAt_mul_besselY1`,
  `Real.hasDerivAt_besselY1`, `Real.deriv_besselY1`
* `Real.sq_mul_deriv_deriv_besselY_add`, `Real.sq_mul_deriv_deriv_besselY0_add`,
  `Real.besselJ_mul_besselY_sub`, `Real.besselY_one_half`, `Real.besselY_neg_one_half`

## References

* Ali Raza, Sonia Naseer, F D Zaman, A H Kara, *Optimal System and Conservation Laws for the
  Generalized Fisher Equation in Cylindrical Coordinates*, arXiv:2303.17462 (2023) (source
  licensed under CC0 1.0).
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology Real ContDiff

namespace Real

/-! ### Real Bessel function `Real.besselY`, symmetries, and real-complex compatibility -/

/-- The Bessel function of the second kind (Neumann–Weber function) `Y_ν(x)` of real order `ν`
at a real argument `x`, defined as `(Complex.besselY ν x).re` (totalized to `0` at `x = 0`). -/
@[pp_nodot]
def besselY (ν x : ℝ) : ℝ :=
  (Complex.besselY (ν : ℂ) (x : ℂ)).re

/-- Unfolds `Real.besselY` to its defining real-part formula. -/
theorem besselY_def (ν x : ℝ) :
    besselY ν x = (Complex.besselY (ν : ℂ) (x : ℂ)).re := rfl

/-- Real-part bridge `Y_ν(x) = (Complex.besselY ν x).re`. -/
theorem besselY_eq_re (ν x : ℝ) :
    besselY ν x = (Complex.besselY (ν : ℂ) (x : ℂ)).re := rfl

/-- Totalized value `Real.besselY ν 0 = 0`. -/
@[simp, grind =]
theorem besselY_zero (ν : ℝ) : besselY ν 0 = 0 := by
  simp [besselY_def]

/-- Integer-order reflection `Y_{-n}(x) = (-1)^n Y_n(x)` for `n : ℤ` and `x : ℝ`. -/
@[simp, grind =]
theorem besselY_neg_int (n : ℤ) (x : ℝ) :
    besselY (-(n : ℝ)) x = (-1 : ℝ) ^ n * besselY n x := by
  have h := congrArg Complex.re (Complex.besselY_neg_int n (x : ℂ))
  have hmul : ((-1 : ℂ) ^ n * Complex.besselY (n : ℂ) (x : ℂ)).re =
      (-1 : ℝ) ^ n * besselY n x := by
    rw [show (-1 : ℂ) ^ n = (((-1 : ℝ) ^ n : ℝ) : ℂ) by push_cast; rfl,
      Complex.re_ofReal_mul, besselY_eq_re, Complex.ofReal_intCast]
  simpa [besselY_eq_re] using h.trans hmul

/-- Negative natural-order reflection `Y_{-n}(x) = (-1)^n Y_n(x)` for `n : ℕ` and `x : ℝ`. -/
@[simp, grind =]
theorem besselY_neg_natCast (n : ℕ) (x : ℝ) :
    besselY (-(n : ℝ)) x = (-1 : ℝ) ^ n * besselY n x := by
  simpa using besselY_neg_int (n : ℤ) x

/-- Weber's sine-cosine representation `Y_ν(x) = (cos(π ν) J_ν(x) - J_{-ν}(x)) / sin(π ν)`
for non-integer orders (`sin(π ν) ≠ 0`) and `x ≠ 0`. -/
theorem besselY_of_sin_ne_zero {ν x : ℝ} (hν : sin (π * ν) ≠ 0) (hx : x ≠ 0) :
    besselY ν x = (cos (π * ν) * besselJ ν x - besselJ (-ν) x) / sin (π * ν) := by
  have hsinC : Complex.sin (π * (ν : ℂ)) ≠ 0 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_sin]
    exact Complex.ofReal_ne_zero.mpr hν
  have h := congrArg Complex.re
    (Complex.besselY_eq_of_sin_ne_zero (Complex.ofReal_ne_zero.mpr hx) hsinC)
  have hcos : Complex.cos (π * (ν : ℂ)) = ((cos (π * ν) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_cos]
  have hsin : Complex.sin (π * (ν : ℂ)) = ((sin (π * ν) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_sin]
  rw [hcos, hsin, Complex.div_ofReal_re, Complex.sub_re, Complex.re_ofReal_mul,
    ← Complex.ofReal_neg, ← besselJ_eq_re, ← besselJ_eq_re, ← besselY_eq_re] at h
  exact h

/-- For `0 < x`, `(Real.besselY ν x : ℂ) = Complex.besselY ν x`. -/
theorem ofReal_besselY_of_pos (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    (besselY ν x : ℂ) = Complex.besselY (ν : ℂ) (x : ℂ) := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  suffices him : (Complex.besselY (ν : ℂ) (x : ℂ)).im = 0 from
    Complex.ext (by simp [besselY_eq_re]) him.symm
  let seq : ℕ → ℝ := fun n ↦ ν + ((n + 5 : ℕ) : ℝ)⁻¹
  have hseq_sin : ∀ᶠ n : ℕ in atTop, sin (π * seq n) ≠ 0 := by
    by_contra h
    rw [not_eventually] at h
    obtain ⟨n, hn⟩ := h.exists
    obtain ⟨m, hm, hnm⟩ := (h.and_eventually (eventually_gt_atTop n)).exists
    rw [not_ne_iff, Real.sin_eq_zero_iff] at hn hm
    obtain ⟨kn, hkn⟩ := hn
    obtain ⟨km, hkm⟩ := hm
    have hdiff : ((km - kn : ℤ) : ℝ) = ((m + 5 : ℕ) : ℝ)⁻¹ - ((n + 5 : ℕ) : ℝ)⁻¹ := by
      have hsub : ((km - kn : ℤ) : ℝ) * π = (seq m - seq n) * π := by
        push_cast
        linear_combination hkm - hkn
      have hseq_diff : seq m - seq n = ((m + 5 : ℕ) : ℝ)⁻¹ - ((n + 5 : ℕ) : ℝ)⁻¹ := by
        dsimp [seq]
        ring
      rw [← hseq_diff]
      exact mul_right_cancel₀ pi_ne_zero hsub
    have hlt0 : ((km - kn : ℤ) : ℝ) < 0 := by
      rw [hdiff, sub_lt_zero]
      exact inv_strictAnti₀ (by positivity) (by exact_mod_cast Nat.add_lt_add_right hnm 5)
    have hgt_neg1 : (-1 : ℝ) < ((km - kn : ℤ) : ℝ) := by
      rw [hdiff]
      have h1 : (0 : ℝ) < ((m + 5 : ℕ) : ℝ)⁻¹ := by positivity
      have h2 : ((n + 5 : ℕ) : ℝ)⁻¹ < 1 :=
        inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < n + 5))
      linarith
    have hk0 : km - kn < 0 := by exact_mod_cast hlt0
    have hk1 : -1 < km - kn := by exact_mod_cast hgt_neg1
    omega
  have him_ev : ∀ᶠ n : ℕ in atTop, (Complex.besselY ((seq n : ℝ) : ℂ) (x : ℂ)).im = 0 := by
    filter_upwards [hseq_sin] with n hsin
    have hsinC : Complex.sin (π * (seq n : ℂ)) ≠ 0 := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_sin]
      exact Complex.ofReal_ne_zero.mpr hsin
    rw [Complex.besselY_eq_of_sin_ne_zero hx0 hsinC]
    have hcos : Complex.cos (π * (seq n : ℂ)) = ((cos (π * seq n) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_cos]
    have hsin' : Complex.sin (π * (seq n : ℂ)) = ((sin (π * seq n) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_sin]
    rw [hcos, hsin', ← Complex.ofReal_neg, ← ofReal_besselJ_of_pos _ hx,
      ← ofReal_besselJ_of_pos _ hx]
    norm_cast
  have htend_seq : Tendsto (fun n : ℕ ↦ (seq n : ℂ)) atTop (𝓝 (ν : ℂ)) := by
    have ht : Tendsto (fun n : ℕ ↦ ((n + 5 : ℕ) : ℝ)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 4)).congr fun n ↦ by
        dsimp only [Function.comp_apply]
        rw [one_div]
        congr 1
        push_cast
        ring
    simpa [seq] using tendsto_const_nhds.add ((Complex.continuous_ofReal.tendsto 0).comp ht)
  have hcont_im : Continuous fun κ : ℂ ↦ (Complex.besselY κ (x : ℂ)).im :=
    Complex.continuous_im.comp (Complex.differentiable_besselY_order hx0).continuous
  exact tendsto_nhds_unique (hcont_im.continuousAt.tendsto.comp htend_seq)
    (tendsto_const_nhds.congr' (him_ev.mono fun _ h ↦ h.symm))

/-! ### Smoothness, contiguous recurrence, derivatives, and Bessel ODE on `(0, ∞)` -/

/-- `Real.besselY ν` is `C^∞`-smooth on `(0, ∞)`. -/
@[fun_prop]
theorem contDiffOn_besselY_Ioi (ν : ℝ) : ContDiffOn ℝ ∞ (besselY ν) (Ioi 0) := by
  have heq : besselY ν = fun x : ℝ ↦
      Complex.reCLM (Complex.besselY (ν : ℂ) (Complex.ofRealCLM x)) :=
    funext fun x ↦ rfl
  rw [heq]
  refine Complex.reCLM.contDiff.comp_contDiffOn ?_
  refine (((Complex.analyticOnNhd_besselY (ν : ℂ)).contDiffOn
    Complex.isOpen_slitPlane.uniqueDiffOn).restrict_scalars ℝ).comp
    Complex.ofRealCLM.contDiff.contDiffOn fun x (hx : 0 < x) ↦
      Complex.ofReal_mem_slitPlane.mpr hx

/-- Contiguous recurrence `2 ν Y_ν(x) = x Y_{ν - 1}(x) + x Y_{ν + 1}(x)` for `ν, x : ℝ`. -/
theorem two_mul_self_mul_besselY (ν x : ℝ) :
    2 * ν * besselY ν x = x * besselY (ν - 1) x + x * besselY (ν + 1) x := by
  have h := congrArg Complex.re (Complex.two_mul_self_mul_besselY (ν : ℂ) (x : ℂ))
  have hsub : (ν : ℂ) - 1 = ((ν - 1 : ℝ) : ℂ) := by push_cast; ring
  have hadd : (ν : ℂ) + 1 = ((ν + 1 : ℝ) : ℂ) := by push_cast; ring
  rw [hsub, hadd, show (2 : ℂ) * (ν : ℂ) = ((2 * ν : ℝ) : ℂ) by push_cast; ring,
    Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul] at h
  rwa [← besselY_eq_re, ← besselY_eq_re, ← besselY_eq_re] at h

/-- Symmetric derivative `Y_ν'(x) = (Y_{ν - 1}(x) - Y_{ν + 1}(x)) / 2` for `0 < x`. -/
theorem hasDerivAt_besselY_div (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (besselY ν) ((besselY (ν - 1) x - besselY (ν + 1) x) / 2) x := by
  have hc := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
    (Complex.hasDerivAt_besselY_div (ν : ℂ) (Complex.ofReal_mem_slitPlane.mpr hx)).comp_ofReal
  have hsub : (ν : ℂ) - 1 = ((ν - 1 : ℝ) : ℂ) := by push_cast; ring
  have hadd : (ν : ℂ) + 1 = ((ν + 1 : ℝ) : ℂ) := by push_cast; ring
  refine (hc.congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ (besselY_eq_re ν y).symm)).congr_deriv ?_
  dsimp only [Complex.reCLM_apply]
  rw [hsub, hadd, Complex.div_ofNat_re, Complex.sub_re, ← besselY_eq_re, ← besselY_eq_re]

/-- Order-raising derivative `Y_ν'(x) = (ν / x) Y_ν(x) - Y_{ν + 1}(x)` for `0 < x`. -/
theorem hasDerivAt_besselY (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (besselY ν) (ν / x * besselY ν x - besselY (ν + 1) x) x := by
  refine (hasDerivAt_besselY_div ν hx).congr_deriv ?_
  field_simp [hx.ne']
  linear_combination -two_mul_self_mul_besselY ν x

/-- Formula `deriv (Real.besselY ν) x = (Y_{ν - 1}(x) - Y_{ν + 1}(x)) / 2` for `0 < x`. -/
theorem deriv_besselY_eq_sub_div (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (besselY ν) x = (besselY (ν - 1) x - besselY (ν + 1) x) / 2 :=
  (hasDerivAt_besselY_div ν hx).deriv

/-- Formula `deriv (Real.besselY ν) x = (ν / x) Y_ν(x) - Y_{ν + 1}(x)` for `0 < x`. -/
theorem deriv_besselY (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (besselY ν) x = ν / x * besselY ν x - besselY (ν + 1) x :=
  (hasDerivAt_besselY ν hx).deriv

/-- Derivative identity `Y_0'(x) = -Y_1(x)` on `(0, ∞)`. -/
theorem hasDerivAt_besselY0 {x : ℝ} (hx : 0 < x) :
    HasDerivAt (besselY 0) (-besselY 1 x) x := by
  simpa using hasDerivAt_besselY 0 hx

/-- Pointwise derivative `deriv (Real.besselY 0) x = -Real.besselY 1 x` on `(0, ∞)`. -/
theorem deriv_besselY0 {x : ℝ} (hx : 0 < x) : deriv (besselY 0) x = -besselY 1 x :=
  (hasDerivAt_besselY0 hx).deriv

/-- Product derivative identity `(x Y_1(x))' = x Y_0(x)` on `(0, ∞)`. -/
theorem hasDerivAt_mul_besselY1 {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ t * besselY 1 t) (x * besselY 0 x) x := by
  refine ((hasDerivAt_id' x).mul (hasDerivAt_besselY 1 hx)).congr_deriv ?_
  have hrec := two_mul_self_mul_besselY 1 x
  norm_num at hrec
  rw [show (1 : ℝ) + 1 = 2 by norm_num]
  field_simp [hx.ne']
  linear_combination hrec

/-- Derivative identity `Y_1'(x) = Y_0(x) - Y_1(x) / x` on `(0, ∞)`. -/
theorem hasDerivAt_besselY1 {x : ℝ} (hx : 0 < x) :
    HasDerivAt (besselY 1) (besselY 0 x - besselY 1 x / x) x := by
  refine (hasDerivAt_besselY 1 hx).congr_deriv ?_
  have hrec := two_mul_self_mul_besselY 1 x
  norm_num at hrec
  rw [show (1 : ℝ) + 1 = 2 by norm_num]
  field_simp [hx.ne']
  linear_combination hrec

/-- Pointwise derivative `deriv (Real.besselY 1) x = Real.besselY 0 x - Real.besselY 1 x / x` on
`(0, ∞)`. -/
theorem deriv_besselY1 {x : ℝ} (hx : 0 < x) :
    deriv (besselY 1) x = besselY 0 x - besselY 1 x / x :=
  (hasDerivAt_besselY1 hx).deriv

/-- **Bessel's differential equation** for `Real.besselY ν` on `(0, ∞)`. -/
theorem sq_mul_deriv_deriv_besselY_add (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    x ^ 2 * deriv (deriv (besselY ν)) x + x * deriv (besselY ν) x +
      (x ^ 2 - ν ^ 2) * besselY ν x = 0 := by
  have hev : deriv (besselY ν) =ᶠ[𝓝 x] fun y ↦ (besselY (ν - 1) y - besselY (ν + 1) y) / 2 := by
    filter_upwards [eventually_gt_nhds hx] with y hy using deriv_besselY_eq_sub_div ν hy
  have hd2 := (((hasDerivAt_besselY_div (ν - 1) hx).sub
    (hasDerivAt_besselY_div (ν + 1) hx)).div_const 2).congr_of_eventuallyEq hev
  have h0 := two_mul_self_mul_besselY ν x
  have hm := two_mul_self_mul_besselY (ν - 1) x
  have hp := two_mul_self_mul_besselY (ν + 1) x
  rw [hd2.deriv, deriv_besselY_eq_sub_div ν hx]
  rw [show ν - 1 + 1 = ν by ring] at hm ⊢
  rw [show ν + 1 - 1 = ν by ring] at hp ⊢
  linear_combination -x / 4 * hm - x / 4 * hp - ν / 2 * h0

/-- **Bessel's differential equation of order `0`** for `Real.besselY 0` on `(0, ∞)`. -/
theorem sq_mul_deriv_deriv_besselY0_add {x : ℝ} (hx : 0 < x) :
    x ^ 2 * deriv (deriv (besselY 0)) x + x * deriv (besselY 0) x + x ^ 2 * besselY 0 x = 0 := by
  simpa using sq_mul_deriv_deriv_besselY_add 0 hx

/-! ### Lommel's Wronskian and spherical half-integer closed forms -/

/-- **Lommel's Wronskian** for `(J_ν, Y_ν)` on `(0, ∞)`:
`J_ν(x) Y_{ν + 1}(x) - J_{ν + 1}(x) Y_ν(x) = -2 / (π x)`. -/
theorem besselJ_mul_besselY_sub (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    besselJ ν x * besselY (ν + 1) x - besselJ (ν + 1) x * besselY ν x = -2 / (π * x) := by
  apply Complex.ofReal_injective
  push_cast
  rw [ofReal_besselJ_of_pos ν hx, ofReal_besselJ_of_pos (ν + 1) hx,
    ofReal_besselY_of_pos ν hx, ofReal_besselY_of_pos (ν + 1) hx]
  push_cast
  exact Complex.besselJ_mul_besselY_sub (ν : ℂ) (Complex.ofReal_mem_slitPlane.mpr hx)

/-- Spherical closed form `Y_{1/2}(x) = -√(2 / (π x)) cos x` for `0 < x`. -/
theorem besselY_one_half {x : ℝ} (hx : 0 < x) :
    besselY (1 / 2) x = -sqrt (2 / (π * x)) * cos x := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have h := congrArg Complex.re (Complex.besselY_one_half hx0)
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
    show (-1 / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) by push_cast; rfl,
    Complex.neg_re, ← besselY_eq_re, ← besselJ_eq_re, besselJ_neg_one_half hx] at h
  linarith

/-- Spherical closed form `Y_{-1/2}(x) = √(2 / (π x)) sin x` for `0 < x`. -/
theorem besselY_neg_one_half {x : ℝ} (hx : 0 < x) :
    besselY (-1 / 2) x = sqrt (2 / (π * x)) * sin x := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have h := congrArg Complex.re (Complex.besselY_neg_one_half hx0)
  rw [show (-1 / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) by push_cast; rfl,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
    ← besselY_eq_re, ← besselJ_eq_re, besselJ_one_half hx] at h
  exact h

end Real

end
