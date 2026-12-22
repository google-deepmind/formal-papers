module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# van Albada Slope Limiter

Algebraic identities, symmetry, homogeneity, sign preservation, Sweby TVD bounds, smoothness,
global Lipschitz continuity, and sharp slope-ratio and adjacent-slope difference estimates for the
regularized two-argument, simplified two-argument, and ratio-form van Albada (1982) slope limiters
$$\mathrm{VA}_\varepsilon(a, b)
  = \frac{(a^2 + \varepsilon^2) b + (b^2 + \varepsilon^2) a}{a^2 + b^2 + 2\varepsilon^2},
  \qquad
  \mathrm{VA}(a, b) = \frac{a^2 b + a b^2}{a^2 + b^2},
  \qquad
  \phi_{\mathrm{VA}}(r) = \frac{r^2 + r}{r^2 + 1}.$$
All results are proved under standard Lean axioms.

## Main declarations

- `NumericalAnalysis.FiniteVolume`:
  - Regularized limiter: `vanAlbadaEps`, `vanAlbadaEps_def`, `vanAlbadaEps_eq_central_factor`,
    `vanAlbadaEps_comm`, `vanAlbadaEps_neg`, `vanAlbadaEps_self`, `vanAlbadaEps_nonneg_of_nonneg`,
    `vanAlbadaEps_nonpos_of_nonpos`, `abs_vanAlbadaEps_le_max`, `vanAlbadaEps_zero_eps`.
  - Simplified limiter: `vanAlbada`, `vanAlbada_def`, `vanAlbada_eq_vanAlbadaEps_zero`,
    `vanAlbada_eq_central_factor`, `vanAlbada_comm`, `vanAlbada_neg`, `vanAlbada_zero_left`,
    `vanAlbada_zero_right`, `vanAlbada_self`, `vanAlbada_mul`, `vanAlbada_div`,
    `vanAlbada_one_left`, `vanAlbada_one_right`.
  - Regularity and Lipschitz continuity: `hasDerivAt_vanAlbada_one`, `abs_deriv_vanAlbada_one_le`,
    `contDiff_vanAlbada_one`, `abs_vanAlbada_one_sub_le`, `abs_vanAlbada_sub_le`.
  - Sharp slope-ratio and adjacent-slope estimates: `abs_vanAlbada_sub_half_right_le`,
    `abs_vanAlbada_sub_half_left_le`, `vanAlbada_div_right_mem_Icc`, `vanAlbada_div_left_mem_Icc`,
    `abs_vanAlbada_le_right`, `abs_vanAlbada_le_left`, `abs_vanAlbada_le_min`,
    `abs_vanAlbada_sub_vanAlbada_le`, `vanAlbada_one_add_sqrt_two`, `vanAlbada_one_sub_sqrt_two`,
    `vanAlbada_diff_sharp`.
  - Ratio-form limiter and Sweby TVD bounds: `vanAlbadaLimiter`,
    `vanAlbadaLimiter_eq_vanAlbada_one`, `vanAlbadaLimiter_apply`, `vanAlbadaLimiter_zero`,
    `vanAlbadaLimiter_one`, `vanAlbadaLimiter_neg_one`, `vanAlbadaLimiter_symm`,
    `vanAlbada_eq_mul_vanAlbadaLimiter`, `vanAlbadaLimiter_nonneg_of_nonneg`,
    `vanAlbadaLimiter_le_two`, `vanAlbadaLimiter_le_two_mul_of_nonneg`,
    `vanAlbadaLimiter_sweby_bounds`, `vanAlbadaLimiter_le_one_add_sqrt_two_div_two`,
    `vanAlbadaLimiter_one_add_sqrt_two`, `abs_vanAlbadaLimiter_le_one_add_sqrt_two_div_two`.

## References

- G. D. van Albada, B. van Leer, and W. W. Roberts, Jr., *A comparative study of computational
  methods in cosmic gas dynamics*, Astronomy and Astrophysics **108** (1982), 76–84.
- P. K. Sweby, *High resolution schemes using flux limiters for hyperbolic conservation laws*,
  SIAM Journal on Numerical Analysis **21** (1984), no. 5, 995–1011,
  DOI: `10.1137/0721062`.
- R. J. LeVeque, *Finite Volume Methods for Hyperbolic Problems*, Cambridge University Press,
  2002, DOI: `10.1017/cbo9780511791253`.
- F. Bouchut, *Nonlinear Stability of Finite Volume Methods for Hyperbolic Conservation Laws*,
  Birkhäuser Basel, 2004, DOI: `10.1007/b93802`.
* Jingcheng Lu, Eitan Tadmor, *Revisting high-resolution schemes with van Albada slope limiter*,
  arXiv:2304.00437 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace NumericalAnalysis.FiniteVolume

/-- Regularized two-argument van Albada slope limiter with regularization parameter `ε`. -/
noncomputable def vanAlbadaEps (ε a b : ℝ) : ℝ :=
  ((a ^ 2 + ε ^ 2) * b + (b ^ 2 + ε ^ 2) * a) / (a ^ 2 + b ^ 2 + 2 * ε ^ 2)

/-- Definitional unfolding of `vanAlbadaEps`. -/
theorem vanAlbadaEps_def (ε a b : ℝ) :
    vanAlbadaEps ε a b =
      ((a ^ 2 + ε ^ 2) * b + (b ^ 2 + ε ^ 2) * a) / (a ^ 2 + b ^ 2 + 2 * ε ^ 2) := by
  unfold vanAlbadaEps; rfl

/-- Central-difference factorization of `vanAlbadaEps`. -/
theorem vanAlbadaEps_eq_central_factor (ε a b : ℝ) :
    vanAlbadaEps ε a b =
      ((a + b) / 2) * (2 * (a * b + ε ^ 2) / (a ^ 2 + b ^ 2 + 2 * ε ^ 2)) := by
  simp only [vanAlbadaEps_def]
  ring

/-- Symmetry of `vanAlbadaEps` in its two slope arguments. -/
theorem vanAlbadaEps_comm (ε a b : ℝ) : vanAlbadaEps ε a b = vanAlbadaEps ε b a := by
  simp only [vanAlbadaEps_def]
  ring

/-- Oddness of `vanAlbadaEps` under joint sign reversal of the slope arguments. -/
theorem vanAlbadaEps_neg (ε a b : ℝ) : vanAlbadaEps ε (-a) (-b) = -vanAlbadaEps ε a b := by
  simp only [vanAlbadaEps_def]
  ring

/-- Diagonal evaluation of `vanAlbadaEps` on equal slope arguments. -/
theorem vanAlbadaEps_self (ε a : ℝ) : vanAlbadaEps ε a a = a := by
  by_cases ha : a = 0
  · subst ha
    simp [vanAlbadaEps_def]
  · have hpos : 0 < a ^ 2 + a ^ 2 + 2 * ε ^ 2 := by positivity
    simp only [vanAlbadaEps_def]
    field_simp [hpos.ne']
    ring

/-- Nonnegativity of `vanAlbadaEps` when both slope arguments are nonnegative. -/
theorem vanAlbadaEps_nonneg_of_nonneg {ε a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ vanAlbadaEps ε a b := by
  rw [vanAlbadaEps_def]
  positivity

/-- Nonpositivity of `vanAlbadaEps` when both slope arguments are nonpositive. -/
theorem vanAlbadaEps_nonpos_of_nonpos {ε a b : ℝ} (ha : a ≤ 0) (hb : b ≤ 0) :
    vanAlbadaEps ε a b ≤ 0 := by
  have h : 0 ≤ vanAlbadaEps ε (-a) (-b) :=
    vanAlbadaEps_nonneg_of_nonneg (neg_nonneg.mpr ha) (neg_nonneg.mpr hb)
  rw [vanAlbadaEps_neg] at h
  linarith

/-- Convex-averaging bound `|vanAlbadaEps ε a b| ≤ max |a| |b|`. -/
theorem abs_vanAlbadaEps_le_max (ε a b : ℝ) :
    |vanAlbadaEps ε a b| ≤ max |a| |b| := by
  rw [vanAlbadaEps_def]
  set D : ℝ := a ^ 2 + b ^ 2 + 2 * ε ^ 2
  rcases eq_or_lt_of_le (by positivity : 0 ≤ D) with hD | hD
  · simp [← hD]
  · rw [abs_div, abs_of_pos hD, div_le_iff₀ hD]
    set M : ℝ := max |a| |b|
    have haM : |a| ≤ M := le_max_left _ _
    have hbM : |b| ≤ M := le_max_right _ _
    have ha2 : 0 ≤ a ^ 2 + ε ^ 2 := by positivity
    have hb2 : 0 ≤ b ^ 2 + ε ^ 2 := by positivity
    calc
      |(a ^ 2 + ε ^ 2) * b + (b ^ 2 + ε ^ 2) * a|
          ≤ |(a ^ 2 + ε ^ 2) * b| + |(b ^ 2 + ε ^ 2) * a| := abs_add_le _ _
      _ = (a ^ 2 + ε ^ 2) * |b| + (b ^ 2 + ε ^ 2) * |a| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha2, abs_of_nonneg hb2]
      _ ≤ (a ^ 2 + ε ^ 2) * M + (b ^ 2 + ε ^ 2) * M :=
          add_le_add (mul_le_mul_of_nonneg_left hbM ha2) (mul_le_mul_of_nonneg_left haM hb2)
      _ = M * D := by ring

/-- Simplified two-argument van Albada slope limiter (`ε = 0`). -/
noncomputable def vanAlbada (a b : ℝ) : ℝ :=
  (a ^ 2 * b + a * b ^ 2) / (a ^ 2 + b ^ 2)

/-- Definitional unfolding of `vanAlbada`. -/
theorem vanAlbada_def (a b : ℝ) :
    vanAlbada a b = (a ^ 2 * b + a * b ^ 2) / (a ^ 2 + b ^ 2) := by
  unfold vanAlbada; rfl

/-- Setting `ε = 0` in `vanAlbadaEps` yields `vanAlbada`. -/
theorem vanAlbadaEps_zero_eps (a b : ℝ) : vanAlbadaEps 0 a b = vanAlbada a b := by
  simp only [vanAlbadaEps_def, vanAlbada_def]
  ring

/-- `vanAlbada` agrees with `vanAlbadaEps` at `ε = 0`. -/
theorem vanAlbada_eq_vanAlbadaEps_zero (a b : ℝ) : vanAlbada a b = vanAlbadaEps 0 a b :=
  (vanAlbadaEps_zero_eps a b).symm

/-- Central-difference factorization of `vanAlbada`. -/
theorem vanAlbada_eq_central_factor (a b : ℝ) :
    vanAlbada a b = ((a + b) / 2) * (2 * a * b / (a ^ 2 + b ^ 2)) := by
  simp only [vanAlbada_def]
  ring

/-- Symmetry of `vanAlbada` in its two slope arguments. -/
theorem vanAlbada_comm (a b : ℝ) : vanAlbada a b = vanAlbada b a := by
  simp only [vanAlbada_def]
  ring

/-- Oddness of `vanAlbada` under joint sign reversal of the slope arguments. -/
theorem vanAlbada_neg (a b : ℝ) : vanAlbada (-a) (-b) = -vanAlbada a b := by
  simp only [vanAlbada_def]
  ring

/-- Vanishing of `vanAlbada` when the left argument is zero. -/
@[simp, grind =]
theorem vanAlbada_zero_left (b : ℝ) : vanAlbada 0 b = 0 := by
  simp [vanAlbada_def]

/-- Vanishing of `vanAlbada` when the right argument is zero. -/
@[simp, grind =]
theorem vanAlbada_zero_right (a : ℝ) : vanAlbada a 0 = 0 := by
  simp [vanAlbada_def]

/-- Diagonal evaluation of `vanAlbada` on equal slope arguments. -/
@[simp, grind =]
theorem vanAlbada_self (a : ℝ) : vanAlbada a a = a := by
  rw [vanAlbada_eq_vanAlbadaEps_zero, vanAlbadaEps_self]

/-- Positive and negative 1-homogeneity of `vanAlbada` under scalar multiplication. -/
theorem vanAlbada_mul (c a b : ℝ) : vanAlbada (c * a) (c * b) = c * vanAlbada a b := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · rcases eq_or_ne (a ^ 2 + b ^ 2) 0 with h0 | hne
    · have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
      have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
      subst ha hb
      simp
    · have hne' : (c * a) ^ 2 + (c * b) ^ 2 ≠ 0 := by
        have hfac : (c * a) ^ 2 + (c * b) ^ 2 = c ^ 2 * (a ^ 2 + b ^ 2) := by ring
        rw [hfac]
        exact mul_ne_zero (pow_ne_zero 2 hc) hne
      simp only [vanAlbada_def]
      field_simp [hne, hne']

/-- Homogeneity of `vanAlbada` under scalar division. -/
theorem vanAlbada_div (a b c : ℝ) : vanAlbada (a / c) (b / c) = vanAlbada a b / c := by
  rw [div_eq_inv_mul a c, div_eq_inv_mul b c, div_eq_inv_mul, vanAlbada_mul]

/-- Rational limiter function `vanAlbada 1 r = (r ^ 2 + r) / (r ^ 2 + 1)`. -/
theorem vanAlbada_one_left (r : ℝ) : vanAlbada 1 r = (r ^ 2 + r) / (r ^ 2 + 1) := by
  simp only [vanAlbada_def]
  ring

/-- Rational limiter function `vanAlbada r 1 = (r ^ 2 + r) / (r ^ 2 + 1)`. -/
theorem vanAlbada_one_right (r : ℝ) : vanAlbada r 1 = (r ^ 2 + r) / (r ^ 2 + 1) := by
  rw [vanAlbada_comm, vanAlbada_one_left]

/-- Exact derivative of the univariate van Albada limiter `r ↦ vanAlbada 1 r`. -/
theorem hasDerivAt_vanAlbada_one (r : ℝ) :
    HasDerivAt (fun x ↦ vanAlbada 1 x) ((1 + 2 * r - r ^ 2) / (r ^ 2 + 1) ^ 2) r := by
  have hfun : (fun x ↦ vanAlbada 1 x) = fun x ↦ (x ^ 2 + x) / (x ^ 2 + 1) :=
    funext vanAlbada_one_left
  rw [hfun]
  have hnum : HasDerivAt (fun x : ℝ ↦ x ^ 2 + x) (2 * r + 1) r := by
    simpa [pow_one] using (hasDerivAt_pow 2 r).fun_add (hasDerivAt_id r)
  have hden : HasDerivAt (fun x : ℝ ↦ x ^ 2 + 1) (2 * r) r := by
    simpa [pow_one] using (hasDerivAt_pow 2 r).add_const (1 : ℝ)
  have hne : r ^ 2 + 1 ≠ 0 := by positivity
  convert hnum.div hden hne using 1
  ring

/-- Sharp uniform derivative bound for `r ↦ vanAlbada 1 r`. -/
theorem abs_deriv_vanAlbada_one_le (r : ℝ) :
    |(1 + 2 * r - r ^ 2) / (r ^ 2 + 1) ^ 2| ≤ (5 + 3 * Real.sqrt 3) / 8 := by
  set s : ℝ := Real.sqrt 3
  have hs : s ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3 : s ^ 3 = 3 * s := by linear_combination s * hs
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hden : 0 < (r ^ 2 + 1) ^ 2 := by positivity
  rw [abs_le]
  constructor
  · rw [le_div_iff₀ hden]
    nlinarith [sq_nonneg r, sq_nonneg (r + 1), sq_nonneg (r ^ 2), hs_pos]
  · rw [div_le_iff₀ hden]
    have hpoly :
        8 * (((5 + 3 * s) / 8) * (r ^ 2 + 1) ^ 2 - (1 + 2 * r - r ^ 2)) =
          (r - (2 - s)) ^ 2 * ((5 + 3 * s) * r ^ 2 + (2 + 2 * s) * r + (15 + 9 * s)) := by
      linear_combination
        ((-6 * r ^ 3 + 8 * r ^ 2 - 10 * r + 36) -
          ((5 + 3 * s) * r ^ 2 + (2 + 2 * s) * r + (15 + 9 * s))) * hs
    have hquad :
        (5 + 3 * s) * ((5 + 3 * s) * r ^ 2 + (2 + 2 * s) * r + (15 + 9 * s)) =
          ((5 + 3 * s) * r + (1 + s)) ^ 2 + (152 + 88 * s) := by
      nlinarith [sq_nonneg r, hs]
    have hquad_nonneg : 0 ≤ (5 + 3 * s) * r ^ 2 + (2 + 2 * s) * r + (15 + 9 * s) := by
      nlinarith [sq_nonneg ((5 + 3 * s) * r + (1 + s)), hs_pos]
    have hprod_nonneg :
        0 ≤ (r - (2 - s)) ^ 2 * ((5 + 3 * s) * r ^ 2 + (2 + 2 * s) * r + (15 + 9 * s)) :=
      mul_nonneg (sq_nonneg _) hquad_nonneg
    linarith

/-- Smoothness (`C^n` for every `n : WithTop ℕ∞`) of `r ↦ vanAlbada 1 r`. -/
theorem contDiff_vanAlbada_one {n : WithTop ℕ∞} : ContDiff ℝ n (fun r ↦ vanAlbada 1 r) := by
  have hfun : (fun r ↦ vanAlbada 1 r) = fun r ↦ (r ^ 2 + r) / (r ^ 2 + 1) :=
    funext vanAlbada_one_left
  rw [hfun]
  refine ((contDiff_id.pow 2).add contDiff_id).div ((contDiff_id.pow 2).add contDiff_const) ?_
  intro r
  positivity

/-- Sharp global Lipschitz continuity of `r ↦ vanAlbada 1 r`. -/
theorem abs_vanAlbada_one_sub_le (r₁ r₂ : ℝ) :
    |vanAlbada 1 r₁ - vanAlbada 1 r₂| ≤ ((5 + 3 * Real.sqrt 3) / 8) * |r₁ - r₂| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun x ↦ vanAlbada 1 x)
    (f' := fun x ↦ (1 + 2 * x - x ^ 2) / (x ^ 2 + 1) ^ 2)
    (s := Set.univ)
    (fun x _ ↦ (hasDerivAt_vanAlbada_one x).hasDerivWithinAt)
    (fun x _ ↦ by
      rw [Real.norm_eq_abs]
      exact abs_deriv_vanAlbada_one_le x)
    convex_univ (Set.mem_univ r₂) (Set.mem_univ r₁)
  simpa [Real.norm_eq_abs] using h

/-- Sharp bound on the deviation of `vanAlbada a b` from the half-slope `b / 2`. -/
theorem abs_vanAlbada_sub_half_right_le (a b : ℝ) :
    |vanAlbada a b - b / 2| ≤ (Real.sqrt 2 / 2) * |b| := by
  rcases eq_or_ne (a ^ 2 + b ^ 2) 0 with h0 | hne
  · have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    subst hb
    simp
  · have hpos : 0 < a ^ 2 + b ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hne)
    have hdiff : vanAlbada a b - b / 2 =
      b * (a ^ 2 + 2 * a * b - b ^ 2) / (2 * (a ^ 2 + b ^ 2)) := by
      simp only [vanAlbada_def]
      field_simp [hne]
      ring
    rw [hdiff, abs_div, abs_mul, abs_of_pos (show 0 < 2 * (a ^ 2 + b ^ 2) by linarith),
      div_le_iff₀ (show 0 < 2 * (a ^ 2 + b ^ 2) by linarith)]
    have hsq : |a ^ 2 + 2 * a * b - b ^ 2| ≤ Real.sqrt 2 * (a ^ 2 + b ^ 2) := by
      have hsq2 : |a ^ 2 + 2 * a * b - b ^ 2| ^ 2 ≤ (Real.sqrt 2 * (a ^ 2 + b ^ 2)) ^ 2 := by
        rw [sq_abs, mul_pow, Real.sq_sqrt (by norm_num)]
        nlinarith [sq_nonneg (a ^ 2 - 2 * a * b - b ^ 2)]
      by_contra! hlt
      have hpos_sum : 0 < |a ^ 2 + 2 * a * b - b ^ 2| + Real.sqrt 2 * (a ^ 2 + b ^ 2) := by
        positivity
      have hprod : 0 < (|a ^ 2 + 2 * a * b - b ^ 2| - Real.sqrt 2 * (a ^ 2 + b ^ 2)) *
          (|a ^ 2 + 2 * a * b - b ^ 2| + Real.sqrt 2 * (a ^ 2 + b ^ 2)) :=
        mul_pos (sub_pos.mpr hlt) hpos_sum
      linarith
    calc
      |b| * |a ^ 2 + 2 * a * b - b ^ 2|
          ≤ |b| * (Real.sqrt 2 * (a ^ 2 + b ^ 2)) :=
        mul_le_mul_of_nonneg_left hsq (abs_nonneg b)
      _ = Real.sqrt 2 / 2 * |b| * (2 * (a ^ 2 + b ^ 2)) := by ring

/-- Sharp bound on the deviation of `vanAlbada a b` from the half-slope `a / 2`. -/
theorem abs_vanAlbada_sub_half_left_le (a b : ℝ) :
    |vanAlbada a b - a / 2| ≤ (Real.sqrt 2 / 2) * |a| := by
  rw [vanAlbada_comm]
  exact abs_vanAlbada_sub_half_right_le b a

/-- Sharp Sweby-region enclosure `vanAlbada a b / b ∈ [(1 - √2)/2, (1 + √2)/2]`. -/
theorem vanAlbada_div_right_mem_Icc (a b : ℝ) :
    vanAlbada a b / b ∈ Set.Icc ((1 - Real.sqrt 2) / 2) ((1 + Real.sqrt 2) / 2) := by
  have hsqrt : 1 ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  rcases eq_or_ne b 0 with rfl | hb
  · simp only [vanAlbada_zero_right, zero_div, Set.mem_Icc]
    constructor <;> linarith
  · have hbound := abs_vanAlbada_sub_half_right_le a b
    have hdiv : |vanAlbada a b / b - 1 / 2| ≤ Real.sqrt 2 / 2 := by
      have heq : vanAlbada a b / b - 1 / 2 = (vanAlbada a b - b / 2) / b := by
        field_simp [hb]
      rw [heq, abs_div, div_le_iff₀ (abs_pos.mpr hb)]
      exact hbound
    rw [abs_le] at hdiv
    rw [Set.mem_Icc]
    constructor <;> linarith

/-- Sharp Sweby-region enclosure `vanAlbada a b / a ∈ [(1 - √2)/2, (1 + √2)/2]`. -/
theorem vanAlbada_div_left_mem_Icc (a b : ℝ) :
    vanAlbada a b / a ∈ Set.Icc ((1 - Real.sqrt 2) / 2) ((1 + Real.sqrt 2) / 2) := by
  rw [vanAlbada_comm]
  exact vanAlbada_div_right_mem_Icc b a

/-- Sharp amplitude bound `|vanAlbada a b| ≤ ((1 + √2) / 2) * |b|`. -/
theorem abs_vanAlbada_le_right (a b : ℝ) :
    |vanAlbada a b| ≤ ((1 + Real.sqrt 2) / 2) * |b| := by
  have hsqrt : 1 ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  · have hmem := vanAlbada_div_right_mem_Icc a b
    rw [Set.mem_Icc] at hmem
    have habs : |vanAlbada a b / b| ≤ (1 + Real.sqrt 2) / 2 := by
      rw [abs_le]
      constructor <;> linarith
    rw [abs_div, div_le_iff₀ (abs_pos.mpr hb)] at habs
    exact habs

/-- Sharp amplitude bound `|vanAlbada a b| ≤ ((1 + √2) / 2) * |a|`. -/
theorem abs_vanAlbada_le_left (a b : ℝ) :
    |vanAlbada a b| ≤ ((1 + Real.sqrt 2) / 2) * |a| := by
  rw [vanAlbada_comm]
  exact abs_vanAlbada_le_right b a

/-- Sharp TVD contraction bound `|vanAlbada a b| ≤ ((1 + √2) / 2) * min |a| |b|`. -/
theorem abs_vanAlbada_le_min (a b : ℝ) :
    |vanAlbada a b| ≤ ((1 + Real.sqrt 2) / 2) * min |a| |b| := by
  rcases le_total |a| |b| with hle | hle
  · rw [min_eq_left hle]
    exact abs_vanAlbada_le_left a b
  · rw [min_eq_right hle]
    exact abs_vanAlbada_le_right a b

private theorem abs_vanAlbada_sub_le_of_dom {a₁ b₁ a₂ b₂ : ℝ}
    (ha₂ : |a₂| ≤ |a₁|) (hb₂ : |b₂| ≤ |a₁|) :
    |vanAlbada a₁ b₁ - vanAlbada a₂ b₂| ≤
      ((9 + 4 * Real.sqrt 2 + 3 * Real.sqrt 3) / 8) * (|a₁ - a₂| + |b₁ - b₂|) := by
  set L₁ : ℝ := (5 + 3 * Real.sqrt 3) / 8
  set C₀ : ℝ := (1 + Real.sqrt 2) / 2
  have hL₁_nonneg : 0 ≤ L₁ := by positivity
  have hC₀_nonneg : 0 ≤ C₀ := by positivity
  rcases eq_or_ne a₁ 0 with rfl | ha₁
  · simp only [abs_zero, abs_nonpos_iff] at ha₂ hb₂
    subst ha₂ hb₂
    simp only [vanAlbada_zero_left, sub_self, abs_zero]
    positivity
  · have ha₁_pos : 0 < |a₁| := abs_pos.mpr ha₁
    have hsplit :
        vanAlbada a₁ b₁ - vanAlbada a₂ b₂ =
          (a₁ - a₂) * vanAlbada 1 (b₁ / a₁) +
            a₂ * (vanAlbada 1 (b₁ / a₁) - vanAlbada 1 (b₂ / a₂)) := by
      have h1 : vanAlbada a₁ b₁ = a₁ * vanAlbada 1 (b₁ / a₁) := by
        calc
          vanAlbada a₁ b₁ = vanAlbada (a₁ * 1) (a₁ * (b₁ / a₁)) := by
            rw [mul_one, mul_div_cancel₀ _ ha₁]
          _ = a₁ * vanAlbada 1 (b₁ / a₁) := vanAlbada_mul a₁ 1 (b₁ / a₁)
      have h2 : vanAlbada a₂ b₂ = a₂ * vanAlbada 1 (b₂ / a₂) := by
        rcases eq_or_ne a₂ 0 with rfl | ha₂_ne
        · simp
        · calc
            vanAlbada a₂ b₂ = vanAlbada (a₂ * 1) (a₂ * (b₂ / a₂)) := by
              rw [mul_one, mul_div_cancel₀ _ ha₂_ne]
            _ = a₂ * vanAlbada 1 (b₂ / a₂) := vanAlbada_mul a₂ 1 (b₂ / a₂)
      rw [h1, h2]
      ring
    have hterm1 : |(a₁ - a₂) * vanAlbada 1 (b₁ / a₁)| ≤ C₀ * |a₁ - a₂| := by
      rw [abs_mul]
      have hv : |vanAlbada 1 (b₁ / a₁)| ≤ C₀ := by
        simpa [C₀] using abs_vanAlbada_le_left 1 (b₁ / a₁)
      calc
        |a₁ - a₂| * |vanAlbada 1 (b₁ / a₁)| ≤ |a₁ - a₂| * C₀ :=
          mul_le_mul_of_nonneg_left hv (abs_nonneg _)
        _ = C₀ * |a₁ - a₂| := mul_comm _ _
    have hterm2 :
        |a₂ * (vanAlbada 1 (b₁ / a₁) - vanAlbada 1 (b₂ / a₂))| ≤
          L₁ * (|a₁ - a₂| + |b₁ - b₂|) := by
      rcases eq_or_ne a₂ 0 with rfl | ha₂_ne
      · simp only [zero_mul, abs_zero]
        exact mul_nonneg hL₁_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
      · rw [abs_mul]
        have hlip := abs_vanAlbada_one_sub_le (b₁ / a₁) (b₂ / a₂)
        have hcross : |a₂| * |b₁ / a₁ - b₂ / a₂| ≤ |a₁ - a₂| + |b₁ - b₂| := by
          have hfrac : b₁ / a₁ - b₂ / a₂ = (a₂ * (b₁ - b₂) - b₂ * (a₁ - a₂)) / (a₁ * a₂) := by
            field_simp [ha₁, ha₂_ne]
            ring
          rw [hfrac, abs_div, abs_mul a₁ a₂]
          have hcancel :
              |a₂| * (|a₂ * (b₁ - b₂) - b₂ * (a₁ - a₂)| / (|a₁| * |a₂|)) =
                |a₂ * (b₁ - b₂) - b₂ * (a₁ - a₂)| / |a₁| := by
            field_simp [ha₁_pos.ne', (abs_pos.mpr ha₂_ne).ne']
          rw [hcancel, div_le_iff₀ ha₁_pos]
          have htri :
              |a₂ * (b₁ - b₂) - b₂ * (a₁ - a₂)| ≤
                |a₂| * |b₁ - b₂| + |b₂| * |a₁ - a₂| := by
            calc
              |a₂ * (b₁ - b₂) - b₂ * (a₁ - a₂)|
                  ≤ |a₂ * (b₁ - b₂)| + |b₂ * (a₁ - a₂)| := abs_sub _ _
              _ = |a₂| * |b₁ - b₂| + |b₂| * |a₁ - a₂| := by rw [abs_mul, abs_mul]
          nlinarith [abs_nonneg (a₁ - a₂), abs_nonneg (b₁ - b₂)]
        calc
          |a₂| * |vanAlbada 1 (b₁ / a₁) - vanAlbada 1 (b₂ / a₂)|
              ≤ |a₂| * (L₁ * |b₁ / a₁ - b₂ / a₂|) :=
            mul_le_mul_of_nonneg_left hlip (abs_nonneg a₂)
          _ = L₁ * (|a₂| * |b₁ / a₁ - b₂ / a₂|) := by ring
          _ ≤ L₁ * (|a₁ - a₂| + |b₁ - b₂|) :=
            mul_le_mul_of_nonneg_left hcross hL₁_nonneg
    calc
      |vanAlbada a₁ b₁ - vanAlbada a₂ b₂|
          ≤ |(a₁ - a₂) * vanAlbada 1 (b₁ / a₁)| +
              |a₂ * (vanAlbada 1 (b₁ / a₁) - vanAlbada 1 (b₂ / a₂))| := by
        rw [hsplit]
        exact abs_add_le _ _
      _ ≤ C₀ * |a₁ - a₂| + L₁ * (|a₁ - a₂| + |b₁ - b₂|) := add_le_add hterm1 hterm2
      _ ≤ (C₀ + L₁) * (|a₁ - a₂| + |b₁ - b₂|) := by
        nlinarith [abs_nonneg (a₁ - a₂), abs_nonneg (b₁ - b₂)]
      _ = ((9 + 4 * Real.sqrt 2 + 3 * Real.sqrt 3) / 8) * (|a₁ - a₂| + |b₁ - b₂|) := by
        dsimp [C₀, L₁]
        ring

/-- Global two-argument Lipschitz continuity of `vanAlbada`. -/
theorem abs_vanAlbada_sub_le (a₁ b₁ a₂ b₂ : ℝ) :
    |vanAlbada a₁ b₁ - vanAlbada a₂ b₂| ≤
      ((9 + 4 * Real.sqrt 2 + 3 * Real.sqrt 3) / 8) * (|a₁ - a₂| + |b₁ - b₂|) := by
  rcases le_total |b₁| |a₁| with h1 | h1 <;> rcases le_total |b₂| |a₂| with h2 | h2
  · rcases le_total |a₂| |a₁| with ha | ha
    · exact abs_vanAlbada_sub_le_of_dom ha (h2.trans ha)
    · rw [abs_sub_comm, abs_sub_comm a₁ a₂, abs_sub_comm b₁ b₂]
      exact abs_vanAlbada_sub_le_of_dom ha (h1.trans ha)
  · rcases le_total |b₂| |a₁| with hab | hab
    · exact abs_vanAlbada_sub_le_of_dom (h2.trans hab) hab
    · rw [abs_sub_comm, vanAlbada_comm a₂ b₂, vanAlbada_comm a₁ b₁,
        abs_sub_comm b₁ b₂, abs_sub_comm a₁ a₂, add_comm |a₂ - a₁| |b₂ - b₁|]
      exact abs_vanAlbada_sub_le_of_dom (h1.trans hab) hab
  · rcases le_total |a₂| |b₁| with hab | hab
    · rw [vanAlbada_comm a₁ b₁, vanAlbada_comm a₂ b₂, add_comm |a₁ - a₂| |b₁ - b₂|]
      exact abs_vanAlbada_sub_le_of_dom (h2.trans hab) hab
    · rw [abs_sub_comm, abs_sub_comm a₁ a₂, abs_sub_comm b₁ b₂]
      exact abs_vanAlbada_sub_le_of_dom (h1.trans hab) hab
  · rcases le_total |b₂| |b₁| with hb | hb
    · rw [vanAlbada_comm a₁ b₁, vanAlbada_comm a₂ b₂, add_comm |a₁ - a₂| |b₁ - b₂|]
      exact abs_vanAlbada_sub_le_of_dom hb (h2.trans hb)
    · rw [abs_sub_comm, vanAlbada_comm a₂ b₂, vanAlbada_comm a₁ b₁,
        abs_sub_comm b₁ b₂, abs_sub_comm a₁ a₂, add_comm |a₂ - a₁| |b₂ - b₁|]
      exact abs_vanAlbada_sub_le_of_dom hb (h1.trans hb)

/-- Sharp adjacent-slope difference bound `|vanAlbada a b - vanAlbada b c| ≤ L * |a - c|`. -/
theorem abs_vanAlbada_sub_vanAlbada_le (a b c : ℝ) :
    |vanAlbada a b - vanAlbada b c| ≤ ((5 + 3 * Real.sqrt 3) / 8) * |a - c| := by
  set L₁ : ℝ := (5 + 3 * Real.sqrt 3) / 8
  have hL₁_nonneg : 0 ≤ L₁ := by positivity
  rcases eq_or_ne b 0 with rfl | hb
  · simp only [vanAlbada_zero_right, vanAlbada_zero_left, sub_self, abs_zero]
    exact mul_nonneg hL₁_nonneg (abs_nonneg _)
  · have hb_pos : 0 < |b| := abs_pos.mpr hb
    have h1 : vanAlbada a b = b * vanAlbada 1 (a / b) := by
      rw [vanAlbada_comm]
      calc
        vanAlbada b a = vanAlbada (b * 1) (b * (a / b)) := by
          rw [mul_one, mul_div_cancel₀ _ hb]
        _ = b * vanAlbada 1 (a / b) := vanAlbada_mul b 1 (a / b)
    have h2 : vanAlbada b c = b * vanAlbada 1 (c / b) := by
      calc
        vanAlbada b c = vanAlbada (b * 1) (b * (c / b)) := by
          rw [mul_one, mul_div_cancel₀ _ hb]
        _ = b * vanAlbada 1 (c / b) := vanAlbada_mul b 1 (c / b)
    rw [h1, h2, ← mul_sub, abs_mul]
    calc
      |b| * |vanAlbada 1 (a / b) - vanAlbada 1 (c / b)|
          ≤ |b| * (L₁ * |a / b - c / b|) :=
        mul_le_mul_of_nonneg_left (abs_vanAlbada_one_sub_le (a / b) (c / b)) (abs_nonneg b)
      _ = L₁ * (|b| * |(a - c) / b|) := by
        rw [sub_div]
        ring
      _ = L₁ * |a - c| := by
        rw [abs_div, mul_div_cancel₀ _ hb_pos.ne']

/-- Exact evaluation `vanAlbada 1 (1 + √2) = (1 + √2) / 2` witnessing upper-bound sharpness. -/
theorem vanAlbada_one_add_sqrt_two :
    vanAlbada 1 (1 + Real.sqrt 2) = (1 + Real.sqrt 2) / 2 := by
  set s : ℝ := Real.sqrt 2
  have hs : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hden : 1 ^ 2 + (1 + s) ^ 2 ≠ 0 := by positivity
  simp only [vanAlbada_def]
  rw [div_eq_div_iff hden (by norm_num)]
  nlinarith [hs]

/-- Exact evaluation `vanAlbada 1 (1 - √2) = (1 - √2) / 2` witnessing lower-bound sharpness. -/
theorem vanAlbada_one_sub_sqrt_two :
    vanAlbada 1 (1 - Real.sqrt 2) = (1 - Real.sqrt 2) / 2 := by
  set s : ℝ := Real.sqrt 2
  have hs : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hden : 1 ^ 2 + (1 - s) ^ 2 ≠ 0 := by positivity
  simp only [vanAlbada_def]
  rw [div_eq_div_iff hden (by norm_num)]
  nlinarith [hs]

/-- Sharpness of the adjacent-slope Lipschitz constant `(5 + 3 * √3) / 8`. -/
theorem vanAlbada_diff_sharp {C : ℝ} (hC : C < (5 + 3 * Real.sqrt 3) / 8) :
    ∃ a b c : ℝ, a ≠ c ∧ C * |a - c| < |vanAlbada a b - vanAlbada b c| := by
  set s : ℝ := Real.sqrt 3
  have hs : s ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3 : s ^ 3 = 3 * s := by linear_combination s * hs
  set r₀ : ℝ := 2 - s
  set L : ℝ := (5 + 3 * s) / 8
  have hderiv_val : (1 + 2 * r₀ - r₀ ^ 2) / (r₀ ^ 2 + 1) ^ 2 = L := by
    have hden : (r₀ ^ 2 + 1) ^ 2 ≠ 0 := by positivity
    rw [div_eq_div_iff hden (by norm_num)]
    dsimp [r₀, L]
    nlinarith [hs, hs3]
  have hd : HasDerivAt (fun x ↦ vanAlbada 1 x) L r₀ := by
    simpa [hderiv_val] using hasDerivAt_vanAlbada_one r₀
  have htend := hd.tendsto_slope_zero_right
  have hev : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
      C < t⁻¹ * (vanAlbada 1 (r₀ + t) - vanAlbada 1 r₀) := by
    simpa [smul_eq_mul] using htend.eventually (Ioi_mem_nhds hC)
  rcases (hev.and self_mem_nhdsWithin).exists with ⟨t, ht_gt, ht_pos⟩
  have ht_pos' : 0 < t := ht_pos
  refine ⟨r₀ + t, 1, r₀, by linarith, ?_⟩
  have habs_ac : |(r₀ + t) - r₀| = t := by
    rw [add_sub_cancel_left, abs_of_pos ht_pos']
  rw [habs_ac, vanAlbada_comm (r₀ + t) 1]
  have hlt : C * t < vanAlbada 1 (r₀ + t) - vanAlbada 1 r₀ := by
    have hmul := mul_lt_mul_of_pos_left ht_gt ht_pos'
    rw [mul_comm t C] at hmul
    rwa [← mul_assoc, mul_inv_cancel₀ ht_pos'.ne', one_mul] at hmul
  exact lt_of_lt_of_le hlt (le_abs_self _)

/-- Ratio-form van Albada slope limiter `φ(r) = (r^2 + r) / (r^2 + 1) = vanAlbada 1 r`. -/
noncomputable def vanAlbadaLimiter (r : ℝ) : ℝ :=
  vanAlbada 1 r

/-- Identification of `vanAlbadaLimiter` with the normalized two-argument limiter `vanAlbada 1`. -/
theorem vanAlbadaLimiter_eq_vanAlbada_one (r : ℝ) :
    vanAlbadaLimiter r = vanAlbada 1 r := by
  unfold vanAlbadaLimiter
  rfl

/-- Explicit rational formula `vanAlbadaLimiter r = (r ^ 2 + r) / (r ^ 2 + 1)`. -/
theorem vanAlbadaLimiter_apply (r : ℝ) :
    vanAlbadaLimiter r = (r ^ 2 + r) / (r ^ 2 + 1) := by
  rw [vanAlbadaLimiter_eq_vanAlbada_one, vanAlbada_one_left]

@[simp]
theorem vanAlbadaLimiter_zero : vanAlbadaLimiter 0 = 0 := by
  rw [vanAlbadaLimiter_eq_vanAlbada_one, vanAlbada_zero_right]

@[simp]
theorem vanAlbadaLimiter_one : vanAlbadaLimiter 1 = 1 := by
  rw [vanAlbadaLimiter_eq_vanAlbada_one, vanAlbada_self]

@[simp]
theorem vanAlbadaLimiter_neg_one : vanAlbadaLimiter (-1) = 0 := by
  rw [vanAlbadaLimiter_apply]
  norm_num

/-- Limiter symmetry `r * φ(1 / r) = φ(r)` for nonzero slope ratio `r`. -/
theorem vanAlbadaLimiter_symm {r : ℝ} (hr : r ≠ 0) :
    r * vanAlbadaLimiter (1 / r) = vanAlbadaLimiter r := by
  rw [vanAlbadaLimiter_eq_vanAlbada_one, vanAlbadaLimiter_eq_vanAlbada_one, ← vanAlbada_mul,
    mul_one, mul_one_div_cancel hr, vanAlbada_comm]

/-- Compatibility between the unregularized two-argument form and the ratio form when `b ≠ 0`. -/
theorem vanAlbada_eq_mul_vanAlbadaLimiter {a b : ℝ} (hb : b ≠ 0) :
    vanAlbada a b = b * vanAlbadaLimiter (a / b) := by
  rw [vanAlbadaLimiter_eq_vanAlbada_one, ← vanAlbada_mul, mul_one, mul_div_cancel₀ _ hb,
    vanAlbada_comm]

/-- Nonnegativity of `vanAlbadaLimiter` for `r ≥ 0`. -/
theorem vanAlbadaLimiter_nonneg_of_nonneg {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ vanAlbadaLimiter r := by
  rw [vanAlbadaLimiter_apply]
  positivity

/-- Global upper bound `vanAlbadaLimiter r ≤ 2` for all `r : ℝ`. -/
theorem vanAlbadaLimiter_le_two (r : ℝ) :
    vanAlbadaLimiter r ≤ 2 := by
  rw [vanAlbadaLimiter_apply]
  have hdenom : 0 < r ^ 2 + 1 := by positivity
  rw [div_le_iff₀ hdenom]
  nlinarith [sq_nonneg (r - 1)]

/-- Upper bound `vanAlbadaLimiter r ≤ 2 * r` for `r ≥ 0`. -/
theorem vanAlbadaLimiter_le_two_mul_of_nonneg {r : ℝ} (hr : 0 ≤ r) :
    vanAlbadaLimiter r ≤ 2 * r := by
  rw [vanAlbadaLimiter_apply]
  have hdenom : 0 < r ^ 2 + 1 := by positivity
  rw [div_le_iff₀ hdenom]
  have hquad : 0 ≤ 2 * r ^ 2 - r + 1 := by nlinarith [sq_nonneg (2 * r - 1)]
  have hmul : 0 ≤ r * (2 * r ^ 2 - r + 1) := mul_nonneg hr hquad
  linarith

/-- Sweby TVD diagram membership: for `r ≥ 0`, `0 ≤ φ(r) ≤ min 2 (2 * r)`. -/
theorem vanAlbadaLimiter_sweby_bounds {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ vanAlbadaLimiter r ∧ vanAlbadaLimiter r ≤ min 2 (2 * r) :=
  ⟨vanAlbadaLimiter_nonneg_of_nonneg hr,
    le_min (vanAlbadaLimiter_le_two r) (vanAlbadaLimiter_le_two_mul_of_nonneg hr)⟩

/-- Global magnitude bound `|vanAlbadaLimiter r| ≤ (1 + √2) / 2` for all `r : ℝ`. -/
theorem abs_vanAlbadaLimiter_le_one_add_sqrt_two_div_two (r : ℝ) :
    |vanAlbadaLimiter r| ≤ (1 + Real.sqrt 2) / 2 := by
  rw [vanAlbadaLimiter_eq_vanAlbada_one]
  simpa using abs_vanAlbada_le_left 1 r

/-- Sharp global upper bound `vanAlbadaLimiter r ≤ (1 + √2) / 2` for all `r : ℝ`. -/
theorem vanAlbadaLimiter_le_one_add_sqrt_two_div_two (r : ℝ) :
    vanAlbadaLimiter r ≤ (1 + Real.sqrt 2) / 2 :=
  (le_abs_self _).trans (abs_vanAlbadaLimiter_le_one_add_sqrt_two_div_two r)

/-- Sharpness of the global upper bound: `vanAlbadaLimiter (1 + √2) = (1 + √2) / 2`. -/
theorem vanAlbadaLimiter_one_add_sqrt_two :
    vanAlbadaLimiter (1 + Real.sqrt 2) = (1 + Real.sqrt 2) / 2 := by
  rw [vanAlbadaLimiter_eq_vanAlbada_one]
  exact vanAlbada_one_add_sqrt_two

end NumericalAnalysis.FiniteVolume
