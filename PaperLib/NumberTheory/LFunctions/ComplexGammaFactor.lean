module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne

import Mathlib.Analysis.SpecialFunctions.PolarCoord
import TauCeti.Analysis.SpecialFunctions.Gamma.Archimedean
import TauCeti.Analysis.SpecialFunctions.Gamma.Order

/-!
# Complex Archimedean Characters, Artin $L$-Factors, and Rank-One Intertwining Integrals

This module develops the reusable complex archimedean machinery behind Tate's thesis, Langlands
classification, and rank-one complex intertwining integrals:

1. **Complex archimedean characters (`Complex.archimedeanChar`)**: for $t \in \mathbb{C}$ and
   $k \in \mathbb{Z}$, the character
   $\psi_{t, k}(z) := |z|_{\mathbb{C}}^t (z / |z|)^k = (\|z\|^2)^t (z / \|z\|)^k$ for $z \neq 0$
   (and $0$ at $z = 0$), with evaluation lemmas at $0$, $1$, positive reals, and the unit circle,
   multiplicativity, inversion, and the integer-exponent identity
   $\psi_{(p+q)/2, p-q}(z) = z^p \bar{z}^q$.
2. **Complex Artin $L$-factors and $\Gamma_{\mathbb{C}}$ analyticity (`Complex.artinLFactor`)**:
   $L_{\mathbb{C}}(u, \psi_{t, k}) := \Gamma_{\mathbb{C}}(u + t + |k|/2)$, shift and sign
   invariance, the real-exponent formula $L_{\mathbb{C}}(u, \psi_{(p+q)/2, p-q}) =
   \Gamma_{\mathbb{C}}(u + \max(p, q))$, nonvanishing and ratio identities
   $\Gamma_{\mathbb{C}}(s) / \Gamma_{\mathbb{C}}(s + 1) = 2\pi / s$ and
   $L_{\mathbb{C}}(0, \psi_{t, k}) / L_{\mathbb{C}}(1, \psi_{t, k}) = 2\pi / (t + |k|/2)$, and
   bidirectional differentiability and analyticity characterizations of `Gammaℂ` and `artinLFactor`.
3. **Exact rank-one complex intertwining integral**: integrability and closed-form evaluation of
   $\int_{\mathbb{C}} (1 + \|z\|^2)^{-s - 1}\,dz = \pi / s$ (and $2\pi / s =
   \Gamma_{\mathbb{C}}(s) / \Gamma_{\mathbb{C}}(s + 1)$ with respect to the self-dual complex
   measure $2\,\mathrm{vol}$) for $\mathrm{Re}(s) > 0$, proved via polar coordinates and the
   improper fundamental theorem of calculus.

## Main declarations

- `Complex.archimedeanChar`: complex archimedean character `|z|_ℂ^t (z / |z|)^k` on `ℂ`.
- `Complex.archimedeanChar_mul`, `Complex.archimedeanChar_inv`,
  `Complex.archimedeanChar_of_int_exponents`: algebraic identities for `archimedeanChar`.
- `Complex.artinLFactor`: complex Artin $L$-factor `Gammaℂ (u + t + |k| / 2)`.
- `Complex.artinLFactor_of_real_pq`, `Complex.Gammaℂ_div_Gammaℂ_add_one`,
  `Complex.artinLFactor_zero_div_one`: Artin $L$-factor and `Gammaℂ` ratio identities.
- `Complex.differentiableAt_Gammaℂ_iff`, `Complex.analyticAt_Gammaℂ_iff`,
  `Complex.analyticAt_artinLFactor_iff`: exact holomorphy/pole characterizations.
- `Complex.integrable_one_add_norm_sq_cpow_neg_sub_one`,
  `Complex.integral_one_add_norm_sq_cpow_neg_sub_one`,
  `Complex.integral_one_add_norm_sq_cpow_neg_sub_one_two_volume`,
  `Complex.integral_one_add_norm_sq_cpow_neg_sub_one_eq_Gammaℂ_div`:
  integrability and exact evaluation of the rank-one complex intertwining integral.
-/

public section

open Filter MeasureTheory Real Set Topology
open scoped ENNReal

namespace Complex

/-! ### Complex archimedean characters -/

/-- The complex archimedean character `z ↦ |z|_ℂ^t * (z / ‖z‖)^k`, normalized to `0` at `z = 0`,
where `|z|_ℂ = ‖z‖ ^ 2` is the normalized complex absolute value. -/
noncomputable def archimedeanChar (t : ℂ) (k : ℤ) (z : ℂ) : ℂ :=
  if z = 0 then 0 else ((‖z‖ ^ 2 : ℝ) : ℂ) ^ t * (z / (‖z‖ : ℂ)) ^ k

/-- Unfolding identity for `Complex.archimedeanChar`. -/
lemma archimedeanChar_def (t : ℂ) (k : ℤ) (z : ℂ) :
    archimedeanChar t k z =
      if z = 0 then 0 else ((‖z‖ ^ 2 : ℝ) : ℂ) ^ t * (z / (‖z‖ : ℂ)) ^ k := by
  rfl

@[simp]
lemma archimedeanChar_zero (t : ℂ) (k : ℤ) : archimedeanChar t k 0 = 0 := by
  simp [archimedeanChar_def]

@[simp]
lemma archimedeanChar_one (t : ℂ) (k : ℤ) : archimedeanChar t k 1 = 1 := by
  simp [archimedeanChar_def]

lemma archimedeanChar_of_ne_zero (t : ℂ) (k : ℤ) {z : ℂ} (hz : z ≠ 0) :
    archimedeanChar t k z = ((‖z‖ ^ 2 : ℝ) : ℂ) ^ t * (z / (‖z‖ : ℂ)) ^ k := by
  simp [archimedeanChar_def, hz]

/-- `archimedeanChar t k` is multiplicative on `ℂˣ` (for nonzero complex numbers). -/
lemma archimedeanChar_mul (t : ℂ) (k : ℤ) {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    archimedeanChar t k (z * w) = archimedeanChar t k z * archimedeanChar t k w := by
  have hzw : z * w ≠ 0 := mul_ne_zero hz hw
  rw [archimedeanChar_of_ne_zero t k hzw, archimedeanChar_of_ne_zero t k hz,
    archimedeanChar_of_ne_zero t k hw, norm_mul, mul_pow, ofReal_mul,
    ofReal_mul_cpow (sq_nonneg _), ofReal_mul, mul_div_mul_comm,
    mul_zpow]
  ring

/-- Negating both parameters inverts `archimedeanChar` on nonzero complex numbers. -/
lemma archimedeanChar_inv (t : ℂ) (k : ℤ) {z : ℂ} (hz : z ≠ 0) :
    archimedeanChar (-t) (-k) z = (archimedeanChar t k z)⁻¹ := by
  rw [archimedeanChar_of_ne_zero (-t) (-k) hz, archimedeanChar_of_ne_zero t k hz,
    cpow_neg, zpow_neg, mul_inv, mul_comm]

/-- On the unit circle `‖z‖ = 1`, `archimedeanChar t k z` reduces to `z ^ k`. -/
lemma archimedeanChar_of_norm_eq_one (t : ℂ) (k : ℤ) {z : ℂ} (hz : ‖z‖ = 1) :
    archimedeanChar t k z = z ^ k := by
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, norm_zero] at hz
    exact zero_ne_one hz
  rw [archimedeanChar_of_ne_zero t k hz0, hz]
  simp

/-- When the angular weight `k` vanishes, `archimedeanChar t 0 z = (‖z‖ ^ 2) ^ t` for `z ≠ 0`. -/
lemma archimedeanChar_zero_int (t : ℂ) {z : ℂ} (hz : z ≠ 0) :
    archimedeanChar t 0 z = ((‖z‖ ^ 2 : ℝ) : ℂ) ^ t := by
  rw [archimedeanChar_of_ne_zero t 0 hz, zpow_zero, mul_one]

/-- On positive real numbers `x > 0`, `archimedeanChar t k (x : ℂ) = ((x ^ 2 : ℝ) : ℂ) ^ t`. -/
lemma archimedeanChar_of_pos_real (t : ℂ) (k : ℤ) {x : ℝ} (hx : 0 < x) :
    archimedeanChar t k (x : ℂ) = ((x ^ 2 : ℝ) : ℂ) ^ t := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  rw [archimedeanChar_of_ne_zero t k hx0, norm_real, Real.norm_of_nonneg hx.le,
    div_self hx0, one_zpow, mul_one]

/-- Algebraic character identification: for integers `p, q` and `z ≠ 0`,
`archimedeanChar ((p + q) / 2) (p - q) z = z ^ p * (conj z) ^ q`. -/
theorem archimedeanChar_of_int_exponents (p q : ℤ) {z : ℂ} (hz : z ≠ 0) :
    archimedeanChar (((p + q : ℤ) : ℂ) / 2) (p - q) z = z ^ p * (starRingEnd ℂ z) ^ q := by
  have hnorm_pos : (0 : ℝ) < ‖z‖ := norm_pos_iff.mpr hz
  have hnorm_ne : (‖z‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hnorm_pos.ne'
  have hrad : ((‖z‖ ^ 2 : ℝ) : ℂ) ^ (((p + q : ℤ) : ℂ) / 2) = (‖z‖ : ℂ) ^ (p + q) := by
    have hre : (((p + q : ℤ) : ℂ) / 2) = ((((p + q : ℤ) : ℝ) / 2 : ℝ) : ℂ) := by
      push_cast
      rfl
    have hexp : (2 : ℝ) * (((p + q : ℤ) : ℝ) / 2) = ((p + q : ℤ) : ℝ) := by ring
    rw [hre, ← ofReal_cpow (sq_nonneg ‖z‖), ← Real.rpow_natCast ‖z‖ 2,
      ← Real.rpow_mul hnorm_pos.le, Nat.cast_ofNat, hexp, Real.rpow_intCast, ofReal_zpow]
  rw [archimedeanChar_of_ne_zero _ _ hz, hrad]
  have hconj : starRingEnd ℂ z = ((‖z‖ : ℂ) ^ (2 : ℤ)) / z := by
    have hmul : z * starRingEnd ℂ z = (‖z‖ : ℂ) ^ (2 : ℤ) := by
      rw [mul_conj, normSq_eq_norm_sq, ofReal_pow, zpow_two, sq]
    exact eq_div_of_mul_eq hz (by simpa [mul_comm] using hmul)
  rw [hconj, div_zpow, div_zpow, ← zpow_mul]
  have h2q : (2 : ℤ) * q = q + q := by ring
  rw [h2q]
  calc
    (‖z‖ : ℂ) ^ (p + q) * (z ^ (p - q) / (‖z‖ : ℂ) ^ (p - q))
        = ((‖z‖ : ℂ) ^ (p + q) / (‖z‖ : ℂ) ^ (p - q)) * z ^ (p - q) := by ring
    _ = (‖z‖ : ℂ) ^ ((p + q) - (p - q)) * z ^ (p - q) := by
      rw [← zpow_sub₀ hnorm_ne]
    _ = (‖z‖ : ℂ) ^ (q + q) * (z ^ p / z ^ q) := by
      rw [show (p + q) - (p - q) = q + q by ring, zpow_sub₀ hz]
    _ = z ^ p * ((‖z‖ : ℂ) ^ (q + q) / z ^ q) := by ring

/-! ### Complex Artin $L$-factors and $\Gamma_{\mathbb{C}}$ ratio and analyticity theory -/

/-- The complex archimedean Artin $L$-factor attached to `archimedeanChar t k`:
`L_ℂ(u, ψ_{t, k}) = Γ_ℂ(u + t + |k| / 2)`. -/
noncomputable def artinLFactor (t : ℂ) (k : ℤ) (u : ℂ) : ℂ :=
  Gammaℂ (u + t + ((|k| : ℤ) : ℂ) / 2)

/-- Unfolding identity for `Complex.artinLFactor`. -/
lemma artinLFactor_def (t : ℂ) (k : ℤ) (u : ℂ) :
    artinLFactor t k u = Gammaℂ (u + t + ((|k| : ℤ) : ℂ) / 2) := by
  rfl

/-- Shifting the continuous character parameter `t` by `s` shifts the argument `u` by `s`. -/
@[simp]
lemma artinLFactor_add_shift (t s : ℂ) (k : ℤ) (u : ℂ) :
    artinLFactor (t + s) k u = artinLFactor t k (u + s) := by
  simp only [artinLFactor_def]
  congr 1
  ring

/-- The complex Artin $L$-factor is invariant under negating the integer weight `k`. -/
@[simp]
lemma artinLFactor_neg_int (t : ℂ) (k : ℤ) (u : ℂ) :
    artinLFactor t (-k) u = artinLFactor t k u := by
  simp [artinLFactor_def]

/-- For real exponents `p, q` whose difference is an integer `k`,
`artinLFactor ((p + q) / 2) k u = Gammaℂ (u + max p q)`. -/
lemma artinLFactor_of_real_pq {p q : ℝ} {k : ℤ} (hk : p - q = k) (u : ℂ) :
    artinLFactor (((p + q : ℝ) : ℂ) / 2) k u = Gammaℂ (u + ((max p q : ℝ) : ℂ)) := by
  rw [artinLFactor_def]
  congr 1
  have habs : ((|k| : ℤ) : ℝ) = |p - q| := by
    rw [Int.cast_abs, ← hk]
  have hmax : (p + q) / 2 + |p - q| / 2 = max p q := by
    rw [max_def_lt]
    split_ifs with h
    · rw [abs_of_neg (sub_neg.mpr h)]
      ring
    · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt h))]
      ring
  have hc : (((p + q : ℝ) : ℂ) / 2) + ((|k| : ℤ) : ℂ) / 2 = ((max p q : ℝ) : ℂ) := by
    rw [← ofReal_intCast, habs]
    exact_mod_cast hmax
  rw [add_assoc, hc]

/-- `Gammaℂ s` is nonzero away from the nonpositive integers `s = -n` (`n : ℕ`). -/
theorem Gammaℂ_ne_zero_of_not_nonpos_int {s : ℂ} (hs : ∀ n : ℕ, s ≠ -(n : ℂ)) :
    Gammaℂ s ≠ 0 := by
  rw [ne_eq, Gammaℂ_eq_zero_iff]
  rintro ⟨n, rfl⟩
  exact hs n rfl

/-- Ratio of consecutive complex gamma factors: for `s ∉ {0, -1, -2, ...}`,
`Gammaℂ s / Gammaℂ (s + 1) = 2 * π / s`. -/
theorem Gammaℂ_div_Gammaℂ_add_one {s : ℂ} (hs : ∀ n : ℕ, s ≠ -(n : ℂ)) :
    Gammaℂ s / Gammaℂ (s + 1) = 2 * (Real.pi : ℂ) / s := by
  have hs0 : s ≠ 0 := by simpa using hs 0
  have hG : Gammaℂ s ≠ 0 := Gammaℂ_ne_zero_of_not_nonpos_int hs
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [Gammaℂ_add_one hs0]
  field_simp [hG, hs0, hpi]

/-- Ratio of the complex Artin $L$-factor at `u = 0` and `u = 1`:
when `t + |k| / 2` is not a nonpositive integer,
`artinLFactor t k 0 / artinLFactor t k 1 = 2 * π / (t + |k| / 2)`. -/
theorem artinLFactor_zero_div_one {t : ℂ} {k : ℤ}
    (h : ∀ n : ℕ, t + ((|k| : ℤ) : ℂ) / 2 ≠ -(n : ℂ)) :
    artinLFactor t k 0 / artinLFactor t k 1 = 2 * (Real.pi : ℂ) / (t + ((|k| : ℤ) : ℂ) / 2) := by
  rw [artinLFactor_def, artinLFactor_def, zero_add,
    show 1 + t + ((|k| : ℤ) : ℂ) / 2 = (t + ((|k| : ℤ) : ℂ) / 2) + 1 by ring]
  exact Gammaℂ_div_Gammaℂ_add_one h

/-- `Gammaℂ` is complex-differentiable at `s` if and only if `s` is not a nonpositive integer. -/
theorem differentiableAt_Gammaℂ_iff {s : ℂ} :
    DifferentiableAt ℂ Gammaℂ s ↔ ∀ n : ℕ, s ≠ -(n : ℂ) := by
  constructor
  · intro hdiff n hn
    subst hn
    have h2pi : (2 : ℂ) * (Real.pi : ℂ) ≠ 0 :=
      mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
    have hfactor_ne : (2 : ℂ) * (2 * (Real.pi : ℂ)) ^ (-( -(n : ℂ))) ≠ 0 :=
      mul_ne_zero two_ne_zero (by simp [h2pi])
    have hfactor_diff :
        DifferentiableAt ℂ (fun z : ℂ ↦ 2 * (2 * (Real.pi : ℂ)) ^ (-z)) (-(n : ℂ)) :=
      (differentiableAt_id.neg.const_cpow (Or.inl h2pi)).const_mul 2
    have hGamma_eq :
        Gamma = fun z : ℂ ↦ Gammaℂ z / (2 * (2 * (Real.pi : ℂ)) ^ (-z)) := by
      ext z
      rw [Gammaℂ_def, mul_div_cancel_left₀]
      exact mul_ne_zero two_ne_zero (by simp [h2pi])
    have hGamma_diff : DifferentiableAt ℂ Gamma (-(n : ℂ)) := by
      rw [hGamma_eq]
      exact hdiff.div hfactor_diff hfactor_ne
    exact not_differentiableAt_Gamma_neg_nat n hGamma_diff
  · intro hs
    have hne : Gammaℂ s ≠ 0 := Gammaℂ_ne_zero_of_not_nonpos_int hs
    have hinv := (differentiable_Gammaℂ_inv s).inv (inv_ne_zero hne)
    rwa [show (fun z : ℂ ↦ (Gammaℂ z)⁻¹)⁻¹ = Gammaℂ from funext fun z ↦ inv_inv _] at hinv

/-- `Gammaℂ` is complex-analytic at `s` if and only if `s` is not a nonpositive integer. -/
theorem analyticAt_Gammaℂ_iff {s : ℂ} :
    AnalyticAt ℂ Gammaℂ s ↔ ∀ n : ℕ, s ≠ -(n : ℂ) := by
  constructor
  · intro han
    exact differentiableAt_Gammaℂ_iff.mp han.differentiableAt
  · intro hs
    have hne : Gammaℂ s ≠ 0 := Gammaℂ_ne_zero_of_not_nonpos_int hs
    have hinv := (differentiable_Gammaℂ_inv.analyticAt s).inv (inv_ne_zero hne)
    rwa [show (fun z : ℂ ↦ (Gammaℂ z)⁻¹)⁻¹ = Gammaℂ from funext fun z ↦ inv_inv _] at hinv

/-- `artinLFactor t k` is complex-analytic at `u` if and only if `u + t + |k| / 2` is not a
nonpositive integer. -/
theorem analyticAt_artinLFactor_iff {t : ℂ} {k : ℤ} {u : ℂ} :
    AnalyticAt ℂ (artinLFactor t k) u ↔ ∀ n : ℕ, u + t + ((|k| : ℤ) : ℂ) / 2 ≠ -(n : ℂ) := by
  have hfun : artinLFactor t k = fun z : ℂ ↦ Gammaℂ (z + (t + ((|k| : ℤ) : ℂ) / 2)) := by
    ext z
    rw [artinLFactor_def, add_assoc]
  rw [hfun]
  constructor
  · intro han
    have hcomp : AnalyticAt ℂ Gammaℂ (u + t + ((|k| : ℤ) : ℂ) / 2) := by
      have hshift :
          AnalyticAt ℂ (fun w : ℂ ↦ w - (t + ((|k| : ℤ) : ℂ) / 2))
            (u + t + ((|k| : ℤ) : ℂ) / 2) := by
        fun_prop
      have heq : Gammaℂ = (fun z : ℂ ↦ Gammaℂ (z + (t + ((|k| : ℤ) : ℂ) / 2))) ∘
          (fun w : ℂ ↦ w - (t + ((|k| : ℤ) : ℂ) / 2)) := by
        ext w
        simp
      rw [heq]
      refine AnalyticAt.comp ?_ hshift
      convert han using 1
      ring
    exact analyticAt_Gammaℂ_iff.mp hcomp
  · intro hs
    have hG : AnalyticAt ℂ Gammaℂ (u + (t + ((|k| : ℤ) : ℂ) / 2)) := by
      rw [analyticAt_Gammaℂ_iff, ← add_assoc]
      exact hs
    have hshift : AnalyticAt ℂ (fun z : ℂ ↦ z + (t + ((|k| : ℤ) : ℂ) / 2)) u :=
      analyticAt_id.add analyticAt_const
    exact AnalyticAt.comp (g := Gammaℂ) (f := fun z : ℂ ↦ z + (t + ((|k| : ℤ) : ℂ) / 2)) hG hshift

/-! ### Exact rank-one complex intertwining integral -/

/-- Radial derivative of the real antiderivative `r ↦ -(2 * σ)⁻¹ * (1 + r ^ 2) ^ (-σ)`. -/
private lemma hasDerivAt_real_radial_antideriv {σ : ℝ} (hσ : 0 < σ) (r : ℝ) :
    HasDerivAt (fun x : ℝ ↦ -(2 * σ)⁻¹ * (1 + x ^ 2) ^ (-σ))
      (r * (1 + r ^ 2) ^ (-σ - 1)) r := by
  have hpos : 0 < 1 + r ^ 2 := by positivity
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * r) r := by
    simpa using (hasDerivAt_pow 2 r).const_add 1
  have h2 := h1.rpow_const (p := -σ) (Or.inl hpos.ne')
  convert h2.const_mul (-(2 * σ)⁻¹) using 1
  have hσ0 : σ ≠ 0 := hσ.ne'
  field_simp [hσ0]

/-- Radial integrability of `r ↦ r * (1 + r ^ 2) ^ (-σ - 1)` on `(0, ∞)` for `σ > 0`. -/
private lemma integrableOn_real_radial {σ : ℝ} (hσ : 0 < σ) :
    IntegrableOn (fun r : ℝ ↦ r * (1 + r ^ 2) ^ (-σ - 1)) (Ioi (0 : ℝ)) := by
  have htend : Tendsto (fun x : ℝ ↦ -(2 * σ)⁻¹ * (1 + x ^ 2) ^ (-σ)) atTop (𝓝 0) := by
    have hbase : Tendsto (fun x : ℝ ↦ 1 + x ^ 2) atTop atTop :=
      tendsto_atTop_add_const_left atTop 1 (tendsto_pow_atTop two_ne_zero)
    have hrpow : Tendsto (fun x : ℝ ↦ (1 + x ^ 2) ^ (-σ)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hσ).comp hbase
    simpa using hrpow.const_mul (-(2 * σ)⁻¹)
  refine integrableOn_Ioi_deriv_of_nonneg'
    (fun x _ ↦ hasDerivAt_real_radial_antideriv hσ x) (fun x hx ↦ ?_) htend
  have hx0 : 0 ≤ x := le_of_lt hx
  exact mul_nonneg hx0 (Real.rpow_nonneg (by positivity) _)

/-- Complex radial derivative of `r ↦ -(2 * s)⁻¹ * ((1 + r ^ 2 : ℝ) : ℂ) ^ (-s)`. -/
private lemma hasDerivAt_complex_radial_antideriv {s : ℂ} (hs : s ≠ 0) (r : ℝ) :
    HasDerivAt (fun x : ℝ ↦ -(2 * s)⁻¹ * ((1 + x ^ 2 : ℝ) : ℂ) ^ (-s))
      ((r : ℂ) * ((1 + r ^ 2 : ℝ) : ℂ) ^ (-s - 1)) r := by
  have hpos : 0 < 1 + r ^ 2 := by positivity
  have hreal : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * r) r := by
    simpa using (hasDerivAt_pow 2 r).const_add 1
  have hpow : HasDerivAt (fun x : ℝ ↦ ((1 + x ^ 2 : ℝ) : ℂ) ^ (-s))
      ((2 * r) • (-s * ((1 + r ^ 2 : ℝ) : ℂ) ^ (-s - 1))) r := by
    simpa [Function.comp_def] using
      (hasDerivAt_ofReal_cpow_const hpos.ne' (neg_ne_zero.mpr hs)).scomp r hreal
  convert hpow.const_mul (-(2 * s)⁻¹) using 1
  rw [real_smul]
  push_cast
  field_simp [hs]

/-- Exact radial complex integral on `(0, ∞)` for `0 < s.re`. -/
private lemma integral_complex_radial {s : ℂ} (hs : 0 < s.re) :
    ∫ r in Ioi (0 : ℝ), (r : ℂ) * ((1 + r ^ 2 : ℝ) : ℂ) ^ (-s - 1) = (2 * s)⁻¹ := by
  have hs0 : s ≠ 0 := by
    intro h
    rw [h, zero_re] at hs
    exact lt_irrefl 0 hs
  have hint : IntegrableOn
      (fun r : ℝ ↦ (r : ℂ) * ((1 + r ^ 2 : ℝ) : ℂ) ^ (-s - 1)) (Ioi (0 : ℝ)) := by
    refine (integrableOn_real_radial hs).mono' ?_ ?_
    · refine Continuous.aestronglyMeasurable ?_
      refine continuous_ofReal.mul ?_
      refine continuous_iff_continuousAt.mpr fun r ↦ ?_
      have hpos : 0 < 1 + r ^ 2 := by positivity
      have hslit : ((1 + r ^ 2 : ℝ) : ℂ) ∈ slitPlane := by
        left
        rw [ofReal_re]
        exact hpos
      have hbase_cont : Continuous (fun x : ℝ ↦ ((1 + x ^ 2 : ℝ) : ℂ)) :=
        continuous_ofReal.comp (by fun_prop)
      exact ContinuousAt.comp (g := fun w : ℂ ↦ w ^ (-s - 1))
        (f := fun x : ℝ ↦ ((1 + x ^ 2 : ℝ) : ℂ))
        (continuousAt_cpow_const hslit) hbase_cont.continuousAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr0 : 0 < r := hr
      have hpos : 0 < 1 + r ^ 2 := by positivity
      rw [norm_mul, norm_real, Real.norm_of_nonneg hr0.le,
        norm_cpow_eq_rpow_re_of_pos hpos, sub_re, neg_re, one_re]
  have htend : Tendsto (fun x : ℝ ↦ -(2 * s)⁻¹ * ((1 + x ^ 2 : ℝ) : ℂ) ^ (-s)) atTop (𝓝 0) := by
    have hnorm : Tendsto (fun x : ℝ ↦ ‖((1 + x ^ 2 : ℝ) : ℂ) ^ (-s)‖) atTop (𝓝 0) := by
      have hbase : Tendsto (fun x : ℝ ↦ 1 + x ^ 2) atTop atTop :=
        tendsto_atTop_add_const_left atTop 1 (tendsto_pow_atTop two_ne_zero)
      have hrpow : Tendsto (fun x : ℝ ↦ (1 + x ^ 2) ^ (-s.re)) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop hs).comp hbase
      refine hrpow.congr fun x ↦ ?_
      have hpos : 0 < 1 + x ^ 2 := by positivity
      rw [norm_cpow_eq_rpow_re_of_pos hpos, neg_re]
    have h0 : Tendsto (fun x : ℝ ↦ ((1 + x ^ 2 : ℝ) : ℂ) ^ (-s)) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
    simpa using h0.const_mul (-(2 * s)⁻¹)
  rw [integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun r _ ↦ hasDerivAt_complex_radial_antideriv hs0 r) hint htend]
  simp

/-- Integrability of the rank-one complex intertwining kernel `(1 + ‖z‖ ^ 2) ^ (-s - 1)` on `ℂ`
for `0 < s.re`. -/
theorem integrable_one_add_norm_sq_cpow_neg_sub_one {s : ℂ} (hs : 0 < s.re) :
    Integrable (fun z : ℂ ↦ ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) ^ (-s - 1)) volume := by
  have hcont : Continuous (fun z : ℂ ↦ ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) ^ (-s - 1)) := by
    refine continuous_iff_continuousAt.mpr fun z ↦ ?_
    have hpos : 0 < 1 + ‖z‖ ^ 2 := by positivity
    have hslit : ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) ∈ slitPlane := by
      left
      rw [ofReal_re]
      exact hpos
    have hbase_cont : Continuous (fun w : ℂ ↦ ((1 + ‖w‖ ^ 2 : ℝ) : ℂ)) :=
      continuous_ofReal.comp (by fun_prop)
    exact ContinuousAt.comp (g := fun w : ℂ ↦ w ^ (-s - 1))
      (f := fun w : ℂ ↦ ((1 + ‖w‖ ^ 2 : ℝ) : ℂ))
      (continuousAt_cpow_const hslit) hbase_cont.continuousAt
  refine ⟨hcont.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  have hlin : ∫⁻ z : ℂ, ENNReal.ofReal ‖((1 + ‖z‖ ^ 2 : ℝ) : ℂ) ^ (-s - 1)‖ =
      ∫⁻ p in polarCoord.target,
        ENNReal.ofReal p.1 *
          ENNReal.ofReal ‖((1 + ‖Complex.polarCoord.symm p‖ ^ 2 : ℝ) : ℂ) ^ (-s - 1)‖ := by
    have h := (Complex.lintegral_comp_polarCoord_symm
      (fun z : ℂ ↦ ENNReal.ofReal ‖((1 + ‖z‖ ^ 2 : ℝ) : ℂ) ^ (-s - 1)‖)).symm
    simpa only [smul_eq_mul] using h
  rw [hlin]
  have hcongr :
      ∫⁻ p in polarCoord.target,
        ENNReal.ofReal p.1 *
          ENNReal.ofReal ‖((1 + ‖Complex.polarCoord.symm p‖ ^ 2 : ℝ) : ℂ) ^ (-s - 1)‖ =
      ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal (p.1 * (1 + p.1 ^ 2) ^ (-s.re - 1)) * 1 := by
    refine setLIntegral_congr_fun polarCoord.open_target.measurableSet fun p hp ↦ ?_
    have hr : 0 < p.1 := hp.1
    have hpos : 0 < 1 + p.1 ^ 2 := by positivity
    rw [Complex.norm_polarCoord_symm, sq_abs, norm_cpow_eq_rpow_re_of_pos hpos, sub_re, neg_re,
      one_re, ← ENNReal.ofReal_mul hr.le, mul_one]
  rw [hcongr]
  have hrad_meas : Measurable (fun r : ℝ ↦ ENNReal.ofReal (r * (1 + r ^ 2) ^ (-s.re - 1))) := by
    have hcont_r : Continuous (fun r : ℝ ↦ r * (1 + r ^ 2) ^ (-s.re - 1)) := by
      refine continuous_id.mul (Continuous.rpow_const (by fun_prop) fun r ↦ Or.inl ?_)
      positivity
    exact hcont_r.measurable.ennreal_ofReal
  have hprod_eq :
      ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal (p.1 * (1 + p.1 ^ 2) ^ (-s.re - 1)) * 1 =
      (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r * (1 + r ^ 2) ^ (-s.re - 1))) *
        volume (Ioo (-Real.pi) Real.pi) := by
    rw [Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict,
      lintegral_prod_mul hrad_meas.aemeasurable aemeasurable_const]
    simp
  rw [hprod_eq]
  have hrad_lt :
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r * (1 + r ^ 2) ^ (-s.re - 1)) < ⊤ := by
    have hint := (integrableOn_real_radial hs).hasFiniteIntegral
    rw [hasFiniteIntegral_iff_norm] at hint
    refine lt_of_le_of_lt (le_of_eq ?_) hint
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hr0 : 0 ≤ r := le_of_lt hr
    have hnn : 0 ≤ r * (1 + r ^ 2) ^ (-s.re - 1) :=
      mul_nonneg hr0 (Real.rpow_nonneg (by positivity) _)
    rw [Real.norm_of_nonneg hnn]
  have hang_lt : volume (Ioo (-Real.pi) Real.pi) < ⊤ := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  exact ENNReal.mul_lt_top hrad_lt hang_lt

/-- Exact evaluation of the rank-one complex intertwining integral with respect to Lebesgue
measure `volume` on `ℂ`: for `0 < s.re`,
`∫ z : ℂ, (1 + ‖z‖ ^ 2) ^ (-s - 1) = π / s`. -/
theorem integral_one_add_norm_sq_cpow_neg_sub_one {s : ℂ} (hs : 0 < s.re) :
    ∫ z : ℂ, ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) ^ (-s - 1) = (Real.pi : ℂ) / s := by
  calc
    ∫ z : ℂ, ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) ^ (-s - 1)
        = ∫ p in polarCoord.target,
            p.1 • ((1 + ‖Complex.polarCoord.symm p‖ ^ 2 : ℝ) : ℂ) ^ (-s - 1) := by
      exact (Complex.integral_comp_polarCoord_symm _).symm
    _ = ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
          ((p.1 : ℂ) * ((1 + p.1 ^ 2 : ℝ) : ℂ) ^ (-s - 1)) * (1 : ℂ) := by
      refine setIntegral_congr_fun polarCoord.open_target.measurableSet fun p _ ↦ ?_
      rw [Complex.norm_polarCoord_symm, sq_abs, real_smul, mul_one]
    _ = (∫ r in Ioi (0 : ℝ), (r : ℂ) * ((1 + r ^ 2 : ℝ) : ℂ) ^ (-s - 1)) *
          ∫ _θ in Ioo (-Real.pi) Real.pi, (1 : ℂ) := by
      rw [← setIntegral_prod_mul]
      rfl
    _ = (2 * s)⁻¹ * ((2 * Real.pi : ℝ) : ℂ) := by
      rw [integral_complex_radial hs, setIntegral_const, real_smul, mul_one,
        Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos])]
      congr 1
      ring_nf
    _ = (Real.pi : ℂ) / s := by
      have hs0 : s ≠ 0 := by
        intro h
        rw [h, zero_re] at hs
        exact lt_irrefl 0 hs
      push_cast
      field_simp [hs0]

/-- Exact evaluation of the rank-one complex intertwining integral with respect to the self-dual
complex measure `2 • volume` (`2 dx dy`): for `0 < s.re`,
`∫ z : ℂ, (1 + ‖z‖ ^ 2) ^ (-s - 1) ∂(2 • volume) = 2 * π / s`. -/
theorem integral_one_add_norm_sq_cpow_neg_sub_one_two_volume {s : ℂ} (hs : 0 < s.re) :
    ∫ z : ℂ, ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) ^ (-s - 1) ∂((2 : ℝ≥0∞) • volume) =
      2 * (Real.pi : ℂ) / s := by
  rw [integral_smul_measure, ENNReal.toReal_ofNat, real_smul,
    integral_one_add_norm_sq_cpow_neg_sub_one hs]
  push_cast
  ring

/-- The rank-one complex intertwining integral with respect to `2 • volume` equals the complex
archimedean gamma ratio `Gammaℂ s / Gammaℂ (s + 1)` for `0 < s.re`. -/
theorem integral_one_add_norm_sq_cpow_neg_sub_one_eq_Gammaℂ_div {s : ℂ} (hs : 0 < s.re) :
    ∫ z : ℂ, ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) ^ (-s - 1) ∂((2 : ℝ≥0∞) • volume) =
      Gammaℂ s / Gammaℂ (s + 1) := by
  have hnonpos : ∀ n : ℕ, s ≠ -(n : ℂ) := by
    intro n hn
    have hre : s.re = -(n : ℝ) := by
      rw [hn, neg_re, natCast_re]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [integral_one_add_norm_sq_cpow_neg_sub_one_two_volume hs, Gammaℂ_div_Gammaℂ_add_one hnonpos]

/-! ### Concrete witnesses -/

/-- Concrete evaluation witness: at `(t, k) = (0, 2)`, the Artin $L$-factor ratio equals
`2 * π`. -/
lemma artinLFactor_zero_two_ratio_witness :
    artinLFactor 0 2 0 / artinLFactor 0 2 1 = 2 * (Real.pi : ℂ) := by
  have h : ∀ n : ℕ, (0 : ℂ) + ((|(2 : ℤ)| : ℤ) : ℂ) / 2 ≠ -(n : ℂ) := by
    intro n hn
    have h1 : (1 : ℂ) = -(n : ℂ) := by norm_num at hn; exact hn
    have hre := congrArg Complex.re h1
    simp only [one_re, neg_re, natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [artinLFactor_zero_div_one h]
  norm_num

/-- Concrete evaluation witness: at `s = 1`, the rank-one complex intertwining integral equals
`π`. -/
lemma integral_one_add_norm_sq_cpow_neg_two_witness :
    ∫ z : ℂ, ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) ^ (-(1 : ℂ) - 1) = (Real.pi : ℂ) := by
  rw [integral_one_add_norm_sq_cpow_neg_sub_one (by simp), div_one]

end Complex
