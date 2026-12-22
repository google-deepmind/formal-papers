module

public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The Gudermannian and Inverse Gudermannian Functions

This module defines the Gudermannian function
$$\mathrm{gd}(\psi) = \arctan(\sinh \psi) = \int_0^\psi \frac{\mathrm{d}t}{\cosh t}
  \qquad (\psi \in \mathbb{R})$$
and its inverse (the inverse Gudermannian or Lambertian function)
$$\mathrm{gd}^{-1}(\varphi) = \mathrm{arsinh}(\tan \varphi)
  = \int_0^\varphi \frac{\mathrm{d}t}{\cos t}
  = \log\Bigl(\tan\Bigl(\frac{\varphi}{2} + \frac{\pi}{4}\Bigr)\Bigr)
  \qquad \bigl(\varphi \in (-\pi/2, \pi/2)\bigr),$$
which bridge circular and hyperbolic trigonometric functions without complexification.

## Main declarations

* `Real.gudermannian`, `Real.gudermannian_def`, `Real.gudermannian_zero`,
  `Real.gudermannian_neg`, `Real.gudermannian_mem_Ioo`,
  `Real.neg_pi_div_two_lt_gudermannian`, `Real.gudermannian_lt_pi_div_two`: definition,
  parity, and open-interval range $(-\pi/2, \pi/2)$.
* `Real.invGudermannian`, `Real.invGudermannian_def`, `Real.invGudermannian_zero`,
  `Real.invGudermannian_neg`, `Real.invGudermannian_gudermannian`,
  `Real.gudermannian_invGudermannian`: inverse Gudermannian function and mutual inverse laws
  between $\mathbb{R}$ and $(-\pi/2, \pi/2)$.
* `Real.tan_gudermannian`, `Real.sin_gudermannian`, `Real.cos_gudermannian`,
  `Real.inv_cos_gudermannian`, `Real.sinh_invGudermannian`, `Real.cosh_invGudermannian`,
  `Real.tanh_invGudermannian`: circular-hyperbolic composition identities.
* `Real.invGudermannian_eq_log_tan`, `Real.invGudermannian_eq_artanh_sin`,
  `Real.invGudermannian_eq_arcosh_inv_cos`, `Real.gudermannian_eq_two_arctan_tanh_half`,
  `Real.gudermannian_eq_two_arctan_exp_sub`, `Real.gudermannian_eq_arcsin_tanh`: logarithmic,
  inverse-hyperbolic-tangent, inverse-hyperbolic-cosine, half-angle, exponential, and
  inverse-sine representations.
* `Real.strictMono_gudermannian`, `Real.strictMonoOn_invGudermannian`,
  `Real.tendsto_gudermannian_atTop`, `Real.tendsto_gudermannian_atBot`,
  `Real.gudermannianOrderIso`, `Real.gudermannianHomeomorph`: monotonicity, asymptotic limits,
  and bundled order isomorphism / homeomorphism $\mathbb{R} \simeq (-\pi/2, \pi/2)$.
* `Real.hasDerivAt_gudermannian`, `Real.deriv_gudermannian`,
  `Real.gudermannian_eq_integral_inv_cosh`, `Real.hasDerivAt_invGudermannian`,
  `Real.invGudermannian_eq_integral_inv_cos`: derivatives and definite-integral formulas.

## References

* Mikhail A. Akhukov, Vasiliy A. Es'kin, Mikhail E. Smorkalov, *Catenary and Mercator
  projection*, arXiv:2401.12991 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace Real

/-! ### Definitions, parity, range, and mutual inverse laws -/

/-- The Gudermannian function $\mathrm{gd}(\psi) = \arctan(\sinh \psi)$ mapping $\mathbb{R}$
bijectively onto $(-\pi / 2, \pi / 2)$. -/
def gudermannian (ψ : ℝ) : ℝ :=
  Real.arctan (Real.sinh ψ)

/-- The inverse Gudermannian (or Lambertian) function
$\mathrm{gd}^{-1}(\varphi) = \mathrm{arsinh}(\tan \varphi)$ for
$\varphi \in (-\pi / 2, \pi / 2)$. -/
def invGudermannian (φ : ℝ) : ℝ :=
  Real.arsinh (Real.tan φ)

/-- Definitional unfolding of `Real.gudermannian`. -/
theorem gudermannian_def (ψ : ℝ) : gudermannian ψ = Real.arctan (Real.sinh ψ) :=
  rfl

/-- Definitional unfolding of `Real.invGudermannian`. -/
theorem invGudermannian_def (φ : ℝ) : invGudermannian φ = Real.arsinh (Real.tan φ) :=
  rfl

/-- At the origin, `gudermannian 0 = 0`. -/
@[simp, grind =]
theorem gudermannian_zero : gudermannian 0 = 0 := by
  simp [gudermannian]

/-- At the origin, `invGudermannian 0 = 0`. -/
@[simp, grind =]
theorem invGudermannian_zero : invGudermannian 0 = 0 := by
  simp [invGudermannian]

/-- The Gudermannian function is odd: `gudermannian (-ψ) = -gudermannian ψ`. -/
@[simp, grind =]
theorem gudermannian_neg (ψ : ℝ) : gudermannian (-ψ) = -gudermannian ψ := by
  simp [gudermannian, Real.sinh_neg, Real.arctan_neg]

/-- The inverse Gudermannian function is odd: `invGudermannian (-φ) = -invGudermannian φ`. -/
@[simp, grind =]
theorem invGudermannian_neg (φ : ℝ) : invGudermannian (-φ) = -invGudermannian φ := by
  simp [invGudermannian, Real.tan_neg, Real.arsinh_neg]

/-- For every `ψ : ℝ`, `gudermannian ψ` lies in the open interval `(-(π / 2), π / 2)`. -/
theorem gudermannian_mem_Ioo (ψ : ℝ) : gudermannian ψ ∈ Ioo (-(π / 2)) (π / 2) :=
  Real.arctan_mem_Ioo (Real.sinh ψ)

/-- Lower bound `-(π / 2) < gudermannian ψ`. -/
theorem neg_pi_div_two_lt_gudermannian (ψ : ℝ) : -(π / 2) < gudermannian ψ :=
  (gudermannian_mem_Ioo ψ).1

/-- Upper bound `gudermannian ψ < π / 2`. -/
theorem gudermannian_lt_pi_div_two (ψ : ℝ) : gudermannian ψ < π / 2 :=
  (gudermannian_mem_Ioo ψ).2

/-- Global left-inverse law `invGudermannian (gudermannian ψ) = ψ` on `ℝ`. -/
@[simp, grind =]
theorem invGudermannian_gudermannian (ψ : ℝ) : invGudermannian (gudermannian ψ) = ψ := by
  rw [invGudermannian, gudermannian, Real.tan_arctan, Real.arsinh_sinh]

/-- Right-inverse law `gudermannian (invGudermannian φ) = φ` on `(-(π / 2), π / 2)`. -/
theorem gudermannian_invGudermannian {φ : ℝ} (hφ : φ ∈ Ioo (-(π / 2)) (π / 2)) :
    gudermannian (invGudermannian φ) = φ := by
  rw [gudermannian, invGudermannian, Real.sinh_arsinh, Real.arctan_tan hφ.1 hφ.2]

/-! ### Circular-hyperbolic identities and alternative representations -/

/-- Tangent of the Gudermannian: `tan (gudermannian ψ) = sinh ψ`. -/
@[simp, grind =]
theorem tan_gudermannian (ψ : ℝ) : Real.tan (gudermannian ψ) = Real.sinh ψ := by
  rw [gudermannian, Real.tan_arctan]

/-- Sine of the Gudermannian: `sin (gudermannian ψ) = tanh ψ`. -/
@[simp, grind =]
theorem sin_gudermannian (ψ : ℝ) : Real.sin (gudermannian ψ) = Real.tanh ψ := by
  rw [gudermannian, Real.sin_arctan, Real.tanh_eq_sinh_div_cosh]
  have hcosh : √(1 + Real.sinh ψ ^ 2) = Real.cosh ψ := by
    rw [show 1 + Real.sinh ψ ^ 2 = Real.cosh ψ ^ 2 by nlinarith [Real.cosh_sq_sub_sinh_sq ψ],
      Real.sqrt_sq (Real.cosh_pos ψ).le]
  rw [hcosh]

/-- Cosine of the Gudermannian: `cos (gudermannian ψ) = (cosh ψ)⁻¹`. -/
@[simp, grind =]
theorem cos_gudermannian (ψ : ℝ) : Real.cos (gudermannian ψ) = (Real.cosh ψ)⁻¹ := by
  rw [gudermannian, Real.cos_arctan, one_div]
  have hcosh : √(1 + Real.sinh ψ ^ 2) = Real.cosh ψ := by
    rw [show 1 + Real.sinh ψ ^ 2 = Real.cosh ψ ^ 2 by nlinarith [Real.cosh_sq_sub_sinh_sq ψ],
      Real.sqrt_sq (Real.cosh_pos ψ).le]
  rw [hcosh]

/-- Secant of the Gudermannian: `(cos (gudermannian ψ))⁻¹ = cosh ψ`. -/
theorem inv_cos_gudermannian (ψ : ℝ) : (Real.cos (gudermannian ψ))⁻¹ = Real.cosh ψ := by
  rw [cos_gudermannian, inv_inv]

/-- Hyperbolic sine of the inverse Gudermannian: `sinh (invGudermannian φ) = tan φ`. -/
theorem sinh_invGudermannian (φ : ℝ) : Real.sinh (invGudermannian φ) = Real.tan φ := by
  rw [invGudermannian, Real.sinh_arsinh]

/-- Hyperbolic cosine of the inverse Gudermannian on `(-(π / 2), π / 2)`:
`cosh (invGudermannian φ) = (cos φ)⁻¹`. -/
theorem cosh_invGudermannian {φ : ℝ} (hφ : φ ∈ Ioo (-(π / 2)) (π / 2)) :
    Real.cosh (invGudermannian φ) = (Real.cos φ)⁻¹ := by
  have hcos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo hφ
  rw [invGudermannian, Real.cosh_arsinh, Real.tan_eq_sin_div_cos]
  have hid : 1 + (Real.sin φ / Real.cos φ) ^ 2 = (Real.cos φ)⁻¹ ^ 2 := by
    have hne : Real.cos φ ≠ 0 := hcos.ne'
    field_simp [hne]
    nlinarith [Real.sin_sq_add_cos_sq φ]
  rw [hid, Real.sqrt_sq (inv_nonneg.mpr hcos.le)]

/-- Hyperbolic tangent of the inverse Gudermannian on `(-(π / 2), π / 2)`:
`tanh (invGudermannian φ) = sin φ`. -/
theorem tanh_invGudermannian {φ : ℝ} (hφ : φ ∈ Ioo (-(π / 2)) (π / 2)) :
    Real.tanh (invGudermannian φ) = Real.sin φ := by
  have hcos : Real.cos φ ≠ 0 := (Real.cos_pos_of_mem_Ioo hφ).ne'
  rw [Real.tanh_eq_sinh_div_cosh, sinh_invGudermannian, cosh_invGudermannian hφ,
    Real.tan_eq_sin_div_cos]
  field_simp [hcos]

/-- Logarithmic half-angle representation on `(-(π / 2), π / 2)`:
`invGudermannian φ = log (tan (φ / 2 + π / 4))`. -/
theorem invGudermannian_eq_log_tan {φ : ℝ} (hφ : φ ∈ Ioo (-(π / 2)) (π / 2)) :
    invGudermannian φ = Real.log (Real.tan (φ / 2 + π / 4)) := by
  have hpi : 0 < π := Real.pi_pos
  set u : ℝ := φ / 2 + π / 4
  have hu1 : 0 < u := by simp only [u]; linarith [hφ.1]
  have hu2 : u < π / 2 := by simp only [u]; linarith [hφ.2]
  have hsinu : 0 < Real.sin u := Real.sin_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcosu : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo ⟨by linarith, hu2⟩
  have htanu : 0 < Real.tan u := by
    rw [Real.tan_eq_sin_div_cos]
    exact div_pos hsinu hcosu
  have hphi : φ = 2 * u - π / 2 := by simp only [u]; ring
  have htan_eq : Real.tan φ = Real.sinh (Real.log (Real.tan u)) := by
    rw [Real.sinh_eq, Real.exp_log htanu, Real.exp_neg, Real.exp_log htanu,
      hphi, Real.tan_eq_sin_div_cos, Real.sin_sub, Real.cos_sub, Real.sin_pi_div_two,
      Real.cos_pi_div_two, Real.sin_two_mul, Real.cos_two_mul, Real.tan_eq_sin_div_cos]
    have hsinu_ne : Real.sin u ≠ 0 := hsinu.ne'
    have hcosu_ne : Real.cos u ≠ 0 := hcosu.ne'
    have hsc : Real.sin u ^ 2 + Real.cos u ^ 2 = 1 := Real.sin_sq_add_cos_sq u
    field_simp [hsinu_ne, hcosu_ne]
    linear_combination -2 * Real.sin u * Real.cos u * hsc
  rw [invGudermannian, htan_eq, Real.arsinh_sinh]

/-- Inverse hyperbolic tangent representation on `(-(π / 2), π / 2)`:
`invGudermannian φ = artanh (sin φ)`. -/
theorem invGudermannian_eq_artanh_sin {φ : ℝ} (hφ : φ ∈ Ioo (-(π / 2)) (π / 2)) :
    invGudermannian φ = Real.artanh (Real.sin φ) := by
  have hsin_gt : -1 < Real.sin φ := by
    have : Real.sin (-(π / 2)) < Real.sin φ :=
      Real.sin_lt_sin_of_lt_of_le_pi_div_two (le_refl _) hφ.2.le hφ.1
    simpa using this
  have hsin_lt : Real.sin φ < 1 := by
    have : Real.sin φ < Real.sin (π / 2) :=
      Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [hφ.1]) (le_refl _) hφ.2
    simpa using this
  apply Real.tanh_injective
  rw [tanh_invGudermannian hφ, Real.tanh_artanh ⟨hsin_gt, hsin_lt⟩]

/-- Inverse hyperbolic cosine representation on `[0, π / 2)`:
`invGudermannian φ = arcosh (cos φ)⁻¹`. -/
theorem invGudermannian_eq_arcosh_inv_cos {φ : ℝ} (hφ : φ ∈ Ico 0 (π / 2)) :
    invGudermannian φ = Real.arcosh (Real.cos φ)⁻¹ := by
  have hpi : 0 < π := Real.pi_pos
  have hφ_ioo : φ ∈ Ioo (-(π / 2)) (π / 2) := ⟨by linarith [hφ.1], hφ.2⟩
  have hnonneg : 0 ≤ invGudermannian φ :=
    Real.arsinh_nonneg_iff.mpr (Real.tan_nonneg_of_nonneg_of_le_pi_div_two hφ.1 hφ.2.le)
  rw [← cosh_invGudermannian hφ_ioo, Real.arcosh_cosh hnonneg]

/-- Half-angle hyperbolic tangent formula `gudermannian ψ = 2 * arctan (tanh (ψ / 2))`. -/
theorem gudermannian_eq_two_arctan_tanh_half (ψ : ℝ) :
    gudermannian ψ = 2 * Real.arctan (Real.tanh (ψ / 2)) := by
  have hlt1 : -1 < Real.tanh (ψ / 2) := by
    have h1 : 1 + Real.tanh (ψ / 2) = Real.exp (ψ / 2) / Real.cosh (ψ / 2) := by
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
      field_simp
      ring
    linarith [div_pos (Real.exp_pos (ψ / 2)) (Real.cosh_pos (ψ / 2))]
  have hlt2 : Real.tanh (ψ / 2) < 1 := by
    have h1 : 1 - Real.tanh (ψ / 2) = Real.exp (-(ψ / 2)) / Real.cosh (ψ / 2) := by
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
      field_simp
      ring
    linarith [div_pos (Real.exp_pos (-(ψ / 2))) (Real.cosh_pos (ψ / 2))]
  rw [Real.two_mul_arctan hlt1 hlt2, gudermannian]
  congr 1
  have hcosh_ne : Real.cosh (ψ / 2) ≠ 0 := (Real.cosh_pos _).ne'
  have hsq : Real.cosh (ψ / 2) ^ 2 - Real.sinh (ψ / 2) ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq _
  calc
    Real.sinh ψ = Real.sinh (2 * (ψ / 2)) := by ring_nf
    _ = 2 * Real.sinh (ψ / 2) * Real.cosh (ψ / 2) := Real.sinh_two_mul (ψ / 2)
    _ = 2 * Real.tanh (ψ / 2) / (1 - Real.tanh (ψ / 2) ^ 2) := by
      rw [Real.tanh_eq_sinh_div_cosh]
      field_simp [hcosh_ne]
      rw [hsq, mul_one]

/-- Exponential arctangent formula `gudermannian ψ = 2 * arctan (exp ψ) - π / 2`. -/
theorem gudermannian_eq_two_arctan_exp_sub (ψ : ℝ) :
    gudermannian ψ = 2 * Real.arctan (Real.exp ψ) - π / 2 := by
  set θ : ℝ := 2 * Real.arctan (Real.exp ψ) - π / 2
  have hθ_pos : 0 < Real.arctan (Real.exp ψ) := Real.arctan_pos.mpr (Real.exp_pos ψ)
  have hθ_lt : Real.arctan (Real.exp ψ) < π / 2 := Real.arctan_lt_pi_div_two (Real.exp ψ)
  have hθ_mem : θ ∈ Ioo (-(π / 2)) (π / 2) :=
    ⟨by simp only [θ]; linarith, by simp only [θ]; linarith⟩
  have hinv : invGudermannian θ = ψ := by
    rw [invGudermannian_eq_log_tan hθ_mem]
    have harg : θ / 2 + π / 4 = Real.arctan (Real.exp ψ) := by simp only [θ]; ring
    rw [harg, Real.tan_arctan, Real.log_exp]
  rw [← hinv, gudermannian_invGudermannian hθ_mem]

/-- Inverse sine hyperbolic tangent formula `gudermannian ψ = arcsin (tanh ψ)`. -/
theorem gudermannian_eq_arcsin_tanh (ψ : ℝ) :
    gudermannian ψ = Real.arcsin (Real.tanh ψ) := by
  rw [← sin_gudermannian, Real.arcsin_sin (neg_pi_div_two_lt_gudermannian ψ).le
    (gudermannian_lt_pi_div_two ψ).le]

/-! ### Order, topology, derivatives, and integral representations -/

/-- `Real.gudermannian` is strictly increasing on `ℝ`. -/
theorem strictMono_gudermannian : StrictMono gudermannian :=
  fun _ _ h ↦ Real.arctan_strictMono (Real.sinh_strictMono h)

/-- `Real.invGudermannian` is strictly increasing on `(-(π / 2), π / 2)`. -/
theorem strictMonoOn_invGudermannian : StrictMonoOn invGudermannian (Ioo (-(π / 2)) (π / 2)) := by
  intro x hx y hy hxy
  rw [← gudermannian_invGudermannian hx, ← gudermannian_invGudermannian hy] at hxy
  exact strictMono_gudermannian.lt_iff_lt.mp hxy

private theorem tendsto_sinh_atTop_aux : Tendsto Real.sinh atTop atTop := by
  have hle : (fun x : ℝ ↦ (Real.exp x - 1) / 2) ≤ᶠ[atTop] Real.sinh := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [Real.sinh_eq]
    have hexp : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)
    linarith
  exact tendsto_atTop_mono' atTop hle
    ((Filter.tendsto_atTop_add_const_right atTop (-1) Real.tendsto_exp_atTop).atTop_div_const
      two_pos)

private theorem tendsto_sinh_atBot_aux : Tendsto Real.sinh atBot atBot := by
  have heq : Real.sinh = fun x ↦ -Real.sinh (-x) := funext fun x ↦ by simp [Real.sinh_neg]
  rw [heq]
  exact Filter.tendsto_neg_atTop_atBot.comp
    (tendsto_sinh_atTop_aux.comp Filter.tendsto_neg_atBot_atTop)

/-- Asymptotic limit at `+∞`: `gudermannian ψ → π / 2` as `ψ → +∞`. -/
theorem tendsto_gudermannian_atTop : Tendsto gudermannian atTop (𝓝[<] (π / 2)) :=
  Real.tendsto_arctan_atTop.comp tendsto_sinh_atTop_aux

/-- Asymptotic limit at `-∞`: `gudermannian ψ → -(π / 2)` as `ψ → -∞`. -/
theorem tendsto_gudermannian_atBot : Tendsto gudermannian atBot (𝓝[>] (-(π / 2))) :=
  Real.tendsto_arctan_atBot.comp tendsto_sinh_atBot_aux

/-- Bundled order isomorphism `ℝ ≃o Ioo (-(π / 2)) (π / 2)` induced by `Real.gudermannian`. -/
def gudermannianOrderIso : ℝ ≃o Ioo (-(π / 2)) (π / 2) where
  toFun ψ := ⟨gudermannian ψ, gudermannian_mem_Ioo ψ⟩
  invFun φ := invGudermannian φ.val
  left_inv ψ := invGudermannian_gudermannian ψ
  right_inv φ := Subtype.ext (gudermannian_invGudermannian φ.property)
  map_rel_iff' := strictMono_gudermannian.le_iff_le

/-- Evaluation of `gudermannianOrderIso`. -/
@[simp, grind =]
theorem gudermannianOrderIso_apply (ψ : ℝ) :
    (gudermannianOrderIso ψ : ℝ) = gudermannian ψ :=
  rfl

/-- Evaluation of `gudermannianOrderIso.symm`. -/
@[simp, grind =]
theorem gudermannianOrderIso_symm_apply (φ : Ioo (-(π / 2)) (π / 2)) :
    gudermannianOrderIso.symm φ = invGudermannian φ.val :=
  rfl

/-- Bundled homeomorphism `ℝ ≃ₜ Ioo (-(π / 2)) (π / 2)` induced by `Real.gudermannian`. -/
def gudermannianHomeomorph : ℝ ≃ₜ Ioo (-(π / 2)) (π / 2) :=
  gudermannianOrderIso.toHomeomorph

/-- Derivative of `Real.gudermannian`: `HasDerivAt gudermannian (cosh ψ)⁻¹ ψ`. -/
theorem hasDerivAt_gudermannian (ψ : ℝ) : HasDerivAt gudermannian (Real.cosh ψ)⁻¹ ψ := by
  have h1 : HasDerivAt (fun t ↦ Real.arctan (Real.sinh t))
      (1 / (1 + Real.sinh ψ ^ 2) * Real.cosh ψ) ψ :=
    (Real.hasDerivAt_arctan (Real.sinh ψ)).comp ψ (Real.hasDerivAt_sinh ψ)
  have hcosh_ne : Real.cosh ψ ≠ 0 := (Real.cosh_pos ψ).ne'
  have heq : 1 / (1 + Real.sinh ψ ^ 2) * Real.cosh ψ = (Real.cosh ψ)⁻¹ := by
    rw [show 1 + Real.sinh ψ ^ 2 = Real.cosh ψ ^ 2 by nlinarith [Real.cosh_sq_sub_sinh_sq ψ]]
    field_simp [hcosh_ne]
  rwa [heq] at h1

/-- `deriv gudermannian ψ = (cosh ψ)⁻¹`. -/
@[simp, grind =]
theorem deriv_gudermannian (ψ : ℝ) : deriv gudermannian ψ = (Real.cosh ψ)⁻¹ :=
  (hasDerivAt_gudermannian ψ).deriv

/-- Integral representation `gudermannian ψ = ∫ t in 0..ψ, (cosh t)⁻¹`. -/
theorem gudermannian_eq_integral_inv_cosh (ψ : ℝ) :
    gudermannian ψ = ∫ t in (0 : ℝ)..ψ, (Real.cosh t)⁻¹ := by
  have hcont : Continuous (fun t ↦ (Real.cosh t)⁻¹) :=
    Real.continuous_cosh.inv₀ (fun t ↦ (Real.cosh_pos t).ne')
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_gudermannian t) (hcont.intervalIntegrable 0 ψ)
  simpa using hint.symm

/-- Derivative of `Real.invGudermannian` on `(-(π / 2), π / 2)`:
`HasDerivAt invGudermannian (cos φ)⁻¹ φ`. -/
theorem hasDerivAt_invGudermannian {φ : ℝ} (hφ : φ ∈ Ioo (-(π / 2)) (π / 2)) :
    HasDerivAt invGudermannian (Real.cos φ)⁻¹ φ := by
  have hcos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo hφ
  have hcos_ne : Real.cos φ ≠ 0 := hcos.ne'
  have htan : HasDerivAt Real.tan (1 / Real.cos φ ^ 2) φ := Real.hasDerivAt_tan hcos_ne
  have hcomp := (Real.hasDerivAt_arsinh (Real.tan φ)).comp φ htan
  have hsqrt : √(1 + Real.tan φ ^ 2) = (Real.cos φ)⁻¹ := by
    rw [Real.tan_eq_sin_div_cos]
    have hid : 1 + (Real.sin φ / Real.cos φ) ^ 2 = (Real.cos φ)⁻¹ ^ 2 := by
      field_simp [hcos_ne]
      nlinarith [Real.sin_sq_add_cos_sq φ]
    rw [hid, Real.sqrt_sq (inv_nonneg.mpr hcos.le)]
  have heq : (√(1 + Real.tan φ ^ 2))⁻¹ * (1 / Real.cos φ ^ 2) = (Real.cos φ)⁻¹ := by
    rw [hsqrt, inv_inv]
    field_simp [hcos_ne]
  rwa [heq] at hcomp

/-- Integral representation on `(-(π / 2), π / 2)`:
`invGudermannian φ = ∫ t in 0..φ, (cos t)⁻¹`. -/
theorem invGudermannian_eq_integral_inv_cos {φ : ℝ} (hφ : φ ∈ Ioo (-(π / 2)) (π / 2)) :
    invGudermannian φ = ∫ t in (0 : ℝ)..φ, (Real.cos t)⁻¹ := by
  have hpi : 0 < π := Real.pi_pos
  have hsub : uIcc (0 : ℝ) φ ⊆ Ioo (-(π / 2)) (π / 2) := by
    intro t ht
    rw [mem_uIcc] at ht
    rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨by linarith [hφ.1], lt_of_le_of_lt h2 hφ.2⟩
    · exact ⟨lt_of_lt_of_le hφ.1 h1, by linarith [hφ.2]⟩
  have hcont : ContinuousOn (fun t ↦ (Real.cos t)⁻¹) (uIcc 0 φ) :=
    Real.continuous_cos.continuousOn.inv₀ (fun t ht ↦ (Real.cos_pos_of_mem_Ioo (hsub ht)).ne')
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ hasDerivAt_invGudermannian (hsub ht)) hcont.intervalIntegrable
  simpa using hint.symm

end Real
