/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Basic
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable

import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
import PaperLib.NumberTheory.ModularForms.JacobiTheta.LemniscaticMoment
import TauCeti.NumberTheory.ModularForms.JacobiTheta.OneVariable

/-!
# Bernoulli Signs, Weight Identities, and Jacobi Theta Evaluation of $E_4(i)$

This module collects arithmetic and special-value foundations for level-one Eisenstein series
`ModularForm.E`, proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Bernoulli signs**: using Euler's formula `riemannZeta_two_mul_nat` and positivity of
   $\zeta(2m)$ (`riemannZeta_re_pos_of_one_lt`), we prove `Bernoulli.four_mul_neg`
   ($B_{4m} < 0$ for $m \ge 1$) and `Bernoulli.four_mul_add_two_pos` ($B_{4m+2} > 0$ for all $m$).
2. **Low-weight Eisenstein identities**: using `ModularForm.dimension_level_one` in the
   one-dimensional spaces of weights $8$, $10$, and $14$, we prove $E_8 = E_4^2$,
   $E_{10} = E_4 E_6$, and $E_{14} = E_4^2 E_6$ both pointwise and as bundled `ModularForm`s.
3. **Jacobi theta representation of $E_4$ and value at $i$**: defining `Complex.jacobiThetaTwo`
   ($\theta_2$), `Complex.jacobiThetaThree` ($\theta_3$), and `Complex.jacobiThetaFour`
   ($\theta_4$), proving weight-$4$ $\mathrm{SL}_2(\mathbb{Z})$-modularity of
   $(\theta_2^8 + \theta_3^8 + \theta_4^8) / 2$ via `jacobiTheta₂_functional_equation` and limit
   $1$ at $i\infty$, we identify
   $E_4(\tau) = (\theta_2(\tau)^8 + \theta_3(\tau)^8 + \theta_4(\tau)^8) / 2$ and deduce
   $E_4(i) = 3\,\Gamma(1/4)^8 / (2\pi)^6 > 0$.

## Main definitions

- `Complex.jacobiThetaTwo`, `Complex.jacobiThetaThree`, `Complex.jacobiThetaFour`: classical Jacobi
  theta nullvalues $\theta_2(\tau), \theta_3(\tau), \theta_4(\tau)$ on $\mathbb{C}$.

## Main results

- `Bernoulli.four_mul_neg`, `Bernoulli.four_mul_add_two_pos`: alternating signs of nonzero even
  Bernoulli numbers.
- `ModularForm.E_eight_modularForm_eq`, `ModularForm.E_eight_eq_E₄_sq`,
  `ModularForm.E_ten_modularForm_eq`, `ModularForm.E_ten_eq_E₄_mul_E₆`,
  `ModularForm.E_fourteen_modularForm_eq`, `ModularForm.E_fourteen_eq_E₄_sq_mul_E₆`: weight-$8$,
  $10$, and $14$ Eisenstein polynomial identities.
- `Complex.jacobiThetaTwo_def`, `Complex.jacobiThetaThree_def`,
  `Complex.jacobiThetaThree_eq_jacobiTheta`, `Complex.jacobiThetaFour_def`,
  `Complex.jacobiThetaTwo_add_one`, `Complex.jacobiThetaThree_add_one`,
  `Complex.jacobiThetaFour_add_one`, `Complex.jacobiThetaThree_S_smul`,
  `Complex.jacobiThetaFour_S_smul`, `Complex.jacobiThetaTwo_S_smul`: unfolding lemmas and modular
  $T$- and $S$-transformations of $\theta_2, \theta_3, \theta_4$.
- `ModularForm.E₄_eq_jacobiTheta_pow_eight`, `ModularForm.E₄_I_eq_Gamma_one_fourth`,
  `ModularForm.E₄_I_re_pos`, `ModularForm.E₄_I_ne_zero`: theta-series identity for $E_4$ and its
  exact positive Gamma-function evaluation at $\tau = i$.

## References

- T. M. Apostol, *Modular Functions and Dirichlet Series in Number Theory*, 2nd ed., Graduate
  Texts in Mathematics **41**, Springer, 1990, `doi:10.1007/978-1-4612-0999-7`.
- E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, Cambridge University Press, 1996,
  `doi:10.1017/9781009004091`.
- D. A. Cox, *The Arithmetic-Geometric Mean of Gauss*, in *Pi: A Source Book*, Springer, 1997,
  `doi:10.1007/978-1-4757-2736-4_55`.
* Bernhard Heim, Markus Neuhauser, *Asymptotic expansion of Fourier coefficients of reciprocals
  of Eisenstein series*, arXiv:2101.07309 (2021) (source licensed under CC BY 4.0).

## Tags

Bernoulli numbers, Eisenstein series, Jacobi theta functions, special values
-/

public section

noncomputable section

open Complex EisensteinSeries Filter ModularForm ModularGroup Topology UpperHalfPlane
open scoped Manifold MatrixGroups ModularForm Real

/-! ### 1. Signs of Even Bernoulli Numbers -/

namespace Bernoulli

private lemma zeta_two_mul_bernoulli_sign_pos {k : ℕ} (hk : k ≠ 0) :
    0 < (-1 : ℝ) ^ (k + 1) * (bernoulli (2 * k) : ℝ) := by
  have hζ := riemannZeta_two_mul_nat hk
  have hre : 0 < (riemannZeta ((2 * k : ℕ) : ℂ)).re := by
    simpa [show ((2 * k : ℕ) : ℂ) = ((2 * k : ℝ) : ℂ) by norm_cast] using
      riemannZeta_re_pos_of_one_lt (x := (2 * k : ℝ)) (by norm_cast; omega)
  rw [show (2 * (k : ℕ) : ℂ) = ((2 * k : ℕ) : ℂ) by push_cast; ring] at hζ
  rw [hζ] at hre
  have hcast :
      ((-1 : ℂ) ^ (k + 1) * (2 : ℂ) ^ (2 * k - 1) * (Real.pi : ℂ) ^ (2 * k) *
          (bernoulli (2 * k) : ℂ) / ((2 * k).factorial : ℂ)) =
        ((((2 : ℝ) ^ (2 * k - 1) * Real.pi ^ (2 * k) / ((2 * k).factorial : ℝ)) *
          ((-1 : ℝ) ^ (k + 1) * (bernoulli (2 * k) : ℝ)) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hcast, Complex.ofReal_re] at hre
  have hpos : 0 < (2 : ℝ) ^ (2 * k - 1) * Real.pi ^ (2 * k) / ((2 * k).factorial : ℝ) := by
    positivity
  nlinarith

/-- For every integer $m \ge 1$, the Bernoulli number $B_{4m}$ is strictly negative. -/
theorem four_mul_neg (m : ℕ) (hm : 1 ≤ m) : bernoulli (4 * m) < 0 := by
  have h := zeta_two_mul_bernoulli_sign_pos (k := 2 * m) (by omega)
  have hsign : (-1 : ℝ) ^ (2 * m + 1) = -1 := by
    rw [pow_add, pow_mul]
    norm_num
  rw [show 2 * (2 * m) = 4 * m by ring, hsign, neg_one_mul] at h
  exact_mod_cast (neg_pos.mp h)

/-- For every $m \in \mathbb{N}$, the Bernoulli number $B_{4m + 2}$ is strictly positive. -/
theorem four_mul_add_two_pos (m : ℕ) : 0 < bernoulli (4 * m + 2) := by
  have h := zeta_two_mul_bernoulli_sign_pos (k := 2 * m + 1) (by omega)
  have hsign : (-1 : ℝ) ^ (2 * m + 1 + 1) = 1 := by
    rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, pow_mul]
    norm_num
  rw [show 2 * (2 * m + 1) = 4 * m + 2 by ring, hsign, one_mul] at h
  exact_mod_cast h

end Bernoulli

/-! ### 2. Weight-8, 10, and 14 Eisenstein Identities -/

namespace ModularForm

private lemma eq_E_of_rank_one {k : ℕ} (hk : 3 ≤ k) (hk2 : Even k)
    (hrank : Module.rank ℂ (ModularForm 𝒮ℒ k) = 1) (f : ModularForm 𝒮ℒ k)
    (hf : Tendsto (f : ℍ → ℂ) atImInfty (𝓝 1)) : f = E hk := by
  have hfin : Module.finrank ℂ (ModularForm 𝒮ℒ k) = 1 :=
    Module.rank_eq_one_iff_finrank_eq_one.mp hrank
  obtain ⟨c, hc⟩ :=
    (finrank_eq_one_iff_of_ne_zero' (E hk) (EisensteinSeries.E_ne_zero hk hk2)).mp hfin f
  have hlim_c : Tendsto (f : ℍ → ℂ) atImInfty (𝓝 (c * 1)) := by
    have hE := (EisensteinSeries.tendsto_E_atImInfty hk hk2).const_mul c
    refine hE.congr fun z ↦ ?_
    rw [← hc]
    rfl
  have hc1 : c = 1 := by
    simpa only [mul_one] using (tendsto_nhds_unique hf hlim_c).symm
  rw [← hc, hc1, one_smul]

private lemma eq_E_of_levelOne_dim_one {k : ℕ} (hk : 3 ≤ k) (hk2 : Even k)
    (hd : (if k ≡ 2 [MOD 12] then k / 12 else k / 12 + 1) = 1)
    (f : ModularForm 𝒮ℒ k) (hf : Tendsto (f : ℍ → ℂ) atImInfty (𝓝 1)) : f = E hk :=
  eq_E_of_rank_one hk hk2 (by rw [ModularForm.dimension_level_one k hk2, hd, Nat.cast_one]) f hf

private lemma coe_E₄_pow_two (z : ℍ) : (E₄.pow 2) z = E₄ z ^ 2 := by
  rw [congrFun (ModularForm.coe_pow E₄ 2) z, Pi.pow_apply]

/-- Bundled level-one weight-$8$ Eisenstein identity $E_8 = E_4^2$. -/
theorem E_eight_modularForm_eq :
    ModularForm.mcast (by decide : (4 : ℤ) + 4 = 8) (E₄.pow 2) = E (by norm_num : 3 ≤ 8) := by
  refine eq_E_of_levelOne_dim_one (by norm_num) (by decide) (by decide) _ ?_
  have hlim : Tendsto (fun z : ℍ ↦ E₄ z ^ 2) atImInfty (𝓝 1) := by
    simpa only [one_pow] using (EisensteinSeries.tendsto_E_atImInfty (k := 4)).pow 2
  exact hlim.congr fun z ↦ by rw [ModularForm.mcast_apply, coe_E₄_pow_two]

/-- Pointwise level-one weight-$8$ Eisenstein identity $E_8(\tau) = E_4(\tau)^2$. -/
theorem E_eight_eq_E₄_sq (z : ℍ) : E (by norm_num : 3 ≤ 8) z = E₄ z ^ 2 := by
  rw [← E_eight_modularForm_eq, ModularForm.mcast_apply, coe_E₄_pow_two]

/-- Bundled level-one weight-$10$ Eisenstein identity $E_{10} = E_4 E_6$. -/
theorem E_ten_modularForm_eq :
    ModularForm.mcast (by decide : (4 : ℤ) + 6 = 10) (E₄.mul E₆) =
      E (by norm_num : 3 ≤ 10) := by
  refine eq_E_of_levelOne_dim_one (by norm_num) (by decide) (by decide) _ ?_
  have hlim : Tendsto (fun z : ℍ ↦ E₄ z * E₆ z) atImInfty (𝓝 1) := by
    simpa only [mul_one] using (EisensteinSeries.tendsto_E_atImInfty (k := 4)).mul
      (EisensteinSeries.tendsto_E_atImInfty (k := 6))
  exact hlim.congr fun _ ↦ rfl

/-- Pointwise level-one weight-$10$ Eisenstein identity $E_{10}(\tau) = E_4(\tau) E_6(\tau)$. -/
theorem E_ten_eq_E₄_mul_E₆ (z : ℍ) : E (by norm_num : 3 ≤ 10) z = E₄ z * E₆ z := by
  rw [← E_ten_modularForm_eq, ModularForm.mcast_apply, ModularForm.coe_mul, Pi.mul_apply]

/-- Bundled level-one weight-$14$ Eisenstein identity $E_{14} = E_4^2 E_6$. -/
theorem E_fourteen_modularForm_eq :
    ModularForm.mcast (by decide : (2 : ℕ) * (4 : ℤ) + 6 = 14) ((E₄.pow 2).mul E₆) =
      E (by norm_num : 3 ≤ 14) := by
  refine eq_E_of_levelOne_dim_one (by norm_num) (by decide) (by decide) _ ?_
  have hlim : Tendsto (fun z : ℍ ↦ E₄ z ^ 2 * E₆ z) atImInfty (𝓝 1) := by
    simpa only [one_pow, mul_one] using ((EisensteinSeries.tendsto_E_atImInfty (k := 4)).pow 2).mul
      (EisensteinSeries.tendsto_E_atImInfty (k := 6))
  exact hlim.congr fun z ↦ by
    rw [ModularForm.mcast_apply, show ((E₄.pow 2).mul E₆) z = (E₄.pow 2) z * E₆ z from rfl,
      coe_E₄_pow_two]

/-- Pointwise level-one weight-$14$ Eisenstein identity $E_{14}(\tau) = E_4(\tau)^2 E_6(\tau)$. -/
theorem E_fourteen_eq_E₄_sq_mul_E₆ (z : ℍ) :
    E (by norm_num : 3 ≤ 14) z = E₄ z ^ 2 * E₆ z := by
  rw [← E_fourteen_modularForm_eq, ModularForm.mcast_apply,
    show ((E₄.pow 2).mul E₆) z = (E₄.pow 2) z * E₆ z from rfl, coe_E₄_pow_two]

end ModularForm

/-! ### 3. Jacobi Theta Representation of $E_4$ and Exact Value at $i$ -/

namespace Complex

/-- The classical Jacobi theta function
$\theta_2(\tau) = e^{\pi i \tau / 4}\,\theta(\tau/2, \tau)
= \sum_{n \in \mathbb{Z}} e^{\pi i (n + 1/2)^2 \tau}$. -/
def jacobiThetaTwo (τ : ℂ) : ℂ :=
  Complex.exp (Real.pi * Complex.I * τ / 4) * jacobiTheta₂ (τ / 2) τ

/-- Definitional unfolding of `Complex.jacobiThetaTwo`. -/
theorem jacobiThetaTwo_def (τ : ℂ) :
    jacobiThetaTwo τ =
      Complex.exp (Real.pi * Complex.I * τ / 4) * jacobiTheta₂ (τ / 2) τ := by
  rw [jacobiThetaTwo]

/-- The classical Jacobi theta function
$\theta_3(\tau) = \theta(\tau) = \sum_{n \in \mathbb{Z}} e^{\pi i n^2 \tau}$. -/
def jacobiThetaThree (τ : ℂ) : ℂ :=
  jacobiTheta τ

/-- Definitional unfolding of `Complex.jacobiThetaThree`. -/
theorem jacobiThetaThree_def (τ : ℂ) : jacobiThetaThree τ = jacobiTheta τ := by
  rw [jacobiThetaThree]

/-- Simp normalization identifying `Complex.jacobiThetaThree` with Mathlib's `jacobiTheta`. -/
@[simp]
theorem jacobiThetaThree_eq_jacobiTheta (τ : ℂ) : jacobiThetaThree τ = jacobiTheta τ := by
  rw [jacobiThetaThree]

/-- The classical Jacobi theta function
$\theta_4(\tau) = \theta(1/2, \tau) = \sum_{n \in \mathbb{Z}} (-1)^n e^{\pi i n^2 \tau}$. -/
def jacobiThetaFour (τ : ℂ) : ℂ :=
  jacobiTheta₂ (1 / 2) τ

/-- Definitional unfolding of `Complex.jacobiThetaFour`. -/
theorem jacobiThetaFour_def (τ : ℂ) : jacobiThetaFour τ = jacobiTheta₂ (1 / 2) τ := by
  rw [jacobiThetaFour]

private lemma cexp_pi_mul_I_mul_even {k : ℤ} (hk : Even k) :
    Complex.exp (Real.pi * Complex.I * (k : ℂ)) = 1 := by
  obtain ⟨m, hm⟩ := hk
  have hm' : (k : ℂ) = (m : ℂ) * 2 := by
    have h' : (k : ℂ) = (m : ℂ) + (m : ℂ) := by exact_mod_cast hm
    linear_combination h'
  rw [hm', show (Real.pi : ℂ) * Complex.I * ((m : ℂ) * 2) =
    (m : ℂ) * (2 * Real.pi * Complex.I) by ring, Complex.exp_int_mul_two_pi_mul_I]

/-- Under $\tau \mapsto \tau + 1$, $\theta_2(\tau + 1) = e^{\pi i / 4}\,\theta_2(\tau)$. -/
theorem jacobiThetaTwo_add_one (τ : ℂ) :
    jacobiThetaTwo (τ + 1) = Complex.exp (Real.pi * Complex.I / 4) * jacobiThetaTwo τ := by
  rw [jacobiThetaTwo_def, jacobiThetaTwo_def, jacobiTheta₂, jacobiTheta₂]
  have hsum :
      (∑' n : ℤ, jacobiTheta₂_term n ((τ + 1) / 2) (τ + 1)) =
        ∑' n : ℤ, jacobiTheta₂_term n (τ / 2) τ := by
    refine tsum_congr fun n ↦ ?_
    simp only [jacobiTheta₂_term]
    have hexp :
        2 * Real.pi * Complex.I * n * ((τ + 1) / 2) + Real.pi * Complex.I * n ^ 2 * (τ + 1) =
          Real.pi * Complex.I * ((n * (n + 1) : ℤ) : ℂ) +
            (2 * Real.pi * Complex.I * n * (τ / 2) + Real.pi * Complex.I * n ^ 2 * τ) := by
      push_cast
      ring
    rw [hexp, Complex.exp_add, cexp_pi_mul_I_mul_even (Int.even_mul_succ_self n), one_mul]
  rw [hsum, show Real.pi * Complex.I * (τ + 1) / 4 =
    Real.pi * Complex.I / 4 + Real.pi * Complex.I * τ / 4 by ring, Complex.exp_add]
  ring

/-- Under $\tau \mapsto \tau + 1$, $\theta_3(\tau + 1) = \theta_4(\tau)$. -/
theorem jacobiThetaThree_add_one (τ : ℂ) : jacobiThetaThree (τ + 1) = jacobiThetaFour τ := by
  rw [jacobiThetaThree_def, jacobiThetaFour_def, jacobiTheta, jacobiTheta₂]
  refine tsum_congr fun n ↦ ?_
  simp only [jacobiTheta₂_term]
  have hexp :
      Real.pi * Complex.I * n ^ 2 * (τ + 1) =
        Real.pi * Complex.I * ((n * (n - 1) : ℤ) : ℂ) +
          (2 * Real.pi * Complex.I * n * (1 / 2) + Real.pi * Complex.I * n ^ 2 * τ) := by
    push_cast
    ring
  rw [hexp, Complex.exp_add, cexp_pi_mul_I_mul_even (Int.even_mul_pred_self n), one_mul]

/-- Under $\tau \mapsto \tau + 1$, $\theta_4(\tau + 1) = \theta_3(\tau)$. -/
theorem jacobiThetaFour_add_one (τ : ℂ) : jacobiThetaFour (τ + 1) = jacobiThetaThree τ := by
  rw [jacobiThetaFour_def, jacobiThetaThree_def, jacobiTheta₂, jacobiTheta]
  refine tsum_congr fun n ↦ ?_
  simp only [jacobiTheta₂_term]
  have hexp :
      2 * Real.pi * Complex.I * n * (1 / 2) + Real.pi * Complex.I * n ^ 2 * (τ + 1) =
        Real.pi * Complex.I * ((n * (n + 1) : ℤ) : ℂ) + Real.pi * Complex.I * n ^ 2 * τ := by
    push_cast
    ring
  rw [hexp, Complex.exp_add, cexp_pi_mul_I_mul_even (Int.even_mul_succ_self n), one_mul]

private lemma neg_I_mul_cpow_half_ne_zero (z : ℍ) :
    (-Complex.I * (z : ℂ)) ^ (1 / 2 : ℂ) ≠ 0 := by
  rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]
  exact Or.inl (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) z.ne_zero)

private lemma neg_I_mul_cpow_half_pow_eight (z : ℍ) :
    ((-Complex.I * (z : ℂ)) ^ (1 / 2 : ℂ)) ^ 8 = (z : ℂ) ^ 4 := by
  have hz : -Complex.I * (z : ℂ) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) z.ne_zero
  have hsq : ((-Complex.I * (z : ℂ)) ^ (1 / 2 : ℂ)) ^ 2 = -Complex.I * (z : ℂ) := by
    rw [Complex.cpow_def_of_ne_zero hz, ← exp_natCast_mul]
    have h2 : (2 : ℕ) * (Complex.log (-Complex.I * (z : ℂ)) * (1 / 2 : ℂ)) =
        Complex.log (-Complex.I * (z : ℂ)) := by
      push_cast
      ring
    rw [h2, Complex.exp_log hz]
  calc
    ((-Complex.I * (z : ℂ)) ^ (1 / 2 : ℂ)) ^ 8
      = (((-Complex.I * (z : ℂ)) ^ (1 / 2 : ℂ)) ^ 2) ^ 4 := by ring
    _ = (-Complex.I * (z : ℂ)) ^ 4 := by rw [hsq]
    _ = (z : ℂ) ^ 4 := by
        rw [mul_pow, neg_pow, Even.neg_one_pow (by decide), one_mul]
        have hI4 : Complex.I ^ 4 = 1 := by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Complex.I_sq]
          norm_num
        rw [hI4, one_mul]

private lemma coe_modular_S_smul (z : ℍ) :
    ((ModularGroup.S • z : ℍ) : ℂ) = -1 / (z : ℂ) := by
  rw [UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_mk, neg_div, one_div, inv_neg]

/-- $S$-transformation of $\theta_3$:
$\theta_3(-1 / z) = (-i z)^{1/2}\,\theta_3(z)$ for $z \in \mathbb{H}$. -/
theorem jacobiThetaThree_S_smul (z : ℍ) :
    jacobiThetaThree ((ModularGroup.S • z : ℍ) : ℂ) =
      (-Complex.I * (z : ℂ)) ^ (1 / 2 : ℂ) * jacobiThetaThree z := by
  simpa only [jacobiThetaThree_eq_jacobiTheta] using jacobiTheta_S_smul z

/-- $S$-transformation of $\theta_4$:
$\theta_4(-1 / z) = (-i z)^{1/2}\,\theta_2(z)$ for $z \in \mathbb{H}$. -/
theorem jacobiThetaFour_S_smul (z : ℍ) :
    jacobiThetaFour ((ModularGroup.S • z : ℍ) : ℂ) =
      (-Complex.I * (z : ℂ)) ^ (1 / 2 : ℂ) * jacobiThetaTwo z := by
  have hfe := jacobiTheta₂_functional_equation ((z : ℂ) / 2) z
  have hA := neg_I_mul_cpow_half_ne_zero z
  have hdiv : ((z : ℂ) / 2) / (z : ℂ) = 1 / 2 := by
    field_simp [z.ne_zero]
  have hexp : -Real.pi * Complex.I * ((z : ℂ) / 2) ^ 2 / (z : ℂ) =
      -(Real.pi * Complex.I * (z : ℂ) / 4) := by
    field_simp [z.ne_zero]
    ring
  rw [hdiv, hexp, Complex.exp_neg] at hfe
  rw [jacobiThetaFour_def, jacobiThetaTwo_def, coe_modular_S_smul]
  have hmul := congrArg ((-Complex.I * (z : ℂ)) ^ (1 / 2 : ℂ) *
    Complex.exp (Real.pi * Complex.I * (z : ℂ) / 4) * ·) hfe
  have hlhs :
      (-Complex.I * (z : ℂ)) ^ (1 / 2 : ℂ) * Complex.exp (Real.pi * Complex.I * (z : ℂ) / 4) *
        (1 / (-Complex.I * (z : ℂ)) ^ (1 / 2 : ℂ) *
          (Complex.exp (Real.pi * Complex.I * (z : ℂ) / 4))⁻¹ *
          jacobiTheta₂ (1 / 2) (-1 / (z : ℂ))) = jacobiTheta₂ (1 / 2) (-1 / (z : ℂ)) := by
    have hexp0 := Complex.exp_ne_zero (Real.pi * Complex.I * (z : ℂ) / 4)
    have hA' : (-(Complex.I * (z : ℂ))) ^ (1 / 2 : ℂ) ≠ 0 := by
      simpa only [neg_mul] using hA
    field_simp [hA, hA', hexp0]
  rw [hlhs] at hmul
  rw [← hmul]
  ring

/-- $S$-transformation of $\theta_2$:
$\theta_2(-1 / z) = (-i z)^{1/2}\,\theta_4(z)$ for $z \in \mathbb{H}$. -/
theorem jacobiThetaTwo_S_smul (z : ℍ) :
    jacobiThetaTwo ((ModularGroup.S • z : ℍ) : ℂ) =
      (-Complex.I * (z : ℂ)) ^ (1 / 2 : ℂ) * jacobiThetaFour z := by
  have hfe := jacobiTheta₂_functional_equation (1 / 2 : ℂ) z
  have hA := neg_I_mul_cpow_half_ne_zero z
  have harg : (1 / 2 : ℂ) / (z : ℂ) = -((-1 / (z : ℂ)) / 2) := by
    field_simp [z.ne_zero]
  have hexp : -Real.pi * Complex.I * (1 / 2 : ℂ) ^ 2 / (z : ℂ) =
      Real.pi * Complex.I * (-1 / (z : ℂ)) / 4 := by
    field_simp [z.ne_zero]
    ring
  rw [harg, jacobiTheta₂_neg_left, hexp] at hfe
  rw [jacobiThetaTwo_def, jacobiThetaFour_def, coe_modular_S_smul]
  have hmul := congrArg ((-Complex.I * (z : ℂ)) ^ (1 / 2 : ℂ) * ·) hfe
  have hrhs :
      (-Complex.I * (z : ℂ)) ^ (1 / 2 : ℂ) * (1 / (-Complex.I * (z : ℂ)) ^ (1 / 2 : ℂ) *
        Complex.exp (Real.pi * Complex.I * (-1 / (z : ℂ)) / 4) *
        jacobiTheta₂ (-1 / (z : ℂ) / 2) (-1 / (z : ℂ))) =
        Complex.exp (Real.pi * Complex.I * (-1 / (z : ℂ)) / 4) *
          jacobiTheta₂ (-1 / (z : ℂ) / 2) (-1 / (z : ℂ)) := by
    have hA' : (-(Complex.I * (z : ℂ))) ^ (1 / 2 : ℂ) ≠ 0 := by
      simpa only [neg_mul] using hA
    field_simp [hA, hA']
  rw [hrhs] at hmul
  exact hmul.symm

end Complex

namespace ModularForm

private lemma mdifferentiable_thetaFourSum :
    MDiff (fun z : ℍ ↦
      ((jacobiThetaTwo (z : ℂ) ^ 8 + jacobiThetaThree (z : ℂ) ^ 8 +
        jacobiThetaFour (z : ℂ) ^ 8) / 2 : ℂ)) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have h2 : DifferentiableOn ℂ jacobiThetaTwo {z : ℂ | 0 < z.im} := by
    intro w hw
    have hcomp : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ jacobiTheta₂ p.1 p.2) (w / 2, w) :=
      (hasFDerivAt_jacobiTheta₂ (w / 2) hw).differentiableAt
    have hpair : DifferentiableAt ℂ (fun z : ℂ ↦ (z / 2, z)) w :=
      (differentiableAt_id.div_const 2).prodMk differentiableAt_id
    have hj : DifferentiableAt ℂ (fun z : ℂ ↦ jacobiTheta₂ (z / 2) z) w :=
      DifferentiableAt.comp (f := fun z : ℂ ↦ (z / 2, z)) w hcomp hpair
    have hexp : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.exp (Real.pi * Complex.I * z / 4)) w :=
      ((differentiableAt_id.const_mul _).div_const 4).cexp
    have heq : jacobiThetaTwo =
        fun z : ℂ ↦ Complex.exp (Real.pi * Complex.I * z / 4) * jacobiTheta₂ (z / 2) z := by
      ext z
      rw [jacobiThetaTwo_def]
    rw [heq]
    exact (hexp.mul hj).differentiableWithinAt
  have h3 : DifferentiableOn ℂ jacobiThetaThree {z : ℂ | 0 < z.im} := by
    have heq : jacobiThetaThree = jacobiTheta := by
      ext z
      rw [jacobiThetaThree_def]
    rw [heq]
    exact fun w hw ↦ (differentiableAt_jacobiTheta hw).differentiableWithinAt
  have h4 : DifferentiableOn ℂ jacobiThetaFour {z : ℂ | 0 < z.im} := by
    have heq : jacobiThetaFour = fun z : ℂ ↦ jacobiTheta₂ (1 / 2) z := by
      ext z
      rw [jacobiThetaFour_def]
    rw [heq]
    exact fun w hw ↦ (differentiableAt_jacobiTheta₂_snd (1 / 2) hw).differentiableWithinAt
  have hsum : DifferentiableOn ℂ (fun z : ℂ ↦
      (jacobiThetaTwo z ^ 8 + jacobiThetaThree z ^ 8 + jacobiThetaFour z ^ 8) / 2)
      {z : ℂ | 0 < z.im} :=
    (((h2.pow 8).add (h3.pow 8)).add (h4.pow 8)).div_const 2
  refine hsum.congr fun w hw ↦ ?_
  lift w to ℍ using hw
  simp [UpperHalfPlane.ofComplex_apply]

private lemma norm_jacobiTheta₂_half_le_of_one_le_im {z : ℍ} (hz : 1 ≤ z.im) :
    ‖jacobiTheta₂ ((z : ℂ) / 2) z‖ ≤
      ∑' n : ℤ, Real.exp (-Real.pi * ((n : ℝ) ^ 2 + n)) := by
  have hsumm_term : Summable fun n : ℤ ↦ jacobiTheta₂_term n (Complex.I / 2) Complex.I :=
    (summable_jacobiTheta₂_term_iff (Complex.I / 2) Complex.I).mpr (by simp)
  have hterm_I (n : ℤ) :
      ‖jacobiTheta₂_term n (Complex.I / 2) Complex.I‖ =
        Real.exp (-Real.pi * ((n : ℝ) ^ 2 + n)) := by
    rw [norm_jacobiTheta₂_term]
    simp only [Complex.I_im, mul_one, Complex.div_ofNat_im]
    congr 1
    ring
  have hsumm : Summable fun n : ℤ ↦ Real.exp (-Real.pi * ((n : ℝ) ^ 2 + n)) := by
    simpa only [hterm_I] using hsumm_term.norm
  have hterm_z (n : ℤ) :
      ‖jacobiTheta₂_term n ((z : ℂ) / 2) z‖ ≤ Real.exp (-Real.pi * ((n : ℝ) ^ 2 + n)) := by
    rw [norm_jacobiTheta₂_term, Complex.div_ofNat_im, UpperHalfPlane.coe_im, Real.exp_le_exp]
    have hsq : 0 ≤ (n : ℝ) ^ 2 + n := by
      have hi : 0 ≤ n * (n + 1) := by
        rcases le_or_gt 0 n with hn | hn
        · exact mul_nonneg hn (by omega)
        · exact mul_nonneg_of_nonpos_of_nonpos hn.le (by omega)
      have hr : (0 : ℝ) ≤ ((n * (n + 1) : ℤ) : ℝ) := by exact_mod_cast hi
      push_cast at hr
      linarith
    have hcoeff : 0 ≤ Real.pi * ((n : ℝ) ^ 2 + n) := mul_nonneg Real.pi_pos.le hsq
    have hmul : Real.pi * ((n : ℝ) ^ 2 + n) * 1 ≤ Real.pi * ((n : ℝ) ^ 2 + n) * z.im :=
      mul_le_mul_of_nonneg_left hz hcoeff
    linarith
  have hsumm_z : Summable fun n : ℤ ↦ ‖jacobiTheta₂_term n ((z : ℂ) / 2) z‖ :=
    hsumm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_z
  exact (norm_tsum_le_tsum_norm hsumm_z).trans (hsumm_z.tsum_mono hsumm hterm_z)

private lemma tendsto_jacobiThetaTwo_atImInfty :
    Tendsto (fun z : ℍ ↦ jacobiThetaTwo z) atImInfty (𝓝 0) := by
  let C : ℝ := ∑' n : ℤ, Real.exp (-Real.pi * ((n : ℝ) ^ 2 + n))
  have hbound : ∀ᶠ z : ℍ in atImInfty,
      ‖jacobiThetaTwo (z : ℂ)‖ ≤ C * Real.exp (-Real.pi * z.im / 4) := by
    rw [UpperHalfPlane.atImInfty, Filter.eventually_comap]
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with y hy z hz
    have hz1 : 1 ≤ z.im := hz.symm ▸ hy
    rw [jacobiThetaTwo_def, norm_mul, Complex.norm_exp]
    have hre : (Real.pi * Complex.I * (z : ℂ) / 4).re = -Real.pi * z.im / 4 := by
      rw [show (Real.pi : ℂ) * Complex.I * (z : ℂ) / 4 =
        ((Real.pi / 4 : ℝ) : ℂ) * ((z : ℂ) * Complex.I) by push_cast; ring,
        Complex.re_ofReal_mul, Complex.mul_I_re, UpperHalfPlane.coe_im]
      ring
    rw [hre, mul_comm C]
    exact mul_le_mul_of_nonneg_left (norm_jacobiTheta₂_half_le_of_one_le_im hz1)
      (Real.exp_pos _).le
  have hlim : Tendsto (fun z : ℍ ↦ C * Real.exp (-Real.pi * z.im / 4)) atImInfty (𝓝 0) := by
    have harg : Tendsto (fun z : ℍ ↦ -Real.pi * z.im / 4) atImInfty atBot := by
      have h1 : Tendsto (fun z : ℍ ↦ z.im) atImInfty atTop := Filter.tendsto_comap
      have h2 := h1.const_mul_atTop_of_neg (show -Real.pi / 4 < 0 by linarith [Real.pi_pos])
      exact h2.congr fun z ↦ by ring
    simpa only [Function.comp_apply, mul_zero] using
      (Real.tendsto_exp_atBot.comp harg).const_mul C
  exact squeeze_zero_norm' hbound hlim

private lemma tendsto_jacobiThetaFour_atImInfty :
    Tendsto (fun z : ℍ ↦ jacobiThetaFour z) atImInfty (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hle : ∀ z : ℍ, ‖jacobiThetaFour z - 1‖ ≤ ‖jacobiTheta (Complex.I * z.im) - 1‖ := fun z ↦ by
    rw [jacobiThetaFour_def]
    exact TauCeti.norm_jacobiTheta₂_sub_one_le (by simp)
  have hlim_I : Tendsto (fun z : ℍ ↦ jacobiTheta (Complex.I * z.im)) atImInfty (𝓝 1) := by
    refine TauCeti.tendsto_jacobiTheta_comap_im_atTop.comp ?_
    rw [Filter.tendsto_comap_iff]
    exact Filter.tendsto_comap.congr fun _ ↦ by simp [Function.comp_apply]
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hle
    (tendsto_iff_norm_sub_tendsto_zero.mp hlim_I)

private lemma tendsto_thetaFourSum_atImInfty :
    Tendsto (fun z : ℍ ↦
      (jacobiThetaTwo z ^ 8 + jacobiThetaThree z ^ 8 + jacobiThetaFour z ^ 8) / 2)
      atImInfty (𝓝 1) := by
  have h3 : Tendsto (fun z : ℍ ↦ jacobiThetaThree z) atImInfty (𝓝 1) := by
    have h := TauCeti.tendsto_jacobiTheta_comap_im_atTop.comp tendsto_coe_atImInfty
    exact h.congr fun z ↦ (jacobiThetaThree_def z).symm
  have hcomb := (((tendsto_jacobiThetaTwo_atImInfty.pow 8).add (h3.pow 8)).add
    (tendsto_jacobiThetaFour_atImInfty.pow 8)).div_const 2
  have hval : ((0 : ℂ) ^ 8 + (1 : ℂ) ^ 8 + (1 : ℂ) ^ 8) / 2 = 1 := by norm_num
  rwa [hval] at hcomb

private noncomputable def thetaFourModularForm : ModularForm 𝒮ℒ 4 :=
  let f : ℍ → ℂ := fun z ↦
    (jacobiThetaTwo z ^ 8 + jacobiThetaThree z ^ 8 + jacobiThetaFour z ^ 8) / 2
  -- Step 1: weight-4 slash-invariance under translation `T`.
  have hT : f ∣[(4 : ℤ)] ModularGroup.T = f := by
    ext z
    rw [slash_action_eq'_iff]
    have hT10 : (ModularGroup.T 1 0 : ℂ) = 0 := by simp [ModularGroup.T]
    have hT11 : (ModularGroup.T 1 1 : ℂ) = 1 := by simp [ModularGroup.T]
    rw [hT10, hT11, zero_mul, zero_add, one_zpow, one_mul]
    dsimp only [f]
    rw [modular_T_smul, coe_vadd, Complex.ofReal_one, add_comm (1 : ℂ) z, jacobiThetaTwo_add_one,
      jacobiThetaThree_add_one, jacobiThetaFour_add_one, mul_pow,
      show (Complex.exp (Real.pi * Complex.I / 4)) ^ 8 = 1 by
        rw [← exp_natCast_mul, show (8 : ℕ) * (Real.pi * Complex.I / 4) =
          2 * Real.pi * Complex.I by push_cast; ring, Complex.exp_two_pi_mul_I], one_mul]
    ring
  -- Step 2: weight-4 slash-invariance under inversion `S`.
  have hS : f ∣[(4 : ℤ)] ModularGroup.S = f := by
    ext z
    rw [slash_action_eq'_iff]
    have hS10 : (ModularGroup.S 1 0 : ℂ) = 1 := by simp [ModularGroup.S]
    have hS11 : (ModularGroup.S 1 1 : ℂ) = 0 := by simp [ModularGroup.S]
    rw [hS10, hS11, one_mul, add_zero, show (4 : ℤ) = ((4 : ℕ) : ℤ) by rfl, zpow_natCast]
    dsimp only [f]
    rw [jacobiThetaTwo_S_smul, jacobiThetaThree_S_smul, jacobiThetaFour_S_smul,
      mul_pow, mul_pow, mul_pow, neg_I_mul_cpow_half_pow_eight]
    ring
  -- Step 3: combine `S` and `T` invariance into `SL(2, ℤ)`-modularity and cusp boundedness.
  have hslash := SlashInvariantForm.slash_action_generators_SL2Z hS hT
  have hslash' : ∀ γ : SL(2, ℤ), f ∣[(4 : ℤ)] Matrix.SpecialLinearGroup.mapGL ℝ γ = f := by
    intro γ
    change f ∣[(4 : ℤ)] γ = f
    exact hslash γ
  { toFun := f
    slash_action_eq' := fun A ⟨γ, hγ⟩ ↦ hγ ▸ hslash' γ
    holo' := mdifferentiable_thetaFourSum
    bdd_at_cusps' := fun {c} hc ↦ by
      rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
      rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
      intro γ _
      rw [hslash γ]
      exact tendsto_thetaFourSum_atImInfty.isBigO_one ℝ }

/-- **Jacobi theta representation of $E_4$**:
$E_4(\tau) = \frac{1}{2}\bigl(\theta_2(\tau)^8 + \theta_3(\tau)^8 + \theta_4(\tau)^8\bigr)$
for every $\tau \in \mathbb{H}$. -/
theorem E₄_eq_jacobiTheta_pow_eight (z : ℍ) :
    E₄ z = (jacobiThetaTwo z ^ 8 + jacobiThetaThree z ^ 8 + jacobiThetaFour z ^ 8) / 2 := by
  have heq : thetaFourModularForm = E₄ :=
    eq_E_of_rank_one (by norm_num) (by decide) levelOne_weight_four_rank_one thetaFourModularForm
      tendsto_thetaFourSum_atImInfty
  rw [← heq]
  rfl

private lemma jacobiThetaThree_I :
    jacobiThetaThree (UpperHalfPlane.I : ℍ) = (Real.jacobiTheta₃ 1 : ℂ) := by
  rw [jacobiThetaThree_eq_jacobiTheta, UpperHalfPlane.coe_I, Real.ofReal_jacobiTheta₃ zero_lt_one,
    Complex.ofReal_one, mul_one]

private lemma jacobiThetaFour_I :
    jacobiThetaFour (UpperHalfPlane.I : ℍ) = (Real.jacobiTheta₄ 1 : ℂ) := by
  rw [jacobiThetaFour_def, UpperHalfPlane.coe_I, jacobiTheta₂, Real.jacobiTheta₄_def,
    Complex.ofReal_tsum]
  refine tsum_congr fun n ↦ ?_
  rw [jacobiTheta₂_term, show 2 * Real.pi * Complex.I * (n : ℂ) * (1 / 2 : ℂ) +
      Real.pi * Complex.I * (n : ℂ) ^ 2 * Complex.I =
      (n : ℂ) * (Real.pi * Complex.I) + ((-Real.pi * (n : ℝ) ^ 2 * 1 : ℝ) : ℂ) by
    push_cast
    linear_combination Real.pi * (n : ℂ) ^ 2 * Complex.I_sq]
  rw [Complex.exp_add, exp_intCast_mul, Complex.exp_pi_mul_I, ← Complex.ofReal_exp]
  push_cast
  ring

private lemma jacobiThetaTwo_I :
    jacobiThetaTwo (UpperHalfPlane.I : ℍ) = (Real.jacobiTheta₄ 1 : ℂ) := by
  have hSI : ModularGroup.S • (UpperHalfPlane.I : ℍ) = UpperHalfPlane.I :=
    ModularGroup.stabilizer_I.mpr (by simp)
  have hS := jacobiThetaTwo_S_smul UpperHalfPlane.I
  rw [hSI, UpperHalfPlane.coe_I, show -Complex.I * Complex.I = (1 : ℂ) by
    rw [neg_mul, Complex.I_mul_I, neg_neg], Complex.one_cpow, one_mul, ← UpperHalfPlane.coe_I,
    jacobiThetaFour_I] at hS
  exact hS

/-- **Exact evaluation of $E_4(i)$**:
$E_4(i) = 3\,\Gamma(1/4)^8 / (2\pi)^6$. -/
theorem E₄_I_eq_Gamma_one_fourth :
    E₄ UpperHalfPlane.I =
      ((3 * Real.Gamma (1 / 4) ^ 8 / (2 * Real.pi) ^ 6 : ℝ) : ℂ) := by
  rw [E₄_eq_jacobiTheta_pow_eight, jacobiThetaTwo_I, jacobiThetaThree_I, jacobiThetaFour_I]
  norm_cast
  have hratio : Real.jacobiTheta₃ 1 ^ 2 = Real.sqrt 2 * Real.jacobiTheta₄ 1 ^ 2 :=
    Real.jacobiTheta₃_one_sq_eq_sqrt_two_mul_jacobiTheta₄_one_sq
  have hpow4 : Real.jacobiTheta₃ 1 ^ 8 = 4 * Real.jacobiTheta₄ 1 ^ 8 := by
    calc
      Real.jacobiTheta₃ 1 ^ 8 = (Real.jacobiTheta₃ 1 ^ 2) ^ 4 := by ring
      _ = (Real.sqrt 2 * Real.jacobiTheta₄ 1 ^ 2) ^ 4 := by rw [hratio]
      _ = ((Real.sqrt 2 ^ 2) ^ 2) * Real.jacobiTheta₄ 1 ^ 8 := by ring
      _ = 4 * Real.jacobiTheta₄ 1 ^ 8 := by rw [Real.sq_sqrt zero_le_two]; norm_num
  have hsum :
      (Real.jacobiTheta₄ 1 ^ 8 + Real.jacobiTheta₃ 1 ^ 8 + Real.jacobiTheta₄ 1 ^ 8) / 2 =
        (3 / 4 : ℝ) * Real.jacobiTheta₃ 1 ^ 8 := by
    linarith
  rw [hsum, Real.jacobiTheta₃_one_eq_Gamma_one_fourth, div_pow, mul_pow]
  have hsqrt8 : Real.sqrt 2 ^ 8 = 16 := by
    calc
      Real.sqrt 2 ^ 8 = (Real.sqrt 2 ^ 2) ^ 4 := by ring
      _ = 2 ^ 4 := by rw [Real.sq_sqrt zero_le_two]
      _ = 16 := by norm_num
  have hpi6 : (Real.pi ^ ((3 : ℝ) / 4)) ^ 8 = Real.pi ^ 6 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
    norm_num
  rw [hsqrt8, hpi6]
  ring

/-- The real part of $E_4(i)$ is strictly positive. -/
theorem E₄_I_re_pos : 0 < (E₄ UpperHalfPlane.I).re := by
  rw [E₄_I_eq_Gamma_one_fourth, Complex.ofReal_re]
  have hΓ : 0 < Real.Gamma (1 / 4) := Real.Gamma_pos_of_pos (by norm_num)
  exact div_pos (mul_pos (by norm_num) (pow_pos hΓ 8))
    (pow_pos (mul_pos two_pos Real.pi_pos) 6)

/-- $E_4(i) \neq 0$ (corollary of $E_4(i) = 3\Gamma(1/4)^8 / (2\pi)^6 > 0$). -/
theorem E₄_I_ne_zero : E₄ UpperHalfPlane.I ≠ 0 := by
  intro h
  have hre : (E₄ UpperHalfPlane.I).re = 0 := by rw [h, Complex.zero_re]
  linarith [E₄_I_re_pos]

end ModularForm

end
