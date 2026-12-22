module

public import PaperLib.NumberTheory.ModularForms.JacobiTheta.SimpleZero

import Mathlib.Analysis.Complex.UpperHalfPlane.Exp
import Mathlib.Combinatorics.Enumerative.Pentagonal.EulerFunction
import TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Pair
import TauCeti.Analysis.SpecialFunctions.JacobiTripleProduct
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# Jacobi Triple Product Extensions and Gauss's Triangular Series

This module derives product expansions and derivative formulas for Mathlib's two-variable Jacobi
theta function $\theta(z, \tau)$ (`jacobiTheta₂`), quarter-period duplication identities,
triangular-number and square-exponent unit-disk specializations of Jacobi's triple product
(building on `TauCeti.hasSum_qTheta_mul_tprod_one_sub_pow` and Mathlib's `eulerFunction`), Gauss's
triangular series identity, and concrete nonvanishing and boundary-divergence witnesses.

## Main declarations

- `JacobiTheta.qTheta_sq_neg_mul`, `JacobiTheta.tprod_one_sub_pow_mul_tprod_one_add_pow_odd`,
  `JacobiTheta.tprod_one_sub_pow_mul_one_add_pow_odd`: symmetric odd-exponent factorization of
  $\theta_{s^2}(-s u)$ and quartic $q$-product duplication over complete normed fields.
- `JacobiTheta.jacobiTheta₂_one_fourth_eq`,
  `JacobiTheta.jacobiTheta₂_one_half_four_mul_ne_zero`: quarter-period series duplication
  $\theta(1/4, \tau) = \theta(1/2, 4\tau)$ and nonvanishing at $(1/2, 4\tau)$.
- `JacobiTheta.jacobiTheta₂_sub_one_add_div_two_eq_mul_qTheta`,
  `JacobiTheta.jacobiTheta₂_eq_tprod`,
  `JacobiTheta.jacobiTheta₂'_neg_one_add_div_two_eq`: shifted `TauCeti.qTheta` representation and
  infinite-product expansion of `jacobiTheta₂`, and Jacobi's triple-cube derivative formula for
  `jacobiTheta₂'` at $-(1 + \tau)/2$.
- `Int.mul_sub_one_nonneg_and_dvd`, `Int.mul_add_one_nonneg_and_dvd`,
  `Int.pentagonal_add_nonneg_and_dvd`, `Int.pentagonal_sub_nonneg_and_dvd`: nonnegativity and
  evenness of $n(n \mp 1)$ and $n(3n \pm 1)$ on $\mathbb{Z}$.
- `Complex.hasSum_triangular_jacobi_triple_product`,
  `Complex.tprod_triangular_jacobi_triple_product`,
  `Complex.hasSum_sq_jacobi_triple_product`, `Complex.tprod_sq_jacobi_triple_product`: unit-disk
  Jacobi triple product specializations in symmetric triangular-number and square-exponent forms.
- `Complex.hasSum_gauss_triangular`, `Complex.tprod_gauss_triangular`: Gauss's triangular series
  identity for $\lVert q \rVert < 1$.
- `JacobiTheta.jacobiTheta₂'_neg_one_add_I_div_two_eq`,
  `Complex.tsum_pentagonal_add_one_half_ne_zero`,
  `Complex.tsum_sq_jacobi_triple_product_one_half_one_third_ne_zero`,
  `Complex.not_summable_pentagonal_add_one`, `Complex.not_summable_gauss_triangular_one`: special
  evaluations, nonvanishing examples, and divergence at $q = 1$.

## References

* Tewodros Amdeberhan, George E. Andrews, Roberto Tauraso, *Further study on MacMahon-type sums
  of divisors*, arXiv:2409.20400 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter Topology
open scoped Real

/-! ### Symmetric `qTheta` Product and Quartic Duplication -/

namespace JacobiTheta

section NormedField

open TauCeti

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

private lemma multipliable_one_add_pow_odd_mul {s : 𝕜} (hs : ‖s‖ < 1) (u : 𝕜) :
    Multipliable fun n : ℕ ↦ 1 + s ^ (2 * n + 1) * u := by
  rcases eq_or_ne s 0 with rfl | hs0
  · simp [multipliable_one]
  · have hs2 : ‖s ^ 2‖ < 1 := norm_pow_lt_one hs two_ne_zero
    refine (multipliable_one_sub_pow_mul hs2 (-s⁻¹ * u)).congr fun n ↦ ?_
    rw [← pow_mul, show 2 * (n + 1) = 2 * n + 1 + 1 by ring, pow_succ]
    field_simp
    ring

/-- Symmetric odd-exponent product expansion of the theta product at nome $s^2$ and argument
$-s u$: for $\lVert s \rVert < 1$ and $u$ in a complete normed field (with $0^{-1} = 0$),
$\theta_{s^2}(-s u) = \prod_{n = 0}^\infty (1 + s^{2n + 1} u)(1 + s^{2n + 1} u^{-1})$. -/
theorem qTheta_sq_neg_mul {s : 𝕜} (hs : ‖s‖ < 1) (u : 𝕜) :
    qTheta (s ^ 2) (-s * u) =
      ∏' n : ℕ, (1 + s ^ (2 * n + 1) * u) * (1 + s ^ (2 * n + 1) * u⁻¹) := by
  rcases eq_or_ne s 0 with rfl | hs0
  · simp [qTheta_def]
  have hs2 : ‖s ^ 2‖ < 1 := norm_pow_lt_one hs two_ne_zero
  rw [qTheta_eq_mul_tprod_mul_tprod hs2 (-s * u), ← mul_assoc]
  have hf : Multipliable fun n : ℕ ↦ 1 + s ^ (2 * (n + 1) + 1) * u :=
    (multipliable_one_sub_pow_mul hs2 (-s * u)).congr fun n ↦ by ring
  have h1 : (1 - (-s * u)) * (∏' n : ℕ, (1 - (s ^ 2) ^ (n + 1) * (-s * u))) =
      ∏' n : ℕ, (1 + s ^ (2 * n + 1) * u) := by
    rw [tprod_eq_zero_mul' (f := fun n : ℕ ↦ 1 + s ^ (2 * n + 1) * u) hf]
    refine congrArg₂ (· * ·) (by ring) (tprod_congr fun n ↦ by ring)
  have h2 : (∏' n : ℕ, (1 - (s ^ 2) ^ (n + 1) * (-s * u)⁻¹)) =
      ∏' n : ℕ, (1 + s ^ (2 * n + 1) * u⁻¹) := by
    refine tprod_congr fun n ↦ ?_
    have hinv : (-s * u)⁻¹ = -(s⁻¹ * u⁻¹) := by
      rw [neg_mul, inv_neg, mul_inv]
    rw [hinv, ← pow_mul, show 2 * (n + 1) = 2 * n + 1 + 1 by ring, pow_succ]
    calc 1 - s ^ (2 * n + 1) * s * -(s⁻¹ * u⁻¹)
        = 1 + s ^ (2 * n + 1) * (s * s⁻¹) * u⁻¹ := by ring
      _ = 1 + s ^ (2 * n + 1) * u⁻¹ := by rw [mul_inv_cancel₀ hs0, mul_one]
  rw [h1, h2, ← (multipliable_one_add_pow_odd_mul hs u).tprod_mul
    (multipliable_one_add_pow_odd_mul hs u⁻¹)]

/-- Quartic $q$-Pochhammer product identity in separated form: for $\lVert q \rVert < 1$ in a
complete normed field,
$\bigl(\prod_{n = 0}^\infty (1 - q^{n + 1})\bigr)\bigl(\prod_{n = 0}^\infty (1 + q^{2n + 1})\bigr)
= \bigl(\prod_{n = 0}^\infty (1 - q^{4(n + 1)})\bigr)
\bigl(\prod_{n = 0}^\infty (1 - q^{4n + 2})\bigr)^2$. -/
theorem tprod_one_sub_pow_mul_tprod_one_add_pow_odd {q : 𝕜} (hq : ‖q‖ < 1) :
    (∏' n : ℕ, (1 - q ^ (n + 1))) * (∏' n : ℕ, (1 + q ^ (2 * n + 1))) =
      (∏' n : ℕ, (1 - q ^ (4 * (n + 1)))) * (∏' n : ℕ, (1 - q ^ (4 * n + 2))) ^ 2 := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one hq two_ne_zero
  rw [tprod_one_sub_pow_eq_tprod_one_sub_pow_odd_mul hq,
    tprod_one_sub_pow_eq_tprod_one_sub_pow_odd_mul hq2]
  have hpair := tprod_one_sub_pow_odd_mul_tprod_one_add_pow_odd hq
  have h4 : (∏' n : ℕ, (1 - ((q ^ 2) ^ 2) ^ (n + 1))) =
      ∏' n : ℕ, (1 - q ^ (4 * (n + 1))) :=
    tprod_congr fun n ↦ by ring
  have h2 : (∏' n : ℕ, (1 - (q ^ 2) ^ (2 * n + 1))) =
      ∏' n : ℕ, (1 - q ^ (4 * n + 2)) :=
    tprod_congr fun n ↦ by ring
  calc ((∏' n : ℕ, (1 - q ^ (2 * n + 1))) *
        ((∏' n : ℕ, (1 - (q ^ 2) ^ (2 * n + 1))) *
          ∏' n : ℕ, (1 - ((q ^ 2) ^ 2) ^ (n + 1)))) *
        ∏' n : ℕ, (1 + q ^ (2 * n + 1))
      = ((∏' n : ℕ, (1 - q ^ (2 * n + 1))) * ∏' n : ℕ, (1 + q ^ (2 * n + 1))) *
          (∏' n : ℕ, (1 - (q ^ 2) ^ (2 * n + 1))) *
          ∏' n : ℕ, (1 - ((q ^ 2) ^ 2) ^ (n + 1)) := by ring
    _ = (∏' n : ℕ, (1 - q ^ (4 * (n + 1)))) * (∏' n : ℕ, (1 - q ^ (4 * n + 2))) ^ 2 := by
      rw [hpair, h2, h4]
      ring

/-- Quartic $q$-Pochhammer product identity in combined form: for $\lVert q \rVert < 1$ in a
complete normed field,
$\prod_{n = 0}^\infty (1 - q^{n + 1})(1 + q^{2n + 1}) =
\prod_{n = 0}^\infty (1 - q^{4(n + 1)})(1 - q^{4n + 2})^2$. -/
theorem tprod_one_sub_pow_mul_one_add_pow_odd {q : 𝕜} (hq : ‖q‖ < 1) :
    (∏' n : ℕ, (1 - q ^ (n + 1)) * (1 + q ^ (2 * n + 1))) =
      ∏' n : ℕ, (1 - q ^ (4 * (n + 1))) * (1 - q ^ (4 * n + 2)) ^ 2 := by
  have hm1 : Multipliable fun n : ℕ ↦ 1 - q ^ (n + 1) := by
    simpa using multipliable_one_sub_pow_mul hq 1
  have hm2 : Multipliable fun n : ℕ ↦ 1 + q ^ (2 * n + 1) :=
    multipliable_one_add_pow_odd hq
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one hq two_ne_zero
  have hq4 : ‖q ^ 4‖ < 1 := norm_pow_lt_one hq (by norm_num)
  have hm4 : Multipliable fun n : ℕ ↦ 1 - q ^ (4 * (n + 1)) :=
    (multipliable_one_sub_pow_mul hq4 1).congr fun n ↦ by ring
  have hmodd2 : Multipliable fun n : ℕ ↦ 1 - q ^ (4 * n + 2) :=
    (multipliable_one_sub_pow_odd hq2).congr fun n ↦ by ring
  have hmsq : Multipliable fun n : ℕ ↦ (1 - q ^ (4 * n + 2)) ^ 2 := by
    simpa only [sq] using hmodd2.mul hmodd2
  rw [hm1.tprod_mul hm2, tprod_one_sub_pow_mul_tprod_one_add_pow_odd hq, hm4.tprod_mul hmsq]
  congr 1
  rw [sq, ← hmodd2.tprod_mul hmodd2]
  exact tprod_congr fun n ↦ (sq _).symm

end NormedField

/-! ### Gauss–Jacobi Quarter-Period Duplication and Constant Evaluation -/

/-- Quarter-period duplication for the two-variable Jacobi theta function: for
$\mathrm{Im}\,\tau > 0$, $\theta(1/4, \tau) = \theta(1/2, 4\tau)$. -/
theorem jacobiTheta₂_one_fourth_eq {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiTheta₂ (1 / 4) τ = jacobiTheta₂ (1 / 2) (4 * τ) := by
  have hsum : Summable fun n : ℤ ↦ jacobiTheta₂_term n (1 / 4) τ :=
    (summable_jacobiTheta₂_term_iff (1 / 4) τ).mpr hτ
  have hsplit : jacobiTheta₂ (1 / 4) τ =
      (∑' m : ℤ, jacobiTheta₂_term (2 * m) (1 / 4) τ) +
        ∑' m : ℤ, jacobiTheta₂_term (2 * m + 1) (1 / 4) τ := by
    rw [jacobiTheta₂, hsum.tsum_int_eq_sum_fin_tsum 2, Fin.sum_univ_two]
    simp [mul_comm]
  have heven : (∑' m : ℤ, jacobiTheta₂_term (2 * m) (1 / 4) τ) =
      jacobiTheta₂ (1 / 2) (4 * τ) := by
    rw [jacobiTheta₂]
    refine tsum_congr fun m ↦ ?_
    simp only [jacobiTheta₂_term]
    congr 1
    push_cast
    ring
  have hodd : (∑' m : ℤ, jacobiTheta₂_term (2 * m + 1) (1 / 4) τ) = 0 := by
    set g : ℤ → ℂ := fun m ↦ jacobiTheta₂_term (2 * m + 1) (1 / 4) τ
    have hneg : ∀ m : ℤ, g (-1 - m) = -g m := fun m ↦ by
      have hexp :
          2 * π * I * ((2 * m + 1 : ℤ) : ℂ) * (1 / 4) +
              π * I * ((2 * m + 1 : ℤ) : ℂ) ^ 2 * τ =
            (2 * π * I * ((2 * (-1 - m) + 1 : ℤ) : ℂ) * (1 / 4) +
                π * I * ((2 * (-1 - m) + 1 : ℤ) : ℂ) ^ 2 * τ) +
              (m : ℂ) * (2 * π * I) + π * I := by
        push_cast
        ring
      have hgm : g m = -g (-1 - m) := by
        simp only [g, jacobiTheta₂_term]
        rw [hexp, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I,
          Complex.exp_pi_mul_I]
        ring
      linear_combination hgm
    have hinv : (∑' m : ℤ, g m) = -(∑' m : ℤ, g m) := by
      calc (∑' m : ℤ, g m)
          = ∑' m : ℤ, g (Equiv.subLeft (-1 : ℤ) m) :=
            ((Equiv.subLeft (-1 : ℤ)).tsum_eq g).symm
        _ = ∑' m : ℤ, -g m := tsum_congr hneg
        _ = -(∑' m : ℤ, g m) := tsum_neg
    have h2 : (2 : ℂ) * ∑' m : ℤ, g m = 0 := by linear_combination hinv
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  rw [hsplit, heven, hodd, add_zero]

/-- For every $\tau \in \mathbb{C}$ with $\mathrm{Im}\,\tau > 0$,
$\theta(1/2, 4\tau) \neq 0$. -/
theorem jacobiTheta₂_one_half_four_mul_ne_zero {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiTheta₂ (1 / 2) (4 * τ) ≠ 0 := by
  have h4τ : 0 < (4 * τ).im := by
    have : (4 * τ).im = 4 * τ.im := by simp
    linarith
  rw [ne_eq, jacobiTheta₂_eq_zero_iff h4τ]
  intro hmem
  let L := UpperHalfPlane.periodPair ⟨4 * τ, h4τ⟩
  have h1mem : (1 : ℂ) ∈ L.lattice := by
    simpa [L, UpperHalfPlane.periodPair_ω₂] using L.ω₂_mem_lattice
  have hsub : 1 / 2 + (1 + 4 * τ) / 2 - 1 ∈ L.lattice := sub_mem hmem h1mem
  have hdiv : (((1 : ℤ) : ℂ) * L.ω₁ + ((0 : ℤ) : ℂ) * L.ω₂) / (2 : ℕ) ∈ L.lattice := by
    convert hsub using 1
    simp only [L, Int.cast_one, one_mul, Int.cast_zero, zero_mul, add_zero,
      UpperHalfPlane.periodPair_ω₁, Nat.cast_ofNat]
    ring
  have hzero := (L.div_mem_lattice_iff_intCast_eq_zero (N := 2) (m := 1) (n := 0)).mp hdiv
  exact absurd hzero.1 (by decide)

private lemma norm_exp_pi_I_mul_lt_one {τ : ℂ} (hτ : 0 < τ.im) :
    ‖cexp (π * I * τ)‖ < 1 := by
  have him : (π * I * τ).re = -π * τ.im := by
    have : π * I * τ = (π * τ) * I := by ring
    rw [this, mul_I_re, im_ofReal_mul]
    ring
  rw [Complex.norm_exp, him, Real.exp_lt_one_iff]
  nlinarith [Real.pi_pos]

private lemma exp_pi_I_mul_sq (τ : ℂ) : cexp (π * I * τ) ^ 2 = cexp (2 * π * I * τ) := by
  rw [← exp_natCast_mul]
  congr 1; push_cast; ring

/-! ### Upper-Half-Plane Jacobi Triple Product Identities -/

/-- Exact shifted `TauCeti.qTheta` identity for `jacobiTheta₂`: for $\mathrm{Im}\,\tau > 0$ and
$z \in \mathbb{C}$,
$\theta(z - (1 + \tau)/2, \tau) = \bigl(\prod_{n = 0}^\infty (1 - e^{2\pi i \tau (n + 1)})\bigr)
\theta_q(e^{2\pi i z})$ where $q = e^{2\pi i \tau}$. -/
theorem jacobiTheta₂_sub_one_add_div_two_eq_mul_qTheta {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiTheta₂ (z - (1 + τ) / 2) τ =
      (∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1))) *
        TauCeti.qTheta (cexp (2 * π * I * τ)) (cexp (2 * π * I * z)) := by
  have hq : ‖cexp (2 * π * I * τ)‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one ⟨τ, hτ⟩
  have hjtp := TauCeti.hasSum_qTheta_mul_tprod_one_sub_pow hq (Complex.exp_ne_zero (2 * π * I * z))
  have htheta := hasSum_jacobiTheta₂_term (z - (1 + τ) / 2) hτ
  have hcongr :
      (fun n : ℤ ↦ jacobiTheta₂_term n (z - (1 + τ) / 2) τ) =
        fun n : ℤ ↦ (-1 : ℂ) ^ n * cexp (2 * π * I * τ) ^ (n * (n - 1) / 2) *
          cexp (2 * π * I * z) ^ n := by
    ext n
    have hneg1 : (-1 : ℂ) = cexp (-(π * I)) := by
      rw [Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
    have hmul2 : ((n * (n - 1) / 2 : ℤ) : ℂ) * 2 = (n : ℂ) * ((n : ℂ) - 1) := by
      have h2 := Int.mul_ediv_cancel' (Int.even_mul_pred_self n).two_dvd
      have hcast : ((2 * (n * (n - 1) / 2) : ℤ) : ℂ) = ((n * (n - 1) : ℤ) : ℂ) :=
        congrArg Int.cast h2
      push_cast at hcast
      linear_combination hcast
    rw [jacobiTheta₂_term, hneg1, ← Complex.exp_intCast_mul, ← Complex.exp_intCast_mul,
      ← Complex.exp_intCast_mul, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    linear_combination -π * I * τ * hmul2
  rw [hcongr] at htheta
  rw [htheta.unique hjtp, mul_comm]

/-- **Jacobi's triple product formula for the two-variable Jacobi theta function**: for every
$\tau \in \mathbb{C}$ with $\mathrm{Im}\,\tau > 0$ and every $z \in \mathbb{C}$,
$\theta(z, \tau) = \bigl(\prod_{n = 0}^\infty (1 - e^{2\pi i \tau (n + 1)})\bigr)
\prod_{n = 0}^\infty (1 + e^{\pi i \tau (2n + 1) + 2\pi i z})
(1 + e^{\pi i \tau (2n + 1) - 2\pi i z})$. -/
theorem jacobiTheta₂_eq_tprod {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiTheta₂ z τ =
      (∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1))) *
        ∏' n : ℕ,
          (1 + cexp (π * I * τ * (2 * n + 1) + 2 * π * I * z)) *
            (1 + cexp (π * I * τ * (2 * n + 1) - 2 * π * I * z)) := by
  have hw := jacobiTheta₂_sub_one_add_div_two_eq_mul_qTheta hτ (z + (1 + τ) / 2)
  rw [add_sub_cancel_right] at hw
  set s : ℂ := cexp (π * I * τ)
  have hs : ‖s‖ < 1 := norm_exp_pi_I_mul_lt_one hτ
  have hsq : s ^ 2 = cexp (2 * π * I * τ) := exp_pi_I_mul_sq τ
  have hexp : cexp (2 * π * I * (z + (1 + τ) / 2)) = -s * cexp (2 * π * I * z) := by
    have : 2 * π * I * (z + (1 + τ) / 2) = π * I + π * I * τ + 2 * π * I * z := by ring
    rw [this, Complex.exp_add, Complex.exp_add, Complex.exp_pi_mul_I]
    simp only [s]
    ring
  rw [hw, hexp, ← hsq, qTheta_sq_neg_mul hs (cexp (2 * π * I * z)), hsq]
  congr 1
  refine tprod_congr fun n ↦ ?_
  rw [← Complex.exp_neg, ← exp_natCast_mul, ← Complex.exp_add, ← Complex.exp_add]
  congr 2 <;> · congr 2; push_cast; ring

/-- **Jacobi's derivative formula** for the two-variable Jacobi theta function at its simple zero
$-(1 + \tau)/2$: for $\mathrm{Im}\,\tau > 0$,
$\theta'(-(1 + \tau)/2, \tau) = -2\pi i \bigl(\prod_{n = 0}^\infty (1 - e^{2\pi i \tau (n + 1)})
\bigr)^3$. -/
theorem jacobiTheta₂'_neg_one_add_div_two_eq {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiTheta₂' (-(1 + τ) / 2) τ =
      -(2 * π * I) * (∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1))) ^ 3 := by
  set P : ℂ := ∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1))
  have hlhs : HasDerivAt (fun z ↦ jacobiTheta₂ (z - (1 + τ) / 2) τ)
      (jacobiTheta₂' (-(1 + τ) / 2) τ) 0 := by
    have hcomp := (hasDerivAt_jacobiTheta₂_fst (0 - (1 + τ) / 2) hτ).comp (0 : ℂ)
      ((hasDerivAt_id (0 : ℂ)).sub_const ((1 + τ) / 2))
    simpa only [Function.comp_def, id_eq, zero_sub, neg_div, mul_one] using hcomp
  have hrhs : HasDerivAt
      (fun z ↦ P * TauCeti.qTheta (cexp (2 * π * I * τ)) (cexp (2 * π * I * z)))
      (P * (-(2 * π * I) * P ^ 2)) 0 :=
    (TauCeti.hasDerivAt_qTheta_exp_zero (UpperHalfPlane.norm_exp_two_pi_I_lt_one ⟨τ, hτ⟩)).const_mul
      P
  have heq : jacobiTheta₂' (-(1 + τ) / 2) τ = P * (-(2 * π * I) * P ^ 2) :=
    hlhs.unique (hrhs.congr_of_eventuallyEq
      (Eventually.of_forall (jacobiTheta₂_sub_one_add_div_two_eq_mul_qTheta hτ)))
  rw [heq]
  ring

end JacobiTheta

/-! ### Nonnegativity and Parity of Quadratic Exponents -/

namespace Int

private lemma two_mul_toNat_div_two {m : ℤ} (hm0 : 0 ≤ m) (hdvd : 2 ∣ m) :
    (2 : ℤ) * ↑(m.toNat / 2) = m := by
  obtain ⟨k, rfl⟩ := hdvd
  have hk : 0 ≤ k := by omega
  obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hk
  norm_cast
  omega

/-- For every integer $n \in \mathbb{Z}$, $n(n - 1) \ge 0$, $2 \mid n(n - 1)$, and
$2 \cdot \bigl(\mathrm{toNat}(n(n - 1)) / 2\bigr) = n(n - 1)$. -/
theorem mul_sub_one_nonneg_and_dvd (n : ℤ) :
    0 ≤ n * (n - 1) ∧ 2 ∣ n * (n - 1) ∧
      (2 : ℤ) * ↑((n * (n - 1)).toNat / 2) = n * (n - 1) := by
  have h0 : 0 ≤ n * (n - 1) := by
    rcases lt_trichotomy n 0 with h | rfl | h <;> nlinarith
  have hdvd : 2 ∣ n * (n - 1) := (Int.even_mul_pred_self n).two_dvd
  exact ⟨h0, hdvd, two_mul_toNat_div_two h0 hdvd⟩

/-- For every integer $n \in \mathbb{Z}$, $n(n + 1) \ge 0$, $2 \mid n(n + 1)$, and
$2 \cdot \bigl(\mathrm{toNat}(n(n + 1)) / 2\bigr) = n(n + 1)$. -/
theorem mul_add_one_nonneg_and_dvd (n : ℤ) :
    0 ≤ n * (n + 1) ∧ 2 ∣ n * (n + 1) ∧
      (2 : ℤ) * ↑((n * (n + 1)).toNat / 2) = n * (n + 1) := by
  have h := mul_sub_one_nonneg_and_dvd (-n)
  have heq : (-n) * (-n - 1) = n * (n + 1) := by ring
  rwa [heq] at h

/-- For every integer $n \in \mathbb{Z}$, $n(3n + 1) \ge 0$, $2 \mid n(3n + 1)$, and
$2 \cdot \bigl(\mathrm{toNat}(n(3n + 1)) / 2\bigr) = n(3n + 1)$. -/
theorem pentagonal_add_nonneg_and_dvd (n : ℤ) :
    0 ≤ n * (3 * n + 1) ∧ 2 ∣ n * (3 * n + 1) ∧
      (2 : ℤ) * ↑((n * (3 * n + 1)).toNat / 2) = n * (3 * n + 1) := by
  have h0 : 0 ≤ n * (3 * n + 1) := by
    rcases lt_trichotomy n 0 with h | rfl | h <;> nlinarith
  have hdvd : 2 ∣ n * (3 * n + 1) := by
    rcases Int.emod_two_eq_zero_or_one n with h | h
    · obtain ⟨k, rfl⟩ : ∃ k : ℤ, n = 2 * k := ⟨n / 2, by omega⟩
      exact ⟨k * (6 * k + 1), by ring⟩
    · obtain ⟨k, rfl⟩ : ∃ k : ℤ, n = 2 * k + 1 := ⟨n / 2, by omega⟩
      exact ⟨(2 * k + 1) * (3 * k + 2), by ring⟩
  exact ⟨h0, hdvd, two_mul_toNat_div_two h0 hdvd⟩

/-- For every integer $n \in \mathbb{Z}$, $n(3n - 1) \ge 0$, $2 \mid n(3n - 1)$, and
$2 \cdot \bigl(\mathrm{toNat}(n(3n - 1)) / 2\bigr) = n(3n - 1)$. -/
theorem pentagonal_sub_nonneg_and_dvd (n : ℤ) :
    0 ≤ n * (3 * n - 1) ∧ 2 ∣ n * (3 * n - 1) ∧
      (2 : ℤ) * ↑((n * (3 * n - 1)).toNat / 2) = n * (3 * n - 1) := by
  have h := pentagonal_add_nonneg_and_dvd (-n)
  have heq : (-n) * (3 * (-n) + 1) = n * (3 * n - 1) := by ring
  rwa [heq] at h

end Int

/-! ### Unit-Disk Jacobi Triple Product Identities -/

namespace Complex

/-- **Symmetric triangular-number Jacobi triple product (`HasSum` form)**: for $q, z \in
\mathbb{C}$ with $\lVert q \rVert < 1$ and $z \neq 0$,
$\sum_{n \in \mathbb{Z}} q^{n(n + 1)/2} z^n =
(1 + z^{-1})\bigl(\prod_{n = 0}^\infty (1 - q^{n + 1})\bigr)
\bigl(\prod_{n = 0}^\infty (1 + q^{n + 1} z^{-1})\bigr)
\bigl(\prod_{n = 0}^\infty (1 + q^{n + 1} z)\bigr)$. -/
theorem hasSum_triangular_jacobi_triple_product {q z : ℂ} (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    HasSum (fun n : ℤ ↦ q ^ ((n * (n + 1)).toNat / 2) * z ^ n)
      ((1 + z⁻¹) * (∏' n : ℕ, (1 - q ^ (n + 1))) *
        (∏' n : ℕ, (1 + q ^ (n + 1) * z⁻¹)) * (∏' n : ℕ, (1 + q ^ (n + 1) * z))) := by
  have hw : -z⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hz)
  have h := (Equiv.neg ℤ).hasSum_iff.mpr (TauCeti.hasSum_qTheta_mul_tprod_one_sub_pow hq hw)
  have hprod :
      TauCeti.qTheta q (-z⁻¹) * (∏' n : ℕ, (1 - q ^ (n + 1))) =
        (1 + z⁻¹) * (∏' n : ℕ, (1 - q ^ (n + 1))) *
          (∏' n : ℕ, (1 + q ^ (n + 1) * z⁻¹)) * (∏' n : ℕ, (1 + q ^ (n + 1) * z)) := by
    rw [TauCeti.qTheta_eq_mul_tprod_mul_tprod hq (-z⁻¹), inv_neg, inv_inv]
    have h1 : (∏' n : ℕ, (1 - q ^ (n + 1) * -z⁻¹)) = ∏' n : ℕ, (1 + q ^ (n + 1) * z⁻¹) :=
      tprod_congr fun n ↦ by ring
    have h2 : (∏' n : ℕ, (1 - q ^ (n + 1) * -z)) = ∏' n : ℕ, (1 + q ^ (n + 1) * z) :=
      tprod_congr fun n ↦ by ring
    rw [h1, h2]
    ring
  rw [hprod] at h
  refine h.congr_fun fun n ↦ ?_
  simp only [Function.comp_apply, Equiv.neg_apply]
  have hexp : (-n) * (-n - 1) / 2 = (((n * (n + 1)).toNat / 2 : ℕ) : ℤ) := by
    have h1 := (Int.mul_add_one_nonneg_and_dvd n).2.2
    have h2 : (-n) * (-n - 1) = n * (n + 1) := by ring
    omega
  have hpow : (-1 : ℂ) ^ (-n) * (-z⁻¹) ^ (-n) = z ^ n := by
    rw [show (-z⁻¹ : ℂ) = (-1 : ℂ) * z⁻¹ by ring, mul_zpow, ← mul_assoc, ← mul_zpow,
      show (-1 : ℂ) * (-1 : ℂ) = 1 by ring, one_zpow, one_mul, inv_zpow', neg_neg]
  rw [hexp, zpow_natCast]
  symm
  calc (-1 : ℂ) ^ (-n) * q ^ ((n * (n + 1)).toNat / 2) * (-z⁻¹) ^ (-n)
      = q ^ ((n * (n + 1)).toNat / 2) * ((-1 : ℂ) ^ (-n) * (-z⁻¹) ^ (-n)) := by ring
    _ = q ^ ((n * (n + 1)).toNat / 2) * z ^ n := by rw [hpow]

/-- **Symmetric triangular-number Jacobi triple product (`tsum` form)**: for $q, z \in
\mathbb{C}$ with $\lVert q \rVert < 1$ and $z \neq 0$,
$(1 + z^{-1})\bigl(\prod_{n = 0}^\infty (1 - q^{n + 1})\bigr)
\bigl(\prod_{n = 0}^\infty (1 + q^{n + 1} z^{-1})\bigr)
\bigl(\prod_{n = 0}^\infty (1 + q^{n + 1} z)\bigr) =
\sum_{n \in \mathbb{Z}} q^{n(n + 1)/2} z^n$. -/
theorem tprod_triangular_jacobi_triple_product {q z : ℂ} (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    (1 + z⁻¹) * (∏' n : ℕ, (1 - q ^ (n + 1))) *
        (∏' n : ℕ, (1 + q ^ (n + 1) * z⁻¹)) * (∏' n : ℕ, (1 + q ^ (n + 1) * z)) =
      ∑' n : ℤ, q ^ ((n * (n + 1)).toNat / 2) * z ^ n :=
  (hasSum_triangular_jacobi_triple_product hq hz).tsum_eq.symm

/-- **Square-exponent Jacobi triple product (`HasSum` form)**: for $q, z \in \mathbb{C}$ with
$\lVert q \rVert < 1$ and $z \neq 0$,
$\sum_{n \in \mathbb{Z}} q^{n^2} z^n =
\bigl(\prod_{n = 0}^\infty (1 - q^{2(n + 1)})\bigr)
\bigl(\prod_{n = 0}^\infty (1 + q^{2n + 1} z)\bigr)
\bigl(\prod_{n = 0}^\infty (1 + q^{2n + 1} z^{-1})\bigr)$. -/
theorem hasSum_sq_jacobi_triple_product {q z : ℂ} (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    HasSum (fun n : ℤ ↦ q ^ (n ^ 2).toNat * z ^ n)
      ((∏' n : ℕ, (1 - q ^ (2 * (n + 1)))) *
        (∏' n : ℕ, (1 + q ^ (2 * n + 1) * z)) * (∏' n : ℕ, (1 + q ^ (2 * n + 1) * z⁻¹))) := by
  rcases eq_or_ne q 0 with rfl | hq0
  · have hp1 : (∏' n : ℕ, (1 - (0 : ℂ) ^ (2 * (n + 1)))) = 1 := by
      have : (fun n : ℕ ↦ 1 - (0 : ℂ) ^ (2 * (n + 1))) = fun _ ↦ 1 := by
        ext n
        rw [zero_pow (by positivity), sub_zero]
      rw [this, tprod_one]
    have hp2 : ∀ w : ℂ, (∏' n : ℕ, (1 + (0 : ℂ) ^ (2 * n + 1) * w)) = 1 := fun w ↦ by
      have : (fun n : ℕ ↦ 1 + (0 : ℂ) ^ (2 * n + 1) * w) = fun _ ↦ 1 := by
        ext n
        rw [zero_pow (by positivity), zero_mul, add_zero]
      rw [this, tprod_one]
    rw [hp1, hp2 z, hp2 z⁻¹, one_mul, one_mul]
    have h0 : ∀ n : ℤ, n ≠ 0 → (0 : ℂ) ^ (n ^ 2).toNat * z ^ n = 0 := fun n hn ↦ by
      have hsq_pos : 0 < n ^ 2 := sq_pos_of_ne_zero hn
      have hne : (n ^ 2).toNat ≠ 0 := by omega
      rw [zero_pow hne, zero_mul]
    simpa using hasSum_single (0 : ℤ) h0
  · have hq2 : ‖q ^ 2‖ < 1 := TauCeti.norm_pow_lt_one hq two_ne_zero
    have hw : -q * z ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hq0) hz
    have h := TauCeti.hasSum_qTheta_mul_tprod_one_sub_pow hq2 hw
    have hm1 : Multipliable fun n : ℕ ↦ 1 + q ^ (2 * n + 1) * z :=
      JacobiTheta.multipliable_one_add_pow_odd_mul hq z
    have hm2 : Multipliable fun n : ℕ ↦ 1 + q ^ (2 * n + 1) * z⁻¹ :=
      JacobiTheta.multipliable_one_add_pow_odd_mul hq z⁻¹
    have hprod :
        TauCeti.qTheta (q ^ 2) (-q * z) * (∏' n : ℕ, (1 - (q ^ 2) ^ (n + 1))) =
          (∏' n : ℕ, (1 - q ^ (2 * (n + 1)))) *
            (∏' n : ℕ, (1 + q ^ (2 * n + 1) * z)) *
            (∏' n : ℕ, (1 + q ^ (2 * n + 1) * z⁻¹)) := by
      rw [mul_comm, JacobiTheta.qTheta_sq_neg_mul hq z, hm1.tprod_mul hm2, ← mul_assoc]
      congr 2
      exact tprod_congr fun n ↦ by ring
    rw [hprod] at h
    refine h.congr_fun fun n ↦ ?_
    set tn : ℕ := (n * (n - 1)).toNat / 2
    have htn_eq : n * (n - 1) / 2 = (tn : ℤ) := by
      have h1 := (Int.mul_sub_one_nonneg_and_dvd n).2.2
      omega
    have htn : (2 * tn : ℤ) + n = ((n ^ 2).toNat : ℤ) := by
      have h2 := (Int.mul_sub_one_nonneg_and_dvd n).2.2
      rw [Int.toNat_of_nonneg (sq_nonneg n)]
      linear_combination h2
    have hsign : (-1 : ℂ) ^ n * (-q * z) ^ n = q ^ n * z ^ n := by
      rw [show (-q * z : ℂ) = (-1 : ℂ) * (q * z) by ring, mul_zpow, ← mul_assoc, ← mul_zpow,
        show (-1 : ℂ) * (-1 : ℂ) = 1 by ring, one_zpow, one_mul, mul_zpow]
    have hqpow : (q ^ 2) ^ tn * q ^ n = q ^ (n ^ 2).toNat := by
      rw [← pow_mul, ← zpow_natCast q (2 * tn), ← zpow_add₀ hq0]
      push_cast
      rw [htn, zpow_natCast]
    rw [htn_eq, zpow_natCast]
    symm
    calc (-1 : ℂ) ^ n * (q ^ 2) ^ tn * (-q * z) ^ n
        = (q ^ 2) ^ tn * ((-1 : ℂ) ^ n * (-q * z) ^ n) := by ring
      _ = ((q ^ 2) ^ tn * q ^ n) * z ^ n := by rw [hsign, mul_assoc]
      _ = q ^ (n ^ 2).toNat * z ^ n := by rw [hqpow]

/-- **Square-exponent Jacobi triple product (`tsum` form)**: for $q, z \in \mathbb{C}$ with
$\lVert q \rVert < 1$ and $z \neq 0$,
$\bigl(\prod_{n = 0}^\infty (1 - q^{2(n + 1)})\bigr)
\bigl(\prod_{n = 0}^\infty (1 + q^{2n + 1} z)\bigr)
\bigl(\prod_{n = 0}^\infty (1 + q^{2n + 1} z^{-1})\bigr) =
\sum_{n \in \mathbb{Z}} q^{n^2} z^n$. -/
theorem tprod_sq_jacobi_triple_product {q z : ℂ} (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    (∏' n : ℕ, (1 - q ^ (2 * (n + 1)))) *
        (∏' n : ℕ, (1 + q ^ (2 * n + 1) * z)) * (∏' n : ℕ, (1 + q ^ (2 * n + 1) * z⁻¹)) =
      ∑' n : ℤ, q ^ (n ^ 2).toNat * z ^ n :=
  (hasSum_sq_jacobi_triple_product hq hz).tsum_eq.symm

/-! ### Gauss's Triangular Series -/

/-- **Gauss's triangular series identity (`HasSum` form)**: for every $q \in \mathbb{C}$ with
$\lVert q \rVert < 1$,
$\sum_{n = 0}^\infty q^{n(n + 1)/2} = \prod_{m = 0}^\infty (1 + q^{m + 1})(1 - q^{2(m + 1)})$. -/
theorem hasSum_gauss_triangular {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ q ^ (n * (n + 1) / 2))
      (∏' m : ℕ, (1 + q ^ (m + 1)) * (1 - q ^ (2 * (m + 1)))) := by
  have hjtp := hasSum_triangular_jacobi_triple_product hq one_ne_zero
  simp only [inv_one, mul_one, one_zpow] at hjtp
  have hm1 : Multipliable fun m : ℕ ↦ 1 + q ^ (m + 1) := TauCeti.multipliable_one_add_pow hq
  have hq2 : ‖q ^ 2‖ < 1 := TauCeti.norm_pow_lt_one hq two_ne_zero
  have hm2 : Multipliable fun m : ℕ ↦ 1 - q ^ (2 * (m + 1)) :=
    (TauCeti.multipliable_one_sub_pow_mul hq2 1).congr fun m ↦ by ring
  have hprod :
      (1 + (1 : ℂ)) * (∏' m : ℕ, (1 - q ^ (m + 1))) *
          (∏' m : ℕ, (1 + q ^ (m + 1))) * (∏' m : ℕ, (1 + q ^ (m + 1))) =
        2 * ∏' m : ℕ, (1 + q ^ (m + 1)) * (1 - q ^ (2 * (m + 1))) := by
    have heuler := TauCeti.tprod_one_add_pow_mul_tprod_one_sub_pow hq
    have hpow2 : (∏' m : ℕ, (1 - (q ^ 2) ^ (m + 1))) = ∏' m : ℕ, (1 - q ^ (2 * (m + 1))) :=
      tprod_congr fun m ↦ by ring
    rw [hpow2] at heuler
    calc (1 + (1 : ℂ)) * (∏' m : ℕ, (1 - q ^ (m + 1))) *
            (∏' m : ℕ, (1 + q ^ (m + 1))) * (∏' m : ℕ, (1 + q ^ (m + 1)))
        = 2 * ((∏' m : ℕ, (1 + q ^ (m + 1))) *
            ((∏' m : ℕ, (1 + q ^ (m + 1))) * ∏' m : ℕ, (1 - q ^ (m + 1)))) := by ring
      _ = 2 * ((∏' m : ℕ, (1 + q ^ (m + 1))) * ∏' m : ℕ, (1 - q ^ (2 * (m + 1)))) := by
          rw [heuler]
      _ = 2 * ∏' m : ℕ, (1 + q ^ (m + 1)) * (1 - q ^ (2 * (m + 1))) := by
          rw [hm1.tprod_mul hm2]
  rw [hprod] at hjtp
  have hpair := hjtp.nat_add_neg_add_one
  have h2sum : HasSum (fun n : ℕ ↦ (2 : ℂ) * q ^ (n * (n + 1) / 2))
      (2 * ∏' m : ℕ, (1 + q ^ (m + 1)) * (1 - q ^ (2 * (m + 1)))) := by
    refine hpair.congr_fun fun n ↦ ?_
    have hpos : (((n : ℤ) * ((n : ℤ) + 1)).toNat / 2) = n * (n + 1) / 2 := by
      norm_cast
    have hneg : ((-((n : ℤ) + 1) * (-((n : ℤ) + 1) + 1)).toNat / 2) =
        n * (n + 1) / 2 := by
      have : -((n : ℤ) + 1) * (-((n : ℤ) + 1) + 1) = (n : ℤ) * ((n : ℤ) + 1) := by ring
      rw [this, hpos]
    rw [hpos, hneg]
    ring
  exact (hasSum_mul_left_iff two_ne_zero).mp h2sum

/-- **Gauss's triangular series identity (`tsum` form)**: for every $q \in \mathbb{C}$ with
$\lVert q \rVert < 1$,
$\prod_{m = 0}^\infty (1 + q^{m + 1})(1 - q^{2(m + 1)}) = \sum_{n = 0}^\infty q^{n(n + 1)/2}$. -/
theorem tprod_gauss_triangular {q : ℂ} (hq : ‖q‖ < 1) :
    ∏' m : ℕ, (1 + q ^ (m + 1)) * (1 - q ^ (2 * (m + 1))) =
      ∑' n : ℕ, q ^ (n * (n + 1) / 2) :=
  (hasSum_gauss_triangular hq).tsum_eq.symm

end Complex

/-! ### Special Values and Boundary Divergence -/

namespace JacobiTheta

/-- Evaluation of Jacobi's derivative formula at $\tau = i$:
$\theta'(-(1 + i)/2, i) = -2\pi i \bigl(\prod_{n = 0}^\infty (1 - e^{-2\pi(n + 1)})\bigr)^3$. -/
theorem jacobiTheta₂'_neg_one_add_I_div_two_eq :
    jacobiTheta₂' (-(1 + Complex.I) / 2) Complex.I =
      -(2 * π * Complex.I) * (∏' n : ℕ, (1 - cexp (-(2 * π)) ^ (n + 1))) ^ 3 := by
  rw [jacobiTheta₂'_neg_one_add_div_two_eq (by simp)]
  have hexp : (2 : ℂ) * π * Complex.I * Complex.I = -(2 * π) := by
    calc (2 : ℂ) * π * Complex.I * Complex.I
        = (2 : ℂ) * π * Complex.I ^ 2 := by ring
      _ = -(2 * π) := by rw [Complex.I_sq]; ring
  rw [hexp]

end JacobiTheta

namespace Complex

/-- Nonvanishing of Euler's pentagonal series at $q = 1 / 2 \in \mathbb{C}$:
$\sum_{n \in \mathbb{Z}} (-1)^n (1/2)^{n(3n + 1)/2} \neq 0$. -/
theorem tsum_pentagonal_add_one_half_ne_zero :
    (∑' n : ℤ, (-1 : ℂ) ^ n * (1 / 2 : ℂ) ^ ((n * (3 * n + 1)).toNat / 2)) ≠ 0 := by
  have hq : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have heq : (∑' n : ℤ, (-1 : ℂ) ^ n * (1 / 2 : ℂ) ^ ((n * (3 * n + 1)).toNat / 2)) =
      eulerFunction (1 / 2 : ℂ) := by
    rw [eulerFunction_eq_tsum_pentagonal, ← (Equiv.neg ℤ).tsum_eq]
    refine tsum_congr fun n ↦ ?_
    simp only [Equiv.neg_apply, Int.cast_negOnePow, zpow_neg]
    have hsign : ((-1 : ℂ) ^ n)⁻¹ = (-1 : ℂ) ^ n := by
      rw [← inv_zpow, inv_neg, inv_one]
    have hexp : (-n * (3 * -n + 1)).toNat / 2 = pentagonal n := by
      have h1 := (Int.pentagonal_add_nonneg_and_dvd (-n)).2.2
      have h2 := two_mul_natCast_pentagonal_neg (-n)
      rw [neg_neg] at h2
      omega
    rw [hsign, hexp]
  rw [heq, eulerFunction_eq_tprod hq]
  exact TauCeti.tprod_one_sub_pow_ne_zero hq

/-- Nonvanishing of the square-exponent Jacobi triple product at $q = 1 / 2$ and $z = 1 / 3$:
$\sum_{n \in \mathbb{Z}} (1/2)^{n^2} (1/3)^n \neq 0$. -/
theorem tsum_sq_jacobi_triple_product_one_half_one_third_ne_zero :
    (∑' n : ℤ, (1 / 2 : ℂ) ^ (n ^ 2).toNat * (1 / 3 : ℂ) ^ n) ≠ 0 := by
  have hq : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hq2 : ‖(1 / 4 : ℂ)‖ < 1 := by norm_num
  rw [← tprod_sq_jacobi_triple_product hq (by norm_num : (1 / 3 : ℂ) ≠ 0)]
  have h1 : (∏' n : ℕ, (1 - (1 / 2 : ℂ) ^ (2 * (n + 1)))) ≠ 0 := by
    have heq : (∏' n : ℕ, (1 - (1 / 2 : ℂ) ^ (2 * (n + 1)))) =
        ∏' n : ℕ, (1 - (1 / 4 : ℂ) ^ (n + 1)) := by
      refine tprod_congr fun n ↦ ?_
      rw [pow_mul]
      norm_num
    rw [heq]
    exact TauCeti.tprod_one_sub_pow_ne_zero hq2
  have h2 : (∏' n : ℕ, (1 + (1 / 2 : ℂ) ^ (2 * n + 1) * (1 / 3))) ≠ 0 := by
    have heq : (∏' n : ℕ, (1 + (1 / 2 : ℂ) ^ (2 * n + 1) * (1 / 3))) =
        ∏' n : ℕ, (1 - (1 / 4 : ℂ) ^ (n + 1) * (-2 / 3)) := by
      refine tprod_congr fun n ↦ ?_
      rw [pow_add, pow_mul]
      norm_num
      ring
    rw [heq]
    refine TauCeti.tprod_one_sub_pow_mul_ne_zero hq2 fun n h0 ↦ ?_
    have hnorm : ‖(1 / 4 : ℂ) ^ (n + 1) * (-2 / 3)‖ < 1 := by
      rw [norm_mul, norm_pow]
      have hp : ‖(1 / 4 : ℂ)‖ ^ (n + 1) ≤ 1 := pow_le_one₀ (norm_nonneg _) hq2.le
      have hw : ‖(-2 / 3 : ℂ)‖ < 1 := by norm_num
      nlinarith [norm_nonneg (-2 / 3 : ℂ)]
    have heq1 : (1 / 4 : ℂ) ^ (n + 1) * (-2 / 3) = 1 := (sub_eq_zero.mp h0).symm
    rw [heq1, norm_one] at hnorm
    exact lt_irrefl 1 hnorm
  have h3 : (∏' n : ℕ, (1 + (1 / 2 : ℂ) ^ (2 * n + 1) * (1 / 3 : ℂ)⁻¹)) ≠ 0 := by
    have heq : (∏' n : ℕ, (1 + (1 / 2 : ℂ) ^ (2 * n + 1) * (1 / 3 : ℂ)⁻¹)) =
        ∏' n : ℕ, (1 - (1 / 4 : ℂ) ^ (n + 1) * (-6)) := by
      refine tprod_congr fun n ↦ ?_
      rw [pow_add, pow_mul]
      norm_num
      ring
    rw [heq]
    refine TauCeti.tprod_one_sub_pow_mul_ne_zero hq2 fun n h0 ↦ ?_
    have hre := congrArg Complex.re (sub_eq_zero.mp h0)
    have hpow_re : ((1 / 4 : ℂ) ^ (n + 1) * (-6)).re ≤ 0 := by
      have hcast : (1 / 4 : ℂ) ^ (n + 1) * (-6) = (((1 / 4 : ℝ) ^ (n + 1) * (-6) : ℝ) : ℂ) := by
        push_cast
        ring
      rw [hcast, ofReal_re]
      have hp : 0 ≤ (1 / 4 : ℝ) ^ (n + 1) := by positivity
      linarith
    rw [one_re] at hre
    linarith
  exact mul_ne_zero (mul_ne_zero h1 h2) h3

/-- At $q = 1$ ($\lVert q \rVert = 1$), the bilateral pentagonal series in Euler's pentagonal
number theorem is not summable. -/
theorem not_summable_pentagonal_add_one :
    ¬ Summable (fun n : ℤ ↦ (-1 : ℂ) ^ n * (1 : ℂ) ^ ((n * (3 * n + 1)).toNat / 2)) := by
  intro hsum
  have hnat : Summable (fun k : ℕ ↦ (-1 : ℂ) ^ (k : ℤ) *
      (1 : ℂ) ^ (((k : ℤ) * (3 * (k : ℤ) + 1)).toNat / 2)) :=
    hsum.comp_injective fun _ _ h ↦ Int.ofNat_inj.mp h
  have htend := hnat.tendsto_atTop_zero.norm
  have hnorm : (fun k : ℕ ↦ ‖(-1 : ℂ) ^ (k : ℤ) *
      (1 : ℂ) ^ (((k : ℤ) * (3 * (k : ℤ) + 1)).toNat / 2)‖) = fun _ ↦ (1 : ℝ) := by
    ext k
    simp
  rw [hnorm, norm_zero] at htend
  exact one_ne_zero (tendsto_nhds_unique htend tendsto_const_nhds).symm

/-- At $q = 1$ ($\lVert q \rVert = 1$), Gauss's triangular series
$\sum_{n = 0}^\infty q^{n(n + 1)/2}$ is not summable. -/
theorem not_summable_gauss_triangular_one :
    ¬ Summable (fun n : ℕ ↦ (1 : ℂ) ^ (n * (n + 1) / 2)) := by
  simp [summable_const_iff]

end Complex

end
