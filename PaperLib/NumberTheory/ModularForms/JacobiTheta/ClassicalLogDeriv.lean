module

public import PaperLib.NumberTheory.ModularForms.JacobiTheta.Classical
public import PaperLib.NumberTheory.ModularForms.JacobiTheta.LogDeriv

import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.UpperHalfPlane.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent

/-!
# Logarithmic Derivatives and Vertical-Strip Positivity for Classical Theta Functions

This module develops the infinite-product logarithmic derivative series and sign/positivity theory
for `UpperHalfPlane.thetaOne` and `UpperHalfPlane.thetaFour`, bridging to `jacobiTheta₁` and
`logDeriv_jacobiTheta₁_add_pi_mul_tau_div_two`:

1. **Cotangent and Fourier logarithmic-derivative expansions of $\theta_1$**:
   - `UpperHalfPlane.hasSum_logDeriv_thetaOne_sub_cot`,
     `UpperHalfPlane.logDeriv_thetaOne_eq_cot_add_tsum`:
     for $\tau \in \mathbb{H}$ ($q = e^{i\pi\tau}$) and $\theta_1(z, \tau) \neq 0$,
     $\theta_1'(z, \tau)/\theta_1(z, \tau) = \cot z + 4\sum_{n=1}^\infty
     \frac{q^{2n}\sin(2z)}{q^{4n} - 2 q^{2n}\cos(2z) + 1}$.
   - `UpperHalfPlane.logDeriv_thetaOne_eq_logDeriv_jacobiTheta₁` and
     `UpperHalfPlane.logDeriv_thetaOne_add_pi_mul_tau_div_two`: direct bridge to `LogDeriv.lean`
     giving the half-period strip Fourier expansion of $\theta_1'/\theta_1$.
2. **Hyperbolic series and vertical-strip positivity**:
   - `UpperHalfPlane.logDeriv_thetaOne_imag_pure_imag`,
     `UpperHalfPlane.logDeriv_thetaOne_imag_eq_neg_I_mul_tanh_add`: pure imaginarity and
     hyperbolic series along $z = iy - \pi/2$ for $\tau = it$.
   - `UpperHalfPlane.re_logDeriv_thetaOne_pos`: strict positivity
     $\mathrm{Re}(\theta_1'(u + iv, it)/\theta_1(u + iv, it)) > 0$ for $t > 0$, $u \in (0, \pi/2)$,
     and $v \in \mathbb{R}$.
3. **Real-axis logarithmic derivative of $\theta_4$**:
   - `UpperHalfPlane.logDeriv_thetaFour_imag_eq_tsum`,
     `UpperHalfPlane.logDeriv_thetaFour_imag_eq_sin_mul_pos`: factorization
     $\theta_4'(y, it)/\theta_4(y, it) = w(t, y) \sin(2y)$ with $w(t, y) > 0$.

## Main declarations

- `UpperHalfPlane.hasSum_logDeriv_thetaOne_sub_cot`,
  `UpperHalfPlane.logDeriv_thetaOne_eq_cot_add_tsum`,
  `UpperHalfPlane.logDeriv_thetaOne_eq_logDeriv_jacobiTheta₁`,
  `UpperHalfPlane.logDeriv_thetaOne_add_pi_mul_tau_div_two`
- `UpperHalfPlane.logDeriv_thetaOne_imag_pure_imag`,
  `UpperHalfPlane.logDeriv_thetaOne_imag_eq_neg_I_mul_tanh_add`,
  `UpperHalfPlane.re_logDeriv_thetaOne_pos`
- `UpperHalfPlane.logDeriv_thetaFour_imag_eq_tsum`,
  `UpperHalfPlane.logDeriv_thetaFour_imag_eq_sin_mul_pos`
- `UpperHalfPlane.thetaOne_witness_pos_re`, `UpperHalfPlane.logDeriv_thetaFour_imag_witness`

## References

* Nataliya A. Balabanova, *A Hamiltonian approach for point vortices on non-orientable surfaces
  II: the Klein bottle*, arXiv:2202.06175 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter Real Topology
open scoped ComplexConjugate Real UpperHalfPlane

namespace UpperHalfPlane

/-! ### 1. Infinite-Product Logarithmic Derivatives of $\theta_1$ -/

private noncomputable def qProdFactor (q : ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  (1 - q ^ (n + 1) * cexp (2 * Complex.I * z)) * (1 - q ^ (n + 1) * cexp (-2 * Complex.I * z))

private lemma qProdFactor_eq_cos (q : ℂ) (n : ℕ) (z : ℂ) :
    qProdFactor q n z =
      1 + (-2 * q ^ (n + 1) * Complex.cos (2 * z) + q ^ (2 * (n + 1))) := by
  have hcos : 2 * Complex.cos (2 * z) =
      cexp (2 * Complex.I * z) + cexp (-2 * Complex.I * z) := by
    rw [Complex.cos, show 2 * z * Complex.I = 2 * Complex.I * z by ring,
      show -(2 * z) * Complex.I = -2 * Complex.I * z by ring]
    ring
  have hmul : q ^ (n + 1) * cexp (2 * Complex.I * z) * (q ^ (n + 1) * cexp (-2 * Complex.I * z)) =
      q ^ (2 * (n + 1)) := by
    calc q ^ (n + 1) * cexp (2 * Complex.I * z) * (q ^ (n + 1) * cexp (-2 * Complex.I * z))
        = (q ^ (n + 1)) ^ 2 * cexp (2 * Complex.I * z + -2 * Complex.I * z) := by
            rw [Complex.exp_add]; ring
      _ = q ^ (2 * (n + 1)) := by
            rw [show 2 * Complex.I * z + -2 * Complex.I * z = 0 by ring,
              Complex.exp_zero, mul_one, ← pow_mul, mul_comm]
  unfold qProdFactor
  linear_combination q ^ (n + 1) * hcos + hmul

private lemma hasProdLocallyUniformlyOn_qProdFactor {q : ℂ} (hq : ‖q‖ < 1) :
    HasProdLocallyUniformlyOn (qProdFactor q) (fun z ↦ ∏' n : ℕ, qProdFactor q n z) Set.univ := by
  refine hasProdLocallyUniformlyOn_of_forall_compact isOpen_univ fun S _ hS ↦ ?_
  have hcont : ContinuousOn (fun z : ℂ ↦ Complex.cos (2 * z)) S :=
    (Complex.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn hcont
  let M₀ : ℝ := max M 0
  let u : ℕ → ℝ := fun n ↦ (2 * M₀ + 1) * ‖q‖ * ‖q‖ ^ n
  have hu : Summable u := (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left _
  have hfn : qProdFactor q =
      (fun n z ↦ 1 + (-2 * q ^ (n + 1) * Complex.cos (2 * z) + q ^ (2 * (n + 1)))) :=
    funext fun n ↦ funext fun z ↦ qProdFactor_eq_cos q n z
  rw [hfn]
  refine hu.hasProdUniformlyOn_nat_one_add hS (Eventually.of_forall fun n z hz ↦ ?_) fun n ↦ ?_
  · calc ‖-2 * q ^ (n + 1) * Complex.cos (2 * z) + q ^ (2 * (n + 1))‖
        ≤ ‖-2 * q ^ (n + 1) * Complex.cos (2 * z)‖ + ‖q ^ (2 * (n + 1))‖ := norm_add_le _ _
      _ = 2 * ‖q‖ ^ (n + 1) * ‖Complex.cos (2 * z)‖ + ‖q‖ ^ (n + 1) * ‖q‖ ^ (n + 1) := by
            rw [norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, norm_pow, norm_pow,
              show ‖q‖ ^ (2 * (n + 1)) = ‖q‖ ^ (n + 1) * ‖q‖ ^ (n + 1) by
                rw [← pow_add, ← two_mul]]
      _ ≤ 2 * ‖q‖ ^ (n + 1) * M₀ + ‖q‖ ^ (n + 1) * 1 := by
            gcongr
            · exact (hM z hz).trans (le_max_left M 0)
            · exact pow_le_one₀ (norm_nonneg q) hq.le
      _ = u n := by simp only [u, pow_succ]; ring
  · fun_prop

private lemma qProdFactor_ne_zero_of_thetaOne_ne_zero {τ : ℍ} {z : ℂ} (hz : τ.thetaOne z ≠ 0)
    (n : ℕ) : qProdFactor (cexp (2 * (π : ℂ) * Complex.I * (τ : ℂ))) n z ≠ 0 := by
  have hpi0 : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h2I : (2 : ℂ) * Complex.I ≠ 0 := by simp [Complex.I_ne_zero]
  intro h0
  apply hz
  rw [thetaOne_eq_zero_iff]
  have hfac : cexp (2 * (π : ℂ) * Complex.I * ((n : ℂ) + 1) * (τ : ℂ) + 2 * Complex.I * z) = 1 ∨
      cexp (2 * (π : ℂ) * Complex.I * ((n : ℂ) + 1) * (τ : ℂ) - 2 * Complex.I * z) = 1 := by
    have hpow : cexp (2 * (π : ℂ) * Complex.I * (τ : ℂ)) ^ (n + 1) =
        cexp (2 * (π : ℂ) * Complex.I * ((n : ℂ) + 1) * (τ : ℂ)) := by
      rw [← Complex.exp_natCast_mul]; congr 1; push_cast; ring
    unfold qProdFactor at h0
    rw [hpow, ← Complex.exp_add, ← Complex.exp_add] at h0
    rcases mul_eq_zero.mp h0 with h1 | h1
    · left; exact (sub_eq_zero.mp h1).symm
    · right; convert (sub_eq_zero.mp h1).symm using 2; ring
  rcases hfac with h1 | h1
  · obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h1
    have hk' : z / (π : ℂ) = (-((n : ℤ) + 1) : ℤ) * (τ : ℂ) + k := by
      apply mul_left_cancel₀ hpi0
      apply mul_left_cancel₀ h2I
      calc (2 : ℂ) * Complex.I * ((π : ℂ) * (z / (π : ℂ)))
          = 2 * Complex.I * z := by rw [mul_div_cancel₀ _ hpi0]
        _ = k * (2 * (π : ℂ) * Complex.I) -
              2 * (π : ℂ) * Complex.I * ((n : ℂ) + 1) * (τ : ℂ) := by linear_combination hk
        _ = 2 * Complex.I * ((π : ℂ) * ((-((n : ℤ) + 1) : ℤ) * (τ : ℂ) + k)) := by
              push_cast; ring
    rw [hk']
    exact intCast_mul_add_intCast_mem_lattice_periodPair τ (-(n + 1 : ℤ)) k
  · obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h1
    have hk' : z / (π : ℂ) = ((n + 1 : ℤ) : ℂ) * (τ : ℂ) + (-k : ℤ) := by
      apply mul_left_cancel₀ hpi0
      apply mul_left_cancel₀ h2I
      calc (2 : ℂ) * Complex.I * ((π : ℂ) * (z / (π : ℂ)))
          = 2 * Complex.I * z := by rw [mul_div_cancel₀ _ hpi0]
        _ = 2 * (π : ℂ) * Complex.I * ((n : ℂ) + 1) * (τ : ℂ) -
              k * (2 * (π : ℂ) * Complex.I) := by linear_combination -hk
        _ = 2 * Complex.I * ((π : ℂ) * (((n + 1 : ℤ) : ℂ) * (τ : ℂ) + (-k : ℤ))) := by
              push_cast; ring
    rw [hk']
    exact intCast_mul_add_intCast_mem_lattice_periodPair τ (n + 1 : ℤ) (-k)

private lemma logDeriv_qProdFactor_eq (τ : ℍ) (z : ℂ) (n : ℕ) :
    logDeriv (qProdFactor (cexp (2 * (π : ℂ) * Complex.I * (τ : ℂ))) n) z =
      4 * (cexp (2 * (π : ℂ) * Complex.I * ((n : ℂ) + 1) * (τ : ℂ)) * Complex.sin (2 * z) /
        (cexp (4 * (π : ℂ) * Complex.I * ((n : ℂ) + 1) * (τ : ℂ)) -
          2 * cexp (2 * (π : ℂ) * Complex.I * ((n : ℂ) + 1) * (τ : ℂ)) * Complex.cos (2 * z) +
          1)) := by
  set q : ℂ := cexp (2 * (π : ℂ) * Complex.I * (τ : ℂ))
  have hcos_eq : qProdFactor q n = fun w ↦
      1 - 2 * q ^ (n + 1) * Complex.cos (2 * w) + q ^ (2 * (n + 1)) := by
    ext w
    rw [qProdFactor_eq_cos]
    ring
  have hd : HasDerivAt (qProdFactor q n) (4 * q ^ (n + 1) * Complex.sin (2 * z)) z := by
    rw [hcos_eq]
    have hcos : HasDerivAt (fun w : ℂ ↦ Complex.cos (2 * w)) (-2 * Complex.sin (2 * z)) z := by
      have hcomp := (Complex.hasDerivAt_cos (2 * z)).comp z ((hasDerivAt_id' z).const_mul (2 : ℂ))
      change HasDerivAt (fun w : ℂ ↦ Complex.cos (2 * w)) (-Complex.sin (2 * z) * (2 * 1)) z
        at hcomp
      convert hcomp using 1
      ring
    have hd3 := ((hasDerivAt_const z (1 : ℂ)).sub (hcos.const_mul (2 * q ^ (n + 1)))).add_const
      (q ^ (2 * (n + 1)))
    convert hd3 using 1
    ring
  have hq1 : q ^ (n + 1) = cexp (2 * (π : ℂ) * Complex.I * ((n : ℂ) + 1) * (τ : ℂ)) := by
    rw [show q = cexp (2 * (π : ℂ) * Complex.I * (τ : ℂ)) from rfl, ← Complex.exp_natCast_mul]
    congr 1; push_cast; ring
  have hq2 : q ^ (2 * (n + 1)) = cexp (4 * (π : ℂ) * Complex.I * ((n : ℂ) + 1) * (τ : ℂ)) := by
    rw [show q = cexp (2 * (π : ℂ) * Complex.I * (τ : ℂ)) from rfl, ← Complex.exp_natCast_mul]
    congr 1; push_cast; ring
  rw [logDeriv_apply, hd.deriv, show qProdFactor q n z =
      1 - 2 * q ^ (n + 1) * Complex.cos (2 * z) + q ^ (2 * (n + 1)) from by rw [hcos_eq],
    hq1, hq2]
  ring_nf

private lemma summable_logDeriv_thetaOne_term (τ : ℍ) (z : ℂ) :
    Summable fun n : ℕ ↦
      4 * (cexp (2 * (π : ℂ) * Complex.I * ((n : ℂ) + 1) * (τ : ℂ)) * Complex.sin (2 * z) /
        (cexp (4 * (π : ℂ) * Complex.I * ((n : ℂ) + 1) * (τ : ℂ)) -
          2 * cexp (2 * (π : ℂ) * Complex.I * ((n : ℂ) + 1) * (τ : ℂ)) * Complex.cos (2 * z) +
          1)) := by
  set q : ℂ := cexp (2 * (π : ℂ) * Complex.I * (τ : ℂ))
  have hq : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
  have htend : Tendsto (fun n : ℕ ↦ ‖q‖ ^ (n + 1) * (2 * ‖Complex.cos (2 * z)‖ + 1))
      atTop (𝓝 0) := by
    have h0 := ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq).comp
      (tendsto_add_atTop_nat 1)).mul_const (2 * ‖Complex.cos (2 * z)‖ + 1)
    simpa only [zero_mul, Function.comp_def] using h0
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  refine (((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left
    (8 * ‖Complex.sin (2 * z)‖ * ‖q‖)).of_norm_bounded_eventually ?_)
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop N] with n hn
  have hq1 : cexp (2 * (π : ℂ) * Complex.I * ((n : ℂ) + 1) * (τ : ℂ)) = q ^ (n + 1) := by
    rw [show q = cexp (2 * (π : ℂ) * Complex.I * (τ : ℂ)) from rfl, ← Complex.exp_natCast_mul]
    congr 1; push_cast; ring
  have hq2 : cexp (4 * (π : ℂ) * Complex.I * ((n : ℂ) + 1) * (τ : ℂ)) = q ^ (2 * (n + 1)) := by
    rw [show q = cexp (2 * (π : ℂ) * Complex.I * (τ : ℂ)) from rfl, ← Complex.exp_natCast_mul]
    congr 1; push_cast; ring
  rw [hq1, hq2]
  have hsmall : ‖q ^ (2 * (n + 1)) - 2 * q ^ (n + 1) * Complex.cos (2 * z)‖ ≤ 1 / 2 := by
    have hlt := (hN n hn).le
    calc ‖q ^ (2 * (n + 1)) - 2 * q ^ (n + 1) * Complex.cos (2 * z)‖
        ≤ ‖q ^ (2 * (n + 1))‖ + ‖2 * q ^ (n + 1) * Complex.cos (2 * z)‖ := norm_sub_le _ _
      _ = ‖q‖ ^ (n + 1) * ‖q‖ ^ (n + 1) + 2 * ‖q‖ ^ (n + 1) * ‖Complex.cos (2 * z)‖ := by
            rw [norm_mul, norm_mul, Complex.norm_ofNat, norm_pow, norm_pow, two_mul, pow_add]
      _ ≤ ‖q‖ ^ (n + 1) * 1 + 2 * ‖q‖ ^ (n + 1) * ‖Complex.cos (2 * z)‖ := by
            gcongr; exact pow_le_one₀ (norm_nonneg q) hq.le
      _ = ‖q‖ ^ (n + 1) * (2 * ‖Complex.cos (2 * z)‖ + 1) := by ring
      _ ≤ 1 / 2 := hlt
  have hden : 1 / 2 ≤ ‖q ^ (2 * (n + 1)) - 2 * q ^ (n + 1) * Complex.cos (2 * z) + 1‖ := by
    have htr := norm_sub_norm_le (1 : ℂ)
      (-(q ^ (2 * (n + 1)) - 2 * q ^ (n + 1) * Complex.cos (2 * z)))
    simp only [norm_one, norm_neg, sub_neg_eq_add] at htr
    rw [add_comm (1 : ℂ)] at htr
    linarith
  have hden_pos : 0 < ‖q ^ (2 * (n + 1)) - 2 * q ^ (n + 1) * Complex.cos (2 * z) + 1‖ :=
    lt_of_lt_of_le (by norm_num) hden
  rw [norm_mul, norm_div, norm_mul, Complex.norm_ofNat, norm_pow]
  calc 4 * (‖q‖ ^ (n + 1) * ‖Complex.sin (2 * z)‖ /
          ‖q ^ (2 * (n + 1)) - 2 * q ^ (n + 1) * Complex.cos (2 * z) + 1‖)
      ≤ 4 * (‖q‖ ^ (n + 1) * ‖Complex.sin (2 * z)‖ / (1 / 2)) := by
        gcongr
    _ = 8 * ‖Complex.sin (2 * z)‖ * ‖q‖ * ‖q‖ ^ n := by
        rw [pow_succ]; ring

/-- Convergent series for $\theta_1'(z, \tau) / \theta_1(z, \tau) - \cot z$ away from the zeros
of $\theta_1$:
$\frac{\theta_1'(z, \tau)}{\theta_1(z, \tau)} - \cot z
  = 4 \sum_{n=1}^\infty \frac{q^{2n}\sin(2z)}{q^{4n} - 2 q^{2n} \cos(2z) + 1}$,
where $q = e^{i\pi\tau}$ ($q^{2n} = e^{2\pi i n \tau}$). -/
theorem hasSum_logDeriv_thetaOne_sub_cot (τ : ℍ) {z : ℂ} (hz : τ.thetaOne z ≠ 0) :
    HasSum (fun n : ℕ ↦
        4 * (cexp (2 * (π : ℂ) * Complex.I * ((n : ℂ) + 1) * (τ : ℂ)) * Complex.sin (2 * z) /
          (cexp (4 * (π : ℂ) * Complex.I * ((n : ℂ) + 1) * (τ : ℂ)) -
            2 * cexp (2 * (π : ℂ) * Complex.I * ((n : ℂ) + 1) * (τ : ℂ)) * Complex.cos (2 * z) +
            1)))
      (logDeriv τ.thetaOne z - Complex.cot z) := by
  set q : ℂ := cexp (2 * (π : ℂ) * Complex.I * (τ : ℂ))
  have hq : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
  obtain ⟨c, hc, hfac⟩ := thetaOne_eq_const_mul_exp_qTheta τ
  let P : ℂ → ℂ := fun w ↦ ∏' n : ℕ, qProdFactor q n w
  have hprod_eq : ∀ w : ℂ, τ.thetaOne w = c * (-2 * Complex.I * Complex.sin w) * P w := by
    intro w
    rw [hfac w, TauCeti.qTheta_def]
    have hsin : cexp (-Complex.I * w) * (1 - cexp (2 * Complex.I * w)) =
        -2 * Complex.I * Complex.sin w := by
      rw [Complex.sin,
        show -w * Complex.I = -Complex.I * w by ring,
        show w * Complex.I = Complex.I * w by ring]
      calc cexp (-Complex.I * w) * (1 - cexp (2 * Complex.I * w))
          = cexp (-Complex.I * w) - cexp (Complex.I * w) := by
            rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; ring
        _ = -2 * Complex.I * ((cexp (-Complex.I * w) - cexp (Complex.I * w)) * Complex.I / 2) := by
            ring_nf; rw [Complex.I_sq]; ring
    have hext : (∏' n : ℕ, (1 - q ^ (n + 1) * cexp (2 * Complex.I * w)) *
          (1 - q ^ (n + 1) * (cexp (2 * Complex.I * w))⁻¹)) = P w := by
      refine tprod_congr fun n ↦ ?_
      rw [← Complex.exp_neg, show -(2 * Complex.I * w) = -2 * Complex.I * w by ring]
      rfl
    rw [hext]
    calc c * cexp (-Complex.I * w) * ((1 - cexp (2 * Complex.I * w)) * P w)
        = c * (cexp (-Complex.I * w) * (1 - cexp (2 * Complex.I * w))) * P w := by ring
      _ = c * (-2 * Complex.I * Complex.sin w) * P w := by rw [hsin]
  have hfin_diff : ∀ N : ℕ,
      DifferentiableOn ℂ (fun w ↦ ∏ n ∈ Finset.range N, qProdFactor q n w) Set.univ :=
    fun N ↦ DifferentiableOn.fun_finsetProd fun n _ ↦ by
      unfold qProdFactor
      fun_prop
  have hP_unif := hasProdLocallyUniformlyOn_qProdFactor hq
  have hP_diff : Differentiable ℂ P := fun w ↦
    ((hP_unif.tendstoLocallyUniformlyOn_finsetRange.differentiableOn
      (Eventually.of_forall fun N ↦ by simpa [Finset.prod_fn] using hfin_diff N)
      isOpen_univ).differentiableAt (isOpen_univ.mem_nhds (Set.mem_univ w)))
  have hne : c * (-2 * Complex.I * Complex.sin z) ≠ 0 ∧ P z ≠ 0 := by
    have hθ := hz
    rw [hprod_eq z] at hθ
    exact mul_ne_zero_iff.mp hθ
  have hlog_split : logDeriv τ.thetaOne z = Complex.cot z + logDeriv P z := by
    have hcongr : τ.thetaOne = fun w ↦ (c * (-2 * Complex.I * Complex.sin w)) * P w :=
      funext hprod_eq
    rw [hcongr, logDeriv_fun_mul z hne.1 hne.2 (by fun_prop) (hP_diff z)]
    have hlog_sin : logDeriv (fun w ↦ c * (-2 * Complex.I * Complex.sin w)) z = Complex.cot z := by
      have hc2 : c * (-2 * Complex.I) ≠ 0 := mul_ne_zero hc (by simp [Complex.I_ne_zero])
      rw [show (fun w ↦ c * (-2 * Complex.I * Complex.sin w)) =
          fun w ↦ (c * (-2 * Complex.I)) * Complex.sin w by funext w; ring]
      rw [logDeriv_const_mul _ _ hc2, Complex.logDeriv_sin]
    rw [hlog_sin]
  have hlog_tend :
      Tendsto (fun N : ℕ ↦ logDeriv (fun w ↦ ∏ n ∈ Finset.range N, qProdFactor q n w) z)
        atTop (𝓝 (logDeriv P z)) :=
    Complex.logDeriv_tendsto isOpen_univ (Set.mem_univ z)
      (by simpa [Finset.prod_fn] using hP_unif.tendstoLocallyUniformlyOn_finsetRange)
      (Eventually.of_forall hfin_diff) hne.2
  have hlog_prod : ∀ N : ℕ,
      logDeriv (fun w ↦ ∏ n ∈ Finset.range N, qProdFactor q n w) z =
        ∑ n ∈ Finset.range N,
          4 * (cexp (2 * (π : ℂ) * Complex.I * ((n : ℂ) + 1) * (τ : ℂ)) * Complex.sin (2 * z) /
            (cexp (4 * (π : ℂ) * Complex.I * ((n : ℂ) + 1) * (τ : ℂ)) -
              2 * cexp (2 * (π : ℂ) * Complex.I * ((n : ℂ) + 1) * (τ : ℂ)) * Complex.cos (2 * z) +
              1)) := by
    intro N
    rw [logDeriv_fun_prod
      (fun n _ ↦ qProdFactor_ne_zero_of_thetaOne_ne_zero hz n)
      (fun n _ ↦ by unfold qProdFactor; fun_prop)]
    exact Finset.sum_congr rfl fun n _ ↦ logDeriv_qProdFactor_eq τ z n
  simp_rw [hlog_prod] at hlog_tend
  have hsub : logDeriv τ.thetaOne z - Complex.cot z = logDeriv P z := by
    linear_combination hlog_split
  rw [hsub]
  exact (summable_logDeriv_thetaOne_term τ z).hasSum_iff_tendsto_nat.mpr hlog_tend

/-- Explicit infinite-series identity for the logarithmic derivative of $\theta_1$:
$\frac{\theta_1'(z, \tau)}{\theta_1(z, \tau)}
  = \cot z + 4 \sum_{n=1}^\infty \frac{q^{2n}\sin(2z)}{q^{4n} - 2 q^{2n} \cos(2z) + 1}$. -/
theorem logDeriv_thetaOne_eq_cot_add_tsum (τ : ℍ) {z : ℂ} (hz : τ.thetaOne z ≠ 0) :
    logDeriv τ.thetaOne z = Complex.cot z + 4 * ∑' n : ℕ,
      cexp (2 * (π : ℂ) * Complex.I * ((n : ℂ) + 1) * (τ : ℂ)) * Complex.sin (2 * z) /
        (cexp (4 * (π : ℂ) * Complex.I * ((n : ℂ) + 1) * (τ : ℂ)) -
          2 * cexp (2 * (π : ℂ) * Complex.I * ((n : ℂ) + 1) * (τ : ℂ)) * Complex.cos (2 * z) +
          1) := by
  have hs := hasSum_logDeriv_thetaOne_sub_cot τ hz
  have hsum := hs.tsum_eq
  rw [tsum_mul_left] at hsum
  linear_combination -hsum

/-- Exact logarithmic-derivative bridge from `UpperHalfPlane.thetaOne` to `jacobiTheta₁`:
$\theta_1'(z, \tau) / \theta_1(z, \tau) = \theta_1'(z \mid \tau) / \theta_1(z \mid \tau)$. -/
theorem logDeriv_thetaOne_eq_logDeriv_jacobiTheta₁ (τ : ℍ) (z : ℂ) :
    logDeriv τ.thetaOne z = logDeriv (fun w ↦ jacobiTheta₁ w (τ : ℂ)) z := by
  rw [show τ.thetaOne = fun w ↦ jacobiTheta₁ w (τ : ℂ) from funext (thetaOne_eq_jacobiTheta₁ τ)]

/-- Fourier series expansion of the logarithmic derivative along the shifted strip
$|\mathrm{Im}\,z| < \pi\,\mathrm{Im}\,\tau / 2$, bridged from `LogDeriv`:
$\frac{\theta_1'(z + \pi\tau/2, \tau)}{\theta_1(z + \pi\tau/2, \tau)}
  = -i + 4 \sum_{n=0}^\infty
    \frac{e^{(n+1)\pi i \tau}}{1 - e^{2(n+1)\pi i \tau}} \sin(2(n+1)z)$. -/
theorem logDeriv_thetaOne_add_pi_mul_tau_div_two (τ : ℍ) {z : ℂ}
    (hz : |z.im| < π * (τ : ℂ).im / 2) :
    logDeriv τ.thetaOne (z + (π : ℂ) * (τ : ℂ) / 2) =
      -Complex.I + 4 * ∑' n : ℕ,
        cexp ((π : ℂ) * Complex.I * (τ : ℂ)) ^ (n + 1) /
          (1 - cexp (2 * (π : ℂ) * Complex.I * (τ : ℂ)) ^ (n + 1)) *
          Complex.sin (2 * (n + 1 : ℂ) * z) := by
  rw [logDeriv_thetaOne_eq_logDeriv_jacobiTheta₁,
    logDeriv_jacobiTheta₁_add_pi_mul_tau_div_two τ.im_pos hz]

/-! ### 2. Hyperbolic Specialization and Vertical-Strip Positivity -/

/-- Pure imaginarity of $\theta_1'(iy - \pi/2, \tau) / \theta_1(iy - \pi/2, \tau)$ for $y \in
\mathbb{R}$ and purely imaginary modular parameter $\tau$ ($\mathrm{Re}\,\tau = 0$). -/
theorem logDeriv_thetaOne_imag_pure_imag {τ : ℍ} (hτ : (τ : ℂ).re = 0) (y : ℝ) :
    (logDeriv τ.thetaOne (Complex.I * (y : ℂ) - (π : ℂ) / 2)).re = 0 := by
  have him : ∀ t : ℝ, (τ.thetaOne (Complex.I * (t : ℂ) - (π : ℂ) / 2)).im = 0 := by
    intro t
    have hconj := thetaOne_conj_of_re_eq_zero hτ (Complex.I * (t : ℂ) - (π : ℂ) / 2)
    have hstar : star (Complex.I * (t : ℂ) - (π : ℂ) / 2) =
        -(Complex.I * (t : ℂ) - (π : ℂ) / 2) - (π : ℂ) := by
      simp only [Complex.star_def, map_sub, map_mul, Complex.conj_I, Complex.conj_ofReal,
        map_div₀, map_ofNat]
      ring
    rw [hstar, show -(Complex.I * (t : ℂ) - (π : ℂ) / 2) - (π : ℂ) =
        -((Complex.I * (t : ℂ) - (π : ℂ) / 2) + (π : ℂ)) by ring, thetaOne_neg, thetaOne_add_pi,
      neg_neg] at hconj
    exact Complex.conj_eq_iff_im.mp (by simpa [Complex.star_def] using hconj)
  have hreal_val : ∀ t : ℝ,
      τ.thetaOne (Complex.I * (t : ℂ) - (π : ℂ) / 2) =
        ((τ.thetaOne (Complex.I * (t : ℂ) - (π : ℂ) / 2)).re : ℂ) := fun t ↦
    Complex.ext rfl (by simp [him t])
  have hd_c : HasDerivAt (fun t : ℝ ↦ τ.thetaOne (Complex.I * (t : ℂ) - (π : ℂ) / 2))
      (deriv τ.thetaOne (Complex.I * (y : ℂ) - (π : ℂ) / 2) * Complex.I) y := by
    have hlin : HasDerivAt (fun t : ℝ ↦ Complex.I * (t : ℂ) - (π : ℂ) / 2) (Complex.I * 1) y := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := y)).const_mul Complex.I).sub_const
        ((π : ℂ) / 2)
    simpa only [mul_one, Function.comp_def] using
      (differentiable_thetaOne τ (Complex.I * (y : ℂ) - (π : ℂ) / 2)).hasDerivAt.comp y hlin
  have hd_re : HasDerivAt (fun t : ℝ ↦ (τ.thetaOne (Complex.I * (t : ℂ) - (π : ℂ) / 2)).re)
      ((deriv τ.thetaOne (Complex.I * (y : ℂ) - (π : ℂ) / 2) * Complex.I).re) y :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt y hd_c
  have hd_c2 :
      HasDerivAt (fun t : ℝ ↦ ((τ.thetaOne (Complex.I * (t : ℂ) - (π : ℂ) / 2)).re : ℂ))
        (((deriv τ.thetaOne (Complex.I * (y : ℂ) - (π : ℂ) / 2) * Complex.I).re : ℝ) : ℂ) y :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y hd_re
  have hderiv_im : (deriv τ.thetaOne (Complex.I * (y : ℂ) - (π : ℂ) / 2) * Complex.I).im = 0 := by
    have hfun : (fun t : ℝ ↦ ((τ.thetaOne (Complex.I * (t : ℂ) - (π : ℂ) / 2)).re : ℂ)) =
        (fun t : ℝ ↦ τ.thetaOne (Complex.I * (t : ℂ) - (π : ℂ) / 2)) :=
      funext fun t ↦ (hreal_val t).symm
    have heq := hd_c.unique (hfun ▸ hd_c2)
    exact (congrArg Complex.im heq).trans (by simp)
  have hderiv_re0 : (deriv τ.thetaOne (Complex.I * (y : ℂ) - (π : ℂ) / 2)).re = 0 := by
    simpa using hderiv_im
  have hval_r : τ.thetaOne (Complex.I * (y : ℂ) - (π : ℂ) / 2) =
      ((τ.thetaOne (Complex.I * (y : ℂ) - (π : ℂ) / 2)).re : ℂ) := hreal_val y
  rw [logDeriv_apply, hval_r, Complex.div_ofReal_re, hderiv_re0, zero_div]

/-- Hyperbolic series expansion along $z = iy - \pi/2$ for $\tau = it$ ($t > 0$):
$\frac{\theta_1'(iy - \pi/2, it)}{\theta_1(iy - \pi/2, it)}
  = -i \tanh y - 4i \sum_{n=1}^\infty
    \frac{e^{-2\pi n t}\sinh(2y)}{e^{-4\pi n t} + 2 e^{-2\pi n t}\cosh(2y) + 1}$. -/
theorem logDeriv_thetaOne_imag_eq_neg_I_mul_tanh_add {t : ℝ} (ht : 0 < t) (y : ℝ) :
    logDeriv (imagAxis t ht).thetaOne (Complex.I * (y : ℂ) - (π : ℂ) / 2) =
      -Complex.I * ((Real.tanh y : ℂ) + 4 * ∑' n : ℕ,
        ((Real.exp (-2 * Real.pi * ((n : ℝ) + 1) * t) * Real.sinh (2 * y) /
          (Real.exp (-4 * Real.pi * ((n : ℝ) + 1) * t) +
            2 * Real.exp (-2 * Real.pi * ((n : ℝ) + 1) * t) * Real.cosh (2 * y) + 1) :
          ℝ) : ℂ)) := by
  have hz : (imagAxis t ht).thetaOne (Complex.I * (y : ℂ) - (π : ℂ) / 2) ≠ 0 :=
    thetaOne_imag_sub_pi_div_two_ne_zero (re_imagAxis t ht) y
  rw [logDeriv_thetaOne_eq_cot_add_tsum (imagAxis t ht) hz]
  have hcot : Complex.cot (Complex.I * (y : ℂ) - (π : ℂ) / 2) = -Complex.I * (Real.tanh y : ℂ) := by
    rw [Complex.cot, Complex.cos_sub_pi_div_two, Complex.sin_sub_pi_div_two,
      show Complex.I * (y : ℂ) = (y : ℂ) * Complex.I by ring,
      Complex.sin_mul_I, Complex.cos_mul_I, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh,
      Real.tanh_eq_sinh_div_cosh]
    have hch : (Real.cosh y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.cosh_pos y).ne'
    push_cast
    field_simp [hch]
  have hsin2 : Complex.sin (2 * (Complex.I * (y : ℂ) - (π : ℂ) / 2)) =
      -Complex.I * (Real.sinh (2 * y) : ℂ) := by
    rw [show 2 * (Complex.I * (y : ℂ) - (π : ℂ) / 2) = 2 * (y : ℂ) * Complex.I - (π : ℂ) by ring,
      Complex.sin_sub_pi,
      show 2 * (y : ℂ) * Complex.I = ((2 * y : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.sin_mul_I, ← Complex.ofReal_sinh]
    ring
  have hcos2 : Complex.cos (2 * (Complex.I * (y : ℂ) - (π : ℂ) / 2)) =
      -(Real.cosh (2 * y) : ℂ) := by
    rw [show 2 * (Complex.I * (y : ℂ) - (π : ℂ) / 2) = 2 * (y : ℂ) * Complex.I - (π : ℂ) by ring,
      Complex.cos_sub_pi,
      show 2 * (y : ℂ) * Complex.I = ((2 * y : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.cos_mul_I, ← Complex.ofReal_cosh]
  have hterm : ∀ n : ℕ,
      cexp (2 * (π : ℂ) * Complex.I * ((n : ℂ) + 1) * (imagAxis t ht : ℂ)) *
          Complex.sin (2 * (Complex.I * (y : ℂ) - (π : ℂ) / 2)) /
        (cexp (4 * (π : ℂ) * Complex.I * ((n : ℂ) + 1) * (imagAxis t ht : ℂ)) -
          2 * cexp (2 * (π : ℂ) * Complex.I * ((n : ℂ) + 1) * (imagAxis t ht : ℂ)) *
            Complex.cos (2 * (Complex.I * (y : ℂ) - (π : ℂ) / 2)) + 1) =
      -Complex.I * ((Real.exp (-2 * Real.pi * ((n : ℝ) + 1) * t) * Real.sinh (2 * y) /
          (Real.exp (-4 * Real.pi * ((n : ℝ) + 1) * t) +
            2 * Real.exp (-2 * Real.pi * ((n : ℝ) + 1) * t) * Real.cosh (2 * y) + 1) : ℝ) : ℂ) := by
    intro n
    have hq1 : cexp (2 * (π : ℂ) * Complex.I * ((n : ℂ) + 1) * (imagAxis t ht : ℂ)) =
        (Real.exp (-2 * Real.pi * ((n : ℝ) + 1) * t) : ℂ) := by
      have hexp : 2 * (π : ℂ) * Complex.I * ((n : ℂ) + 1) * (imagAxis t ht : ℂ) =
          ((-2 * Real.pi * ((n : ℝ) + 1) * t : ℝ) : ℂ) := by
        rw [coe_imagAxis]; push_cast; ring_nf; rw [Complex.I_sq]; ring
      rw [hexp, Complex.ofReal_exp]
    have hq2 : cexp (4 * (π : ℂ) * Complex.I * ((n : ℂ) + 1) * (imagAxis t ht : ℂ)) =
        (Real.exp (-4 * Real.pi * ((n : ℝ) + 1) * t) : ℂ) := by
      have hexp : 4 * (π : ℂ) * Complex.I * ((n : ℂ) + 1) * (imagAxis t ht : ℂ) =
          ((-4 * Real.pi * ((n : ℝ) + 1) * t : ℝ) : ℂ) := by
        rw [coe_imagAxis]; push_cast; ring_nf; rw [Complex.I_sq]; ring
      rw [hexp, Complex.ofReal_exp]
    rw [hq1, hq2, hsin2, hcos2]
    push_cast
    ring
  rw [hcot, tsum_congr hterm, tsum_mul_left]
  ring

/-- Strict positivity of the real part of the logarithmic derivative along vertical strips:
for every $t > 0$, every $u \in (0, \pi/2)$, and every $v \in \mathbb{R}$,
$\mathrm{Re}\!\left(\frac{\theta_1'(u + iv, it)}{\theta_1(u + iv, it)}\right) > 0$. -/
theorem re_logDeriv_thetaOne_pos {t : ℝ} (ht : 0 < t) {u v : ℝ} (hu0 : 0 < u)
    (hu_lt : u < π / 2) :
    0 < (logDeriv (imagAxis t ht).thetaOne ((u : ℂ) + Complex.I * (v : ℂ))).re := by
  set τ : ℍ := imagAxis t ht
  set z : ℂ := (u : ℂ) + Complex.I * (v : ℂ)
  have hz : τ.thetaOne z ≠ 0 :=
    thetaOne_imagAxis_ne_zero_of_mem_Ioo ht hu0 (hu_lt.trans (half_lt_self Real.pi_pos))
  have hs := (hasSum_logDeriv_thetaOne_sub_cot τ hz).map Complex.reCLM (by fun_prop)
  have hre_split : (logDeriv τ.thetaOne z).re = (Complex.cot z).re + ∑' n : ℕ,
      (4 * (cexp (2 * (π : ℂ) * Complex.I * ((n : ℂ) + 1) * (τ : ℂ)) * Complex.sin (2 * z) /
        (cexp (4 * (π : ℂ) * Complex.I * ((n : ℂ) + 1) * (τ : ℂ)) -
          2 * cexp (2 * (π : ℂ) * Complex.I * ((n : ℂ) + 1) * (τ : ℂ)) * Complex.cos (2 * z) +
          1))).re := by
    have hsum := hs.tsum_eq
    simp only [Function.comp_apply, Complex.reCLM_apply, Complex.sub_re] at hsum
    linarith
  have hsin2u : 0 < Real.sin (2 * u) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcot_pos : 0 < (Complex.cot z).re := by
    set w : ℂ := cexp (2 * Complex.I * z)
    have hw_eq : w = (Real.exp (-2 * v) : ℂ) *
        ((Real.cos (2 * u) : ℂ) + Complex.I * (Real.sin (2 * u) : ℂ)) := by
      have hexp : 2 * Complex.I * z = ((-2 * v : ℝ) : ℂ) + ((2 * u : ℝ) : ℂ) * Complex.I := by
        simp only [z]; push_cast; ring_nf; rw [Complex.I_sq]; ring
      rw [show w = cexp (2 * Complex.I * z) from rfl, hexp, Complex.exp_add, Complex.ofReal_exp,
        Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
      ring
    have hw_im : 0 < w.im := by
      rw [hw_eq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
        Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im]
      linarith [mul_pos (Real.exp_pos (-2 * v)) hsin2u]
    have hw_ne : 1 - w ≠ 0 := by
      intro h0
      have him0 := congrArg Complex.im (sub_eq_zero.mp h0)
      simp at him0
      linarith
    have hcot_eq : Complex.cot z =
        ((-Complex.I * (w + 1)) * star (1 - w)) / ((Complex.normSq (1 - w) : ℝ) : ℂ) := by
      rw [Complex.cot_eq_exp_ratio]
      have hmul : (1 - w) * star (1 - w) = ((Complex.normSq (1 - w) : ℝ) : ℂ) := by
        rw [Complex.normSq_eq_conj_mul_self, Complex.star_def, mul_comm]
      have hstar_ne : star (1 - w) ≠ 0 := star_ne_zero.mpr hw_ne
      rw [← hmul]
      change (w + 1) / (Complex.I * (1 - w)) = _
      field_simp [Complex.I_ne_zero, hw_ne, hstar_ne]
      ring_nf; rw [Complex.I_sq]; ring
    have hnum_re : ((-Complex.I * (w + 1)) * star (1 - w)).re = 2 * w.im := by
      simp [Complex.mul_re]
      ring
    rw [hcot_eq, Complex.div_ofReal_re, hnum_re]
    exact div_pos (by linarith) (Complex.normSq_pos.mpr hw_ne)
  have hterm_nn : ∀ n : ℕ, 0 ≤
      (4 * (cexp (2 * (π : ℂ) * Complex.I * ((n : ℂ) + 1) * (τ : ℂ)) * Complex.sin (2 * z) /
        (cexp (4 * (π : ℂ) * Complex.I * ((n : ℂ) + 1) * (τ : ℂ)) -
          2 * cexp (2 * (π : ℂ) * Complex.I * ((n : ℂ) + 1) * (τ : ℂ)) * Complex.cos (2 * z) +
          1))).re := by
    intro n
    set Q : ℝ := Real.exp (-2 * Real.pi * ((n : ℝ) + 1) * t)
    have hQ : 0 < Q := Real.exp_pos _
    have hq1 : cexp (2 * (π : ℂ) * Complex.I * ((n : ℂ) + 1) * (τ : ℂ)) = (Q : ℂ) := by
      have hexp : 2 * (π : ℂ) * Complex.I * ((n : ℂ) + 1) * (τ : ℂ) =
          ((-2 * Real.pi * ((n : ℝ) + 1) * t : ℝ) : ℂ) := by
        rw [show (τ : ℂ) = Complex.I * t from coe_imagAxis t ht]
        push_cast; ring_nf; rw [Complex.I_sq]; ring
      rw [hexp, Complex.ofReal_exp]
    have hq2 : cexp (4 * (π : ℂ) * Complex.I * ((n : ℂ) + 1) * (τ : ℂ)) = (Q : ℂ) ^ 2 := by
      rw [show 4 * (π : ℂ) * Complex.I * ((n : ℂ) + 1) * (τ : ℂ) =
          ((2 : ℕ) : ℂ) * (2 * (π : ℂ) * Complex.I * ((n : ℂ) + 1) * (τ : ℂ)) by push_cast; ring,
        Complex.exp_natCast_mul, hq1]
    set a : ℂ := (Q : ℂ) * cexp (2 * Complex.I * z)
    set b : ℂ := (Q : ℂ) * cexp (-2 * Complex.I * z)
    have hqfac : qProdFactor (cexp (2 * (π : ℂ) * Complex.I * (τ : ℂ))) n z =
        (1 - a) * (1 - b) := by
      unfold qProdFactor
      have hp : cexp (2 * (π : ℂ) * Complex.I * (τ : ℂ)) ^ (n + 1) = (Q : ℂ) := by
        rw [← Complex.exp_natCast_mul]
        calc cexp (((n + 1 : ℕ) : ℂ) * (2 * (π : ℂ) * Complex.I * (τ : ℂ)))
            = cexp (2 * (π : ℂ) * Complex.I * ((n : ℂ) + 1) * (τ : ℂ)) := by
                congr 1; push_cast; ring
          _ = (Q : ℂ) := hq1
      rw [hp]
    have hfac_ne : (1 - a) * (1 - b) ≠ 0 := by
      rw [← hqfac]
      exact qProdFactor_ne_zero_of_thetaOne_ne_zero hz n
    have ha_ne : 1 - a ≠ 0 := left_ne_zero_of_mul hfac_ne
    have hb_ne : 1 - b ≠ 0 := right_ne_zero_of_mul hfac_ne
    have hsplit_term :
        4 * (cexp (2 * (π : ℂ) * Complex.I * ((n : ℂ) + 1) * (τ : ℂ)) * Complex.sin (2 * z) /
          (cexp (4 * (π : ℂ) * Complex.I * ((n : ℂ) + 1) * (τ : ℂ)) -
            2 * cexp (2 * (π : ℂ) * Complex.I * ((n : ℂ) + 1) * (τ : ℂ)) * Complex.cos (2 * z) +
            1)) =
        (-2 * Complex.I * a / (1 - a)) + (2 * Complex.I * b / (1 - b)) := by
      set w : ℂ := cexp (2 * Complex.I * z)
      have hw0 : w ≠ 0 := Complex.exp_ne_zero _
      have hw_neg : cexp (-2 * Complex.I * z) = w⁻¹ := by
        rw [show -2 * Complex.I * z = -(2 * Complex.I * z) by ring, Complex.exp_neg]
      have hb_w : b = (Q : ℂ) * w⁻¹ := by rw [← hw_neg]
      have ha_ne' : 1 - (Q : ℂ) * w ≠ 0 := ha_ne
      have hb_ne' : 1 - (Q : ℂ) * w⁻¹ ≠ 0 := by simpa [hb_w] using hb_ne
      rw [hq1, hq2, Complex.sin, Complex.cos,
        show 2 * z * Complex.I = 2 * Complex.I * z by ring,
        show -(2 * z) * Complex.I = -2 * Complex.I * z by ring,
        show cexp (2 * Complex.I * z) = w from rfl, hw_neg, show a = (Q : ℂ) * w from rfl, hb_w]
      have hden : (Q : ℂ) ^ 2 - 2 * (Q : ℂ) * ((w + w⁻¹) / 2) + 1 =
          (1 - (Q : ℂ) * w) * (1 - (Q : ℂ) * w⁻¹) := by
        field_simp [hw0]; ring
      have hwQ : w - (Q : ℂ) ≠ 0 := by
        intro h
        apply hb_ne'
        rw [← sub_eq_zero.mp h, mul_inv_cancel₀ hw0, sub_self]
      have hQw : -(Q : ℂ) + w ≠ 0 := fun h ↦ hwQ (by linear_combination h)
      rw [hden]
      field_simp [Complex.I_ne_zero, hw0, ha_ne', hb_ne', hwQ, hQw]
      ring
    have ha_re : 0 < (-2 * Complex.I * a / (1 - a)).re := by
      have ha_im : 0 < a.im := by
        have hexp : 2 * Complex.I * z =
            ((-2 * v : ℝ) : ℂ) + ((2 * u : ℝ) : ℂ) * Complex.I := by
          simp only [z]
          push_cast
          linear_combination 2 * (v : ℂ) * Complex.I_sq
        have ha_eq : a = ((Q * Real.exp (-2 * v) : ℝ) : ℂ) *
            ((Real.cos (2 * u) : ℂ) + Complex.I * (Real.sin (2 * u) : ℂ)) := by
          calc a = (Q : ℂ) * (cexp ((-2 * v : ℝ) : ℂ) * cexp (((2 * u : ℝ) : ℂ) * Complex.I)) := by
                rw [show a = (Q : ℂ) * cexp (2 * Complex.I * z) from rfl, hexp, Complex.exp_add]
            _ = (Q : ℂ) * ((Real.exp (-2 * v) : ℂ) *
                  ((Real.cos (2 * u) : ℂ) + Complex.I * (Real.sin (2 * u) : ℂ))) := by
                rw [← Complex.ofReal_exp (-2 * v), Complex.exp_mul_I,
                  ← Complex.ofReal_cos (2 * u), ← Complex.ofReal_sin (2 * u)]
                ring
            _ = _ := by rw [Complex.ofReal_mul Q (Real.exp (-2 * v))]; ring
        rw [ha_eq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
          Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
          Complex.ofReal_im]
        linarith [mul_pos (mul_pos hQ (Real.exp_pos (-2 * v))) hsin2u]
      have hdiv_eq : -2 * Complex.I * a / (1 - a) =
          ((-2 * Complex.I * a) * star (1 - a)) / ((Complex.normSq (1 - a) : ℝ) : ℂ) := by
        have hmul : (1 - a) * star (1 - a) = ((Complex.normSq (1 - a) : ℝ) : ℂ) := by
          rw [Complex.normSq_eq_conj_mul_self, Complex.star_def, mul_comm]
        rw [← mul_div_mul_right (-2 * Complex.I * a) (1 - a) (star_ne_zero.mpr ha_ne), hmul]
      have hnum : ((-2 * Complex.I * a) * star (1 - a)).re = 2 * a.im := by
        simp [Complex.mul_re]
        ring
      rw [hdiv_eq, Complex.div_ofReal_re, hnum]
      exact div_pos (by linarith) (Complex.normSq_pos.mpr ha_ne)
    have hb_re : 0 < (2 * Complex.I * b / (1 - b)).re := by
      have hb_im : b.im < 0 := by
        have hexp : -2 * Complex.I * z =
            ((2 * v : ℝ) : ℂ) + ((-2 * u : ℝ) : ℂ) * Complex.I := by
          simp only [z]
          push_cast
          linear_combination -2 * (v : ℂ) * Complex.I_sq
        have hb_eq : b = ((Q * Real.exp (2 * v) : ℝ) : ℂ) *
            ((Real.cos (2 * u) : ℂ) - Complex.I * (Real.sin (2 * u) : ℂ)) := by
          calc b = (Q : ℂ) * (cexp ((2 * v : ℝ) : ℂ) * cexp (((-2 * u : ℝ) : ℂ) * Complex.I)) := by
                rw [show b = (Q : ℂ) * cexp (-2 * Complex.I * z) from rfl, hexp, Complex.exp_add]
            _ = (Q : ℂ) * ((Real.exp (2 * v) : ℂ) *
                  ((Real.cos (2 * u) : ℂ) - Complex.I * (Real.sin (2 * u) : ℂ))) := by
                rw [← Complex.ofReal_exp (2 * v), Complex.exp_mul_I, ← Complex.ofReal_cos (-2 * u),
                  ← Complex.ofReal_sin (-2 * u), show (-2 * u : ℝ) = -(2 * u) by ring,
                  Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
                ring
            _ = _ := by rw [Complex.ofReal_mul Q (Real.exp (2 * v))]; ring
        rw [hb_eq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im,
          Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
          Complex.ofReal_im]
        linarith [mul_pos (mul_pos hQ (Real.exp_pos (2 * v))) hsin2u]
      have hdiv_eq : 2 * Complex.I * b / (1 - b) =
          ((2 * Complex.I * b) * star (1 - b)) / ((Complex.normSq (1 - b) : ℝ) : ℂ) := by
        have hmul : (1 - b) * star (1 - b) = ((Complex.normSq (1 - b) : ℝ) : ℂ) := by
          rw [Complex.normSq_eq_conj_mul_self, Complex.star_def, mul_comm]
        rw [← mul_div_mul_right (2 * Complex.I * b) (1 - b) (star_ne_zero.mpr hb_ne), hmul]
      have hnum : ((2 * Complex.I * b) * star (1 - b)).re = -(2 * b.im) := by
        simp [Complex.mul_re]
        ring
      rw [hdiv_eq, Complex.div_ofReal_re, hnum]
      exact div_pos (by linarith) (Complex.normSq_pos.mpr hb_ne)
    rw [hsplit_term, Complex.add_re]
    linarith
  rw [hre_split]
  exact add_pos_of_pos_of_nonneg hcot_pos (tsum_nonneg hterm_nn)

/-! ### 3. Real-Axis Logarithmic Derivative of $\theta_4$ -/

private lemma summable_thetaFour_logDeriv_piece {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (u : ℂ) (hu : ‖u‖ = 1) :
    Summable fun n : ℕ ↦ 2 * Complex.I * ((r : ℂ) ^ (2 * n + 1) * u /
      (1 - (r : ℂ) ^ (2 * n + 1) * u)) := by
  have hden : ∀ n : ℕ, 1 - r ≤ ‖1 - (r : ℂ) ^ (2 * n + 1) * u‖ := fun n ↦ by
    have hnorm : ‖(r : ℂ) ^ (2 * n + 1) * u‖ ≤ r := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le, hu, mul_one]
      calc r ^ (2 * n + 1) = r ^ (2 * n) * r := by rw [pow_succ]
        _ ≤ 1 * r := by gcongr; exact pow_le_one₀ hr0.le hr1.le
        _ = r := one_mul r
    have htr := norm_sub_norm_le (1 : ℂ) ((r : ℂ) ^ (2 * n + 1) * u)
    rw [norm_one] at htr
    linarith
  have hr2 : 0 ≤ r ^ 2 := sq_nonneg r
  have hr2_lt : r ^ 2 < 1 := by nlinarith
  refine ((summable_geometric_of_lt_one hr2 hr2_lt).mul_left (2 * r / (1 - r))).of_norm_bounded
    fun n ↦ ?_
  have hd_pos : 0 < ‖1 - (r : ℂ) ^ (2 * n + 1) * u‖ := lt_of_lt_of_le (sub_pos.mpr hr1) (hden n)
  rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, norm_div, norm_mul,
    norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le, hu, mul_one]
  calc 2 * (r ^ (2 * n + 1) / ‖1 - (r : ℂ) ^ (2 * n + 1) * u‖)
      ≤ 2 * (r ^ (2 * n + 1) / (1 - r)) := by gcongr; exact hden n
    _ = 2 * r / (1 - r) * (r ^ 2) ^ n := by
          rw [pow_add, pow_one, pow_mul]; ring

/-- Explicit hyperbolic-trigonometric series for the logarithmic derivative of $\theta_4(y, it)$
for $t > 0$ and $y \in \mathbb{R}$:
$\frac{\theta_4'(y, it)}{\theta_4(y, it)}
  = 4 \sin(2y) \sum_{n=0}^\infty
    \frac{e^{-(2n+1)\pi t}}{1 - 2 e^{-(2n+1)\pi t}\cos(2y) + e^{-(4n+2)\pi t}}$. -/
theorem logDeriv_thetaFour_imag_eq_tsum {t : ℝ} (ht : 0 < t) (y : ℝ) :
    logDeriv (imagAxis t ht).thetaFour (y : ℂ) =
      ((4 * Real.sin (2 * y) * ∑' n : ℕ,
        Real.exp (-((2 * (n : ℝ) + 1) * Real.pi * t)) /
          (1 - 2 * Real.exp (-((2 * (n : ℝ) + 1) * Real.pi * t)) * Real.cos (2 * y) +
            Real.exp (-2 * ((2 * (n : ℝ) + 1) * Real.pi * t))) : ℝ) : ℂ) := by
  set τ : ℍ := imagAxis t ht
  set r : ℝ := Real.exp (-Real.pi * t)
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
  have hrC_exp : (r : ℂ) = cexp ((-Real.pi * t : ℝ) : ℂ) := by rw [Complex.ofReal_exp]
  set w₀ : ℂ := (y : ℂ) - (π : ℂ) * (τ : ℂ) / 2
  have hθ4_ne : τ.thetaFour (y : ℂ) ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    rw [Complex.zero_re] at hre
    linarith [(thetaFour_real_pos ht y).1]
  have hw₀_ne : τ.thetaOne w₀ ≠ 0 := by
    rw [thetaOne_eq_thetaFour_shift, show w₀ + (π : ℂ) * (τ : ℂ) / 2 = (y : ℂ) by ring]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.exp_ne_zero _))
      hθ4_ne
  have hshift_log : logDeriv τ.thetaOne w₀ = Complex.I + logDeriv τ.thetaFour (y : ℂ) := by
    set g : ℂ → ℂ := fun w ↦ -Complex.I * cexp (Complex.I * w + (π : ℂ) * Complex.I * (τ : ℂ) / 4)
    set h : ℂ → ℂ := fun w ↦ τ.thetaFour (w + (π : ℂ) * (τ : ℂ) / 2)
    have hfun : τ.thetaOne = g * h := funext fun w ↦ thetaOne_eq_thetaFour_shift τ w
    have hg0 : g w₀ ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.exp_ne_zero _)
    have hy_eq : w₀ + (π : ℂ) * (τ : ℂ) / 2 = (y : ℂ) := by ring
    have hh0 : h w₀ ≠ 0 := by simpa only [h, hy_eq] using hθ4_ne
    have hgd : HasDerivAt g (Complex.I * g w₀) w₀ := by
      have hlin : HasDerivAt (fun w : ℂ ↦ Complex.I * w + (π : ℂ) * Complex.I * (τ : ℂ) / 4)
          Complex.I w₀ := by
        simpa using ((hasDerivAt_id w₀).const_mul Complex.I).add_const
          ((π : ℂ) * Complex.I * (τ : ℂ) / 4)
      convert hlin.cexp.const_mul (-Complex.I) using 1
      simp only [g]; ring
    have hlg : logDeriv g w₀ = Complex.I := by
      rw [logDeriv_apply, hgd.deriv, mul_div_cancel_right₀ _ hg0]
    have hlh : logDeriv h w₀ = logDeriv τ.thetaFour (y : ℂ) := by
      have hadd : HasDerivAt (fun w : ℂ ↦ w + (π : ℂ) * (τ : ℂ) / 2) 1 w₀ :=
        (hasDerivAt_id' w₀).add_const ((π : ℂ) * (τ : ℂ) / 2)
      have hd : HasDerivAt h (deriv τ.thetaFour (y : ℂ)) w₀ := by
        have hcomp := (differentiable_thetaFour τ (w₀ + (π : ℂ) * (τ : ℂ) / 2)).hasDerivAt.comp
          w₀ hadd
        rw [hy_eq, mul_one] at hcomp
        exact hcomp
      rw [logDeriv_apply, logDeriv_apply, hd.deriv]
      simp [h, hy_eq]
    have hg_diff : DifferentiableAt ℂ g w₀ := by unfold g; fun_prop
    have hh_diff : DifferentiableAt ℂ h w₀ :=
      (differentiable_thetaFour τ _).comp w₀ (differentiableAt_id.add_const _)
    rw [hfun, logDeriv_mul w₀ hg0 hh0 hg_diff hh_diff, hlg, hlh]
  set u : ℂ := cexp (2 * Complex.I * (y : ℂ))
  set u' : ℂ := cexp (-2 * Complex.I * (y : ℂ))
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u]
    rw [show 2 * Complex.I * (y : ℂ) = ((2 * y : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hu'_norm : ‖u'‖ = 1 := by
    dsimp only [u']
    rw [show -2 * Complex.I * (y : ℂ) = ((-2 * y : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have huu' : u * u' = 1 := by
    rw [← Complex.exp_add, show 2 * Complex.I * (y : ℂ) + -2 * Complex.I * (y : ℂ) = 0 by ring,
      Complex.exp_zero]
  have hr_exp : cexp ((π : ℂ) * (t : ℂ)) = (r : ℂ)⁻¹ := by
    rw [hrC_exp, ← Complex.exp_neg]
    congr 1; push_cast; ring
  have hw_exp : cexp (2 * Complex.I * w₀) = (r : ℂ)⁻¹ * u := by
    have hexp : 2 * Complex.I * w₀ = (π : ℂ) * (t : ℂ) + 2 * Complex.I * (y : ℂ) := by
      simp only [w₀, τ, coe_imagAxis]
      ring_nf; rw [Complex.I_sq]; ring
    rw [hexp, Complex.exp_add, hr_exp]
  have h1r_ne : ∀ n : ℕ, 1 - (r : ℂ) ^ (2 * n + 1) * u ≠ 0 ∧
      1 - (r : ℂ) ^ (2 * n + 1) * u' ≠ 0 := fun n ↦ by
    have hlt : ‖(r : ℂ) ^ (2 * n + 1)‖ < 1 := by
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le]
      exact pow_lt_one₀ hr0.le hr1 (by omega)
    constructor <;> intro h0
    · have := congrArg norm (sub_eq_zero.mp h0)
      rw [norm_one, norm_mul, hu_norm, mul_one] at this; linarith
    · have := congrArg norm (sub_eq_zero.mp h0)
      rw [norm_one, norm_mul, hu'_norm, mul_one] at this; linarith
  let f : ℕ → ℂ := fun n ↦ -2 * Complex.I * ((r : ℂ) ^ (2 * n + 1) * u /
    (1 - (r : ℂ) ^ (2 * n + 1) * u))
  let g : ℕ → ℂ := fun n ↦ 2 * Complex.I * ((r : ℂ) ^ (2 * n + 1) * u' /
    (1 - (r : ℂ) ^ (2 * n + 1) * u'))
  have hf_sum : Summable f :=
    (summable_thetaFour_logDeriv_piece hr0 hr1 u hu_norm).neg.congr fun n ↦ by
      simp only [f]; ring
  have hg_sum : Summable g := summable_thetaFour_logDeriv_piece hr0 hr1 u' hu'_norm
  have hcot_eq : Complex.cot w₀ - Complex.I = g 0 := by
    have h1w : 1 - (r : ℂ)⁻¹ * u ≠ 0 := by
      intro h0
      have h10 : 1 - (r : ℂ) ^ (2 * 0 + 1) * u' = 0 := by
        simp only [mul_zero, zero_add, pow_one]
        have h2 : (r : ℂ) * u' - u * u' = 0 := by
          calc (r : ℂ) * u' - u * u'
              = (r : ℂ) * u' - ((r : ℂ) * (r : ℂ)⁻¹) * (u * u') := by
                rw [mul_inv_cancel₀ hrC, one_mul]
            _ = (r : ℂ) * u' * (1 - (r : ℂ)⁻¹ * u) := by ring
            _ = 0 := by rw [h0, mul_zero]
        rw [huu'] at h2
        linear_combination -h2
      exact (h1r_ne 0).2 h10
    have hru : (r : ℂ) - u ≠ 0 := fun h ↦
      h1w (by rw [← sub_eq_zero.mp h, inv_mul_cancel₀ hrC, sub_self])
    have hg0_ne : 1 - (r : ℂ) ^ (2 * 0 + 1) * u' ≠ 0 := (h1r_ne 0).2
    rw [Complex.cot_eq_exp_ratio, hw_exp]
    simp only [g, pow_one, mul_zero, zero_add] at hg0_ne ⊢
    have hlhs : ((r : ℂ)⁻¹ * u + 1) / (Complex.I * (1 - (r : ℂ)⁻¹ * u)) =
        (u + (r : ℂ)) / (Complex.I * ((r : ℂ) - u)) := by
      field_simp [hrC]
    change ((r : ℂ)⁻¹ * u + 1) / (Complex.I * (1 - (r : ℂ)⁻¹ * u)) - Complex.I =
      2 * Complex.I * ((r : ℂ) * u' / (1 - (r : ℂ) * u'))
    rw [hlhs]
    field_simp [Complex.I_ne_zero, hru, hg0_ne]
    calc (u + (r : ℂ) - Complex.I ^ 2 * ((r : ℂ) - u)) * (1 - (r : ℂ) * u')
        = 2 * (r : ℂ) - 2 * (r : ℂ) ^ 2 * u' := by rw [Complex.I_sq]; ring
      _ = 2 * Complex.I ^ 2 * (r : ℂ) * u' * ((r : ℂ) - u) := by
          rw [Complex.I_sq]
          calc 2 * (r : ℂ) - 2 * (r : ℂ) ^ 2 * u'
              = 2 * (r : ℂ) * (u * u') - 2 * (r : ℂ) ^ 2 * u' := by rw [huu', mul_one]
            _ = _ := by ring
      _ = _ := by ring
  have hterm : ∀ n : ℕ,
      4 * (cexp (2 * (π : ℂ) * Complex.I * ((n : ℂ) + 1) * (τ : ℂ)) * Complex.sin (2 * w₀) /
        (cexp (4 * (π : ℂ) * Complex.I * ((n : ℂ) + 1) * (τ : ℂ)) -
          2 * cexp (2 * (π : ℂ) * Complex.I * ((n : ℂ) + 1) * (τ : ℂ)) * Complex.cos (2 * w₀) +
          1)) = f n + g (n + 1) := by
    intro n
    have hq1 :
        cexp (2 * (π : ℂ) * Complex.I * ((n : ℂ) + 1) * (τ : ℂ)) = (r : ℂ) ^ (2 * n + 2) := by
      rw [hrC_exp, ← Complex.exp_natCast_mul]
      congr 1
      rw [coe_imagAxis]; push_cast; ring_nf; rw [Complex.I_sq]; ring
    have hq2 : cexp (4 * (π : ℂ) * Complex.I * ((n : ℂ) + 1) * (τ : ℂ)) =
        ((r : ℂ) ^ (2 * n + 2)) ^ 2 := by
      rw [← hq1, ← Complex.exp_natCast_mul]; congr 1; push_cast; ring
    have hw_neg : cexp (-2 * Complex.I * w₀) = (r : ℂ) * u' := by
      rw [show (-2 * Complex.I * w₀) = -(2 * Complex.I * w₀) by ring, Complex.exp_neg]
      have hmul_eq : cexp (2 * Complex.I * w₀) * ((r : ℂ) * u') = 1 := by
        rw [hw_exp]
        calc ((r : ℂ)⁻¹ * u) * ((r : ℂ) * u') = ((r : ℂ)⁻¹ * (r : ℂ)) * (u * u') := by ring
          _ = 1 * 1 := by rw [inv_mul_cancel₀ hrC, huu']
          _ = 1 := one_mul 1
      exact inv_eq_of_mul_eq_one_right hmul_eq
    have ha_ne : 1 - (r : ℂ) ^ (2 * n + 1) * u ≠ 0 := (h1r_ne n).1
    have hb_ne : 1 - (r : ℂ) ^ (2 * (n + 1) + 1) * u' ≠ 0 := (h1r_ne (n + 1)).2
    have hpow1 : (r : ℂ) ^ (2 * n + 2) = (r : ℂ) ^ (2 * n + 1) * (r : ℂ) := by
      rw [show 2 * n + 2 = (2 * n + 1) + 1 by omega, pow_succ]
    have hpow2 : (r : ℂ) ^ (2 * (n + 1) + 1) = (r : ℂ) ^ (2 * n + 1) * (r : ℂ) ^ 2 := by
      rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, pow_add]
    rw [hq1, hq2, Complex.sin, Complex.cos,
      show 2 * w₀ * Complex.I = 2 * Complex.I * w₀ by ring,
      show -(2 * w₀) * Complex.I = -2 * Complex.I * w₀ by ring,
      hw_exp, hw_neg]
    dsimp only [f, g]
    rw [hpow1, hpow2]
    have ha_ne' : 1 - (r : ℂ) ^ (2 * n + 1) * u ≠ 0 := ha_ne
    have hb_ne' : 1 - (r : ℂ) ^ (2 * n + 1) * (r : ℂ) ^ 2 * u' ≠ 0 := by
      rwa [← hpow2]
    have hden_eq : ((r : ℂ) ^ (2 * n + 1) * (r : ℂ)) ^ 2 -
        2 * ((r : ℂ) ^ (2 * n + 1) * (r : ℂ)) * (((r : ℂ)⁻¹ * u + (r : ℂ) * u') / 2) + 1 =
        (1 - (r : ℂ) ^ (2 * n + 1) * u) * (1 - (r : ℂ) ^ (2 * n + 1) * (r : ℂ) ^ 2 * u') := by
      field_simp [hrC]
      linear_combination -((r : ℂ) ^ (2 * n + 1)) ^ 2 * (r : ℂ) ^ 2 * huu'
    rw [hden_eq]
    field_simp [Complex.I_ne_zero, hrC, ha_ne', hb_ne']
    ring_nf
  have hcomb : logDeriv τ.thetaFour (y : ℂ) = ∑' n : ℕ, (f n + g n) := by
    have hs := (hasSum_logDeriv_thetaOne_sub_cot τ hw₀_ne).tsum_eq
    have hg1 : Summable fun n : ℕ ↦ g (n + 1) := hg_sum.comp_injective Nat.succ_injective
    rw [tsum_congr hterm, hf_sum.tsum_add hg1] at hs
    have hsplit_g : g 0 + ∑' n : ℕ, g (n + 1) = ∑' n : ℕ, g n := hg_sum.tsum_eq_zero_add.symm
    have hfg : ∑' n : ℕ, (f n + g n) = (∑' n : ℕ, f n) + ∑' n : ℕ, g n :=
      hf_sum.tsum_add hg_sum
    have hsub : logDeriv τ.thetaOne w₀ - Complex.cot w₀ =
        logDeriv τ.thetaFour (y : ℂ) - (Complex.cot w₀ - Complex.I) := by
      linear_combination hshift_log
    rw [hsub, hcot_eq] at hs
    linear_combination -hs + hsplit_g + hfg.symm
  have hpair : ∀ n : ℕ, f n + g n =
      ((4 * Real.sin (2 * y) *
        (Real.exp (-((2 * (n : ℝ) + 1) * Real.pi * t)) /
          (1 - 2 * Real.exp (-((2 * (n : ℝ) + 1) * Real.pi * t)) * Real.cos (2 * y) +
            Real.exp (-2 * ((2 * (n : ℝ) + 1) * Real.pi * t)))) : ℝ) : ℂ) := by
    intro n
    have hrn : (r : ℂ) ^ (2 * n + 1) =
        (Real.exp (-((2 * (n : ℝ) + 1) * Real.pi * t)) : ℂ) := by
      rw [← Complex.ofReal_pow, show r = Real.exp (-Real.pi * t) from rfl, ← Real.exp_natCast_mul]
      congr 2; push_cast; ring
    have hr2n : (Real.exp (-((2 * (n : ℝ) + 1) * Real.pi * t)) : ℂ) ^ 2 =
        (Real.exp (-2 * ((2 * (n : ℝ) + 1) * Real.pi * t)) : ℂ) := by
      rw [← Complex.ofReal_pow, ← Real.exp_natCast_mul]
      congr 2; push_cast; ring
    have hu_cos : u + u' = 2 * (Real.cos (2 * y) : ℂ) := by
      rw [Complex.ofReal_cos (2 * y), show ((2 * y : ℝ) : ℂ) = 2 * (y : ℂ) by push_cast; rfl,
        Complex.cos, show 2 * (y : ℂ) * Complex.I = 2 * Complex.I * (y : ℂ) by ring,
        show -(2 * (y : ℂ)) * Complex.I = -2 * Complex.I * (y : ℂ) by ring]
      dsimp only [u, u']; ring
    have hu_sin : u - u' = 2 * Complex.I * (Real.sin (2 * y) : ℂ) := by
      rw [Complex.ofReal_sin (2 * y), show ((2 * y : ℝ) : ℂ) = 2 * (y : ℂ) by push_cast; rfl,
        Complex.sin, show 2 * (y : ℂ) * Complex.I = 2 * Complex.I * (y : ℂ) by ring,
        show -(2 * (y : ℂ)) * Complex.I = -2 * Complex.I * (y : ℂ) by ring]
      dsimp only [u, u']; ring_nf; rw [Complex.I_sq]; ring
    have ha_ne : 1 - (r : ℂ) ^ (2 * n + 1) * u ≠ 0 := (h1r_ne n).1
    have hb_ne : 1 - (r : ℂ) ^ (2 * n + 1) * u' ≠ 0 := (h1r_ne n).2
    have hden_c : (1 - (r : ℂ) ^ (2 * n + 1) * u) * (1 - (r : ℂ) ^ (2 * n + 1) * u') =
        ((1 - 2 * Real.exp (-((2 * (n : ℝ) + 1) * Real.pi * t)) * Real.cos (2 * y) +
          Real.exp (-2 * ((2 * (n : ℝ) + 1) * Real.pi * t)) : ℝ) : ℂ) := by
      simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul,
        Complex.ofReal_ofNat]
      rw [← hr2n, ← hrn]
      linear_combination -((r : ℂ) ^ (2 * n + 1)) * hu_cos + ((r : ℂ) ^ (2 * n + 1)) ^ 2 * huu'
    have hnum_eq :
        -2 * Complex.I * ((r : ℂ) ^ (2 * n + 1) * u) * (1 - (r : ℂ) ^ (2 * n + 1) * u') +
          2 * Complex.I * ((r : ℂ) ^ (2 * n + 1) * u') * (1 - (r : ℂ) ^ (2 * n + 1) * u) =
        4 * (Real.sin (2 * y) : ℂ) * (r : ℂ) ^ (2 * n + 1) := by
      calc _ = -2 * Complex.I * (r : ℂ) ^ (2 * n + 1) * (u - u') := by ring
        _ = -2 * Complex.I * (r : ℂ) ^ (2 * n + 1) *
              (2 * Complex.I * (Real.sin (2 * y) : ℂ)) := by rw [hu_sin]
        _ = 4 * (Real.sin (2 * y) : ℂ) * (r : ℂ) ^ (2 * n + 1) := by
            ring_nf; rw [Complex.I_sq]; ring
    dsimp only [f, g]
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
    rw [← hden_c, ← hrn]
    calc -2 * Complex.I * ((r : ℂ) ^ (2 * n + 1) * u / (1 - (r : ℂ) ^ (2 * n + 1) * u)) +
          2 * Complex.I * ((r : ℂ) ^ (2 * n + 1) * u' / (1 - (r : ℂ) ^ (2 * n + 1) * u'))
        = (-2 * Complex.I * ((r : ℂ) ^ (2 * n + 1) * u) * (1 - (r : ℂ) ^ (2 * n + 1) * u') +
            2 * Complex.I * ((r : ℂ) ^ (2 * n + 1) * u') * (1 - (r : ℂ) ^ (2 * n + 1) * u)) /
            ((1 - (r : ℂ) ^ (2 * n + 1) * u) * (1 - (r : ℂ) ^ (2 * n + 1) * u')) := by
          field_simp [ha_ne, hb_ne]
      _ = 4 * (Real.sin (2 * y) : ℂ) * ((r : ℂ) ^ (2 * n + 1) /
            ((1 - (r : ℂ) ^ (2 * n + 1) * u) * (1 - (r : ℂ) ^ (2 * n + 1) * u'))) := by
          rw [hnum_eq]; ring
  rw [hcomb, tsum_congr hpair]
  simp_rw [Complex.ofReal_mul]
  rw [tsum_mul_left, ← Complex.ofReal_tsum, ← Complex.ofReal_mul]

/-- Strict positivity of the series weight in `logDeriv_thetaFour_imag_eq_tsum`, isolating the sign
of $\theta_4'(y, it) / \theta_4(y, it)$ to $\sin(2y)$. -/
theorem logDeriv_thetaFour_imag_eq_sin_mul_pos {t : ℝ} (ht : 0 < t) (y : ℝ) :
    ∃ w : ℝ, 0 < w ∧
      logDeriv (imagAxis t ht).thetaFour (y : ℂ) = ((w * Real.sin (2 * y) : ℝ) : ℂ) := by
  let a : ℕ → ℝ := fun n ↦ Real.exp (-((2 * (n : ℝ) + 1) * Real.pi * t)) /
    (1 - 2 * Real.exp (-((2 * (n : ℝ) + 1) * Real.pi * t)) * Real.cos (2 * y) +
      Real.exp (-2 * ((2 * (n : ℝ) + 1) * Real.pi * t)))
  have hden_pos : ∀ n : ℕ,
      0 < 1 - 2 * Real.exp (-((2 * (n : ℝ) + 1) * Real.pi * t)) * Real.cos (2 * y) +
        Real.exp (-2 * ((2 * (n : ℝ) + 1) * Real.pi * t)) := fun n ↦ by
    set rn : ℝ := Real.exp (-((2 * (n : ℝ) + 1) * Real.pi * t))
    have hrn_lt : rn < 1 := Real.exp_lt_one_iff.mpr (by
      have hn1 : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
      have hpos : 0 < (2 * (n : ℝ) + 1) * Real.pi * t := mul_pos (mul_pos hn1 Real.pi_pos) ht
      linarith)
    have hrn2 : Real.exp (-2 * ((2 * (n : ℝ) + 1) * Real.pi * t)) = rn ^ 2 := by
      rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    rw [hrn2]
    have hcos : Real.cos (2 * y) ≤ 1 := Real.cos_le_one (2 * y)
    have hrn0 : 0 < rn := Real.exp_pos _
    nlinarith [sq_nonneg (1 - rn)]
  have ha_pos : ∀ n : ℕ, 0 < a n := fun n ↦ div_pos (Real.exp_pos _) (hden_pos n)
  have ha_summable : Summable a := by
    let r : ℝ := Real.exp (-Real.pi * t)
    have hr0 : 0 < r := Real.exp_pos _
    have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
    refine ((summable_geometric_of_lt_one (sq_nonneg r) (by nlinarith)).mul_left
      (r / (1 - r) ^ 2)).of_nonneg_of_le (fun n ↦ (ha_pos n).le) fun n ↦ ?_
    set rn : ℝ := Real.exp (-((2 * (n : ℝ) + 1) * Real.pi * t))
    have hrn_eq : rn = r * (r ^ 2) ^ n := by
      have hr2_exp : r ^ 2 = Real.exp (2 * (-Real.pi * t)) := by
        rw [show r = Real.exp (-Real.pi * t) from rfl, ← Real.exp_natCast_mul]
        norm_num
      rw [hr2_exp, ← Real.exp_natCast_mul, ← Real.exp_add]
      dsimp only [rn]
      congr 1; ring
    have hrn2 : Real.exp (-2 * ((2 * (n : ℝ) + 1) * Real.pi * t)) = rn ^ 2 := by
      rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    have hden_lb : (1 - r) ^ 2 ≤ 1 - 2 * rn * Real.cos (2 * y) + rn ^ 2 := by
      have hrn_le : rn ≤ r := by
        rw [hrn_eq]
        exact mul_le_of_le_one_right hr0.le (pow_le_one₀ (sq_nonneg r) (by nlinarith))
      have hcos : Real.cos (2 * y) ≤ 1 := Real.cos_le_one (2 * y)
      have hrn0 : 0 < rn := Real.exp_pos _
      nlinarith
    have hsq_pos : 0 < (1 - r) ^ 2 := pow_pos (sub_pos.mpr hr1) 2
    calc a n = rn / (1 - 2 * rn * Real.cos (2 * y) + rn ^ 2) := by
          simp only [a, rn, hrn2]
      _ ≤ rn / (1 - r) ^ 2 := div_le_div_of_nonneg_left (Real.exp_pos _).le hsq_pos hden_lb
      _ = r / (1 - r) ^ 2 * (r ^ 2) ^ n := by rw [hrn_eq]; ring
  have htsum_pos : 0 < ∑' n : ℕ, a n :=
    lt_of_lt_of_le (ha_pos 0) (ha_summable.le_tsum 0 fun _ _ ↦ (ha_pos _).le)
  refine ⟨4 * ∑' n : ℕ, a n, by positivity, ?_⟩
  rw [logDeriv_thetaFour_imag_eq_tsum ht y]
  congr 1
  simp only [a]
  ring

/-! ### 4. Concrete Non-Vacuity Witnesses -/

/-- Non-vacuity witness at $\tau = i/2$:
$\theta_1'(\pi/4 + i, i/2) / \theta_1(\pi/4 + i, i/2)$ has strictly positive real part. -/
theorem thetaOne_witness_pos_re :
    0 < (logDeriv (imagAxis (1 / 2) (by norm_num)).thetaOne ((π / 4 : ℝ) + Complex.I)).re := by
  simpa using re_logDeriv_thetaOne_pos (t := 1 / 2) (by norm_num) (u := π / 4) (v := 1)
    (by positivity) (by linarith [Real.pi_pos])

/-- Non-vacuity witness at $\tau = 2i$: $\theta_4'(\pi/4, 2i) / \theta_4(\pi/4, 2i)$ is strictly
positive and real. -/
theorem logDeriv_thetaFour_imag_witness :
    0 < (logDeriv (imagAxis 2 (by norm_num)).thetaFour ((π / 4 : ℝ) : ℂ)).re ∧
      (logDeriv (imagAxis 2 (by norm_num)).thetaFour ((π / 4 : ℝ) : ℂ)).im = 0 := by
  obtain ⟨w, hw, heq⟩ := logDeriv_thetaFour_imag_eq_sin_mul_pos (t := 2) (by norm_num) (π / 4)
  have hsin : Real.sin (2 * (π / 4)) = 1 := by
    rw [show (2 : ℝ) * (π / 4) = π / 2 by ring, Real.sin_pi_div_two]
  rw [heq, hsin, mul_one]
  exact ⟨by simpa using hw, by simp⟩

end UpperHalfPlane

end
