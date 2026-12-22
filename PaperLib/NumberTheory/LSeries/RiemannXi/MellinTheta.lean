module

public import PaperLib.NumberTheory.LSeries.RiemannXi.Basic
public import PaperLib.NumberTheory.ModularForms.JacobiTheta.RealTheta

import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Riemann's $\Phi$-Kernel, Mellin Transform of $\xi$, and Mellin–Fourier Inversion

This module develops Riemann's differential theta kernel
$$\Phi(x) = 4 x^4 \psi''(x^2) + 6 x^2 \psi'(x^2)$$
on top of `Real.riemannPsi` (`PaperLib.NumberTheory.ModularForms.JacobiTheta.RealTheta`) and
establishes the global Mellin and Fourier cosine transform pair between $\Phi$ and Riemann's
entire functions `riemannXi` and `riemannBigXi`
(`PaperLib.NumberTheory.LSeries.RiemannXi.Basic`):

1. **Riemann's theta kernel $\Phi$ (`riemannXiKernel`)**: explicit Gaussian series expansion on
   $(0, \infty)$, modular transformation $\Phi(1/x) = x\,\Phi(x)$, smoothness on $(0, \infty)$,
   strict positivity $\Phi(x) > 0$ on $(0, \infty)$ (and evenness / nonnegativity on $\mathbb{R}$),
   and super-exponential Gaussian decay at both $+\infty$ and $0^+$ at every rate $\delta < \pi$.
2. **Global Mellin transform and folded / cosine representations of $\xi$ and $\Xi$**:
   unconditional Mellin convergence on all of $\mathbb{C}$, the global Mellin identity
   $\int_0^\infty x^{s - 1} \Phi(x)\,dx = \xi(s)$ for all $s \in \mathbb{C}$, total mass
   $\int_0^\infty \Phi(x)\,dx = \frac{1}{2}$, the folded representation over $(1, \infty)$, and
   Riemann's Fourier cosine transform $\Xi(t) = 2 \int_0^\infty e^{u/2}\Phi(e^u)\cos(t u)\,du$.
3. **Mellin and Fourier cosine inversion**: for every vertical line $\mathrm{Re}(s) = c$ and every
   $x > 0$, the inverse Mellin transform and Bromwich vertical-line integral of $x^{-s}\xi(s)$
   recover $\Phi(x)$, yielding the full-line and half-line cosine inversion formulas recovering
   $e^{u/2}\Phi(e^u)$ from $\Xi(t)$.

## Main declarations

- `riemannXiKernel`, `riemannXiKernel_def`, `riemannXiKernel_zero`, `riemannXiKernel_neg`
- `riemannXiKernel_eq_tsum`, `riemannXiKernel_inv`, `exp_half_mul_riemannXiKernel_exp_neg`
- `contDiffOn_riemannXiKernel`, `continuousOn_riemannXiKernel`, `continuousAt_riemannXiKernel`
- `riemannXiKernel_pos`, `riemannXiKernel_nonneg`, `riemannXiKernel_ne_zero`
- `exists_riemannXiKernel_le_exp_neg_mul_sq`, `exists_riemannXiKernel_le_exp_neg_sq`,
  `exists_riemannXiKernel_le_exp_neg_mul_inv_sq`, `exists_riemannXiKernel_le_exp_neg_inv_sq`
- `integrableOn_cpow_mul_riemannXiKernel`, `mellinConvergent_riemannXiKernel`,
  `mellin_riemannXiKernel`, `integral_Ioi_cpow_mul_riemannXiKernel`, `integral_Ioi_riemannXiKernel`,
  `riemannXi_eq_integral_Ioi_one`, `integrableOn_exp_half_mul_riemannXiKernel_mul_cos`,
  `riemannBigXi_ofReal_eq_two_mul_integral_cos`, `riemannBigXi_ofReal_re_eq_two_mul_integral_cos`
- `mellinInv_riemannXi`, `verticalLineIntegral_cpow_neg_mul_riemannXi`,
  `integrable_riemannBigXi_mul_cos`, `integral_riemannBigXi_mul_cos`,
  `integral_Ioi_riemannBigXi_re_mul_cos`
-/

@[expose] public section

open Complex Real Filter MeasureTheory Set Topology
open scoped Real

/-! ### 1. Riemann's Theta Kernel $\Phi$ -/

section KernelProperties

/-- Riemann's differential theta kernel $\Phi(x) = 4 x^4 \psi''(x^2) + 6 x^2 \psi'(x^2)$,
whose Mellin transform equals the entire Riemann $\xi$-function on all of $\mathbb{C}$. -/
noncomputable def riemannXiKernel (x : ℝ) : ℝ :=
  4 * x ^ 4 * deriv (deriv Real.riemannPsi) (x ^ 2) + 6 * x ^ 2 * deriv Real.riemannPsi (x ^ 2)

/-- Definitional unfolding of `riemannXiKernel`. -/
theorem riemannXiKernel_def (x : ℝ) :
    riemannXiKernel x =
      4 * x ^ 4 * deriv (deriv Real.riemannPsi) (x ^ 2) +
        6 * x ^ 2 * deriv Real.riemannPsi (x ^ 2) :=
  rfl

/-- `riemannXiKernel` vanishes at `0`. -/
@[simp]
theorem riemannXiKernel_zero : riemannXiKernel 0 = 0 := by
  simp [riemannXiKernel_def]

/-- `riemannXiKernel` is an even function on `ℝ`. -/
@[simp]
theorem riemannXiKernel_neg (x : ℝ) : riemannXiKernel (-x) = riemannXiKernel x := by
  simp only [riemannXiKernel_def]
  ring_nf

private lemma summable_riemannXiKernel_parts {x : ℝ} (hx : 0 < x) :
    (Summable fun n : ℕ ↦ (2 * Real.pi ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 4 * x ^ 4) *
      Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * x ^ 2)) ∧
    (Summable fun n : ℕ ↦ (3 * Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * x ^ 2) *
      Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * x ^ 2)) := by
  have hx2 : 0 < x ^ 2 := sq_pos_of_pos hx
  refine ⟨((Real.summable_pow_mul_exp_neg_pi_mul_sq_nat 4 hx2).mul_left
      (2 * Real.pi ^ 2 * x ^ 4)).congr fun n ↦ by ring,
    ((Real.summable_pow_mul_exp_neg_pi_mul_sq_nat 2 hx2).mul_left
      (3 * Real.pi * x ^ 2)).congr fun n ↦ by ring⟩

/-- Explicit Gaussian series expansion of `riemannXiKernel` on $(0, \infty)$:
$$\Phi(x) = 2 \sum_{n=0}^{\infty} \bigl(2\pi^2 (n+1)^4 x^4 - 3\pi (n+1)^2 x^2\bigr)
  e^{-\pi (n+1)^2 x^2}.$$ -/
theorem riemannXiKernel_eq_tsum {x : ℝ} (hx : 0 < x) :
    riemannXiKernel x =
      2 * ∑' n : ℕ,
        (2 * Real.pi ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 4 * x ^ 4 -
          3 * Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * x ^ 2) *
          Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * x ^ 2) := by
  have hx2 : 0 < x ^ 2 := sq_pos_of_pos hx
  obtain ⟨hsum4, hsum2⟩ := summable_riemannXiKernel_parts hx
  rw [riemannXiKernel_def, Real.deriv_deriv_riemannPsi_eq_tsum hx2,
    Real.deriv_riemannPsi_eq_tsum hx2]
  have h1 :
      ∑' n : ℕ,
        (2 * Real.pi ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 4 * x ^ 4 -
          3 * Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * x ^ 2) *
          Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * x ^ 2) =
        2 * Real.pi ^ 2 * x ^ 4 *
          (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 4 *
            Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * x ^ 2)) -
        3 * Real.pi * x ^ 2 *
          (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 *
            Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * x ^ 2)) := by
    rw [show (fun n : ℕ ↦ (2 * Real.pi ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 4 * x ^ 4 -
        3 * Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * x ^ 2) *
        Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * x ^ 2)) =
      fun n : ℕ ↦ (2 * Real.pi ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 4 * x ^ 4) *
        Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * x ^ 2) -
        (3 * Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * x ^ 2) *
        Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * x ^ 2) from funext fun _ ↦ by ring,
      hsum4.tsum_sub hsum2, ← tsum_mul_left, ← tsum_mul_left]
    congr 1 <;> exact tsum_congr fun _ ↦ by ring
  rw [h1]
  ring

/-- Modular transformation law for `riemannXiKernel` on $(0, \infty)$:
$\Phi(1 / x) = x\,\Phi(x)$. -/
theorem riemannXiKernel_inv {x : ℝ} (hx : 0 < x) :
    riemannXiKernel (1 / x) = x * riemannXiKernel x := by
  have hinv := Real.four_sq_deriv_deriv_add_six_mul_deriv_riemannPsi_inv (sq_pos_of_pos hx)
  rw [Real.sqrt_sq hx.le] at hinv
  rw [riemannXiKernel_def, riemannXiKernel_def,
    show (1 / x) ^ 2 = 1 / x ^ 2 by ring,
    show (1 / x) ^ 4 = (1 / x ^ 2) ^ 2 by ring,
    ← show (x ^ 2) ^ 2 = x ^ 4 by ring]
  exact hinv

/-- Evenness of the logarithmic kernel $u \mapsto e^{u / 2} \Phi(e^u)$ on $\mathbb{R}$. -/
theorem exp_half_mul_riemannXiKernel_exp_neg (u : ℝ) :
    Real.exp ((-u) / 2) * riemannXiKernel (Real.exp (-u)) =
      Real.exp (u / 2) * riemannXiKernel (Real.exp u) := by
  rw [Real.exp_neg, ← one_div, riemannXiKernel_inv (Real.exp_pos u), ← mul_assoc, ← Real.exp_add]
  congr 2; ring

/-- `riemannXiKernel` is smooth ($C^\infty$) on $(0, \infty)$. -/
theorem contDiffOn_riemannXiKernel : ContDiffOn ℝ ⊤ riemannXiKernel (Ioi 0) := by
  have hd1 : ContDiffOn ℝ ⊤ (deriv Real.riemannPsi) (Ioi 0) :=
    Real.contDiffOn_riemannPsi.deriv_of_isOpen isOpen_Ioi (by simp)
  have hd2 : ContDiffOn ℝ ⊤ (deriv (deriv Real.riemannPsi)) (Ioi 0) :=
    hd1.deriv_of_isOpen isOpen_Ioi (by simp)
  have hsq : ContDiffOn ℝ ⊤ (fun x : ℝ ↦ x ^ 2) (Ioi 0) := (contDiff_id.pow 2).contDiffOn
  have hmaps : MapsTo (fun x : ℝ ↦ x ^ 2) (Ioi 0) (Ioi 0) := fun _ hx ↦ sq_pos_of_pos hx
  exact ((contDiffOn_const.mul (contDiff_id.pow 4).contDiffOn).mul (hd2.comp hsq hmaps)).add
    ((contDiffOn_const.mul hsq).mul (hd1.comp hsq hmaps))

/-- `riemannXiKernel` is continuous on $(0, \infty)$. -/
theorem continuousOn_riemannXiKernel : ContinuousOn riemannXiKernel (Ioi 0) :=
  contDiffOn_riemannXiKernel.continuousOn

/-- `riemannXiKernel` is continuous at every $x > 0$. -/
theorem continuousAt_riemannXiKernel {x : ℝ} (hx : 0 < x) : ContinuousAt riemannXiKernel x :=
  continuousOn_riemannXiKernel.continuousAt (isOpen_Ioi.mem_nhds hx)

private lemma riemannXiKernel_pos_of_one_le {x : ℝ} (hx : 1 ≤ x) : 0 < riemannXiKernel x := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  obtain ⟨hsum4, hsum2⟩ := summable_riemannXiKernel_parts hx0
  rw [riemannXiKernel_eq_tsum hx0]
  have hsum : Summable fun n : ℕ ↦
      (2 * Real.pi ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 4 * x ^ 4 -
        3 * Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * x ^ 2) *
        Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * x ^ 2) :=
    (hsum4.sub hsum2).congr fun n ↦ by ring
  have hterm_pos : ∀ n : ℕ,
      0 < (2 * Real.pi ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 4 * x ^ 4 -
            3 * Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * x ^ 2) *
            Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * x ^ 2) := fun n ↦ by
    have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    have hprod : 1 ≤ ((n + 1 : ℕ) : ℝ) * x := one_le_mul_of_one_le_of_one_le hn1 hx
    have hge1 : 1 ≤ ((n + 1 : ℕ) : ℝ) ^ 2 * x ^ 2 := by nlinarith
    have hpi : 3 < Real.pi := Real.pi_gt_three
    rw [show 2 * Real.pi ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 4 * x ^ 4 -
        3 * Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * x ^ 2 =
        Real.pi * (((n + 1 : ℕ) : ℝ) ^ 2 * x ^ 2) *
          (2 * Real.pi * (((n + 1 : ℕ) : ℝ) ^ 2 * x ^ 2) - 3) by ring]
    have hpos1 : 0 < 2 * Real.pi * (((n + 1 : ℕ) : ℝ) ^ 2 * x ^ 2) - 3 := by nlinarith
    positivity
  have htsum_pos := hsum.tsum_pos (fun n ↦ (hterm_pos n).le) 0 (hterm_pos 0)
  positivity

/-- Strict positivity $\Phi(x) > 0$ for every $x > 0$. -/
theorem riemannXiKernel_pos {x : ℝ} (hx : 0 < x) : 0 < riemannXiKernel x := by
  rcases le_or_gt 1 x with hge | hlt
  · exact riemannXiKernel_pos_of_one_le hge
  · have hpos := riemannXiKernel_pos_of_one_le ((one_le_div hx).mpr hlt.le)
    rw [riemannXiKernel_inv hx] at hpos
    exact pos_of_mul_pos_right hpos hx.le

/-- Nonnegativity $\Phi(x) \ge 0$ for every $x \in \mathbb{R}$. -/
theorem riemannXiKernel_nonneg (x : ℝ) : 0 ≤ riemannXiKernel x := by
  rcases lt_trichotomy x 0 with hlt | rfl | hgt
  · rw [← riemannXiKernel_neg]
    exact (riemannXiKernel_pos (neg_pos.mpr hlt)).le
  · simp
  · exact (riemannXiKernel_pos hgt).le

/-- Nonvanishing $\Phi(x) \ne 0$ for every $x > 0$. -/
theorem riemannXiKernel_ne_zero {x : ℝ} (hx : 0 < x) : riemannXiKernel x ≠ 0 :=
  (riemannXiKernel_pos hx).ne'

private lemma le_inv_mul_exp {η y : ℝ} (hη : 0 < η) (hy : 0 ≤ y) :
    y ≤ η⁻¹ * Real.exp (η * y) := by
  have h := Real.pow_div_factorial_le_exp (η * y) (mul_nonneg hη.le hy) 1
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one] at h
  have hmul := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hη.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hη.ne', one_mul] at hmul

/-- Uniform super-exponential Gaussian decay of `riemannXiKernel` on $[c, \infty)$ ($c > 0$) for
any decay rate $\delta < \pi$: $\Phi(x) \le C e^{-\delta x^2}$. -/
theorem exists_riemannXiKernel_le_exp_neg_mul_sq {c δ : ℝ} (hc : 0 < c) (hδ : δ < Real.pi) :
    ∃ C > 0, ∀ x ≥ c, riemannXiKernel x ≤ C * Real.exp (-δ * x ^ 2) := by
  obtain ⟨C₁, hC₁, hbd₁⟩ := Real.exists_abs_deriv_riemannPsi_le_mul_exp (sq_pos_of_pos hc)
  obtain ⟨C₂, hC₂, hbd₂⟩ := Real.exists_abs_deriv_deriv_riemannPsi_le_mul_exp (sq_pos_of_pos hc)
  set η : ℝ := Real.pi - δ
  have hη : 0 < η := sub_pos.mpr hδ
  refine ⟨8 * C₂ * η⁻¹ ^ 2 + 6 * C₁ * η⁻¹, by positivity, fun x hx ↦ ?_⟩
  have hy_ge : c ^ 2 ≤ x ^ 2 := by nlinarith
  have h1 := hbd₁ (x ^ 2) hy_ge
  have h2 := hbd₂ (x ^ 2) hy_ge
  have hx0 : 0 < x := hc.trans_le hx
  have hpow1 : x ^ 2 ≤ η⁻¹ * Real.exp (η * x ^ 2) := le_inv_mul_exp hη (sq_nonneg x)
  have hpow2 : x ^ 4 ≤ 2 * η⁻¹ ^ 2 * Real.exp (η * x ^ 2) := by
    have h := Real.pow_div_factorial_le_exp (η * x ^ 2) (by positivity) 2
    simp only [Nat.factorial_two, Nat.cast_ofNat] at h
    have hmul := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2 * η⁻¹ ^ 2)
    have hsimp : 2 * η⁻¹ ^ 2 * ((η * x ^ 2) ^ 2 / 2) = x ^ 4 := by
      have hne : η ≠ 0 := hη.ne'; field_simp [hne]
    rwa [hsimp] at hmul
  have hexp_split : Real.exp (η * x ^ 2) * Real.exp (-Real.pi * x ^ 2) = Real.exp (-δ * x ^ 2) := by
    rw [← Real.exp_add]; congr 1; simp only [η]; ring
  calc riemannXiKernel x
      ≤ |riemannXiKernel x| := le_abs_self _
    _ ≤ |4 * x ^ 4 * deriv (deriv Real.riemannPsi) (x ^ 2)| +
          |6 * x ^ 2 * deriv Real.riemannPsi (x ^ 2)| := abs_add_le _ _
    _ = 4 * x ^ 4 * |deriv (deriv Real.riemannPsi) (x ^ 2)| +
          6 * x ^ 2 * |deriv Real.riemannPsi (x ^ 2)| := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 4 * x ^ 4),
          abs_mul, abs_of_pos (by positivity : 0 < 6 * x ^ 2)]
    _ ≤ 4 * x ^ 4 * (C₂ * Real.exp (-Real.pi * x ^ 2)) +
          6 * x ^ 2 * (C₁ * Real.exp (-Real.pi * x ^ 2)) := by gcongr
    _ ≤ 4 * (2 * η⁻¹ ^ 2 * Real.exp (η * x ^ 2)) * (C₂ * Real.exp (-Real.pi * x ^ 2)) +
          6 * (η⁻¹ * Real.exp (η * x ^ 2)) * (C₁ * Real.exp (-Real.pi * x ^ 2)) := by gcongr
    _ = (8 * C₂ * η⁻¹ ^ 2 + 6 * C₁ * η⁻¹) *
          (Real.exp (η * x ^ 2) * Real.exp (-Real.pi * x ^ 2)) := by ring
    _ = (8 * C₂ * η⁻¹ ^ 2 + 6 * C₁ * η⁻¹) * Real.exp (-δ * x ^ 2) := by rw [hexp_split]

/-- Uniform Gaussian decay $\Phi(x) \le C e^{-x^2}$ on $[c, \infty)$ for any $c > 0$. -/
theorem exists_riemannXiKernel_le_exp_neg_sq {c : ℝ} (hc : 0 < c) :
    ∃ C > 0, ∀ x ≥ c, riemannXiKernel x ≤ C * Real.exp (-x ^ 2) := by
  obtain ⟨C, hC, hbd⟩ :=
    exists_riemannXiKernel_le_exp_neg_mul_sq hc (by linarith [Real.pi_gt_three] : (1 : ℝ) < Real.pi)
  exact ⟨C, hC, fun x hx ↦ by simpa only [neg_one_mul] using hbd x hx⟩

/-- Uniform super-exponential decay of `riemannXiKernel` near $0^+$ on $(0, c]$ ($c > 0$) for any
decay rate $\delta < \pi$: $\Phi(x) \le C e^{-\delta / x^2}$. -/
theorem exists_riemannXiKernel_le_exp_neg_mul_inv_sq {c δ : ℝ} (hc : 0 < c) (hδ : δ < Real.pi) :
    ∃ C > 0, ∀ x ∈ Ioc 0 c, riemannXiKernel x ≤ C * Real.exp (-δ / x ^ 2) := by
  set δ' : ℝ := (δ + Real.pi) / 2
  have hδ'_lt : δ' < Real.pi := by dsimp only [δ']; linarith
  set η : ℝ := δ' - δ
  have hη : 0 < η := by dsimp only [η, δ']; linarith
  obtain ⟨C', hC', hbd⟩ := exists_riemannXiKernel_le_exp_neg_mul_sq (one_div_pos.mpr hc) hδ'_lt
  refine ⟨C' * (1 + η⁻¹), by positivity, fun x hx ↦ ?_⟩
  have hx0 : 0 < x := hx.1
  have hPhi : riemannXiKernel x = (1 / x) * riemannXiKernel (1 / x) := by
    rw [riemannXiKernel_inv hx0]; field_simp [hx0.ne']
  have hbound_inv := hbd (1 / x) (one_div_le_one_div_of_le hx0 hx.2)
  have hy_le : 1 / x ≤ (1 + η⁻¹) * Real.exp (η * (1 / x) ^ 2) := by
    have h1 : 1 ≤ Real.exp (η * (1 / x) ^ 2) := Real.one_le_exp (by positivity)
    have h2 : (1 / x) ^ 2 ≤ η⁻¹ * Real.exp (η * (1 / x) ^ 2) := le_inv_mul_exp hη (sq_nonneg _)
    have hquad : 1 / x ≤ 1 + (1 / x) ^ 2 := by nlinarith [sq_nonneg (1 / x - 1)]
    nlinarith
  have hexp_eq :
      Real.exp (η * (1 / x) ^ 2) * Real.exp (-δ' * (1 / x) ^ 2) = Real.exp (-δ / x ^ 2) := by
    rw [← Real.exp_add]; congr 1; simp only [η]; ring
  calc riemannXiKernel x
      = (1 / x) * riemannXiKernel (1 / x) := hPhi
    _ ≤ (1 / x) * (C' * Real.exp (-δ' * (1 / x) ^ 2)) :=
        mul_le_mul_of_nonneg_left hbound_inv (by positivity)
    _ ≤ ((1 + η⁻¹) * Real.exp (η * (1 / x) ^ 2)) * (C' * Real.exp (-δ' * (1 / x) ^ 2)) := by
        gcongr
    _ = C' * (1 + η⁻¹) * (Real.exp (η * (1 / x) ^ 2) * Real.exp (-δ' * (1 / x) ^ 2)) := by ring
    _ = C' * (1 + η⁻¹) * Real.exp (-δ / x ^ 2) := by rw [hexp_eq]

/-- Uniform super-exponential decay $\Phi(x) \le C e^{-1 / x^2}$ on $(0, c]$ for any $c > 0$. -/
theorem exists_riemannXiKernel_le_exp_neg_inv_sq {c : ℝ} (hc : 0 < c) :
    ∃ C > 0, ∀ x ∈ Ioc 0 c, riemannXiKernel x ≤ C * Real.exp (-1 / x ^ 2) :=
  exists_riemannXiKernel_le_exp_neg_mul_inv_sq hc
    (by linarith [Real.pi_gt_three] : (1 : ℝ) < Real.pi)

end KernelProperties

/-! ### 2. Mellin Transform of $\Phi$, Folded Integral, and Cosine Representation of $\Xi$ -/

section MellinTransform

private lemma isBigO_riemannXiKernel_atTop (a : ℝ) :
    (fun x : ℝ ↦ (riemannXiKernel x : ℂ)) =O[atTop] (fun x : ℝ ↦ x ^ (-a)) := by
  obtain ⟨C, _, hbd⟩ := exists_riemannXiKernel_le_exp_neg_sq zero_lt_one
  have hexp : (fun x : ℝ ↦ (riemannXiKernel x : ℂ)) =O[atTop] fun x : ℝ ↦ Real.exp (-1 * x) := by
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (riemannXiKernel_nonneg x),
      Real.norm_of_nonneg (Real.exp_pos _).le]
    refine (hbd x hx).trans ?_
    gcongr
    nlinarith
  exact hexp.trans (isLittleO_exp_neg_mul_rpow_atTop zero_lt_one (-a)).isBigO

private lemma isBigO_riemannXiKernel_zero (b : ℝ) :
    (fun x : ℝ ↦ (riemannXiKernel x : ℂ)) =O[𝓝[>] 0] (fun x : ℝ ↦ x ^ (-b)) := by
  have htop := (isBigO_riemannXiKernel_atTop (1 - b)).comp_tendsto tendsto_inv_nhdsGT_zero
  have hmul : (fun x : ℝ ↦ (x : ℂ) * (riemannXiKernel x : ℂ)) =O[𝓝[>] 0]
      (fun x : ℝ ↦ x ^ (1 - b)) := by
    refine htop.congr' ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      simp only [Function.comp_apply, ← one_div, riemannXiKernel_inv hx, Complex.ofReal_mul]
    · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      simp only [Function.comp_apply, Real.inv_rpow hx.le, ← Real.rpow_neg hx.le, neg_neg]
  have hid : (fun x : ℝ ↦ ((x : ℂ))⁻¹) =O[𝓝[>] 0] (fun x : ℝ ↦ x ^ (-1 : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    simp [Real.rpow_neg_one, abs_of_pos hx]
  refine (hid.mul hmul).congr' ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    rw [← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hx.ne'), one_mul]
  · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    rw [← Real.rpow_add hx]
    congr 1
    ring

private lemma locallyIntegrableOn_ofReal_riemannXiKernel :
    LocallyIntegrableOn (fun x : ℝ ↦ (riemannXiKernel x : ℂ)) (Ioi 0) :=
  (Complex.continuous_ofReal.comp_continuousOn continuousOn_riemannXiKernel).locallyIntegrableOn
    measurableSet_Ioi

/-- The Mellin transform of `riemannXiKernel` converges (`MellinConvergent`) for every
$s \in \mathbb{C}$. -/
theorem mellinConvergent_riemannXiKernel (s : ℂ) :
    MellinConvergent (fun x : ℝ ↦ (riemannXiKernel x : ℂ)) s :=
  mellinConvergent_of_isBigO_rpow locallyIntegrableOn_ofReal_riemannXiKernel
    (isBigO_riemannXiKernel_atTop (s.re + 1)) (lt_add_one s.re)
    (isBigO_riemannXiKernel_zero (s.re - 1)) (sub_one_lt s.re)

/-- Integrability of $x \mapsto x^{s - 1} \Phi(x)$ on $(0, \infty)$ for every $s \in \mathbb{C}$. -/
theorem integrableOn_cpow_mul_riemannXiKernel (s : ℂ) :
    IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * (riemannXiKernel x : ℂ)) (Ioi 0) := by
  simpa only [MellinConvergent, smul_eq_mul] using mellinConvergent_riemannXiKernel s

private lemma differentiable_mellin_riemannXiKernel :
    Differentiable ℂ (mellin (fun x : ℝ ↦ (riemannXiKernel x : ℂ))) := fun s ↦
  mellin_differentiableAt_of_isBigO_rpow locallyIntegrableOn_ofReal_riemannXiKernel
    (isBigO_riemannXiKernel_atTop (s.re + 1)) (lt_add_one s.re)
    (isBigO_riemannXiKernel_zero (s.re - 1)) (sub_one_lt s.re)

private lemma tendsto_riemannXi_antideriv_atTop (s : ℂ) :
    Tendsto
      (fun y : ℝ ↦ 2 * (y : ℂ) ^ (s / 2 + 1) * ((deriv Real.riemannPsi y : ℝ) : ℂ) -
        (s - 1) * (y : ℂ) ^ (s / 2) * (Real.riemannPsi y : ℂ))
      atTop (𝓝 0) := by
  obtain ⟨C₀, _, hbd₀⟩ := Real.exists_riemannPsi_le_mul_exp zero_lt_one
  obtain ⟨C₁, _, hbd₁⟩ := Real.exists_abs_deriv_riemannPsi_le_mul_exp zero_lt_one
  have hlim : ∀ a : ℝ, Tendsto (fun y : ℝ ↦ y ^ a * Real.exp (-Real.pi * y)) atTop (𝓝 0) :=
    fun a ↦ by
      refine (isLittleO_exp_neg_mul_rpow_atTop Real.pi_pos (-a)).tendsto_div_nhds_zero.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
      rw [Real.rpow_neg hy.le, div_inv_eq_mul, mul_comm]
  have hlim_sum :
      Tendsto (fun y : ℝ ↦ (2 * C₁) * (y ^ (s.re / 2 + 1) * Real.exp (-Real.pi * y)) +
          (‖s - 1‖ * C₀) * (y ^ (s.re / 2) * Real.exp (-Real.pi * y)))
        atTop (𝓝 0) := by
    simpa using ((hlim _).const_mul (2 * C₁)).add ((hlim _).const_mul (‖s - 1‖ * C₀))
  refine squeeze_zero_norm' ?_ hlim_sum
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
  have hy0 : 0 < y := zero_lt_one.trans_le hy
  have hn1 : ‖(y : ℂ) ^ (s / 2 + 1)‖ = y ^ (s.re / 2 + 1) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hy0]; simp
  have hn0 : ‖(y : ℂ) ^ (s / 2)‖ = y ^ (s.re / 2) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hy0]; simp
  calc ‖2 * (y : ℂ) ^ (s / 2 + 1) * ((deriv Real.riemannPsi y : ℝ) : ℂ) -
          (s - 1) * (y : ℂ) ^ (s / 2) * (Real.riemannPsi y : ℂ)‖
      ≤ ‖2 * (y : ℂ) ^ (s / 2 + 1) * ((deriv Real.riemannPsi y : ℝ) : ℂ)‖ +
          ‖(s - 1) * (y : ℂ) ^ (s / 2) * (Real.riemannPsi y : ℂ)‖ := norm_sub_le _ _
    _ = 2 * y ^ (s.re / 2 + 1) * |deriv Real.riemannPsi y| +
          ‖s - 1‖ * y ^ (s.re / 2) * Real.riemannPsi y := by
        simp only [norm_mul, Complex.norm_ofNat, hn1, hn0, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.riemannPsi_nonneg y)]
    _ ≤ 2 * y ^ (s.re / 2 + 1) * (C₁ * Real.exp (-Real.pi * y)) +
          ‖s - 1‖ * y ^ (s.re / 2) * (C₀ * Real.exp (-Real.pi * y)) := by
        gcongr; exacts [hbd₁ y hy, hbd₀ y hy]
    _ = (2 * C₁) * (y ^ (s.re / 2 + 1) * Real.exp (-Real.pi * y)) +
          (‖s - 1‖ * C₀) * (y ^ (s.re / 2) * Real.exp (-Real.pi * y)) := by ring

private lemma tendsto_riemannXi_antideriv_nhdsGT_zero {s : ℂ} (hs : 6 < s.re) :
    Tendsto
      (fun y : ℝ ↦ 2 * (y : ℂ) ^ (s / 2 + 1) * ((deriv Real.riemannPsi y : ℝ) : ℂ) -
        (s - 1) * (y : ℂ) ^ (s / 2) * (Real.riemannPsi y : ℂ))
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C₀, hC₀, hbd₀⟩ := Real.exists_riemannPsi_le_mul_exp zero_lt_one
  obtain ⟨C₁, hC₁, hbd₁⟩ := Real.exists_abs_deriv_riemannPsi_le_mul_exp zero_lt_one
  set M : ℝ := 2 * (C₁ + C₀ / 2 + 1 / 4) + ‖s - 1‖ * (C₀ + 1)
  have hpow_lim : Tendsto (fun y : ℝ ↦ M * y ^ (s.re / 2 - 3)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun y : ℝ ↦ y ^ (s.re / 2 - 3)) (𝓝[>] 0) (𝓝 0) := by
      simpa [Real.zero_rpow (by linarith : s.re / 2 - 3 ≠ 0)] using
        (Real.continuousAt_rpow_const 0 (s.re / 2 - 3) (Or.inr (by linarith))).tendsto.mono_left
          nhdsWithin_le_nhds
    simpa using h1.const_mul M
  refine squeeze_zero_norm' ?_ hpow_lim
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with y hy
  have hy0 : 0 < y := hy.1
  have hy1 : y ≤ 1 := hy.2
  set u : ℝ := 1 / y
  have hu1 : 1 ≤ u := (one_le_div hy0).mpr hy1
  have hu0 : 0 < u := zero_lt_one.trans_le hu1
  have hsqrt_le : Real.sqrt u ≤ u := by
    have : Real.sqrt u ^ 2 ≤ u ^ 2 := by rw [Real.sq_sqrt hu0.le]; nlinarith
    nlinarith [Real.sqrt_nonneg u]
  have hu_le3 : u ≤ u ^ 3 := by
    have : 1 ≤ u ^ 2 := by nlinarith
    nlinarith
  have hexp_le : Real.exp (-Real.pi * u) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos])
  have hpsi_u : Real.riemannPsi u ≤ C₀ := (hbd₀ u hu1).trans (by nlinarith [hC₀])
  have hdpsi_u : |deriv Real.riemannPsi u| ≤ C₁ := (hbd₁ u hu1).trans (by nlinarith [hC₁])
  have hu3 : u ^ 3 = y ^ (-3 : ℝ) := by
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hy0.le,
      Real.rpow_natCast, inv_eq_one_div, one_div_pow]
  have hpsi_y : Real.riemannPsi y ≤ (C₀ + 1) * y ^ (-3 : ℝ) := by
    have hinv := Real.riemannPsi_inv_eq hu0
    rw [show 1 / u = y by simp [u]] at hinv
    have hsqrt3 : Real.sqrt u ≤ u ^ 3 := hsqrt_le.trans hu_le3
    rw [← hu3]
    nlinarith [Real.riemannPsi_nonneg u, Real.sqrt_nonneg u]
  have hdpsi_y : |deriv Real.riemannPsi y| ≤ (C₁ + C₀ / 2 + 1 / 4) * y ^ (-3 : ℝ) := by
    have hinv := Real.deriv_riemannPsi_inv hu0
    rw [show 1 / u = y by simp [u]] at hinv
    rw [hinv, ← hu3]
    have hsub1 := abs_sub_le (-u ^ 2 * Real.sqrt u * deriv Real.riemannPsi u -
        u * Real.sqrt u * Real.riemannPsi u / 2) 0 (u * Real.sqrt u / 4)
    have hsub2 := abs_sub_le (-u ^ 2 * Real.sqrt u * deriv Real.riemannPsi u) 0
        (u * Real.sqrt u * Real.riemannPsi u / 2)
    have ha1 : |-u ^ 2 * Real.sqrt u * deriv Real.riemannPsi u| =
        u ^ 2 * Real.sqrt u * |deriv Real.riemannPsi u| := by
      rw [abs_mul, neg_mul, abs_neg, abs_of_nonneg (by positivity)]
    have ha2 : |u * Real.sqrt u * Real.riemannPsi u / 2| =
        u * Real.sqrt u * Real.riemannPsi u / 2 :=
      abs_of_nonneg (div_nonneg (mul_nonneg (mul_nonneg hu0.le (Real.sqrt_nonneg u))
        (Real.riemannPsi_nonneg u)) zero_le_two)
    have ha3 : |u * Real.sqrt u / 4| = u * Real.sqrt u / 4 := abs_of_nonneg (by positivity)
    simp only [sub_zero, zero_sub, abs_neg] at hsub1 hsub2
    have hu2s : u ^ 2 * Real.sqrt u ≤ u ^ 3 := by nlinarith
    have hus : u * Real.sqrt u ≤ u ^ 3 := by nlinarith
    have hb1 : u ^ 2 * Real.sqrt u * |deriv Real.riemannPsi u| ≤ u ^ 3 * C₁ :=
      mul_le_mul hu2s hdpsi_u (abs_nonneg _) (by positivity)
    have hb2 : u * Real.sqrt u * Real.riemannPsi u ≤ u ^ 3 * C₀ :=
      mul_le_mul hus hpsi_u (Real.riemannPsi_nonneg u) (by positivity)
    linarith
  have hn1 : ‖(y : ℂ) ^ (s / 2 + 1)‖ = y ^ (s.re / 2 + 1) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hy0]; simp
  have hn0 : ‖(y : ℂ) ^ (s / 2)‖ = y ^ (s.re / 2) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hy0]; simp
  have hy_pow1 : y ^ (s.re / 2 + 1) * y ^ (-3 : ℝ) ≤ y ^ (s.re / 2 - 3) := by
    rw [← Real.rpow_add hy0]
    exact Real.rpow_le_rpow_of_exponent_ge hy0 hy1 (by linarith)
  have hy_pow0 : y ^ (s.re / 2) * y ^ (-3 : ℝ) = y ^ (s.re / 2 - 3) := by
    rw [← Real.rpow_add hy0, sub_eq_add_neg]
  calc ‖2 * (y : ℂ) ^ (s / 2 + 1) * ((deriv Real.riemannPsi y : ℝ) : ℂ) -
          (s - 1) * (y : ℂ) ^ (s / 2) * (Real.riemannPsi y : ℂ)‖
      ≤ ‖2 * (y : ℂ) ^ (s / 2 + 1) * ((deriv Real.riemannPsi y : ℝ) : ℂ)‖ +
          ‖(s - 1) * (y : ℂ) ^ (s / 2) * (Real.riemannPsi y : ℂ)‖ := norm_sub_le _ _
    _ = 2 * y ^ (s.re / 2 + 1) * |deriv Real.riemannPsi y| +
          ‖s - 1‖ * y ^ (s.re / 2) * Real.riemannPsi y := by
        simp only [norm_mul, Complex.norm_ofNat, hn1, hn0, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.riemannPsi_nonneg y)]
    _ ≤ 2 * y ^ (s.re / 2 + 1) * ((C₁ + C₀ / 2 + 1 / 4) * y ^ (-3 : ℝ)) +
          ‖s - 1‖ * y ^ (s.re / 2) * ((C₀ + 1) * y ^ (-3 : ℝ)) := by gcongr
    _ = 2 * (C₁ + C₀ / 2 + 1 / 4) * (y ^ (s.re / 2 + 1) * y ^ (-3 : ℝ)) +
          ‖s - 1‖ * (C₀ + 1) * (y ^ (s.re / 2) * y ^ (-3 : ℝ)) := by ring
    _ ≤ 2 * (C₁ + C₀ / 2 + 1 / 4) * y ^ (s.re / 2 - 3) +
          ‖s - 1‖ * (C₀ + 1) * y ^ (s.re / 2 - 3) := by
        rw [hy_pow0]; gcongr
    _ = M * y ^ (s.re / 2 - 3) := by simp only [M]; ring

private lemma mellin_riemannXiKernel_of_six_lt_re {s : ℂ} (hs : 6 < s.re) :
    mellin (fun x : ℝ ↦ (riemannXiKernel x : ℂ)) s = riemannXi s := by
  let g : ℝ → ℂ := fun y ↦
    ((4 * y ^ 2 * deriv (deriv Real.riemannPsi) y + 6 * y * deriv Real.riemannPsi y : ℝ) : ℂ)
  have hcomp :
      (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) • (riemannXiKernel x : ℂ)) =ᵐ[volume.restrict (Ioi 0)]
        fun x : ℝ ↦ (x : ℂ) ^ (s - 1) • g (x ^ (2 : ℝ)) :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun x _ ↦ by
      simp only [g, Real.rpow_two, riemannXiKernel_def]
      congr 2
      ring
  have hmellin_g :
      mellin (fun x : ℝ ↦ (riemannXiKernel x : ℂ)) s = (1 / 2 : ℂ) * mellin g (s / 2) := by
    have h1 : mellin (fun x : ℝ ↦ (riemannXiKernel x : ℂ)) s =
        mellin (fun x : ℝ ↦ g (x ^ (2 : ℝ))) s := integral_congr_ae hcomp
    rw [h1, mellin_comp_rpow g s 2]
    norm_num [Complex.real_smul]
  have hg_conv : MellinConvergent g (s / 2) := by
    have hmc : MellinConvergent (fun x : ℝ ↦ g (x ^ (2 : ℝ))) s :=
      (mellinConvergent_riemannXiKernel s).congr hcomp
    simpa only [Complex.ofReal_ofNat] using
      (MellinConvergent.comp_rpow (f := g) (s := s) (a := 2) (by norm_num)).mp hmc
  let F : ℝ → ℂ := fun y ↦
    2 * (y : ℂ) ^ (s / 2 + 1) * ((deriv Real.riemannPsi y : ℝ) : ℂ) -
      (s - 1) * (y : ℂ) ^ (s / 2) * (Real.riemannPsi y : ℂ)
  let F' : ℝ → ℂ := fun y ↦
    (1 / 2 : ℂ) * ((y : ℂ) ^ (s / 2 - 1) * g y) -
      (1 / 2 : ℂ) * s * (s - 1) * ((y : ℂ) ^ (s / 2 - 1) * (Real.riemannPsi y : ℂ))
  have hs2_ne : s / 2 ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp only [div_ofNat_re, zero_re] at this; linarith
  have hs21_ne : s / 2 + 1 ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h
    simp only [add_re, div_ofNat_re, one_re, zero_re] at this
    linarith
  have hF0 : F 0 = 0 := by simp [F, Complex.zero_cpow hs2_ne, Complex.zero_cpow hs21_ne]
  have hderiv : ∀ y ∈ Ioi (0 : ℝ), HasDerivAt F (F' y) y := fun y (hy : 0 < y) ↦ by
    have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
    have hpow1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ (s / 2 + 1))
        ((s / 2 + 1) * (y : ℂ) ^ (s / 2)) y := by
      simpa only [add_sub_cancel_right] using hasDerivAt_ofReal_cpow_const hy.ne' hs21_ne
    have hpow0 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ (s / 2))
        ((s / 2) * (y : ℂ) ^ (s / 2 - 1)) y :=
      hasDerivAt_ofReal_cpow_const hy.ne' hs2_ne
    have hpsi : HasDerivAt (fun t : ℝ ↦ (Real.riemannPsi t : ℂ))
        ((deriv Real.riemannPsi y : ℝ) : ℂ) y :=
      (Real.hasDerivAt_riemannPsi hy).differentiableAt.hasDerivAt.ofReal_comp
    have hdpsi : HasDerivAt (fun t : ℝ ↦ ((deriv Real.riemannPsi t : ℝ) : ℂ))
        ((deriv (deriv Real.riemannPsi) y : ℝ) : ℂ) y :=
      (Real.hasDerivAt_deriv_riemannPsi hy).differentiableAt.hasDerivAt.ofReal_comp
    refine (((hpow1.const_mul 2).mul hdpsi).sub ((hpow0.const_mul (s - 1)).mul hpsi)).congr_deriv ?_
    have hy1 : (y : ℂ) ^ (s / 2) = (y : ℂ) ^ (s / 2 - 1) * (y : ℂ) := by
      conv_lhs => rw [show s / 2 = (s / 2 - 1) + 1 by ring]
      rw [Complex.cpow_add _ _ hyc, Complex.cpow_one]
    have hy2 : (y : ℂ) ^ (s / 2 + 1) = (y : ℂ) ^ (s / 2 - 1) * (y : ℂ) ^ 2 := by
      conv_lhs => rw [show s / 2 + 1 = (s / 2 - 1) + 2 by ring]
      rw [Complex.cpow_add _ _ hyc, Complex.cpow_two]
    simp only [F', g]; push_cast; rw [hy1, hy2]; ring
  have h1_int : IntegrableOn (fun y : ℝ ↦ (1 / 2 : ℂ) * ((y : ℂ) ^ (s / 2 - 1) * g y)) (Ioi 0) :=
    IntegrableOn.congr_fun (Integrable.const_mul hg_conv (1 / 2 : ℂ))
      (fun _ _ ↦ by simp only [smul_eq_mul]) measurableSet_Ioi
  have h2_int : IntegrableOn
      (fun y : ℝ ↦ (1 / 2 : ℂ) * s * (s - 1) * ((y : ℂ) ^ (s / 2 - 1) * (Real.riemannPsi y : ℂ)))
      (Ioi 0) :=
    (Real.integrableOn_cpow_mul_riemannPsi_Ioi (by linarith)).const_mul _
  have hcont0 : ContinuousWithinAt F (Ici 0) 0 := by
    rw [show Ici (0 : ℝ) = insert 0 (Ioi 0) from insert_Ioi.symm, continuousWithinAt_insert_self]
    simpa only [ContinuousWithinAt, hF0] using tendsto_riemannXi_antideriv_nhdsGT_zero hs
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hcont0 hderiv (h1_int.sub h2_int)
    (tendsto_riemannXi_antideriv_atTop s)
  rw [hF0, sub_zero] at hftc
  have hsub : ∫ y in Ioi (0 : ℝ), F' y =
      (1 / 2 : ℂ) * mellin g (s / 2) -
        (1 / 2 : ℂ) * s * (s - 1) *
          ∫ y in Ioi (0 : ℝ), (y : ℂ) ^ (s / 2 - 1) * (Real.riemannPsi y : ℂ) := by
    simp only [F']
    rw [integral_sub h1_int h2_int, integral_const_mul, integral_const_mul, mellin]
    simp only [smul_eq_mul]
  rw [hsub] at hftc
  have hs0 : s ≠ 0 := fun h ↦ by rw [h, zero_re] at hs; linarith
  have hs1 : s ≠ 1 := fun h ↦ by rw [h, one_re] at hs; linarith
  rw [hmellin_g, sub_eq_zero.mp hftc,
    Real.integral_Ioi_cpow_mul_riemannPsi_eq_completedRiemannZeta (by linarith),
    riemannXi_eq_mul_completedRiemannZeta hs0 hs1]

/-- **Global Mellin transform of Riemann's $\Phi$-kernel**: for every $s \in \mathbb{C}$,
$\mathcal{M}(\Phi)(s) = \xi(s)$. -/
theorem mellin_riemannXiKernel (s : ℂ) :
    mellin (fun x : ℝ ↦ (riemannXiKernel x : ℂ)) s = riemannXi s := by
  have hf : AnalyticOnNhd ℂ (mellin (fun x : ℝ ↦ (riemannXiKernel x : ℂ))) univ :=
    differentiable_mellin_riemannXiKernel.differentiableOn.analyticOnNhd isOpen_univ
  have hev : mellin (fun x : ℝ ↦ (riemannXiKernel x : ℂ)) =ᶠ[𝓝 (7 : ℂ)] riemannXi := by
    have hopen : IsOpen {z : ℂ | (6 : ℝ) < z.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (by norm_num : (6 : ℝ) < (7 : ℂ).re)] with z hz
    exact mellin_riemannXiKernel_of_six_lt_re hz
  exact hf.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_riemannXi isPreconnected_univ
    (mem_univ (7 : ℂ)) hev (mem_univ s)

/-- Integral form of the global Mellin transform identity: for every $s \in \mathbb{C}$,
$\int_0^\infty x^{s - 1} \Phi(x)\,dx = \xi(s)$. -/
theorem integral_Ioi_cpow_mul_riemannXiKernel (s : ℂ) :
    ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) * (riemannXiKernel x : ℂ) = riemannXi s := by
  simpa only [mellin, smul_eq_mul] using mellin_riemannXiKernel s

/-- Total mass of Riemann's theta kernel: $\int_0^\infty \Phi(x)\,dx = \frac{1}{2}$. -/
theorem integral_Ioi_riemannXiKernel :
    ∫ x in Ioi (0 : ℝ), riemannXiKernel x = 1 / 2 := by
  apply Complex.ofReal_injective
  have h := integral_Ioi_cpow_mul_riemannXiKernel 1
  simp only [sub_self, Complex.cpow_zero, one_mul, riemannXi_one] at h
  have hof : ∫ x in Ioi (0 : ℝ), (riemannXiKernel x : ℂ) =
      ((∫ x in Ioi (0 : ℝ), riemannXiKernel x : ℝ) : ℂ) :=
    integral_ofReal
  rw [hof] at h
  simpa using h

/-- Folded integral representation of `riemannXi` over $(1, \infty)$ for every $s \in \mathbb{C}$:
$$\xi(s) = \int_1^\infty \bigl(x^{s - 1} + x^{-s}\bigr)\,\Phi(x)\,dx.$$ -/
theorem riemannXi_eq_integral_Ioi_one (s : ℂ) :
    riemannXi s =
      ∫ x in Ioi (1 : ℝ), ((x : ℂ) ^ (s - 1) + (x : ℂ) ^ (-s)) * (riemannXiKernel x : ℂ) := by
  let h : ℝ → ℂ := (Ioi (1 : ℝ)).indicator fun t : ℝ ↦ (riemannXiKernel t : ℂ)
  have hconv_h : ∀ z : ℂ, MellinConvergent h z := fun z ↦ by
    have hi := (integrableOn_cpow_mul_riemannXiKernel z).mono_set (Ioi_subset_Ioi zero_le_one)
    have hind : IntegrableOn ((Ioi (1 : ℝ)).indicator
        fun x : ℝ ↦ (x : ℂ) ^ (z - 1) * (riemannXiKernel x : ℂ)) (Ioi 0) :=
      (integrableOn_indicator_iff (measurableSet_Ioi (a := (1 : ℝ))).nullMeasurableSet).mpr
        (hi.mono_set inter_subset_left)
    exact hind.congr_fun (fun x _ ↦ by simp only [h, smul_eq_mul, indicator_mul_right])
      measurableSet_Ioi
  have hae : ∀ᵐ x : ℝ ∂volume.restrict (Ioi (0 : ℝ)),
      (riemannXiKernel x : ℂ) = h x + (x : ℂ) ^ (-1 : ℂ) * h (1 / x) := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards [compl_mem_ae_iff.mpr
        (Subsingleton.measure_zero (s := {(1 : ℝ)}) subsingleton_singleton volume)]
      with x hx1 (hx0 : 0 < x)
    rcases lt_or_gt_of_ne (mem_compl_singleton_iff.mp hx1) with hlt | hgt
    · have hinv_gt : 1 < 1 / x := (one_lt_div hx0).mpr hlt
      simp only [h, indicator_of_notMem (notMem_Ioi.mpr hlt.le),
        indicator_of_mem (mem_Ioi.mpr hinv_gt), zero_add, Complex.cpow_neg_one]
      rw [riemannXiKernel_inv hx0, Complex.ofReal_mul,
        inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hx0.ne')]
    · have hinv_lt : 1 / x < 1 := (div_lt_one hx0).mpr hgt
      simp only [h, indicator_of_mem (mem_Ioi.mpr hgt),
        indicator_of_notMem (notMem_Ioi.mpr hinv_lt.le), mul_zero, add_zero]
  have hconv_inv : MellinConvergent (fun x : ℝ ↦ (x : ℂ) ^ (-1 : ℂ) * h (1 / x)) s := by
    refine (hasMellin_sub (mellinConvergent_riemannXiKernel s) (hconv_h s)).1.congr ?_
    filter_upwards [hae] with x hx
    simp only [smul_eq_mul, hx, add_sub_cancel_left]
  have hmellin_inv : mellin (fun x : ℝ ↦ (x : ℂ) ^ (-1 : ℂ) * h (1 / x)) s = mellin h (1 - s) := by
    have hstep1 : mellin (fun x : ℝ ↦ h (1 / x)) (s + (-1 : ℂ)) = mellin h (1 - s) := by
      simpa only [one_div, show -(s + (-1 : ℂ)) = 1 - s by ring] using
        mellin_comp_inv h (s + (-1 : ℂ))
    have hstep2 := mellin_cpow_smul (fun x : ℝ ↦ h (1 / x)) s (-1 : ℂ)
    rw [hstep1] at hstep2
    simpa only [smul_eq_mul] using hstep2
  have hmellin_h : ∀ z : ℂ,
      mellin h z = ∫ x in Ioi (1 : ℝ), (x : ℂ) ^ (z - 1) * (riemannXiKernel x : ℂ) := fun z ↦ by
    rw [mellin]
    have heq : (fun x : ℝ ↦ (x : ℂ) ^ (z - 1) • h x) =
        (Ioi 1).indicator (fun x : ℝ ↦ (x : ℂ) ^ (z - 1) * (riemannXiKernel x : ℂ)) := by
      ext x; simp only [h, smul_eq_mul, indicator_mul_right]
    rw [heq, setIntegral_indicator measurableSet_Ioi,
      inter_eq_right.mpr (Ioi_subset_Ioi zero_le_one)]
  have hi1 := (integrableOn_cpow_mul_riemannXiKernel s).mono_set (Ioi_subset_Ioi zero_le_one)
  have hi2 : IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (-s) * (riemannXiKernel x : ℂ)) (Ioi 1) := by
    simpa only [show (1 - s) - 1 = -s by ring] using
      (integrableOn_cpow_mul_riemannXiKernel (1 - s)).mono_set (Ioi_subset_Ioi zero_le_one)
  calc riemannXi s
      = mellin (fun x : ℝ ↦ (riemannXiKernel x : ℂ)) s := (mellin_riemannXiKernel s).symm
    _ = mellin (fun x : ℝ ↦ h x + (x : ℂ) ^ (-1 : ℂ) * h (1 / x)) s :=
        integral_congr_ae (hae.mono fun x hx ↦ by dsimp only; rw [hx])
    _ = mellin h s + mellin (fun x : ℝ ↦ (x : ℂ) ^ (-1 : ℂ) * h (1 / x)) s :=
        (hasMellin_add (hconv_h s) hconv_inv).2
    _ = mellin h s + mellin h (1 - s) := by rw [hmellin_inv]
    _ = (∫ x in Ioi (1 : ℝ), (x : ℂ) ^ (s - 1) * (riemannXiKernel x : ℂ)) +
          ∫ x in Ioi (1 : ℝ), (x : ℂ) ^ (-s) * (riemannXiKernel x : ℂ) := by
        rw [hmellin_h s, hmellin_h (1 - s), show (1 - s) - 1 = -s by ring]
    _ = ∫ x in Ioi (1 : ℝ), ((x : ℂ) ^ (s - 1) + (x : ℂ) ^ (-s)) * (riemannXiKernel x : ℂ) := by
        rw [← integral_add hi1 hi2]
        exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring

/-- Integrability of the cosine transform integrand $u \mapsto e^{u / 2} \Phi(e^u) \cos(t u)$ on
$(0, \infty)$ for every $t \in \mathbb{R}$. -/
theorem integrableOn_exp_half_mul_riemannXiKernel_mul_cos (t : ℝ) :
    IntegrableOn
      (fun u : ℝ ↦ Real.exp (u / 2) * riemannXiKernel (Real.exp u) * Real.cos (t * u)) (Ioi 0) := by
  obtain ⟨C, _, hbd⟩ := exists_riemannXiKernel_le_exp_neg_sq zero_lt_one
  have hint_exp : IntegrableOn (fun u : ℝ ↦ C * Real.exp (-(3 / 2 : ℝ) * u)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by norm_num : -(3 / 2 : ℝ) < 0) 0).const_mul C
  have hcont : ContinuousOn
      (fun u : ℝ ↦ Real.exp (u / 2) * riemannXiKernel (Real.exp u) * Real.cos (t * u)) (Ioi 0) :=
    ((Real.continuous_exp.comp (continuous_id.div_const 2)).continuousOn.mul
      (continuousOn_riemannXiKernel.comp Real.continuous_exp.continuousOn
        (fun u _ ↦ Real.exp_pos u))).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn
  refine hint_exp.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
  have hsq_ge : 2 * u ≤ Real.exp u ^ 2 := by
    rw [← Real.exp_natCast_mul]
    have h := Real.add_one_le_exp ((2 : ℕ) * u)
    push_cast at h ⊢
    linarith
  have hphi := hbd (Real.exp u) (Real.one_le_exp hu.le)
  have hcos : |Real.cos (t * u)| ≤ 1 := Real.abs_cos_le_one (t * u)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
    abs_of_nonneg (riemannXiKernel_nonneg _)]
  calc Real.exp (u / 2) * riemannXiKernel (Real.exp u) * |Real.cos (t * u)|
      ≤ Real.exp (u / 2) * (C * Real.exp (-Real.exp u ^ 2)) * 1 := by gcongr
    _ = C * (Real.exp (u / 2) * Real.exp (-Real.exp u ^ 2)) := by ring
    _ ≤ C * (Real.exp (u / 2) * Real.exp (-(2 * u))) := by gcongr
    _ = C * Real.exp (-(3 / 2 : ℝ) * u) := by rw [← Real.exp_add]; congr 2; ring

/-- Fourier cosine representation of the centered Riemann $\Xi$-function on $\mathbb{R}$:
$$\Xi(t) = 2 \int_0^\infty e^{u / 2}\,\Phi(e^u)\,\cos(t u)\,du.$$ -/
theorem riemannBigXi_ofReal_eq_two_mul_integral_cos (t : ℝ) :
    riemannBigXi (t : ℂ) =
      2 * ∫ u in Ioi (0 : ℝ),
        ((Real.exp (u / 2) * riemannXiKernel (Real.exp u) * Real.cos (t * u) : ℝ) : ℂ) := by
  rw [riemannBigXi_def, riemannXi_eq_integral_Ioi_one]
  have himage : Real.exp '' Ioi (0 : ℝ) = Ioi 1 := by
    ext x
    simp only [mem_image, mem_Ioi]
    exact ⟨fun ⟨_, hu, h⟩ ↦ h ▸ Real.one_lt_exp_iff.mpr hu,
      fun hx ↦ ⟨Real.log x, Real.log_pos hx, Real.exp_log (zero_lt_one.trans hx)⟩⟩
  have hderiv : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt Real.exp (Real.exp u) (Ioi 0) u :=
    fun u _ ↦ (Real.hasDerivAt_exp u).hasDerivWithinAt
  rw [← himage, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv
    Real.exp_injective.injOn, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
  rw [abs_of_pos (Real.exp_pos u), Complex.real_smul]
  have hexp_cpow : ∀ z : ℂ, ((Real.exp u : ℝ) : ℂ) ^ z = Complex.exp (z * (u : ℂ)) := fun z ↦ by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos u).ne'),
      ← Complex.ofReal_log (Real.exp_pos u).le, Real.log_exp, mul_comm]
  rw [hexp_cpow, hexp_cpow,
    show ((1 / 2 : ℂ) + (t : ℂ) * I - 1) * (u : ℂ) =
      -((u : ℂ) / 2) + ((t * u : ℝ) : ℂ) * I by push_cast; ring,
    show -((1 / 2 : ℂ) + (t : ℂ) * I) * (u : ℂ) =
      -((u : ℂ) / 2) + (-((t * u : ℝ) : ℂ) * I) by push_cast; ring,
    Complex.exp_add, Complex.exp_add, ← mul_add,
    show Complex.exp (((t * u : ℝ) : ℂ) * I) + Complex.exp (-((t * u : ℝ) : ℂ) * I) =
      2 * Complex.cos ((t * u : ℝ) : ℂ) by rw [Complex.cos]; ring,
    ← Complex.ofReal_cos, Complex.ofReal_exp, ← mul_assoc, ← mul_assoc, ← Complex.exp_add,
    show (u : ℂ) + -((u : ℂ) / 2) = (((u / 2 : ℝ) : ℂ)) by push_cast; ring,
    ← Complex.ofReal_exp]
  push_cast
  ring

/-- Real-valued Fourier cosine representation of $\Xi(t)$ for $t \in \mathbb{R}$:
$$\mathrm{Re}\,\Xi(t) = 2 \int_0^\infty e^{u / 2}\,\Phi(e^u)\,\cos(t u)\,du.$$ -/
theorem riemannBigXi_ofReal_re_eq_two_mul_integral_cos (t : ℝ) :
    (riemannBigXi (t : ℂ)).re =
      2 * ∫ u in Ioi (0 : ℝ),
        Real.exp (u / 2) * riemannXiKernel (Real.exp u) * Real.cos (t * u) := by
  have h := congrArg Complex.re (riemannBigXi_ofReal_eq_two_mul_integral_cos t)
  have hof :
      ∫ u in Ioi (0 : ℝ),
          ((Real.exp (u / 2) * riemannXiKernel (Real.exp u) * Real.cos (t * u) : ℝ) : ℂ) =
        ((∫ u in Ioi (0 : ℝ),
          Real.exp (u / 2) * riemannXiKernel (Real.exp u) * Real.cos (t * u) : ℝ) : ℂ) :=
    integral_ofReal
  rw [hof] at h
  simpa using h

end MellinTransform

/-! ### 3. Inverse Mellin and Fourier Cosine Inversion Formulas for $\xi$ and $\Xi$ -/

section Inversion

/-- **Inverse Mellin formula for `riemannXi`**: along every vertical line $\mathrm{Re}(s) = c$ and
for every $x > 0$, the inverse Mellin transform of $\xi$ recovers Riemann's theta kernel $\Phi(x)$.
-/
theorem mellinInv_riemannXi (c : ℝ) {x : ℝ} (hx : 0 < x) :
    mellinInv c riemannXi x = (riemannXiKernel x : ℂ) := by
  have hfun : mellin (fun y : ℝ ↦ (riemannXiKernel y : ℂ)) = riemannXi :=
    funext mellin_riemannXiKernel
  rw [← hfun]
  exact mellinInv_mellin_eq c (fun y : ℝ ↦ (riemannXiKernel y : ℂ)) hx
    (mellinConvergent_riemannXiKernel c)
    (by rw [hfun]; exact verticalIntegrable_riemannXi c)
    (Complex.continuous_ofReal.continuousAt.comp (continuousAt_riemannXiKernel hx))

/-- **Bromwich vertical-line inversion for `riemannXi`**: for every $c \in \mathbb{R}$ and $x > 0$,
$$\frac{1}{2\pi i} \int_{(c)} x^{-s}\,\xi(s)\,ds = \Phi(x).$$ -/
theorem verticalLineIntegral_cpow_neg_mul_riemannXi (c : ℝ) {x : ℝ} (hx : 0 < x) :
    verticalLineIntegral c (fun s ↦ (x : ℂ) ^ (-s) * riemannXi s) = (riemannXiKernel x : ℂ) := by
  rw [← mellinInv_eq_verticalLineIntegral, mellinInv_riemannXi c hx]

/-- Integrability of $t \mapsto \Xi(t) \cos(t u)$ on $\mathbb{R}$ for every $u \in \mathbb{R}$. -/
theorem integrable_riemannBigXi_mul_cos (u : ℝ) :
    Integrable (fun t : ℝ ↦ riemannBigXi (t : ℂ) * (Real.cos (t * u) : ℂ)) := by
  have hxi : Integrable (fun t : ℝ ↦ riemannBigXi (t : ℂ)) := by
    simpa only [Complex.VerticalIntegrable, riemannBigXi_def, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_ofNat] using verticalIntegrable_riemannXi (1 / 2)
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ riemannBigXi (t : ℂ) * (Real.cos (t * u) : ℂ))
      volume :=
    ((continuous_riemannBigXi.comp Complex.continuous_ofReal).mul
      (Complex.continuous_ofReal.comp (Real.continuous_cos.comp
        (continuous_id.mul continuous_const)))).aestronglyMeasurable
  refine hxi.norm.mono' hmeas (Eventually.of_forall fun t ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one (t * u))

/-- Full-line Fourier cosine inversion for $\Xi$: for every $u \in \mathbb{R}$,
$$\int_{-\infty}^{\infty} \Xi(t)\,\cos(t u)\,dt = 2\pi\,e^{u / 2}\,\Phi(e^u).$$ -/
theorem integral_riemannBigXi_mul_cos (u : ℝ) :
    ∫ t : ℝ, riemannBigXi (t : ℂ) * (Real.cos (t * u) : ℂ) =
      2 * (Real.pi : ℂ) * (Real.exp (u / 2) : ℂ) * (riemannXiKernel (Real.exp u) : ℂ) := by
  have hinv := verticalLineIntegral_cpow_neg_mul_riemannXi (1 / 2) (Real.exp_pos u)
  rw [verticalLineIntegral_def] at hinv
  have hintegrand :
      (fun t : ℝ ↦ ((Real.exp u : ℝ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)) *
          riemannXi (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)) =
        fun t : ℝ ↦ (Real.exp (-(u / 2)) : ℂ) *
          (riemannBigXi (t : ℂ) * (Real.cos (t * u) : ℂ) -
            I * (riemannBigXi (t : ℂ) * (Real.sin (t * u) : ℂ))) := by
    ext t
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos u).ne'),
      ← Complex.ofReal_log (Real.exp_pos u).le, Real.log_exp]
    have hexp :
        (u : ℂ) * -(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) =
          ((-(u / 2) : ℝ) : ℂ) + (-((t * u : ℝ) : ℂ)) * I := by
      push_cast
      ring
    rw [hexp, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I, Complex.cos_neg,
      Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hxi : riemannXi (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) = riemannBigXi (t : ℂ) := by
      simp [riemannBigXi_def]
    rw [hxi]
    ring
  rw [hintegrand, integral_const_mul] at hinv
  have hsin_int : Integrable (fun t : ℝ ↦ I * (riemannBigXi (t : ℂ) * (Real.sin (t * u) : ℂ))) := by
    have hxi : Integrable (fun t : ℝ ↦ riemannBigXi (t : ℂ)) := by
      simpa only [Complex.VerticalIntegrable, riemannBigXi_def, Complex.ofReal_div,
        Complex.ofReal_one, Complex.ofReal_ofNat] using verticalIntegrable_riemannXi (1 / 2)
    have hmeas : AEStronglyMeasurable
        (fun t : ℝ ↦ I * (riemannBigXi (t : ℂ) * (Real.sin (t * u) : ℂ))) volume :=
      (continuous_const.mul ((continuous_riemannBigXi.comp Complex.continuous_ofReal).mul
        (Complex.continuous_ofReal.comp (Real.continuous_sin.comp
          (continuous_id.mul continuous_const))))).aestronglyMeasurable
    refine hxi.norm.mono' hmeas (Eventually.of_forall fun t ↦ ?_)
    rw [norm_mul, Complex.norm_I, one_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_sin_le_one (t * u))
  have hsin_zero : ∫ t : ℝ, I * (riemannBigXi (t : ℂ) * (Real.sin (t * u) : ℂ)) = 0 := by
    have hneg :
        ∫ t : ℝ, I * (riemannBigXi (t : ℂ) * (Real.sin (t * u) : ℂ)) =
          -(∫ t : ℝ, I * (riemannBigXi (t : ℂ) * (Real.sin (t * u) : ℂ))) := by
      rw [← integral_neg]
      conv_lhs => rw [← integral_neg_eq_self]
      refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      simp only [Complex.ofReal_neg, riemannBigXi_neg, neg_mul, Real.sin_neg]
      ring
    have h2 : (2 : ℂ) * ∫ t : ℝ, I * (riemannBigXi (t : ℂ) * (Real.sin (t * u) : ℂ)) = 0 := by
      linear_combination hneg
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  rw [integral_sub (integrable_riemannBigXi_mul_cos u) hsin_int, hsin_zero, sub_zero] at hinv
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := by simp [Real.pi_ne_zero]
  have hexp_cancel : (Real.exp (u / 2) : ℂ) * (Real.exp (-(u / 2)) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
  calc ∫ t : ℝ, riemannBigXi (t : ℂ) * (Real.cos (t * u) : ℂ)
      = 2 * (Real.pi : ℂ) * (1 / (2 * (Real.pi : ℂ))) *
          ((Real.exp (u / 2) : ℂ) * (Real.exp (-(u / 2)) : ℂ)) *
            ∫ t : ℝ, riemannBigXi (t : ℂ) * (Real.cos (t * u) : ℂ) := by
        rw [hexp_cancel, mul_one_div_cancel h2pi, one_mul, one_mul]
    _ = 2 * (Real.pi : ℂ) * (Real.exp (u / 2) : ℂ) *
          (1 / (2 * (Real.pi : ℂ)) * ((Real.exp (-(u / 2)) : ℂ) *
            ∫ t : ℝ, riemannBigXi (t : ℂ) * (Real.cos (t * u) : ℂ))) := by ring
    _ = 2 * (Real.pi : ℂ) * (Real.exp (u / 2) : ℂ) * (riemannXiKernel (Real.exp u) : ℂ) := by
        rw [hinv]

/-- Half-line real Fourier cosine inversion for $\Xi$: for every $u \in \mathbb{R}$,
$$\frac{1}{\pi} \int_0^\infty \mathrm{Re}\,\Xi(t)\,\cos(t u)\,dt
  = e^{u / 2}\,\Phi(e^u).$$ -/
theorem integral_Ioi_riemannBigXi_re_mul_cos (u : ℝ) :
    (1 / Real.pi) * ∫ t in Ioi (0 : ℝ), (riemannBigXi (t : ℂ)).re * Real.cos (t * u) =
      Real.exp (u / 2) * riemannXiKernel (Real.exp u) := by
  set f : ℝ → ℝ := fun t ↦ (riemannBigXi (t : ℂ)).re * Real.cos (t * u)
  have hfull_re : ∫ t : ℝ, f t = 2 * Real.pi * Real.exp (u / 2) * riemannXiKernel (Real.exp u) := by
    have h := congrArg Complex.re (integral_riemannBigXi_mul_cos u)
    have hre : (∫ t : ℝ, riemannBigXi (t : ℂ) * (Real.cos (t * u) : ℂ)).re =
        ∫ t : ℝ, (riemannBigXi (t : ℂ) * (Real.cos (t * u) : ℂ)).re :=
      (integral_re (integrable_riemannBigXi_mul_cos u)).symm
    rw [hre] at h
    have hcongr :
        (fun t : ℝ ↦ (riemannBigXi (t : ℂ) * (Real.cos (t * u) : ℂ)).re) = f := by
      ext t
      simp only [f, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    rw [hcongr] at h
    rw [show 2 * (Real.pi : ℂ) * (Real.exp (u / 2) : ℂ) * (riemannXiKernel (Real.exp u) : ℂ) =
      ((2 * Real.pi * Real.exp (u / 2) * riemannXiKernel (Real.exp u) : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_re] at h
    exact h
  have hf_abs : (fun t : ℝ ↦ f |t|) = f := by
    ext t
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht]
    · rw [abs_of_nonpos ht]
      simp only [f, Complex.ofReal_neg, riemannBigXi_neg, neg_mul, Real.cos_neg]
  have hsplit : ∫ t : ℝ, f t = 2 * ∫ t in Ioi (0 : ℝ), f t := by
    conv_lhs => rw [← hf_abs]
    exact integral_comp_abs
  rw [hsplit] at hfull_re
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  linarith

end Inversion
