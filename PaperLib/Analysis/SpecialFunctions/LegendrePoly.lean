module

public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Legendre
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import PaperLib.Analysis.Approximation.LegendreProjection
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Analytic Bounds and Energy Inequality for Legendre Polynomials

Builds on the canonical real Legendre polynomials `Polynomial.legendre` ($P_\ell \in \mathbb{R}[X]$)
from `PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Legendre` and the uniform bound
`Polynomial.abs_legendre_eval_le_one` and derivative recurrence
`Polynomial.derivative_legendre_succ_two_sub` from
`PaperLib.Analysis.Approximation.LegendreProjection` to establish pointwise real-variable
calculus identities, the Sturm--Liouville energy bound on $[-1, 1]$, strict interior and
higher-derivative bounds, and trigonometric small-angle bounds for $1 - P_\ell(\cos \theta)$.

## Main declarations

* `Polynomial.deriv_legendre_eval_eq`, `Polynomial.deriv_deriv_legendre_eval_eq`,
  `Polynomial.legendre_eval_ode`, `Polynomial.deriv_legendreEnergy`,
  `Polynomial.legendreEnergy_le`: identification of analytic `deriv` with algebraic polynomial
  `derivative`, pointwise Legendre differential equation, and Sturm--Liouville energy inequality on
  $[-1, 1]$.
* `Polynomial.abs_legendre_eval_lt_one`, `Polynomial.abs_deriv_legendre_eval_le`,
  `Polynomial.abs_secondDeriv_legendre_eval_le`: strict interior bound $|P_\ell(t)| < 1$ on
  $(-1, 1)$, first-derivative bound $|P_\ell'(t)| \le \ell(\ell + 1)/2$, and second-derivative
  bound $|P_\ell''(t)| \le \ell^4$ on $[-1, 1]$.
* `Polynomial.one_sub_legendre_cos_nonneg`, `Polynomial.one_sub_legendre_cos_pos`,
  `Polynomial.one_sub_legendre_cos_le`, `Polynomial.one_sub_legendre_cos_ge`: trigonometric
  nonnegativity, strict positivity on $(0, \pi)$, and two-sided quadratic small-angle bounds for
  $1 - P_\ell(\cos \theta)$.

## References

* G. Szegő, *Orthogonal Polynomials*, Amer. Math. Soc. Colloq. Publ. 23, 1939,
  DOI `10.1090/coll/023`.
* G. E. Andrews, R. Askey, and R. Roy, *Special Functions*, Cambridge Univ. Press, 1999,
  DOI `10.1017/cbo9781107325937`.
* P. Deift, *Orthogonal Polynomials and Random Matrices: A Riemann-Hilbert Approach*, Amer. Math.
  Soc., 2000, DOI `10.1090/cln/003`.
* W. Gautschi, *Orthogonal Polynomials: Computation and Approximation*, Oxford Univ. Press, 2004,
  DOI `10.1093/oso/9780198506720.001.0001`.
* Marco Carfagnini, *A note on small probabilities for spherical random fields at a critical
  regime*, arXiv:2508.08562 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set Topology

namespace Polynomial

private lemma nat_two_step_induction {P : ℕ → Prop} (h0 : P 0) (h1 : P 1)
    (hstep : ∀ n : ℕ, P n → P (n + 1) → P (n + 2)) : ∀ n : ℕ, P n := by
  have hpair : ∀ n : ℕ, P n ∧ P (n + 1) := by
    intro n
    induction n with
    | zero => exact ⟨h0, h1⟩
    | succ n ih => exact ⟨ih.2, hstep n ih.1 ih.2⟩
  exact fun n ↦ (hpair n).1

/-! ### Analytic derivatives, Legendre ODE, and Sturm--Liouville energy bound -/

/-- Analytic first derivative of `t ↦ (legendre ℓ).eval t` equals evaluation of the formal
polynomial derivative `derivative (legendre ℓ)`. -/
theorem deriv_legendre_eval_eq (ℓ : ℕ) (t : ℝ) :
    deriv (fun s : ℝ ↦ (legendre ℓ).eval s) t = (derivative (legendre ℓ)).eval t :=
  ((legendre ℓ).hasDerivAt t).deriv

/-- Analytic second derivative of `t ↦ (legendre ℓ).eval t` equals evaluation of
`derivative^[2] (legendre ℓ)`. -/
theorem deriv_deriv_legendre_eval_eq (ℓ : ℕ) (t : ℝ) :
    deriv (deriv (fun s : ℝ ↦ (legendre ℓ).eval s)) t =
      (derivative^[2] (legendre ℓ)).eval t := by
  have hfn : deriv (fun s : ℝ ↦ (legendre ℓ).eval s) =
      fun s : ℝ ↦ (derivative (legendre ℓ)).eval s :=
    _root_.funext (deriv_legendre_eval_eq ℓ)
  rw [hfn, ((derivative (legendre ℓ)).hasDerivAt t).deriv, Function.iterate_succ_apply',
    Function.iterate_one]

private lemma differentiable_deriv_legendre_eval (ℓ : ℕ) :
    Differentiable ℝ (deriv (fun s : ℝ ↦ (legendre ℓ).eval s)) := by
  have hfn : deriv (fun s : ℝ ↦ (legendre ℓ).eval s) =
      fun s : ℝ ↦ (derivative (legendre ℓ)).eval s :=
    _root_.funext (deriv_legendre_eval_eq ℓ)
  rw [hfn]
  exact (derivative (legendre ℓ)).differentiable

/-- Pointwise Legendre differential equation for analytic derivatives of `Polynomial.legendre`:
$(1 - t^2) P_\ell''(t) - 2 t P_\ell'(t) + \ell(\ell + 1) P_\ell(t) = 0$. -/
theorem legendre_eval_ode (ℓ : ℕ) (t : ℝ) :
    (1 - t ^ 2) * deriv (deriv (fun s : ℝ ↦ (legendre ℓ).eval s)) t -
      2 * t * deriv (fun s : ℝ ↦ (legendre ℓ).eval s) t +
      (ℓ : ℝ) * ((ℓ : ℝ) + 1) * (legendre ℓ).eval t = 0 := by
  rw [deriv_deriv_legendre_eval_eq, deriv_legendre_eval_eq]
  have hode := iterate_derivative_legendre_eval_ode ℓ 0 t
  simp only [Nat.cast_zero, zero_add, add_zero, sub_zero, mul_one,
    Function.iterate_zero, Function.iterate_one, id_eq] at hode
  exact hode

/-- Derivative identity for the Legendre energy functional
$E_\ell(t) = (1 - t^2)(P_\ell'(t))^2 + \ell(\ell + 1) P_\ell(t)^2$:
$E_\ell'(t) = 2 t (P_\ell'(t))^2$. -/
theorem deriv_legendreEnergy (ℓ : ℕ) (t : ℝ) :
    deriv (fun s : ℝ ↦ (1 - s ^ 2) * deriv (fun u : ℝ ↦ (legendre ℓ).eval u) s ^ 2 +
      (ℓ : ℝ) * ((ℓ : ℝ) + 1) * (legendre ℓ).eval s ^ 2) t =
      2 * t * deriv (fun u : ℝ ↦ (legendre ℓ).eval u) t ^ 2 := by
  have hdP : HasDerivAt (fun s : ℝ ↦ (legendre ℓ).eval s)
      (deriv (fun u : ℝ ↦ (legendre ℓ).eval u) t) t := by
    rw [deriv_legendre_eval_eq]
    exact (legendre ℓ).hasDerivAt t
  have hdP' : HasDerivAt (deriv (fun u : ℝ ↦ (legendre ℓ).eval u))
      (deriv (deriv (fun u : ℝ ↦ (legendre ℓ).eval u)) t) t :=
    (differentiable_deriv_legendre_eval ℓ t).hasDerivAt
  have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2) (-2 * t) t := by
    convert (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_pow 2 t) using 1
    ring
  have h2 : HasDerivAt (fun s : ℝ ↦ deriv (fun u : ℝ ↦ (legendre ℓ).eval u) s ^ 2)
      (2 * deriv (fun u : ℝ ↦ (legendre ℓ).eval u) t *
        deriv (deriv (fun u : ℝ ↦ (legendre ℓ).eval u)) t) t := by
    convert hdP'.fun_mul hdP' using 1
    · ext s; ring
    · ring
  have h3 : HasDerivAt
      (fun s : ℝ ↦ (ℓ : ℝ) * ((ℓ : ℝ) + 1) * (legendre ℓ).eval s ^ 2)
      ((ℓ : ℝ) * ((ℓ : ℝ) + 1) *
        (2 * (legendre ℓ).eval t * deriv (fun u : ℝ ↦ (legendre ℓ).eval u) t)) t := by
    have hsq : HasDerivAt (fun s : ℝ ↦ (legendre ℓ).eval s ^ 2)
        (2 * (legendre ℓ).eval t * deriv (fun u : ℝ ↦ (legendre ℓ).eval u) t) t := by
      convert hdP.fun_mul hdP using 1
      · ext s; ring
      · ring
    exact hsq.const_mul ((ℓ : ℝ) * ((ℓ : ℝ) + 1))
  rw [((h1.fun_mul h2).fun_add h3).deriv]
  have hode := legendre_eval_ode ℓ t
  linear_combination 2 * deriv (fun u : ℝ ↦ (legendre ℓ).eval u) t * hode

/-- Energy bound on $[-1, 1]$: for every $\ell \in \mathbb{N}$ and $t \in [-1, 1]$,
$(1 - t^2)(P_\ell'(t))^2 + \ell(\ell + 1) P_\ell(t)^2 \le \ell(\ell + 1)$. -/
theorem legendreEnergy_le {ℓ : ℕ} {t : ℝ} (ht : t ∈ Icc (-1) 1) :
    (1 - t ^ 2) * deriv (fun s : ℝ ↦ (legendre ℓ).eval s) t ^ 2 +
      (ℓ : ℝ) * ((ℓ : ℝ) + 1) * (legendre ℓ).eval t ^ 2 ≤
      (ℓ : ℝ) * ((ℓ : ℝ) + 1) := by
  set E : ℝ → ℝ := fun s : ℝ ↦
    (1 - s ^ 2) * deriv (fun u : ℝ ↦ (legendre ℓ).eval u) s ^ 2 +
      (ℓ : ℝ) * ((ℓ : ℝ) + 1) * (legendre ℓ).eval s ^ 2
  have hEdiff : Differentiable ℝ E := by
    have h1 : Differentiable ℝ (fun s : ℝ ↦ (1 : ℝ) - s ^ 2) :=
      (differentiable_const 1).sub (differentiable_id.pow 2)
    have h2 : Differentiable ℝ (fun s : ℝ ↦ deriv (fun u : ℝ ↦ (legendre ℓ).eval u) s ^ 2) :=
      (differentiable_deriv_legendre_eval ℓ).pow 2
    have h3 : Differentiable ℝ
        (fun s : ℝ ↦ (ℓ : ℝ) * ((ℓ : ℝ) + 1) * (legendre ℓ).eval s ^ 2) :=
      ((legendre ℓ).differentiable.pow 2).const_mul _
    exact (h1.mul h2).add h3
  rcases le_total 0 t with ht0 | ht0
  · have hmono : MonotoneOn E (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hEdiff.continuous.continuousOn
        hEdiff.differentiableOn fun s hs ↦ ?_
      rw [interior_Ici] at hs
      rw [deriv_legendreEnergy]
      exact mul_nonneg (mul_nonneg zero_le_two (mem_Ioi.mp hs).le) (sq_nonneg _)
    have hle := hmono (mem_Ici.mpr ht0) (mem_Ici.mpr zero_le_one) ht.2
    have hE1 : E 1 = (ℓ : ℝ) * ((ℓ : ℝ) + 1) := by
      simp only [E, legendre_eval_one]
      ring
    linarith
  · have hanti : AntitoneOn E (Iic 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Iic 0) hEdiff.continuous.continuousOn
        hEdiff.differentiableOn fun s hs ↦ ?_
      rw [interior_Iic] at hs
      rw [deriv_legendreEnergy]
      have hs0 : s ≤ 0 := (mem_Iio.mp hs).le
      nlinarith [sq_nonneg (deriv (fun u : ℝ ↦ (legendre ℓ).eval u) s)]
    have hle := hanti (mem_Iic.mpr (by norm_num)) (mem_Iic.mpr ht0) ht.1
    have hEneg1 : E (-1) = (ℓ : ℝ) * ((ℓ : ℝ) + 1) := by
      simp only [E, legendre_eval_neg_one]
      have hsq : ((-1 : ℝ) ^ ℓ) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      rw [hsq]
      ring
    linarith

/-! ### Strict interior and derivative bounds on `[-1, 1]` -/

/-- Strict interior bound $|P_\ell(t)| < 1$ for every $\ell \ge 1$ and $t \in (-1, 1)$. -/
theorem abs_legendre_eval_lt_one {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {t : ℝ} (ht : t ∈ Ioo (-1) 1) :
    |(legendre ℓ).eval t| < 1 := by
  have hle : |(legendre ℓ).eval t| ≤ 1 := abs_legendre_eval_le_one ℓ ⟨ht.1.le, ht.2.le⟩
  refine lt_of_le_of_ne hle fun habs ↦ ?_
  have hsq_t : (legendre ℓ).eval t ^ 2 = 1 := by
    rw [← sq_abs, habs, one_pow]
  set s : ℝ := |t|
  have hs0 : 0 ≤ s := abs_nonneg t
  have hs1 : s < 1 := abs_lt.mpr ht
  have hsq_s : (legendre ℓ).eval s ^ 2 = 1 := by
    rcases le_total 0 t with ht0 | ht0
    · simp only [s, abs_of_nonneg ht0, hsq_t]
    · simp only [s, abs_of_nonpos ht0, legendre_eval_neg]
      calc ((-1 : ℝ) ^ ℓ * (legendre ℓ).eval t) ^ 2
          = ((-1 : ℝ) ^ ℓ) ^ 2 * (legendre ℓ).eval t ^ 2 := by ring
        _ = 1 := by
          have : ((-1 : ℝ) ^ ℓ) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
          rw [this, hsq_t, mul_one]
  set E : ℝ → ℝ := fun u : ℝ ↦
    (1 - u ^ 2) * deriv (fun x : ℝ ↦ (legendre ℓ).eval x) u ^ 2 +
      (ℓ : ℝ) * ((ℓ : ℝ) + 1) * (legendre ℓ).eval u ^ 2
  have hEdiff : Differentiable ℝ E := by
    have h1 : Differentiable ℝ (fun u : ℝ ↦ (1 : ℝ) - u ^ 2) :=
      (differentiable_const 1).sub (differentiable_id.pow 2)
    have h2 : Differentiable ℝ (fun u : ℝ ↦ deriv (fun x : ℝ ↦ (legendre ℓ).eval x) u ^ 2) :=
      (differentiable_deriv_legendre_eval ℓ).pow 2
    have h3 : Differentiable ℝ
        (fun u : ℝ ↦ (ℓ : ℝ) * ((ℓ : ℝ) + 1) * (legendre ℓ).eval u ^ 2) :=
      ((legendre ℓ).differentiable.pow 2).const_mul _
    exact (h1.mul h2).add h3
  have hEmono : MonotoneOn E (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hEdiff.continuous.continuousOn
      hEdiff.differentiableOn fun u hu ↦ ?_
    rw [interior_Ici] at hu
    rw [deriv_legendreEnergy]
    exact mul_nonneg (mul_nonneg zero_le_two (mem_Ioi.mp hu).le) (sq_nonneg _)
  have hEs_ge : (ℓ : ℝ) * ((ℓ : ℝ) + 1) ≤ E s := by
    have h1ms : 0 ≤ 1 - s ^ 2 := by nlinarith
    have hterm1 : 0 ≤ (1 - s ^ 2) * deriv (fun x : ℝ ↦ (legendre ℓ).eval x) s ^ 2 :=
      mul_nonneg h1ms (sq_nonneg _)
    simp only [E, hsq_s, mul_one]
    linarith
  have hE1 : E 1 = (ℓ : ℝ) * ((ℓ : ℝ) + 1) := by
    simp only [E, legendre_eval_one]
    ring
  have hEconst : ∀ u ∈ Icc s 1, E u = (ℓ : ℝ) * ((ℓ : ℝ) + 1) := by
    intro u hu
    have hle1 : E u ≤ E 1 := hEmono (mem_Ici.mpr (hs0.trans hu.1)) (mem_Ici.mpr zero_le_one) hu.2
    have hge1 : E s ≤ E u := hEmono (mem_Ici.mpr hs0) (mem_Ici.mpr (hs0.trans hu.1)) hu.1
    linarith
  have hP'zero : ∀ u ∈ Ioo s 1, deriv (fun x : ℝ ↦ (legendre ℓ).eval x) u = 0 := by
    intro u hu
    have hu_pos : 0 < u := lt_of_le_of_lt hs0 hu.1
    have hcongr : E =ᶠ[𝓝 u] fun _ : ℝ ↦ (ℓ : ℝ) * ((ℓ : ℝ) + 1) :=
      Filter.eventually_of_mem (Ioo_mem_nhds hu.1 hu.2) fun x hx ↦
        hEconst x ⟨hx.1.le, hx.2.le⟩
    have hderiv0 : deriv E u = 0 := by
      rw [hcongr.deriv_eq, deriv_const']
    rw [deriv_legendreEnergy] at hderiv0
    have hsq0 : deriv (fun x : ℝ ↦ (legendre ℓ).eval x) u ^ 2 = 0 :=
      (mul_eq_zero.mp hderiv0).resolve_left (mul_ne_zero two_ne_zero hu_pos.ne')
    exact sq_eq_zero_iff.mp hsq0
  set m : ℝ := (s + 1) / 2
  have hm_mem : m ∈ Ioo s 1 := by
    simp only [m]
    exact ⟨by linarith, by linarith⟩
  have hP''m : deriv (deriv (fun x : ℝ ↦ (legendre ℓ).eval x)) m = 0 := by
    have hcongr : deriv (fun x : ℝ ↦ (legendre ℓ).eval x) =ᶠ[𝓝 m] fun _ : ℝ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (Ioo_mem_nhds hm_mem.1 hm_mem.2) hP'zero
    rw [hcongr.deriv_eq, deriv_const']
  have hc_pos : (0 : ℝ) < (ℓ : ℝ) * ((ℓ : ℝ) + 1) := by
    have : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    positivity
  have hPm_sq : (legendre ℓ).eval m ^ 2 = 1 := by
    have hEm := hEconst m ⟨hm_mem.1.le, hm_mem.2.le⟩
    simp only [E, hP'zero m hm_mem, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, zero_add] at hEm
    exact mul_left_cancel₀ hc_pos.ne' (by linarith)
  have hode := legendre_eval_ode ℓ m
  rw [hP''m, hP'zero m hm_mem] at hode
  simp only [mul_zero, sub_self, zero_add] at hode
  have hPm_zero : (legendre ℓ).eval m = 0 := (mul_eq_zero.mp hode).resolve_left hc_pos.ne'
  rw [hPm_zero] at hPm_sq
  norm_num at hPm_sq

/-- First-derivative bound $|P_\ell'(t)| \le \ell(\ell + 1) / 2$ on $[-1, 1]$. -/
theorem abs_deriv_legendre_eval_le {ℓ : ℕ} {t : ℝ} (ht : t ∈ Icc (-1) 1) :
    |deriv (fun s : ℝ ↦ (legendre ℓ).eval s) t| ≤ (ℓ : ℝ) * ((ℓ : ℝ) + 1) / 2 := by
  rw [deriv_legendre_eval_eq]
  induction ℓ using nat_two_step_induction with
  | h0 =>
      simp [legendre_zero]
  | h1 =>
      simp [legendre_one]
  | hstep n ihn ihn1 =>
      have hrec := congr_arg (eval t) (derivative_legendre_succ_two_sub n)
      simp only [eval_sub, eval_mul, eval_C] at hrec
      have hP : |(legendre (n + 1)).eval t| ≤ 1 := abs_legendre_eval_le_one (n + 1) ht
      have htri : |(derivative (legendre (n + 2))).eval t| ≤
          |(derivative (legendre n)).eval t| +
            (2 * (n : ℝ) + 3) * |(legendre (n + 1)).eval t| := by
        calc |(derivative (legendre (n + 2))).eval t|
            = |(derivative (legendre n)).eval t +
                (2 * (n : ℝ) + 3) * (legendre (n + 1)).eval t| := by
                congr 1; linarith
          _ ≤ |(derivative (legendre n)).eval t| +
                |(2 * (n : ℝ) + 3) * (legendre (n + 1)).eval t| := abs_add_le _ _
          _ = |(derivative (legendre n)).eval t| +
                (2 * (n : ℝ) + 3) * |(legendre (n + 1)).eval t| := by
                rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * (n : ℝ) + 3)]
      have hpos : (0 : ℝ) ≤ 2 * (n : ℝ) + 3 := by positivity
      push_cast
      nlinarith

private lemma abs_secondDeriv_legendre_eval_le_quarter {ℓ : ℕ} {t : ℝ} (ht : t ∈ Icc (-1) 1) :
    |deriv (deriv (fun s : ℝ ↦ (legendre ℓ).eval s)) t| ≤ (ℓ : ℝ) ^ 4 / 4 := by
  rw [deriv_deriv_legendre_eval_eq]
  induction ℓ using nat_two_step_induction with
  | h0 =>
      simp [legendre_zero]
  | h1 =>
      simp [legendre_one]
  | hstep n ihn ihn1 =>
      have hdiff := congr_arg (eval t) (congr_arg derivative (derivative_legendre_succ_two_sub n))
      simp only [derivative_sub, derivative_C_mul, eval_sub, eval_mul, eval_C] at hdiff
      have hrec2 : (derivative^[2] (legendre (n + 2))).eval t -
          (derivative^[2] (legendre n)).eval t =
          (2 * (n : ℝ) + 3) * (derivative (legendre (n + 1))).eval t := by
        rw [Function.iterate_succ_apply' derivative 1, Function.iterate_one]
        exact hdiff
      have hd1 : |(derivative (legendre (n + 1))).eval t| ≤
          ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 1) / 2 := by
        rw [← deriv_legendre_eval_eq]
        exact abs_deriv_legendre_eval_le ht
      have htri : |(derivative^[2] (legendre (n + 2))).eval t| ≤
          |(derivative^[2] (legendre n)).eval t| +
            (2 * (n : ℝ) + 3) * |(derivative (legendre (n + 1))).eval t| := by
        calc |(derivative^[2] (legendre (n + 2))).eval t|
            = |(derivative^[2] (legendre n)).eval t +
                (2 * (n : ℝ) + 3) * (derivative (legendre (n + 1))).eval t| := by
                congr 1; linarith
          _ ≤ |(derivative^[2] (legendre n)).eval t| +
                |(2 * (n : ℝ) + 3) * (derivative (legendre (n + 1))).eval t| := abs_add_le _ _
          _ = |(derivative^[2] (legendre n)).eval t| +
                (2 * (n : ℝ) + 3) * |(derivative (legendre (n + 1))).eval t| := by
                rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * (n : ℝ) + 3)]
      have hpos : (0 : ℝ) ≤ 2 * (n : ℝ) + 3 := by positivity
      have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      push_cast at hd1 ⊢
      nlinarith [sq_nonneg (n : ℝ), sq_nonneg ((n : ℝ) ^ 2)]

/-- Second-derivative bound $|P_\ell''(t)| \le \ell^4$ on $[-1, 1]$. -/
theorem abs_secondDeriv_legendre_eval_le {ℓ : ℕ} {t : ℝ} (ht : t ∈ Icc (-1) 1) :
    |deriv (deriv (fun s : ℝ ↦ (legendre ℓ).eval s)) t| ≤ (ℓ : ℝ) ^ 4 := by
  have hq := abs_secondDeriv_legendre_eval_le_quarter (ℓ := ℓ) ht
  have hnonneg : (0 : ℝ) ≤ (ℓ : ℝ) ^ 4 := by positivity
  linarith

/-! ### Trigonometric and small-angle bounds -/

private lemma sin_le_self_of_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x := by
  have hdiff : Differentiable ℝ (fun s : ℝ ↦ s - Real.sin s) :=
    differentiable_id.sub Real.differentiable_sin
  have hmono : MonotoneOn (fun s : ℝ ↦ s - Real.sin s) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hdiff.continuous.continuousOn
      hdiff.differentiableOn fun s _ ↦ ?_
    have hd : HasDerivAt (fun u : ℝ ↦ u - Real.sin u) (1 - Real.cos s) s :=
      (hasDerivAt_id s).fun_sub (Real.hasDerivAt_sin s)
    rw [hd.deriv]
    linarith [Real.cos_le_one s]
  have hle := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx
  dsimp only at hle
  rw [Real.sin_zero] at hle
  linarith

private lemma one_sub_half_sq_le_cos_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 ≤ Real.cos x := by
  have hdiff : Differentiable ℝ (fun s : ℝ ↦ Real.cos s - (1 - s ^ 2 / 2)) :=
    Real.differentiable_cos.sub
      ((differentiable_const 1).sub ((differentiable_id.pow 2).div_const 2))
  have hmono : MonotoneOn (fun s : ℝ ↦ Real.cos s - (1 - s ^ 2 / 2)) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hdiff.continuous.continuousOn
      hdiff.differentiableOn fun s hs ↦ ?_
    rw [interior_Ici] at hs
    have hd : HasDerivAt (fun u : ℝ ↦ Real.cos u - (1 - u ^ 2 / 2)) (-Real.sin s + s) s := by
      have h1 : HasDerivAt (fun u : ℝ ↦ 1 - u ^ 2 / 2) (-s) s := by
        convert (hasDerivAt_const s (1 : ℝ)).fun_sub ((hasDerivAt_pow 2 s).div_const 2) using 1
        ring
      convert (Real.hasDerivAt_cos s).fun_sub h1 using 1
      ring
    rw [hd.deriv]
    linarith [sin_le_self_of_nonneg (mem_Ioi.mp hs).le]
  have hle := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx
  dsimp only at hle
  rw [Real.cos_zero] at hle
  linarith

private lemma one_sub_cos_le_half_sq (θ : ℝ) : 1 - Real.cos θ ≤ θ ^ 2 / 2 := by
  rcases le_total 0 θ with hθ | hθ
  · linarith [one_sub_half_sq_le_cos_of_nonneg hθ]
  · have h := one_sub_half_sq_le_cos_of_nonneg (neg_nonneg.mpr hθ)
    rw [Real.cos_neg] at h
    linarith

private lemma self_sub_cube_div_six_le_sin_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 ≤ Real.sin x := by
  have hdiff : Differentiable ℝ (fun s : ℝ ↦ Real.sin s - (s - s ^ 3 / 6)) :=
    Real.differentiable_sin.sub (differentiable_id.sub ((differentiable_id.pow 3).div_const 6))
  have hmono : MonotoneOn (fun s : ℝ ↦ Real.sin s - (s - s ^ 3 / 6)) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hdiff.continuous.continuousOn
      hdiff.differentiableOn fun s hs ↦ ?_
    rw [interior_Ici] at hs
    have hd : HasDerivAt (fun u : ℝ ↦ Real.sin u - (u - u ^ 3 / 6))
        (Real.cos s - (1 - s ^ 2 / 2)) s := by
      have h1 : HasDerivAt (fun u : ℝ ↦ u - u ^ 3 / 6) (1 - s ^ 2 / 2) s := by
        convert (hasDerivAt_id s).fun_sub ((hasDerivAt_pow 3 s).div_const 6) using 1
        · norm_num
        · ring
      exact (Real.hasDerivAt_sin s).fun_sub h1
    rw [hd.deriv]
    linarith [one_sub_half_sq_le_cos_of_nonneg (mem_Ioi.mp hs).le]
  have hle := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx
  dsimp only at hle
  rw [Real.sin_zero] at hle
  linarith

private lemma cos_le_taylor4_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have hdiff : Differentiable ℝ (fun s : ℝ ↦ (1 - s ^ 2 / 2 + s ^ 4 / 24) - Real.cos s) :=
    (((differentiable_const 1).sub ((differentiable_id.pow 2).div_const 2)).add
      ((differentiable_id.pow 4).div_const 24)).sub Real.differentiable_cos
  have hmono : MonotoneOn (fun s : ℝ ↦ (1 - s ^ 2 / 2 + s ^ 4 / 24) - Real.cos s) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hdiff.continuous.continuousOn
      hdiff.differentiableOn fun s hs ↦ ?_
    rw [interior_Ici] at hs
    have hd : HasDerivAt (fun u : ℝ ↦ (1 - u ^ 2 / 2 + u ^ 4 / 24) - Real.cos u)
        (Real.sin s - (s - s ^ 3 / 6)) s := by
      have h1 : HasDerivAt (fun u : ℝ ↦ 1 - u ^ 2 / 2 + u ^ 4 / 24) (-s + s ^ 3 / 6) s := by
        convert ((hasDerivAt_const s (1 : ℝ)).fun_sub ((hasDerivAt_pow 2 s).div_const 2)).fun_add
          ((hasDerivAt_pow 4 s).div_const 24) using 1
        norm_num; ring
      convert h1.fun_sub (Real.hasDerivAt_cos s) using 1
      ring
    rw [hd.deriv]
    linarith [self_sub_cube_div_six_le_sin_of_nonneg (mem_Ioi.mp hs).le]
  have hle := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx
  dsimp only at hle
  rw [Real.cos_zero] at hle
  linarith

private lemma quarter_sq_le_one_sub_cos {θ : ℝ} (hθ : |θ| ≤ 1) :
    θ ^ 2 / 4 ≤ 1 - Real.cos θ := by
  have hcos : Real.cos |θ| ≤ 1 - |θ| ^ 2 / 2 + |θ| ^ 4 / 24 :=
    cos_le_taylor4_of_nonneg (abs_nonneg θ)
  have hcos_abs : Real.cos |θ| = Real.cos θ := by
    rcases le_total 0 θ with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, Real.cos_neg]
  have h4 : |θ| ^ 4 / 24 ≤ θ ^ 2 / 24 := by
    have hsq1 : |θ| ^ 2 ≤ 1 := by nlinarith [abs_nonneg θ]
    have hpow4 : |θ| ^ 4 ≤ θ ^ 2 := by
      calc |θ| ^ 4 = |θ| ^ 2 * |θ| ^ 2 := by ring
        _ ≤ |θ| ^ 2 * 1 := mul_le_mul_of_nonneg_left hsq1 (sq_nonneg _)
        _ = θ ^ 2 := by rw [mul_one, sq_abs]
    linarith
  rw [hcos_abs, sq_abs] at hcos
  linarith [sq_nonneg θ]

private lemma deriv_legendre_eval_one (ℓ : ℕ) :
    deriv (fun s : ℝ ↦ (legendre ℓ).eval s) 1 = (ℓ : ℝ) * ((ℓ : ℝ) + 1) / 2 := by
  have hode := legendre_eval_ode ℓ 1
  simp only [one_pow, sub_self, zero_mul, zero_sub, mul_one, legendre_eval_one] at hode
  linarith

private lemma one_sub_legendre_eval_le {ℓ : ℕ} {t : ℝ} (ht : t ∈ Icc (-1) 1) :
    1 - (legendre ℓ).eval t ≤ (ℓ : ℝ) * ((ℓ : ℝ) + 1) / 2 * (1 - t) := by
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · rw [legendre_eval_one]
    simp
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ ↦ (legendre ℓ).eval s)
      (deriv (fun s : ℝ ↦ (legendre ℓ).eval s)) hlt
      (legendre ℓ).differentiable.continuous.continuousOn
      (fun x _ ↦ by
        rw [deriv_legendre_eval_eq]
        exact (legendre ℓ).hasDerivAt x)
    have hξ_mem : ξ ∈ Icc (-1) 1 := ⟨by linarith [ht.1, hξ.1], hξ.2.le⟩
    have hd : deriv (fun s : ℝ ↦ (legendre ℓ).eval s) ξ ≤ (ℓ : ℝ) * ((ℓ : ℝ) + 1) / 2 :=
      le_trans (le_abs_self _) (abs_deriv_legendre_eval_le hξ_mem)
    have h1mt : 0 ≤ 1 - t := by linarith
    have hdiff : 1 - (legendre ℓ).eval t =
        deriv (fun s : ℝ ↦ (legendre ℓ).eval s) ξ * (1 - t) := by
      have hne : (1 - t) ≠ 0 := by linarith
      rw [legendre_eval_one] at hslope
      exact (div_eq_iff hne).mp hslope.symm
    rw [hdiff]
    exact mul_le_mul_of_nonneg_right hd h1mt

private lemma one_sub_legendre_eval_ge {ℓ : ℕ} {t : ℝ} (ht : t ∈ Icc (-1) 1) :
    (ℓ : ℝ) * ((ℓ : ℝ) + 1) / 2 * (1 - t) - (ℓ : ℝ) ^ 4 / 8 * (1 - t) ^ 2 ≤
      1 - (legendre ℓ).eval t := by
  set c1 : ℝ := (ℓ : ℝ) * ((ℓ : ℝ) + 1) / 2
  set c2 : ℝ := (ℓ : ℝ) ^ 4 / 8
  set g : ℝ → ℝ := fun s : ℝ ↦ 1 - (legendre ℓ).eval s - c1 * (1 - s) + c2 * (1 - s) ^ 2
  have hgdiff : Differentiable ℝ g := by
    have h1 : Differentiable ℝ (fun s : ℝ ↦ 1 - (legendre ℓ).eval s) :=
      (differentiable_const 1).sub (legendre ℓ).differentiable
    have h2 : Differentiable ℝ (fun s : ℝ ↦ c1 * (1 - s)) :=
      ((differentiable_const 1).sub differentiable_id).const_mul c1
    have h3 : Differentiable ℝ (fun s : ℝ ↦ c2 * (1 - s) ^ 2) :=
      (((differentiable_const 1).sub differentiable_id).pow 2).const_mul c2
    exact (h1.sub h2).add h3
  have hg_anti : AntitoneOn g (Icc t 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc t 1) hgdiff.continuous.continuousOn
      hgdiff.differentiableOn fun s hs ↦ ?_
    rw [interior_Icc] at hs
    have hd1 : HasDerivAt (fun u : ℝ ↦ 1 - (legendre ℓ).eval u)
        (-deriv (fun u : ℝ ↦ (legendre ℓ).eval u) s) s := by
      have hP : HasDerivAt (fun u : ℝ ↦ (legendre ℓ).eval u)
          (deriv (fun u : ℝ ↦ (legendre ℓ).eval u) s) s := by
        rw [deriv_legendre_eval_eq]
        exact (legendre ℓ).hasDerivAt s
      simpa using (hasDerivAt_const s (1 : ℝ)).fun_sub hP
    have hd2 : HasDerivAt (fun u : ℝ ↦ c1 * (1 - u)) (-c1) s := by
      have : HasDerivAt (fun u : ℝ ↦ (1 : ℝ) - u) (-1) s := by
        simpa using (hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id s)
      simpa using this.const_mul c1
    have hd3 : HasDerivAt (fun u : ℝ ↦ c2 * (1 - u) ^ 2) (-2 * c2 * (1 - s)) s := by
      have hsq : HasDerivAt (fun u : ℝ ↦ (1 - u) ^ 2) (-2 * (1 - s)) s := by
        have hlin : HasDerivAt (fun u : ℝ ↦ (1 : ℝ) - u) (-1) s := by
          simpa using (hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id s)
        convert hlin.fun_mul hlin using 1
        · ext u; ring
        · ring
      convert hsq.const_mul c2 using 1
      ring
    have hg_deriv : deriv g s =
        -deriv (fun u : ℝ ↦ (legendre ℓ).eval u) s - (-c1) + -2 * c2 * (1 - s) :=
      ((hd1.fun_sub hd2).fun_add hd3).deriv
    rw [hg_deriv]
    obtain ⟨η, hη, hslope⟩ := exists_hasDerivAt_eq_slope
      (deriv (fun u : ℝ ↦ (legendre ℓ).eval u))
      (deriv (deriv (fun u : ℝ ↦ (legendre ℓ).eval u))) hs.2
      (differentiable_deriv_legendre_eval ℓ).continuous.continuousOn
      (fun x _ ↦ (differentiable_deriv_legendre_eval ℓ x).hasDerivAt)
    have hη_mem : η ∈ Icc (-1) 1 := ⟨by linarith [ht.1, hs.1, hη.1], hη.2.le⟩
    have hd2_le : deriv (deriv (fun u : ℝ ↦ (legendre ℓ).eval u)) η ≤ (ℓ : ℝ) ^ 4 / 4 :=
      le_trans (le_abs_self _) (abs_secondDeriv_legendre_eval_le_quarter hη_mem)
    have h1ms : 0 ≤ 1 - s := by linarith [hs.2]
    have hdiff_P' : c1 - deriv (fun u : ℝ ↦ (legendre ℓ).eval u) s =
        deriv (deriv (fun u : ℝ ↦ (legendre ℓ).eval u)) η * (1 - s) := by
      have hne : (1 - s) ≠ 0 := by linarith [hs.2]
      rw [deriv_legendre_eval_one] at hslope
      exact (div_eq_iff hne).mp hslope.symm
    have hbound : c1 - deriv (fun u : ℝ ↦ (legendre ℓ).eval u) s ≤ (ℓ : ℝ) ^ 4 / 4 * (1 - s) := by
      rw [hdiff_P']
      exact mul_le_mul_of_nonneg_right hd2_le h1ms
    have hterm_c2 : -2 * c2 * (1 - s) = -((ℓ : ℝ) ^ 4 / 4 * (1 - s)) := by
      simp only [c2]; ring
    linarith
  have hle := hg_anti ⟨le_rfl, ht.2⟩ ⟨ht.2, le_rfl⟩ ht.2
  have hg1 : g 1 = 0 := by
    simp only [g, legendre_eval_one]
    ring
  linarith

/-- Nonnegativity $0 \le 1 - P_\ell(\cos \theta)$ for all $\ell \in \mathbb{N}$ and
$\theta \in \mathbb{R}$. -/
theorem one_sub_legendre_cos_nonneg (ℓ : ℕ) (θ : ℝ) :
    0 ≤ 1 - (legendre ℓ).eval (Real.cos θ) := by
  have hle : (legendre ℓ).eval (Real.cos θ) ≤ 1 :=
    le_trans (le_abs_self _)
      (abs_legendre_eval_le_one ℓ ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩)
  linarith

/-- Strict positivity $0 < 1 - P_\ell(\cos \theta)$ for $\ell \ge 1$ and $\theta \in (0, \pi)$. -/
theorem one_sub_legendre_cos_pos {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {θ : ℝ}
    (hθ0 : 0 < θ) (hθpi : θ < Real.pi) :
    0 < 1 - (legendre ℓ).eval (Real.cos θ) := by
  have hcos_gt : -1 < Real.cos θ := by
    rw [← Real.cos_pi]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi hθ0.le le_rfl hθpi
  have hcos_lt : Real.cos θ < 1 := by
    rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hθpi.le hθ0
  have hlt := abs_legendre_eval_lt_one hℓ ⟨hcos_gt, hcos_lt⟩
  linarith [(abs_lt.mp hlt).2]

/-- Small-angle upper bound $1 - P_\ell(\cos \theta) \le \ell^2 \theta^2 + \ell^4 \theta^4$ for
all $\ell \in \mathbb{N}$ and $\theta \in \mathbb{R}$. -/
theorem one_sub_legendre_cos_le (ℓ : ℕ) (θ : ℝ) :
    1 - (legendre ℓ).eval (Real.cos θ) ≤ (ℓ : ℝ) ^ 2 * θ ^ 2 + (ℓ : ℝ) ^ 4 * θ ^ 4 := by
  have h1 := one_sub_legendre_eval_le (ℓ := ℓ) ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
  have h2 := one_sub_cos_le_half_sq θ
  have hnonneg : (0 : ℝ) ≤ (ℓ : ℝ) * ((ℓ : ℝ) + 1) / 2 := by positivity
  have hstep : 1 - (legendre ℓ).eval (Real.cos θ) ≤
      (ℓ : ℝ) * ((ℓ : ℝ) + 1) / 4 * θ ^ 2 := by
    calc 1 - (legendre ℓ).eval (Real.cos θ)
        ≤ (ℓ : ℝ) * ((ℓ : ℝ) + 1) / 2 * (1 - Real.cos θ) := h1
      _ ≤ (ℓ : ℝ) * ((ℓ : ℝ) + 1) / 2 * (θ ^ 2 / 2) := mul_le_mul_of_nonneg_left h2 hnonneg
      _ = (ℓ : ℝ) * ((ℓ : ℝ) + 1) / 4 * θ ^ 2 := by ring
  have hcoeff : (ℓ : ℝ) * ((ℓ : ℝ) + 1) / 4 ≤ (ℓ : ℝ) ^ 2 := by
    cases ℓ with
    | zero => simp
    | succ n =>
        have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        push_cast
        nlinarith
  have h4 : (0 : ℝ) ≤ (ℓ : ℝ) ^ 4 * θ ^ 4 := by positivity
  nlinarith [sq_nonneg θ]

/-- Small-angle lower bound $\frac{1}{16} \ell^2 \theta^2 \le 1 - P_\ell(\cos \theta)$ whenever
$\ell |\theta| \le 1$. -/
theorem one_sub_legendre_cos_ge {ℓ : ℕ} {θ : ℝ} (hℓθ : (ℓ : ℝ) * |θ| ≤ 1) :
    (1 / 16 : ℝ) * (ℓ : ℝ) ^ 2 * θ ^ 2 ≤ 1 - (legendre ℓ).eval (Real.cos θ) := by
  cases ℓ with
  | zero =>
      simp [legendre_zero]
  | succ n =>
      have hk_ge : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      have habs_le : |θ| ≤ 1 := by
        nlinarith [abs_nonneg θ]
      have hlo_cos : θ ^ 2 / 4 ≤ 1 - Real.cos θ := quarter_sq_le_one_sub_cos habs_le
      have hhi_cos : 1 - Real.cos θ ≤ θ ^ 2 / 2 := one_sub_cos_le_half_sq θ
      have h1mt_nonneg : 0 ≤ 1 - Real.cos θ := by linarith [Real.cos_le_one θ]
      have hsq_cos : (1 - Real.cos θ) ^ 2 ≤ θ ^ 4 / 4 := by
        calc (1 - Real.cos θ) ^ 2
            ≤ (θ ^ 2 / 2) ^ 2 := by nlinarith
          _ = θ ^ 4 / 4 := by ring
      have hP := one_sub_legendre_eval_ge (ℓ := n + 1) ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
      set k : ℝ := ((n + 1 : ℕ) : ℝ)
      have hlin : k ^ 2 / 8 * θ ^ 2 ≤ k * (k + 1) / 2 * (1 - Real.cos θ) := by
        nlinarith [sq_nonneg θ]
      have hquad : k ^ 4 / 8 * (1 - Real.cos θ) ^ 2 ≤ k ^ 4 * θ ^ 4 / 32 := by
        have hk4 : 0 ≤ k ^ 4 := by positivity
        nlinarith
      have hkt_sq : k ^ 2 * θ ^ 2 ≤ 1 := by
        have hnonneg : 0 ≤ k * |θ| := mul_nonneg (by positivity) (abs_nonneg θ)
        calc k ^ 2 * θ ^ 2 = (k * |θ|) ^ 2 := by rw [mul_pow, sq_abs]
          _ ≤ 1 ^ 2 := by nlinarith
          _ = 1 := one_pow 2
      have hkt4 : k ^ 4 * θ ^ 4 ≤ k ^ 2 * θ ^ 2 := by
        calc k ^ 4 * θ ^ 4 = (k ^ 2 * θ ^ 2) * (k ^ 2 * θ ^ 2) := by ring
          _ ≤ 1 * (k ^ 2 * θ ^ 2) := mul_le_mul_of_nonneg_right hkt_sq (by positivity)
          _ = k ^ 2 * θ ^ 2 := one_mul _
      nlinarith

end Polynomial
