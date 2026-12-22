module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import PaperLib.NumberTheory.Polynomial.Voutier.Interpolation
public import TauCeti.NumberTheory.Height.MahlerMeasure

import Mathlib.Tactic

/-!
# Laurent–Voutier Interpolation Determinant Inequalities (Form 1 and Form 2)

This module deduces the two explicit logarithmic lower bounds on `log M(α)` used in Voutier's
proof (1996, §§3–4) from `interpolation_master_ineq`:

1. **`confluent_vandermonde_form1`**: the general-degree inequality using `cosh t ≤ exp |t|` and
   the uniform Rodrigues `ℓ²`-bound (`rodriguesPoly_sum_sq_le`), used for all `d ≥ 12`.
2. **`confluent_vandermonde_form2`**: the refined finite-degree inequality using Young's
   supermultiplicativity (`cosh(w u) ≤ (cosh u)^w`), exact Rodrigues `ℓ²`-norms
   (`rodriguesPoly_sum_sq_eq`), and exact hyperbolic summation
   `∑_{j=0}^{N-1} cosh((2j - (N-1)) y) = sinh(N y) / sinh(y)`, used for `d = 10`.

## References

* P. Voutier, *An effective lower bound for the height of algebraic numbers*, *Acta Arithmetica*
  **74** (1996), no. 1, 81–95, `doi:10.4064/aa-74-1-81-95`.
* M. Laurent, *Sur quelques résultats récents de transcendance*, *Astérisque* **198–200** (1991),
  209–230.
* Richard Mandel, Alexander Ushakov, *The Diophantine problem for systems of algebraic equations
  with exponents*, arXiv:2210.00086 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.NumberField.Voutier

open scoped BigOperators

/-! ### Section 1: Hyperbolic and Young Supermultiplicativity Lemmas -/

private lemma cosh_le_cosh_of_nonneg {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    Real.cosh x ≤ Real.cosh y := by
  rw [Real.cosh_eq, Real.cosh_eq]
  have h1 : Real.exp y * Real.exp (-(x + y)) = Real.exp (-x) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp x * Real.exp (-(x + y)) = Real.exp (-y) := by
    rw [← Real.exp_add]; congr 1; ring
  have hdiff :
      (Real.exp y + Real.exp (-y)) / 2 - (Real.exp x + Real.exp (-x)) / 2 =
        (Real.exp y - Real.exp x) * (1 - Real.exp (-(x + y))) / 2 := by
    linarith [show (Real.exp y - Real.exp x) * (1 - Real.exp (-(x + y))) =
      Real.exp y - Real.exp x - Real.exp y * Real.exp (-(x + y)) +
        Real.exp x * Real.exp (-(x + y)) by ring]
  have ha : 0 ≤ Real.exp y - Real.exp x := sub_nonneg.mpr (Real.exp_le_exp.mpr hxy)
  have hb : 0 ≤ 1 - Real.exp (-(x + y)) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  linarith [div_nonneg (mul_nonneg ha hb) (by norm_num : (0 : ℝ) ≤ 2)]

private lemma cosh_le_exp_abs (x : ℝ) : Real.cosh x ≤ Real.exp |x| := by
  rw [← Real.cosh_abs, Real.cosh_eq]
  have hle : Real.exp (-|x|) ≤ Real.exp |x| := Real.exp_le_exp.mpr (by linarith [abs_nonneg x])
  linarith

private lemma cosh_mul_le_cosh_rpow {u w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    Real.cosh (w * u) ≤ Real.cosh u ^ w := by
  have hc_pos : 0 < Real.cosh u := Real.cosh_pos u
  have h1 := Real.geom_mean_le_arith_mean2_weighted hw0 (sub_nonneg.mpr hw1)
    (div_nonneg (Real.exp_pos u).le hc_pos.le) zero_le_one (by ring)
  have h2 := Real.geom_mean_le_arith_mean2_weighted hw0 (sub_nonneg.mpr hw1)
    (div_nonneg (Real.exp_pos (-u)).le hc_pos.le) zero_le_one (by ring)
  rw [Real.one_rpow, mul_one, mul_one] at h1 h2
  have hsum : (Real.exp u / Real.cosh u) ^ w / 2 + (Real.exp (-u) / Real.cosh u) ^ w / 2 ≤ 1 := by
    have havg : (Real.exp u / Real.cosh u + Real.exp (-u) / Real.cosh u) / 2 = 1 := by
      rw [← add_div, div_div, mul_comm (Real.cosh u) 2, ← div_div, ← Real.cosh_eq,
        div_self hc_pos.ne']
    calc (Real.exp u / Real.cosh u) ^ w / 2 + (Real.exp (-u) / Real.cosh u) ^ w / 2
        ≤ (w * (Real.exp u / Real.cosh u) + (1 - w)) / 2 +
            (w * (Real.exp (-u) / Real.cosh u) + (1 - w)) / 2 := by linarith
      _ = w * ((Real.exp u / Real.cosh u + Real.exp (-u) / Real.cosh u) / 2) + (1 - w) := by ring
      _ = 1 := by rw [havg]; ring
  have hpow1 : (Real.exp u / Real.cosh u) ^ w = Real.exp (w * u) / Real.cosh u ^ w := by
    rw [Real.div_rpow (Real.exp_pos u).le hc_pos.le, ← Real.exp_mul, mul_comm u w]
  have hpow2 : (Real.exp (-u) / Real.cosh u) ^ w = Real.exp (-(w * u)) / Real.cosh u ^ w := by
    rw [Real.div_rpow (Real.exp_pos (-u)).le hc_pos.le, ← Real.exp_mul]
    congr 2; ring
  rw [hpow1, hpow2] at hsum
  have hlhs : Real.exp (w * u) / Real.cosh u ^ w / 2 + Real.exp (-(w * u)) / Real.cosh u ^ w / 2 =
      Real.cosh (w * u) / Real.cosh u ^ w := by
    rw [Real.cosh_eq (w * u)]; ring
  rw [hlhs] at hsum
  exact (div_le_one (Real.rpow_pos_of_pos hc_pos w)).mp hsum

private lemma prod_weighted_cosh_le {d N : ℕ} (hd : 2 ≤ d)
    (w : Fin N → ℝ) (hw : ∀ j, 0 ≤ w j) (hW : 0 < ∑ j, w j)
    (a : Fin N → ℝ) (t : Fin d → ℝ) (ht0 : ∀ i, 0 ≤ t i)
    {L L₀ : ℝ} (hL : 0 < L) (hLL₀ : L ≤ L₀)
    (htL : ∀ i, t i ≤ L) (htsum : ∑ i, t i = 2 * L) :
    (∏ i : Fin d, ∑ j : Fin N, w j * Real.cosh (a j * t i)) ≤
      (∑ j : Fin N, w j) ^ (d - 2) *
        (∑ j : Fin N, w j * Real.cosh (a j * L₀)) ^ 2 := by
  set W0 := ∑ j : Fin N, w j
  let g : ℝ → ℝ := fun x => (∑ j : Fin N, w j * Real.cosh (a j * x)) / W0
  have hg_pos : ∀ x, 0 < g x := fun x => by
    apply div_pos _ hW
    have hge : W0 ≤ ∑ j : Fin N, w j * Real.cosh (a j * x) := by
      calc W0 = ∑ j : Fin N, w j * 1 := by simp [W0]
        _ ≤ ∑ j : Fin N, w j * Real.cosh (a j * x) :=
            Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left (Real.one_le_cosh _) (hw j)
    exact lt_of_lt_of_le hW hge
  have hg_rpow : ∀ i : Fin d, g (t i) ≤ g L ^ (t i / L) := by
    intro i
    set u := t i / L
    have hu0 : 0 ≤ u := div_nonneg (ht0 i) hL.le
    have hu1 : u ≤ 1 := (div_le_one hL).mpr (htL i)
    have hterm : ∀ j : Fin N,
        w j * Real.cosh (a j * t i) / g L ^ u ≤
          u * (w j * Real.cosh (a j * L) / g L) + (1 - u) * w j := by
      intro j
      have hcosh : Real.cosh (a j * t i) ≤ Real.cosh (a j * L) ^ u := by
        have heq : a j * t i = u * (a j * L) := by
          simp only [u]; field_simp [hL.ne']
        rw [heq]
        exact cosh_mul_le_cosh_rpow hu0 hu1
      have hy := Real.geom_mean_le_arith_mean2_weighted hu0 (sub_nonneg.mpr hu1)
        (div_nonneg (Real.cosh_pos (a j * L)).le (hg_pos L).le) zero_le_one (by ring)
      rw [Real.one_rpow, mul_one, mul_one,
        Real.div_rpow (Real.cosh_pos _).le (hg_pos L).le] at hy
      have hstep : Real.cosh (a j * t i) / g L ^ u ≤
          u * (Real.cosh (a j * L) / g L) + (1 - u) :=
        (div_le_div_of_nonneg_right hcosh (Real.rpow_pos_of_pos (hg_pos L) u).le).trans hy
      calc w j * Real.cosh (a j * t i) / g L ^ u
          = w j * (Real.cosh (a j * t i) / g L ^ u) := by ring
        _ ≤ w j * (u * (Real.cosh (a j * L) / g L) + (1 - u)) :=
            mul_le_mul_of_nonneg_left hstep (hw j)
        _ = u * (w j * Real.cosh (a j * L) / g L) + (1 - u) * w j := by ring
    have hsum_le :
        (∑ j : Fin N, w j * Real.cosh (a j * t i)) / g L ^ u ≤ W0 := by
      rw [Finset.sum_div]
      calc ∑ j : Fin N, w j * Real.cosh (a j * t i) / g L ^ u
          ≤ ∑ j : Fin N, (u * (w j * Real.cosh (a j * L) / g L) + (1 - u) * w j) :=
            Finset.sum_le_sum fun j _ => hterm j
        _ = u * ((∑ j : Fin N, w j * Real.cosh (a j * L)) / g L) + (1 - u) * W0 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_div]
        _ = u * W0 + (1 - u) * W0 := by
            have hg_mul : (∑ j : Fin N, w j * Real.cosh (a j * L)) / g L = W0 := by
              have hnum : (∑ j : Fin N, w j * Real.cosh (a j * L)) ≠ 0 := by
                have := mul_pos (hg_pos L) hW
                simpa [g, div_mul_cancel₀ _ hW.ne'] using this.ne'
              change (∑ j : Fin N, w j * Real.cosh (a j * L)) /
                ((∑ j : Fin N, w j * Real.cosh (a j * L)) / W0) = W0
              rw [div_div_eq_mul_div, mul_comm, mul_div_cancel_right₀ _ hnum]
            rw [hg_mul]
        _ = W0 := by ring
    have hdiv : g (t i) / g L ^ u ≤ 1 := by
      simp only [g]
      rw [div_right_comm]
      exact (div_le_one hW).mpr hsum_le
    exact (div_le_one (Real.rpow_pos_of_pos (hg_pos L) u)).mp hdiv
  have hg_mono : g L ≤ g L₀ := by
    apply div_le_div_of_nonneg_right _ hW.le
    refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hw j)
    rw [← Real.cosh_abs (a j * L), ← Real.cosh_abs (a j * L₀), abs_mul, abs_mul,
      abs_of_pos hL, abs_of_pos (lt_of_lt_of_le hL hLL₀)]
    exact cosh_le_cosh_of_nonneg (mul_nonneg (abs_nonneg _) hL.le)
      (mul_le_mul_of_nonneg_left hLL₀ (abs_nonneg _))
  have hprod_g : ∏ i : Fin d, g (t i) ≤ g L₀ ^ 2 := by
    calc ∏ i : Fin d, g (t i)
        ≤ ∏ i : Fin d, g L ^ (t i / L) :=
          Finset.prod_le_prod₀ (fun i _ => (hg_pos (t i)).le) (fun i _ => hg_rpow i)
      _ = g L ^ (∑ i : Fin d, t i / L) := by
          rw [Real.rpow_sum_of_pos (hg_pos L)]
      _ = g L ^ (2 : ℝ) := by
          rw [← Finset.sum_div, htsum, mul_div_cancel_right₀ 2 hL.ne']
      _ = g L ^ 2 := Real.rpow_two (g L)
      _ ≤ g L₀ ^ 2 := by nlinarith [hg_pos L, hg_pos L₀]
  have hprod_eq :
      (∏ i : Fin d, ∑ j : Fin N, w j * Real.cosh (a j * t i)) =
        W0 ^ d * ∏ i : Fin d, g (t i) := by
    simp only [g, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hpow_ne : W0 ^ d ≠ 0 := pow_ne_zero d hW.ne'
    rw [mul_div_cancel₀ _ hpow_ne]
  rw [hprod_eq]
  calc W0 ^ d * ∏ i : Fin d, g (t i)
      ≤ W0 ^ d * g L₀ ^ 2 := mul_le_mul_of_nonneg_left hprod_g (pow_nonneg hW.le d)
    _ = W0 ^ (d - 2) * (∑ j : Fin N, w j * Real.cosh (a j * L₀)) ^ 2 := by
        have hd_split : W0 ^ d = W0 ^ (d - 2) * W0 ^ 2 := by
          rw [← pow_add, Nat.sub_add_cancel hd]
        change W0 ^ d * ((∑ j : Fin N, w j * Real.cosh (a j * L₀)) / W0) ^ 2 = _
        rw [hd_split, div_pow, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero 2 hW.ne')]

private lemma sum_cosh_eq_sinh_div_sinh {N : ℕ} {y : ℝ} (hy : 0 < y) :
    (∑ j : Fin N, Real.cosh ((2 * (j.val : ℝ) - ((N : ℝ) - 1)) * y)) =
      Real.sinh ((N : ℝ) * y) / Real.sinh y := by
  have hsy : 0 < Real.sinh y := Real.sinh_pos_iff.mpr hy
  rw [eq_div_iff hsy.ne']
  have htel : ∀ j : ℕ,
      2 * (Real.cosh ((2 * (j : ℝ) - ((N : ℝ) - 1)) * y) * Real.sinh y) =
        Real.sinh ((2 * ((j + 1 : ℕ) : ℝ) - (N : ℝ)) * y) -
          Real.sinh ((2 * (j : ℝ) - (N : ℝ)) * y) := by
    intro j
    have ha : (2 * ((j + 1 : ℕ) : ℝ) - (N : ℝ)) * y =
        (2 * (j : ℝ) - ((N : ℝ) - 1)) * y + y := by push_cast; ring
    have hb : (2 * (j : ℝ) - (N : ℝ)) * y =
        (2 * (j : ℝ) - ((N : ℝ) - 1)) * y - y := by ring
    rw [ha, hb, Real.sinh_add, Real.sinh_sub]
    ring
  have h2 :
      2 * ((∑ j : Fin N, Real.cosh ((2 * (j.val : ℝ) - ((N : ℝ) - 1)) * y)) * Real.sinh y) =
        2 * Real.sinh ((N : ℝ) * y) := by
    rw [Fin.sum_univ_eq_sum_range (fun j => Real.cosh ((2 * (j : ℝ) - ((N : ℝ) - 1)) * y)),
      Finset.sum_mul, Finset.mul_sum]
    have hcongr :
        ∑ j ∈ Finset.range N, 2 * (Real.cosh ((2 * (j : ℝ) - ((N : ℝ) - 1)) * y) * Real.sinh y) =
          ∑ j ∈ Finset.range N,
            (Real.sinh ((2 * ((j + 1 : ℕ) : ℝ) - (N : ℝ)) * y) -
              Real.sinh ((2 * (j : ℝ) - (N : ℝ)) * y)) :=
      Finset.sum_congr rfl fun j _ => htel j
    rw [hcongr, Finset.sum_range_sub (fun j => Real.sinh ((2 * (j : ℝ) - (N : ℝ)) * y)) N]
    have htop : (2 * (N : ℝ) - (N : ℝ)) * y = (N : ℝ) * y := by ring
    have hbot : (2 * ((0 : ℕ) : ℝ) - (N : ℝ)) * y = -((N : ℝ) * y) := by simp
    rw [htop, hbot, Real.sinh_neg]; ring
  linarith

private lemma sum_cosh_le_exp_div_two_sinh {N : ℕ} {y : ℝ} (hy : 0 < y) :
    (∑ j : Fin N, Real.cosh ((2 * (j.val : ℝ) - ((N : ℝ) - 1)) * y)) ≤
      Real.exp ((N : ℝ) * y) / (2 * Real.sinh y) := by
  rw [sum_cosh_eq_sinh_div_sinh hy]
  have hsy : 0 < Real.sinh y := Real.sinh_pos_iff.mpr hy
  have hsinh_le : Real.sinh ((N : ℝ) * y) ≤ Real.exp ((N : ℝ) * y) / 2 := by
    rw [Real.sinh_eq]
    linarith [Real.exp_pos (-((N : ℝ) * y))]
  calc Real.sinh ((N : ℝ) * y) / Real.sinh y
      ≤ (Real.exp ((N : ℝ) * y) / 2) / Real.sinh y :=
        div_le_div_of_nonneg_right hsinh_le hsy.le
    _ = Real.exp ((N : ℝ) * y) / (2 * Real.sinh y) := by ring

/-! ### Section 2: Form 1 and Form 2 Logarithmic Inequalities -/

/-- **Laurent–Voutier interpolation determinant inequality (Form 1)** for any monic algebraic unit
`α` of degree `d ≥ 2` not a root of unity and any finite set `P` of primes preserving degree. -/
theorem confluent_vandermonde_form1
    {F : Type*} [Field F] [CharZero F] {α : F}
    (hα : IsAlgebraic ℚ α) (hd : 2 ≤ (minpoly ℚ α).natDegree)
    (hord : ¬IsOfFinOrder α)
    (hmon : (TauCeti.primitiveMinpoly α).Monic)
    (hc0 : |(TauCeti.primitiveMinpoly α).coeff 0| = 1)
    (m : ℕ) (hm : 1 ≤ m)
    (P : Finset ℕ) (hP_prime : ∀ p ∈ P, Nat.Prime p)
    (hP_deg : ∀ p ∈ P, (minpoly ℚ (α ^ p)).natDegree = (minpoly ℚ α).natDegree) :
    let d := (minpoly ℚ α).natDegree
    let k := P.card
    (((m ^ 2 + k : ℕ) : ℝ) / 2) *
        (2 * Real.log (d : ℝ) - Real.log (4 / Real.pi) -
          2 * Real.log (d.factorial : ℝ) / (d : ℝ) -
          Real.log (((m + k) * d : ℕ) : ℝ)) +
      (m : ℝ) * ∑ p ∈ P, Real.log (p : ℝ) +
      ∑ u ∈ Finset.range m,
        (Real.log (((2 * u).factorial * (2 * u + 1).factorial : ℕ) : ℝ) / 2 -
          Real.log (u.factorial : ℝ)) ≤
      (((m + k : ℕ) : ℝ) * ((m : ℝ) + ∑ p ∈ P, (p : ℝ))) *
        Real.log (TauCeti.mahlerMeasure α) := by
  intro d k
  set N := (m + k) * d
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : 0 < N := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast this
  obtain ⟨t, ht0, _, htsum, hmaster⟩ :=
    interpolation_master_ineq hα hd hord hmon hc0 m hm P hP_prime hP_deg
  have hcosh_N : ∀ (j : Fin N) {y : ℝ}, 0 ≤ y →
      Real.cosh ((2 * (j.val : ℝ) - ((N : ℝ) - 1)) * y) ≤ Real.exp ((N : ℝ) * y) := by
    intro j y hy
    refine (cosh_le_exp_abs _).trans (Real.exp_le_exp.mpr ?_)
    rw [abs_mul, abs_of_nonneg hy]
    refine mul_le_mul_of_nonneg_right ?_ hy
    have hj_lt : (j.val : ℝ) ≤ (N : ℝ) - 1 := by
      have : j.val + 1 ≤ N := j.isLt
      have : (j.val : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast this
      linarith
    have hj_nn : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
    rw [abs_le]
    constructor <;> linarith
  have hub_alpha :
      (∏ u ∈ Finset.range m,
        ∏ i : Fin d,
          ∑ j : Fin N,
            (Rat.cast ((rodriguesPoly N u).eval (j.val : ℚ)) : ℝ) ^ 2 *
              Real.cosh ((2 * (j.val : ℝ) - ((N : ℝ) - 1)) * t i)) ≤
        (∏ u ∈ Finset.range m,
          (((u.factorial : ℝ) ^ 2 / (((2 * u).factorial : ℝ) * ((2 * u + 1).factorial : ℝ))) *
            (N : ℝ) ^ (2 * u + 1)) ^ d) *
          Real.exp (2 * (m : ℝ) * (N : ℝ) * Real.log (TauCeti.mahlerMeasure α)) := by
    have hu_le : ∀ u ∈ Finset.range m,
        (∏ i : Fin d,
          ∑ j : Fin N,
            (Rat.cast ((rodriguesPoly N u).eval (j.val : ℚ)) : ℝ) ^ 2 *
              Real.cosh ((2 * (j.val : ℝ) - ((N : ℝ) - 1)) * t i)) ≤
          (((u.factorial : ℝ) ^ 2 / (((2 * u).factorial : ℝ) * ((2 * u + 1).factorial : ℝ))) *
            (N : ℝ) ^ (2 * u + 1)) ^ d *
            Real.exp (2 * (N : ℝ) * Real.log (TauCeti.mahlerMeasure α)) := by
      intro u _
      have hi_le : ∀ i : Fin d,
          (∑ j : Fin N,
            (Rat.cast ((rodriguesPoly N u).eval (j.val : ℚ)) : ℝ) ^ 2 *
              Real.cosh ((2 * (j.val : ℝ) - ((N : ℝ) - 1)) * t i)) ≤
            (((u.factorial : ℝ) ^ 2 / (((2 * u).factorial : ℝ) * ((2 * u + 1).factorial : ℝ))) *
              (N : ℝ) ^ (2 * u + 1)) * Real.exp ((N : ℝ) * t i) := by
        intro i
        calc ∑ j : Fin N,
              (Rat.cast ((rodriguesPoly N u).eval (j.val : ℚ)) : ℝ) ^ 2 *
                Real.cosh ((2 * (j.val : ℝ) - ((N : ℝ) - 1)) * t i)
            ≤ ∑ j : Fin N,
              (Rat.cast ((rodriguesPoly N u).eval (j.val : ℚ)) : ℝ) ^ 2 *
                Real.exp ((N : ℝ) * t i) :=
              Finset.sum_le_sum fun j _ =>
                mul_le_mul_of_nonneg_left (hcosh_N j (ht0 i)) (sq_nonneg _)
          _ = (∑ j ∈ Finset.range N, (Rat.cast ((rodriguesPoly N u).eval (j : ℚ)) : ℝ) ^ 2) *
                Real.exp ((N : ℝ) * t i) := by
              rw [← Finset.sum_mul,
                Fin.sum_univ_eq_sum_range
                  (fun j => (Rat.cast ((rodriguesPoly N u).eval (j : ℚ)) : ℝ) ^ 2)]
          _ ≤ (((u.factorial : ℝ) ^ 2 / (((2 * u).factorial : ℝ) * ((2 * u + 1).factorial : ℝ))) *
                (N : ℝ) ^ (2 * u + 1)) * Real.exp ((N : ℝ) * t i) :=
              mul_le_mul_of_nonneg_right (rodriguesPoly_sum_sq_le N u) (Real.exp_pos _).le
      calc ∏ i : Fin d,
            ∑ j : Fin N,
              (Rat.cast ((rodriguesPoly N u).eval (j.val : ℚ)) : ℝ) ^ 2 *
                Real.cosh ((2 * (j.val : ℝ) - ((N : ℝ) - 1)) * t i)
          ≤ ∏ i : Fin d,
              ((((u.factorial : ℝ) ^ 2 / (((2 * u).factorial : ℝ) * ((2 * u + 1).factorial : ℝ))) *
                (N : ℝ) ^ (2 * u + 1)) * Real.exp ((N : ℝ) * t i)) :=
            Finset.prod_le_prod₀
              (fun i _ => Finset.sum_nonneg fun j _ =>
                mul_nonneg (sq_nonneg _) (Real.cosh_pos _).le)
              (fun i _ => hi_le i)
        _ = (((u.factorial : ℝ) ^ 2 / (((2 * u).factorial : ℝ) * ((2 * u + 1).factorial : ℝ))) *
              (N : ℝ) ^ (2 * u + 1)) ^ d * Real.exp (∑ i : Fin d, (N : ℝ) * t i) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
              ← Real.exp_sum]
        _ = (((u.factorial : ℝ) ^ 2 / (((2 * u).factorial : ℝ) * ((2 * u + 1).factorial : ℝ))) *
              (N : ℝ) ^ (2 * u + 1)) ^ d *
              Real.exp (2 * (N : ℝ) * Real.log (TauCeti.mahlerMeasure α)) := by
            rw [← Finset.mul_sum, htsum]; congr 2; ring
    calc ∏ u ∈ Finset.range m,
          ∏ i : Fin d,
            ∑ j : Fin N,
              (Rat.cast ((rodriguesPoly N u).eval (j.val : ℚ)) : ℝ) ^ 2 *
                Real.cosh ((2 * (j.val : ℝ) - ((N : ℝ) - 1)) * t i)
        ≤ ∏ u ∈ Finset.range m,
            ((((u.factorial : ℝ) ^ 2 / (((2 * u).factorial : ℝ) * ((2 * u + 1).factorial : ℝ))) *
              (N : ℝ) ^ (2 * u + 1)) ^ d *
              Real.exp (2 * (N : ℝ) * Real.log (TauCeti.mahlerMeasure α))) :=
          Finset.prod_le_prod₀
            (fun u _ => Finset.prod_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
              mul_nonneg (sq_nonneg _) (Real.cosh_pos _).le)
            hu_le
      _ = (∏ u ∈ Finset.range m,
            (((u.factorial : ℝ) ^ 2 / (((2 * u).factorial : ℝ) * ((2 * u + 1).factorial : ℝ))) *
              (N : ℝ) ^ (2 * u + 1)) ^ d) *
            Real.exp (2 * (m : ℝ) * (N : ℝ) * Real.log (TauCeti.mahlerMeasure α)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← Real.exp_natCast_mul]
          congr 2; ring
  have hub_primes :
      (∏ p ∈ P,
        ∏ i : Fin d,
          ∑ j : Fin N,
            Real.cosh ((2 * (j.val : ℝ) - ((N : ℝ) - 1)) * ((p : ℝ) * t i))) ≤
        ((N : ℝ) ^ d) ^ k *
          Real.exp (2 * (∑ p ∈ P, (p : ℝ)) * (N : ℝ) * Real.log (TauCeti.mahlerMeasure α)) := by
    have hp_le : ∀ p ∈ P,
        (∏ i : Fin d,
          ∑ j : Fin N,
            Real.cosh ((2 * (j.val : ℝ) - ((N : ℝ) - 1)) * ((p : ℝ) * t i))) ≤
          (N : ℝ) ^ d * Real.exp (2 * (p : ℝ) * (N : ℝ) * Real.log (TauCeti.mahlerMeasure α)) := by
      intro p _
      have hi_le : ∀ i : Fin d,
          (∑ j : Fin N,
            Real.cosh ((2 * (j.val : ℝ) - ((N : ℝ) - 1)) * ((p : ℝ) * t i))) ≤
            (N : ℝ) * Real.exp ((N : ℝ) * ((p : ℝ) * t i)) := by
        intro i
        calc ∑ j : Fin N, Real.cosh ((2 * (j.val : ℝ) - ((N : ℝ) - 1)) * ((p : ℝ) * t i))
            ≤ ∑ _j : Fin N, Real.exp ((N : ℝ) * ((p : ℝ) * t i)) :=
              Finset.sum_le_sum fun j _ => hcosh_N j (mul_nonneg (Nat.cast_nonneg p) (ht0 i))
          _ = (N : ℝ) * Real.exp ((N : ℝ) * ((p : ℝ) * t i)) := by
              simp
      calc ∏ i : Fin d,
            ∑ j : Fin N, Real.cosh ((2 * (j.val : ℝ) - ((N : ℝ) - 1)) * ((p : ℝ) * t i))
          ≤ ∏ i : Fin d, ((N : ℝ) * Real.exp ((N : ℝ) * ((p : ℝ) * t i))) :=
            Finset.prod_le_prod₀
              (fun i _ => Finset.sum_nonneg fun j _ => (Real.cosh_pos _).le)
              (fun i _ => hi_le i)
        _ = (N : ℝ) ^ d * Real.exp (∑ i : Fin d, (N : ℝ) * ((p : ℝ) * t i)) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
              ← Real.exp_sum]
        _ = (N : ℝ) ^ d *
              Real.exp (2 * (p : ℝ) * (N : ℝ) * Real.log (TauCeti.mahlerMeasure α)) := by
            have : ∑ i : Fin d, (N : ℝ) * ((p : ℝ) * t i) =
                (N : ℝ) * (p : ℝ) * ∑ i : Fin d, t i := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
            rw [this, htsum]; congr 2; ring
    calc ∏ p ∈ P,
          ∏ i : Fin d,
            ∑ j : Fin N, Real.cosh ((2 * (j.val : ℝ) - ((N : ℝ) - 1)) * ((p : ℝ) * t i))
        ≤ ∏ p ∈ P, ((N : ℝ) ^ d *
            Real.exp (2 * (p : ℝ) * (N : ℝ) * Real.log (TauCeti.mahlerMeasure α))) :=
          Finset.prod_le_prod₀
            (fun p _ => Finset.prod_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
              (Real.cosh_pos _).le)
            hp_le
      _ = ((N : ℝ) ^ d) ^ k *
            Real.exp (2 * (∑ p ∈ P, (p : ℝ)) * (N : ℝ) * Real.log (TauCeti.mahlerMeasure α)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, ← Real.exp_sum]
          congr 2
          rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  have hcomb :
      ((d : ℝ) ^ (2 * d) / ((4 / Real.pi) ^ d * (d.factorial : ℝ) ^ 2)) ^ (m ^ 2 + k) *
        (∏ p ∈ P, (p : ℝ) ^ (2 * m * d)) ≤
        ((∏ u ∈ Finset.range m,
          (((u.factorial : ℝ) ^ 2 / (((2 * u).factorial : ℝ) * ((2 * u + 1).factorial : ℝ))) *
            (N : ℝ) ^ (2 * u + 1)) ^ d) *
          Real.exp (2 * (m : ℝ) * (N : ℝ) * Real.log (TauCeti.mahlerMeasure α))) *
        (((N : ℝ) ^ d) ^ k *
          Real.exp (2 * (∑ p ∈ P, (p : ℝ)) * (N : ℝ) * Real.log (TauCeti.mahlerMeasure α))) :=
    hmaster.trans (mul_le_mul hub_alpha hub_primes
      (Finset.prod_nonneg fun p _ => Finset.prod_nonneg fun i _ =>
        Finset.sum_nonneg fun j _ => (Real.cosh_pos _).le)
      (by positivity))
  have hlhs_pos : 0 < ((d : ℝ) ^ (2 * d) / ((4 / Real.pi) ^ d * (d.factorial : ℝ) ^ 2)) ^
      (m ^ 2 + k) * (∏ p ∈ P, (p : ℝ) ^ (2 * m * d)) := by
    have h4pi : 0 < 4 / Real.pi := div_pos (by norm_num) Real.pi_pos
    have hfac : 0 < (d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
    have hPpos : 0 < ∏ p ∈ P, (p : ℝ) ^ (2 * m * d) :=
      Finset.prod_pos fun p hp => pow_pos (Nat.cast_pos.mpr (hP_prime p hp).pos) _
    positivity
  have hlog := Real.log_le_log hlhs_pos hcomb
  have hlog_lhs :
      Real.log (((d : ℝ) ^ (2 * d) / ((4 / Real.pi) ^ d * (d.factorial : ℝ) ^ 2)) ^ (m ^ 2 + k) *
        (∏ p ∈ P, (p : ℝ) ^ (2 * m * d))) =
        ((m ^ 2 + k : ℕ) : ℝ) *
          (2 * (d : ℝ) * Real.log (d : ℝ) - (d : ℝ) * Real.log (4 / Real.pi) -
            2 * Real.log (d.factorial : ℝ)) +
          2 * (m : ℝ) * (d : ℝ) * ∑ p ∈ P, Real.log (p : ℝ) := by
    have h4pi : 0 < 4 / Real.pi := div_pos (by norm_num) Real.pi_pos
    have hfac : 0 < (d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
    have hPne : ∏ p ∈ P, (p : ℝ) ^ (2 * m * d) ≠ 0 :=
      (Finset.prod_pos fun p hp => pow_pos (Nat.cast_pos.mpr (hP_prime p hp).pos) _).ne'
    rw [Real.log_mul (by positivity) hPne, Real.log_pow,
      Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow,
      Real.log_prod (fun p hp => (pow_pos (Nat.cast_pos.mpr (hP_prime p hp).pos) _).ne')]
    simp_rw [Real.log_pow, Nat.cast_mul, ← Finset.mul_sum]
    push_cast; ring
  have hsum_odd : ∑ u ∈ Finset.range m, (2 * u + 1) = m ^ 2 := by
    clear * -
    induction m with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  have hlog_rhs :
      Real.log (((∏ u ∈ Finset.range m,
          (((u.factorial : ℝ) ^ 2 / (((2 * u).factorial : ℝ) * ((2 * u + 1).factorial : ℝ))) *
            (N : ℝ) ^ (2 * u + 1)) ^ d) *
          Real.exp (2 * (m : ℝ) * (N : ℝ) * Real.log (TauCeti.mahlerMeasure α))) *
        (((N : ℝ) ^ d) ^ k *
          Real.exp (2 * (∑ p ∈ P, (p : ℝ)) * (N : ℝ) * Real.log (TauCeti.mahlerMeasure α)))) =
        (d : ℝ) * (∑ u ∈ Finset.range m,
          (2 * Real.log (u.factorial : ℝ) -
            Real.log (((2 * u).factorial * (2 * u + 1).factorial : ℕ) : ℝ))) +
          (d : ℝ) * ((m ^ 2 + k : ℕ) : ℝ) * Real.log (N : ℝ) +
          2 * (N : ℝ) * ((m : ℝ) + ∑ p ∈ P, (p : ℝ)) * Real.log (TauCeti.mahlerMeasure α) := by
    have hu_pos : ∀ u ∈ Finset.range m,
        0 < (((u.factorial : ℝ) ^ 2 / (((2 * u).factorial : ℝ) * ((2 * u + 1).factorial : ℝ))) *
          (N : ℝ) ^ (2 * u + 1)) ^ d := fun u _ => by
      have hf1 : 0 < (u.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hf2 : 0 < ((2 * u).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hf3 : 0 < ((2 * u + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      positivity
    have hprod_u_pos : 0 < ∏ u ∈ Finset.range m,
        (((u.factorial : ℝ) ^ 2 / (((2 * u).factorial : ℝ) * ((2 * u + 1).factorial : ℝ))) *
          (N : ℝ) ^ (2 * u + 1)) ^ d := Finset.prod_pos hu_pos
    rw [Real.log_mul (mul_pos hprod_u_pos (Real.exp_pos _)).ne'
        (mul_pos (by positivity) (Real.exp_pos _)).ne',
      Real.log_mul hprod_u_pos.ne' (Real.exp_pos _).ne',
      Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_exp, Real.log_exp, Real.log_pow, Real.log_pow,
      Real.log_prod (fun u hu => (hu_pos u hu).ne')]
    have hsum_u :
        ∑ u ∈ Finset.range m,
          Real.log ((((u.factorial : ℝ) ^ 2 /
            (((2 * u).factorial : ℝ) * ((2 * u + 1).factorial : ℝ))) *
            (N : ℝ) ^ (2 * u + 1)) ^ d) =
          (d : ℝ) * (∑ u ∈ Finset.range m,
            (2 * Real.log (u.factorial : ℝ) -
              Real.log (((2 * u).factorial * (2 * u + 1).factorial : ℕ) : ℝ))) +
            (d : ℝ) * ((m ^ 2 : ℕ) : ℝ) * Real.log (N : ℝ) := by
      have hterm : ∀ u ∈ Finset.range m,
          Real.log ((((u.factorial : ℝ) ^ 2 /
            (((2 * u).factorial : ℝ) * ((2 * u + 1).factorial : ℝ))) *
            (N : ℝ) ^ (2 * u + 1)) ^ d) =
            (d : ℝ) * (2 * Real.log (u.factorial : ℝ) -
              Real.log (((2 * u).factorial * (2 * u + 1).factorial : ℕ) : ℝ)) +
              (d : ℝ) * ((2 * u + 1 : ℕ) : ℝ) * Real.log (N : ℝ) := by
        intro u _
        have hf1 : 0 < (u.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
        have hf2 : 0 < ((2 * u).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
        have hf3 : 0 < ((2 * u + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
        rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
          Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow,
          show ((2 * u).factorial : ℝ) * ((2 * u + 1).factorial : ℝ) =
            (((2 * u).factorial * (2 * u + 1).factorial : ℕ) : ℝ) by push_cast; rfl]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      have h2 : ∑ u ∈ Finset.range m, (d : ℝ) * ((2 * u + 1 : ℕ) : ℝ) * Real.log (N : ℝ) =
          (d : ℝ) * ((∑ u ∈ Finset.range m, (2 * u + 1) : ℕ) : ℝ) * Real.log (N : ℝ) := by
        rw [Nat.cast_sum, Finset.mul_sum, Finset.sum_mul]
      rw [h2, hsum_odd]
    rw [hsum_u, Nat.cast_add]
    ring
  rw [hlog_lhs, hlog_rhs] at hlog
  have h2d_pos : 0 < 2 * (d : ℝ) := by positivity
  have hN_cast : (N : ℝ) = ((m + k : ℕ) : ℝ) * (d : ℝ) := by
    simp only [N, Nat.cast_mul]
  have hsum_rod :
      (d : ℝ) * (∑ u ∈ Finset.range m,
        (2 * Real.log (u.factorial : ℝ) -
          Real.log (((2 * u).factorial * (2 * u + 1).factorial : ℕ) : ℝ))) =
        -(2 * (d : ℝ)) * ∑ u ∈ Finset.range m,
          (Real.log (((2 * u).factorial * (2 * u + 1).factorial : ℕ) : ℝ) / 2 -
            Real.log (u.factorial : ℝ)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => by ring
  rw [hsum_rod, hN_cast] at hlog
  have hfin :
      (2 * (d : ℝ)) *
        ((((m ^ 2 + k : ℕ) : ℝ) / 2) *
            (2 * Real.log (d : ℝ) - Real.log (4 / Real.pi) -
              2 * Real.log (d.factorial : ℝ) / (d : ℝ) -
              Real.log (((m + k) * d : ℕ) : ℝ)) +
          (m : ℝ) * ∑ p ∈ P, Real.log (p : ℝ) +
          ∑ u ∈ Finset.range m,
            (Real.log (((2 * u).factorial * (2 * u + 1).factorial : ℕ) : ℝ) / 2 -
              Real.log (u.factorial : ℝ))) ≤
      (2 * (d : ℝ)) *
        ((((m + k : ℕ) : ℝ) * ((m : ℝ) + ∑ p ∈ P, (p : ℝ))) *
          Real.log (TauCeti.mahlerMeasure α)) := by
    have hmul_div : (d : ℝ) * (2 * Real.log (d.factorial : ℝ) / (d : ℝ)) =
        2 * Real.log (d.factorial : ℝ) := mul_div_cancel₀ _ hd_pos.ne'
    have hN_eq : Real.log (((m + k) * d : ℕ) : ℝ) = Real.log (((m + k : ℕ) : ℝ) * (d : ℝ)) := by
      simp [Nat.cast_mul]
    rw [hN_eq]
    nlinarith
  exact le_of_mul_le_mul_left hfin h2d_pos

/-- **Laurent–Voutier interpolation determinant inequality (Form 2)** using Young's
supermultiplicativity, exact discrete Rodrigues `ℓ²`-norms, and exact hyperbolic summation.
Used for the critical degree `d = 10`. -/
theorem confluent_vandermonde_form2
    {F : Type*} [Field F] [CharZero F] {α : F}
    (hα : IsAlgebraic ℚ α) (hd : 2 ≤ (minpoly ℚ α).natDegree)
    (hord : ¬IsOfFinOrder α)
    (hmon : (TauCeti.primitiveMinpoly α).Monic)
    (hc0 : |(TauCeti.primitiveMinpoly α).coeff 0| = 1)
    (m : ℕ) (hm : 1 ≤ m)
    (P : Finset ℕ) (hP_prime : ∀ p ∈ P, Nat.Prime p)
    (hP_deg : ∀ p ∈ P, (minpoly ℚ (α ^ p)).natDegree = (minpoly ℚ α).natDegree)
    {L₀ : ℝ} (hL₀ : Real.log (TauCeti.mahlerMeasure α) ≤ L₀) :
    let d := (minpoly ℚ α).natDegree
    let k := P.card
    let N := (m + k) * d
    (((m ^ 2 + k : ℕ) : ℝ) / 2) *
        (2 * (d : ℝ) * Real.log (d : ℝ) - (d : ℝ) * Real.log (4 / Real.pi) -
          2 * Real.log (d.factorial : ℝ)) +
      (m : ℝ) * (d : ℝ) * ∑ p ∈ P, Real.log (p : ℝ) ≤
      (((d - 2 : ℕ) : ℝ) / 2) * Real.log (N : ℝ) + (N : ℝ) * L₀ -
        Real.log (2 * Real.sinh L₀) +
      (∑ u ∈ Finset.Ico 1 m,
        (((d : ℝ) / 2) *
          Real.log ((Nat.choose (N + u) (2 * u + 1) : ℝ) / (Nat.choose (2 * u) u : ℝ)) +
          Real.log (Real.cosh (((N - 1 : ℕ) : ℝ) * L₀)))) +
      (∑ p ∈ P,
        ((((d - 2 : ℕ) : ℝ) / 2) * Real.log (N : ℝ) + (N : ℝ) * (p : ℝ) * L₀ -
          Real.log (2 * Real.sinh ((p : ℝ) * L₀)))) := by
  intro d k N
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hN_pos_nat : 0 < N := Nat.mul_pos (by omega) (by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos_nat
  have hα_ne : α ≠ 0 := by
    intro h0; have : (minpoly ℚ α).natDegree = 1 := by rw [h0, minpoly.zero]; simp
    omega
  have hL_pos : 0 < Real.log (TauCeti.mahlerMeasure α) := by
    apply Real.log_pos
    refine lt_of_le_of_ne (TauCeti.one_le_mahlerMeasure α) fun h1 => ?_
    rcases (TauCeti.mahlerMeasure_eq_one_iff hα).mp h1.symm with h0 | ⟨n, hn, hpow⟩
    · exact hα_ne h0
    · exact hord (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hpow⟩)
  have hL₀_pos : 0 < L₀ := lt_of_lt_of_le hL_pos hL₀
  obtain ⟨t, ht0, htL, htsum, hmaster⟩ :=
    interpolation_master_ineq hα hd hord hmon hc0 m hm P hP_prime hP_deg
  have hub_u0 :
      (∏ i : Fin d,
        ∑ j : Fin N,
          (Rat.cast ((rodriguesPoly N 0).eval (j.val : ℚ)) : ℝ) ^ 2 *
            Real.cosh ((2 * (j.val : ℝ) - ((N : ℝ) - 1)) * t i)) ≤
        (N : ℝ) ^ (d - 2) * (Real.exp ((N : ℝ) * L₀) / (2 * Real.sinh L₀)) ^ 2 := by
    have hsimp : ∀ i : Fin d,
        (∑ j : Fin N,
          (Rat.cast ((rodriguesPoly N 0).eval (j.val : ℚ)) : ℝ) ^ 2 *
            Real.cosh ((2 * (j.val : ℝ) - ((N : ℝ) - 1)) * t i)) =
          ∑ j : Fin N, (1 : ℝ) * Real.cosh ((2 * (j.val : ℝ) - ((N : ℝ) - 1)) * t i) := by
      intro i
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [rodriguesPoly_zero, Polynomial.eval_one, Rat.cast_one, one_pow]
    simp_rw [hsimp]
    have hstep1 := prod_weighted_cosh_le hd (fun _ : Fin N => (1 : ℝ))
      (fun _ => zero_le_one) (by simpa using hN_pos)
      (fun j => 2 * (j.val : ℝ) - ((N : ℝ) - 1)) t ht0 hL_pos hL₀ htL htsum
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      one_mul] at hstep1
    have hstep2 := sum_cosh_le_exp_div_two_sinh (N := N) hL₀_pos
    simpa only [one_mul] using hstep1.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => (Real.cosh_pos _).le) hstep2 2)
      (by positivity))
  have hW0_eq : ∀ u : ℕ,
      (∑ j : Fin N, (Rat.cast ((rodriguesPoly N u).eval (j.val : ℚ)) : ℝ) ^ 2) =
        (Nat.choose (N + u) (2 * u + 1) : ℝ) / (Nat.choose (2 * u) u : ℝ) := by
    intro u
    rw [Fin.sum_univ_eq_sum_range
      (fun j => (Rat.cast ((rodriguesPoly N u).eval (j : ℚ)) : ℝ) ^ 2)]
    have hq := congrArg (Rat.cast (K := ℝ)) (rodriguesPoly_sum_sq_eq N u)
    simpa using hq
  have hW0_pos : ∀ u ∈ Finset.Ico 1 m,
      0 < (Nat.choose (N + u) (2 * u + 1) : ℝ) / (Nat.choose (2 * u) u : ℝ) := by
    intro u hu
    have hum : u < m := (Finset.mem_Ico.mp hu).2
    have hle1 : 2 * u + 1 ≤ N + u := by
      have : u + 1 ≤ m := hum
      have : m ≤ N := by
        calc m = m * 1 := (mul_one m).symm
          _ ≤ (m + k) * d := Nat.mul_le_mul (by omega) (by omega)
      omega
    exact div_pos (Nat.cast_pos.mpr (Nat.choose_pos hle1))
      (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
  have hub_uge1 : ∀ u ∈ Finset.Ico 1 m,
      (∏ i : Fin d,
        ∑ j : Fin N,
          (Rat.cast ((rodriguesPoly N u).eval (j.val : ℚ)) : ℝ) ^ 2 *
            Real.cosh ((2 * (j.val : ℝ) - ((N : ℝ) - 1)) * t i)) ≤
        ((Nat.choose (N + u) (2 * u + 1) : ℝ) / (Nat.choose (2 * u) u : ℝ)) ^ d *
          (Real.cosh (((N - 1 : ℕ) : ℝ) * L₀)) ^ 2 := by
    intro u hu
    set W0 := (Nat.choose (N + u) (2 * u + 1) : ℝ) / (Nat.choose (2 * u) u : ℝ)
    have hWpos : 0 < W0 := hW0_pos u hu
    have hstep1 := prod_weighted_cosh_le hd
      (fun j : Fin N => (Rat.cast ((rodriguesPoly N u).eval (j.val : ℚ)) : ℝ) ^ 2)
      (fun j => sq_nonneg _) (by rw [hW0_eq]; exact hWpos)
      (fun j => 2 * (j.val : ℝ) - ((N : ℝ) - 1)) t ht0 hL_pos hL₀ htL htsum
    rw [hW0_eq] at hstep1
    have hstep2 :
        (∑ j : Fin N,
          (Rat.cast ((rodriguesPoly N u).eval (j.val : ℚ)) : ℝ) ^ 2 *
            Real.cosh ((2 * (j.val : ℝ) - ((N : ℝ) - 1)) * L₀)) ≤
          W0 * Real.cosh (((N - 1 : ℕ) : ℝ) * L₀) := by
      calc ∑ j : Fin N,
            (Rat.cast ((rodriguesPoly N u).eval (j.val : ℚ)) : ℝ) ^ 2 *
              Real.cosh ((2 * (j.val : ℝ) - ((N : ℝ) - 1)) * L₀)
          ≤ ∑ j : Fin N,
            (Rat.cast ((rodriguesPoly N u).eval (j.val : ℚ)) : ℝ) ^ 2 *
              Real.cosh (((N - 1 : ℕ) : ℝ) * L₀) := by
            refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            rw [← Real.cosh_abs ((2 * (j.val : ℝ) - ((N : ℝ) - 1)) * L₀)]
            apply cosh_le_cosh_of_nonneg (abs_nonneg _)
            rw [abs_mul, abs_of_pos hL₀_pos]
            refine mul_le_mul_of_nonneg_right ?_ hL₀_pos.le
            have hN1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
              rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
            rw [hN1, abs_le]
            have hj_le : (j.val : ℝ) ≤ (N : ℝ) - 1 := by
              have : j.val + 1 ≤ N := j.isLt
              have : (j.val : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast this
              linarith
            have hj_nn : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
            constructor <;> linarith
        _ = W0 * Real.cosh (((N - 1 : ℕ) : ℝ) * L₀) := by
            rw [← Finset.sum_mul, hW0_eq]
    calc _ ≤ W0 ^ (d - 2) * (W0 * Real.cosh (((N - 1 : ℕ) : ℝ) * L₀)) ^ 2 :=
          hstep1.trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ =>
              mul_nonneg (sq_nonneg _) (Real.cosh_pos _).le) hstep2 2)
            (pow_nonneg hWpos.le _))
      _ = W0 ^ d * (Real.cosh (((N - 1 : ℕ) : ℝ) * L₀)) ^ 2 := by
          rw [mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hd]
  have hub_P : ∀ p ∈ P,
      (∏ i : Fin d,
        ∑ j : Fin N,
          Real.cosh ((2 * (j.val : ℝ) - ((N : ℝ) - 1)) * ((p : ℝ) * t i))) ≤
        (N : ℝ) ^ (d - 2) *
          (Real.exp ((N : ℝ) * ((p : ℝ) * L₀)) / (2 * Real.sinh ((p : ℝ) * L₀))) ^ 2 := by
    intro p hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (hP_prime p hp).pos
    have hpL₀_pos : 0 < (p : ℝ) * L₀ := mul_pos hp_pos hL₀_pos
    have hstep1 := prod_weighted_cosh_le hd (fun _ : Fin N => (1 : ℝ))
      (fun _ => zero_le_one) (by simpa using hN_pos)
      (fun j => (2 * (j.val : ℝ) - ((N : ℝ) - 1)) * (p : ℝ)) t ht0 hL_pos hL₀ htL htsum
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      one_mul, mul_assoc] at hstep1
    have hstep2 := sum_cosh_le_exp_div_two_sinh (N := N) hpL₀_pos
    exact hstep1.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => (Real.cosh_pos _).le)
        (by simpa [mul_assoc] using hstep2) 2)
      (by positivity))
  have hrange_split :
      (∏ u ∈ Finset.range m,
        ∏ i : Fin d,
          ∑ j : Fin N,
            (Rat.cast ((rodriguesPoly N u).eval (j.val : ℚ)) : ℝ) ^ 2 *
              Real.cosh ((2 * (j.val : ℝ) - ((N : ℝ) - 1)) * t i)) =
        (∏ i : Fin d,
          ∑ j : Fin N,
            (Rat.cast ((rodriguesPoly N 0).eval (j.val : ℚ)) : ℝ) ^ 2 *
              Real.cosh ((2 * (j.val : ℝ) - ((N : ℝ) - 1)) * t i)) *
        (∏ u ∈ Finset.Ico 1 m,
          ∏ i : Fin d,
            ∑ j : Fin N,
              (Rat.cast ((rodriguesPoly N u).eval (j.val : ℚ)) : ℝ) ^ 2 *
                Real.cosh ((2 * (j.val : ℝ) - ((N : ℝ) - 1)) * t i)) := by
    have hset : Finset.range m = insert 0 (Finset.Ico 1 m) := by
      ext u; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hset, Finset.prod_insert (by simp)]
  rw [hrange_split] at hmaster
  have hcomb :
      ((d : ℝ) ^ (2 * d) / ((4 / Real.pi) ^ d * (d.factorial : ℝ) ^ 2)) ^ (m ^ 2 + k) *
        (∏ p ∈ P, (p : ℝ) ^ (2 * m * d)) ≤
        ((N : ℝ) ^ (d - 2) * (Real.exp ((N : ℝ) * L₀) / (2 * Real.sinh L₀)) ^ 2) *
        (∏ u ∈ Finset.Ico 1 m,
          (((Nat.choose (N + u) (2 * u + 1) : ℝ) / (Nat.choose (2 * u) u : ℝ)) ^ d *
            (Real.cosh (((N - 1 : ℕ) : ℝ) * L₀)) ^ 2)) *
        (∏ p ∈ P,
          ((N : ℝ) ^ (d - 2) *
            (Real.exp ((N : ℝ) * ((p : ℝ) * L₀)) / (2 * Real.sinh ((p : ℝ) * L₀))) ^ 2)) := by
    have hprod_uge1 := Finset.prod_le_prod₀
      (fun u _ => Finset.prod_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (sq_nonneg _) (Real.cosh_pos _).le)
      hub_uge1
    have hprod_P := Finset.prod_le_prod₀
      (fun p _ => Finset.prod_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        (Real.cosh_pos _).le)
      hub_P
    have h12 := mul_le_mul hub_u0 hprod_uge1
      (Finset.prod_nonneg fun u _ => Finset.prod_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (sq_nonneg _) (Real.cosh_pos _).le)
      (by positivity)
    exact hmaster.trans (mul_le_mul h12 hprod_P
      (Finset.prod_nonneg fun p _ => Finset.prod_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        (Real.cosh_pos _).le)
      (mul_nonneg (by positivity)
        (Finset.prod_nonneg fun u hu => mul_nonneg (pow_nonneg (hW0_pos u hu).le _) (sq_nonneg _))))
  have hlhs_pos : 0 < ((d : ℝ) ^ (2 * d) / ((4 / Real.pi) ^ d * (d.factorial : ℝ) ^ 2)) ^
      (m ^ 2 + k) * (∏ p ∈ P, (p : ℝ) ^ (2 * m * d)) := by
    have h4pi : 0 < 4 / Real.pi := div_pos (by norm_num) Real.pi_pos
    have hfac : 0 < (d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
    have hPpos : 0 < ∏ p ∈ P, (p : ℝ) ^ (2 * m * d) :=
      Finset.prod_pos fun p hp => pow_pos (Nat.cast_pos.mpr (hP_prime p hp).pos) _
    positivity
  have hlog := Real.log_le_log hlhs_pos hcomb
  have hlog_lhs :
      Real.log (((d : ℝ) ^ (2 * d) / ((4 / Real.pi) ^ d * (d.factorial : ℝ) ^ 2)) ^ (m ^ 2 + k) *
        (∏ p ∈ P, (p : ℝ) ^ (2 * m * d))) =
        2 * ((((m ^ 2 + k : ℕ) : ℝ) / 2) *
          (2 * (d : ℝ) * Real.log (d : ℝ) - (d : ℝ) * Real.log (4 / Real.pi) -
            2 * Real.log (d.factorial : ℝ)) +
          (m : ℝ) * (d : ℝ) * ∑ p ∈ P, Real.log (p : ℝ)) := by
    have h4pi : 0 < 4 / Real.pi := div_pos (by norm_num) Real.pi_pos
    have hfac : 0 < (d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
    have hPne : ∏ p ∈ P, (p : ℝ) ^ (2 * m * d) ≠ 0 :=
      (Finset.prod_pos fun p hp => pow_pos (Nat.cast_pos.mpr (hP_prime p hp).pos) _).ne'
    rw [Real.log_mul (by positivity) hPne, Real.log_pow,
      Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow,
      Real.log_prod (fun p hp => (pow_pos (Nat.cast_pos.mpr (hP_prime p hp).pos) _).ne')]
    simp_rw [Real.log_pow, Nat.cast_mul, ← Finset.mul_sum]
    push_cast; ring
  have hs0_pos : 0 < 2 * Real.sinh L₀ := mul_pos two_pos (Real.sinh_pos_iff.mpr hL₀_pos)
  have hA_pos : 0 < (N : ℝ) ^ (d - 2) * (Real.exp ((N : ℝ) * L₀) / (2 * Real.sinh L₀)) ^ 2 := by
    positivity
  have hB_pos : 0 < ∏ u ∈ Finset.Ico 1 m,
      (((Nat.choose (N + u) (2 * u + 1) : ℝ) / (Nat.choose (2 * u) u : ℝ)) ^ d *
        (Real.cosh (((N - 1 : ℕ) : ℝ) * L₀)) ^ 2) :=
    Finset.prod_pos fun u hu => mul_pos (pow_pos (hW0_pos u hu) _) (pow_pos (Real.cosh_pos _) _)
  have hC_pos : 0 < ∏ p ∈ P,
      ((N : ℝ) ^ (d - 2) *
        (Real.exp ((N : ℝ) * ((p : ℝ) * L₀)) / (2 * Real.sinh ((p : ℝ) * L₀))) ^ 2) :=
    Finset.prod_pos fun p hp => by
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (hP_prime p hp).pos
      have hs_pos : 0 < 2 * Real.sinh ((p : ℝ) * L₀) :=
        mul_pos two_pos (Real.sinh_pos_iff.mpr (mul_pos hp_pos hL₀_pos))
      positivity
  have hlog_rhs :
      Real.log (((N : ℝ) ^ (d - 2) * (Real.exp ((N : ℝ) * L₀) / (2 * Real.sinh L₀)) ^ 2) *
        (∏ u ∈ Finset.Ico 1 m,
          (((Nat.choose (N + u) (2 * u + 1) : ℝ) / (Nat.choose (2 * u) u : ℝ)) ^ d *
            (Real.cosh (((N - 1 : ℕ) : ℝ) * L₀)) ^ 2)) *
        (∏ p ∈ P,
          ((N : ℝ) ^ (d - 2) *
            (Real.exp ((N : ℝ) * ((p : ℝ) * L₀)) / (2 * Real.sinh ((p : ℝ) * L₀))) ^ 2))) =
        2 * ((((d - 2 : ℕ) : ℝ) / 2) * Real.log (N : ℝ) + (N : ℝ) * L₀ -
              Real.log (2 * Real.sinh L₀) +
            (∑ u ∈ Finset.Ico 1 m,
              (((d : ℝ) / 2) *
                Real.log ((Nat.choose (N + u) (2 * u + 1) : ℝ) / (Nat.choose (2 * u) u : ℝ)) +
                Real.log (Real.cosh (((N - 1 : ℕ) : ℝ) * L₀)))) +
            (∑ p ∈ P,
              ((((d - 2 : ℕ) : ℝ) / 2) * Real.log (N : ℝ) + (N : ℝ) * (p : ℝ) * L₀ -
                Real.log (2 * Real.sinh ((p : ℝ) * L₀))))) := by
    rw [Real.log_mul (mul_pos hA_pos hB_pos).ne' hC_pos.ne',
      Real.log_mul hA_pos.ne' hB_pos.ne',
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_div (Real.exp_pos _).ne' hs0_pos.ne', Real.log_exp,
      Real.log_prod (fun u hu =>
        (mul_pos (pow_pos (hW0_pos u hu) _) (pow_pos (Real.cosh_pos _) _)).ne'),
      Real.log_prod (fun p hp => by
        have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (hP_prime p hp).pos
        have hs_pos : 0 < 2 * Real.sinh ((p : ℝ) * L₀) :=
          mul_pos two_pos (Real.sinh_pos_iff.mpr (mul_pos hp_pos hL₀_pos))
        exact (mul_pos (pow_pos hN_pos _) (pow_pos (div_pos (Real.exp_pos _) hs_pos) _)).ne')]
    have hsumB :
        ∑ u ∈ Finset.Ico 1 m,
          Real.log (((Nat.choose (N + u) (2 * u + 1) : ℝ) / (Nat.choose (2 * u) u : ℝ)) ^ d *
            (Real.cosh (((N - 1 : ℕ) : ℝ) * L₀)) ^ 2) =
          2 * ∑ u ∈ Finset.Ico 1 m,
            (((d : ℝ) / 2) *
              Real.log ((Nat.choose (N + u) (2 * u + 1) : ℝ) / (Nat.choose (2 * u) u : ℝ)) +
              Real.log (Real.cosh (((N - 1 : ℕ) : ℝ) * L₀))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [Real.log_mul (pow_pos (hW0_pos u hu) _).ne' (pow_pos (Real.cosh_pos _) _).ne',
        Real.log_pow, Real.log_pow]
      ring
    have hsumC :
        ∑ p ∈ P,
          Real.log ((N : ℝ) ^ (d - 2) *
            (Real.exp ((N : ℝ) * ((p : ℝ) * L₀)) / (2 * Real.sinh ((p : ℝ) * L₀))) ^ 2) =
          2 * ∑ p ∈ P,
            ((((d - 2 : ℕ) : ℝ) / 2) * Real.log (N : ℝ) + (N : ℝ) * (p : ℝ) * L₀ -
              Real.log (2 * Real.sinh ((p : ℝ) * L₀))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (hP_prime p hp).pos
      have hs_pos : 0 < 2 * Real.sinh ((p : ℝ) * L₀) :=
        mul_pos two_pos (Real.sinh_pos_iff.mpr (mul_pos hp_pos hL₀_pos))
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
        Real.log_div (Real.exp_pos _).ne' hs_pos.ne', Real.log_exp]
      ring
    rw [hsumB, hsumC]
    ring
  rw [hlog_lhs, hlog_rhs] at hlog
  linarith

end PaperLib.NumberField.Voutier
