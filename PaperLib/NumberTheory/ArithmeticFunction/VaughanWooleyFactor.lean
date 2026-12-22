module

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import PaperLib.NumberTheory.DirichletCharacter.RamanujanSum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Nat.Totient
public import Mathlib.Order.Interval.Finset.Nat

import PaperLib.NumberTheory.ArithmeticFunction.NormalOrder
import PaperLib.NumberTheory.ArithmeticFunction.TotientSum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Ramanujan Sum GCD Bounds, Vaughan--Wooley Factorization, and Squarefree Counting

This module develops reusable multiplicative-number-theory bounds arising in fourth-moment
analyses of exponential sums with multiplicative coefficients:

1. **Ramanujan sum GCD upper bound**: proves `Nat.totient_mul_le_mul_totient`,
   $\varphi(ab) \le a\,\varphi(b)$, and combines it with Hölder's formula
   (`ZMod.ramanujanSum_intCast_eq_holder`) to bound Ramanujan sums in both `ZMod` and
   `CircleMethod.stdExp` form by $\gcd(n, q)$.
2. **Vaughan--Wooley multiplicative quadruples factorization**: canonically factors every
   positive solution $m_1 m_3 = m_2 m_4$ into $m_1 = a_1 a_3$, $m_2 = a_1 a_4$, $m_3 = a_2 a_4$,
   $m_4 = a_2 a_3$ with $\gcd(a_3, a_4) = 1$, proves uniqueness of the coprime factorization, and
   transfers congruence conditions $d_1 \mid m_1 - m_2$, $d_2 \mid m_3 - m_4$ into divisibility
   $\mathrm{lcm}(d_1 / \gcd(a_1, d_1),\, d_2 / \gcd(a_2, d_2)) \mid a_3 - a_4$.
3. **Reciprocal totient-squared progression sum**: combines `Nat.div_totient_le_const_mul_log_log`
   with the reciprocal-square progression bound to estimate
   $\sum_{q \le Q,\, L \mid q} \varphi(q)^{-2} \le 2 e^{22} (1 + \log\log Q)^2 / L^2$.
4. **Vaughan--Wooley quadruple LCM sum bound**: proves the five-step substitution bound
   $$\sum_{d_1, d_2 \le B} \frac{d_1 d_2}{[d_1, d_2]^2}
     \sum_{1 \le a_2 \le a_1 \le B}
       \frac{1}{a_1^{3/2} a_2^{1/2} [d_1 / (a_1, d_1),\, d_2 / (a_2, d_2)]}
     \le 512\,(1 + \log B)^2,$$
   together with its $a_1^{-2}$ specialization.
5. **Squarefree counting asymptotic**: proves $\mathbf{1}_{\mathrm{Squarefree}(n)} =
   \sum_{d^2 \mid n} \mu(d)$ and combines it with `ArithmeticFunction.tsum_moebius_div_sq` to
   establish $|\#\{1 \le n \le M : \text{squarefree}\} - \frac{6}{\pi^2} M| \le 3\sqrt{M} + 1$.

## Main declarations

- `Nat.totient_mul_le_mul_totient`, `ZMod.norm_ramanujanSum_intCast_le_gcd`,
  `CircleMethod.norm_sum_coprime_stdExp_le_gcd`: Ramanujan sum GCD upper bounds.
- `Nat.exists_vaughanWooley_factor`, `Nat.vaughanWooley_factor_unique`,
  `Nat.vaughanWooley_factor_ne_of_ne`, `Nat.vaughanWooley_factor_lcm_dvd_sub`,
  `Nat.exists_vaughanWooley_factor_of_dvd`: Vaughan--Wooley multiplicative quadruple
  factorization and congruence transfer.
- `Nat.sum_Icc_dvd_inv_totient_sq_le`: reciprocal totient-squared sum along progressions.
- `Nat.sum_vaughanWooley_lcm_bound`, `Nat.sum_vaughanWooley_lcm_bound_sq`: universal
  logarithmic-square bounds for the Vaughan--Wooley quadruple LCM sums.
- `Nat.sum_moebius_sq_dvd`, `Nat.abs_card_squarefree_Icc_sub_le`: Möbius square-divisor
  identity and quantitative squarefree counting asymptotic.
- `ZMod.norm_ramanujanSum_four_two`, `Nat.vaughanWooley_factor_witness`,
  `Nat.card_squarefree_Icc_ten`, `Nat.sum_vaughanWooley_lcm_one`: concrete witnesses.

## References

* Seth Hardy, *Bounds for Exponential Sums With Random Multiplicative Coefficients*,
  arXiv:2401.16256 (2024) (source licensed under CC BY 4.0).
-/

public section

open Finset
open scoped ArithmeticFunction.Moebius

/-! ### Part 1: Ramanujan sum GCD upper bound -/

namespace Nat

/-- Submultiplicativity upper bound $\varphi(a b) \le a\,\varphi(b)$ for Euler's totient, proved
by injecting reduced residues modulo $a b$ into quotient--remainder pairs modulo $b$. -/
theorem totient_mul_le_mul_totient (a b : ℕ) : (a * b).totient ≤ a * b.totient := by
  rcases eq_or_ne b 0 with rfl | hb0
  · simp
  have hb_pos : 0 < b := Nat.pos_of_ne_zero hb0
  rw [Nat.totient_eq_card_coprime, Nat.totient_eq_card_coprime]
  conv_rhs => rw [← Finset.card_range a, ← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun x ↦ (x / b, x % b)) ?_ ?_
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, Finset.mem_product] at hx ⊢
    refine ⟨(Nat.div_lt_iff_lt_mul hb_pos).mpr hx.1, Nat.mod_lt x hb_pos, ?_⟩
    have hcop : b.Coprime x := hx.2.coprime_dvd_left (dvd_mul_left b a)
    rwa [Nat.Coprime, Nat.gcd_rec, Nat.gcd_comm] at hcop
  · intro x _ y _ hxy
    have h1 : x / b = y / b := congrArg Prod.fst hxy
    have h2 : x % b = y % b := congrArg Prod.snd hxy
    rw [← Nat.div_add_mod x b, ← Nat.div_add_mod y b, h1, h2]

end Nat

namespace ZMod

/-- **Ramanujan sum GCD upper bound** (`ZMod` form): for every $q \ge 1$ (`[NeZero q]`) and
$n \in \mathbb{Z}$, $\|c_q(n)\| \le \gcd(n, q)$. -/
theorem norm_ramanujanSum_intCast_le_gcd {q : ℕ} [NeZero q] (n : ℤ) :
    ‖ZMod.ramanujanSum q (n : ZMod q)‖ ≤ (Int.gcd n q : ℝ) := by
  set g : ℕ := Int.gcd n q
  have hg_dvd : g ∣ q := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right n q)
  have hqg_pos : 0 < q / g :=
    Nat.div_pos (Nat.le_of_dvd (NeZero.pos q) hg_dvd) (Nat.pos_of_dvd_of_pos hg_dvd (NeZero.pos q))
  have hphi_pos : 0 < (q / g).totient := Nat.totient_pos.mpr hqg_pos
  have hdiv_le : q.totient / (q / g).totient ≤ g := by
    rw [Nat.div_le_iff_le_mul_add_pred hphi_pos, mul_comm (q / g).totient g]
    calc q.totient = (g * (q / g)).totient := by rw [Nat.mul_div_cancel' hg_dvd]
      _ ≤ g * (q / g).totient := Nat.totient_mul_le_mul_totient g (q / g)
      _ ≤ g * (q / g).totient + ((q / g).totient - 1) := Nat.le_add_right _ _
  rw [ZMod.ramanujanSum_intCast_eq_holder, norm_mul, Complex.norm_intCast, Complex.norm_natCast]
  have hmu : (|μ (q / g)| : ℝ) ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  calc (|μ (q / g)| : ℝ) * ((q.totient / (q / g).totient : ℕ) : ℝ)
      ≤ 1 * (g : ℝ) := mul_le_mul hmu (by exact_mod_cast hdiv_le) (Nat.cast_nonneg _) zero_le_one
    _ = (g : ℝ) := one_mul _

end ZMod

namespace CircleMethod

/-- **Ramanujan sum GCD upper bound** (`CircleMethod.stdExp` form): for every $q \ge 1$ and
$n \in \mathbb{Z}$, $\|\sum_{1 \le b \le q,\, (b, q) = 1} e(b n / q)\| \le \gcd(n, q)$. -/
theorem norm_sum_coprime_stdExp_le_gcd {q : ℕ} (hq : 1 ≤ q) (n : ℤ) :
    ‖∑ b ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
        CircleMethod.stdExp ((b : ℝ) * (n : ℝ) / (q : ℝ))‖ ≤ (Int.gcd n q : ℝ) := by
  have : NeZero q := ⟨by omega⟩
  have hsum : ∑ b ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
        CircleMethod.stdExp ((b : ℝ) * (n : ℝ) / (q : ℝ)) =
      ZMod.ramanujanSum q (n : ZMod q) := by
    rw [ZMod.ramanujanSum_eq_sum_coprime]
    have hterm : ∀ b : ℕ, CircleMethod.stdExp ((b : ℝ) * (n : ℝ) / (q : ℝ)) =
        ZMod.stdAddChar ((n : ZMod q) * (b : ZMod q)) := fun b ↦ by
      rw [show ((b : ℝ) * (n : ℝ) / (q : ℝ)) = (((b : ℤ) * n : ℤ) : ℝ) / (q : ℝ) by push_cast; ring,
        CircleMethod.stdExp_div_eq_stdAddChar, Int.cast_mul, Int.cast_natCast, mul_comm]
    simp_rw [hterm]
    rcases eq_or_lt_of_le hq with rfl | hq2
    · rw [show (Finset.Icc 1 1).filter (Nat.Coprime · 1) = {1} by decide,
        show (Finset.range 1).filter (Nat.Coprime · 1) = {0} by decide,
        Finset.sum_singleton, Finset.sum_singleton]
      exact congrArg ZMod.stdAddChar (Subsingleton.elim _ _)
    · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext b; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
      constructor
      · rintro ⟨⟨_, hbq⟩, hcop⟩
        refine ⟨lt_of_le_of_ne hbq fun hb_eq ↦ ?_, hcop⟩
        rw [hb_eq] at hcop; have : q = 1 := by simpa [Nat.Coprime] using hcop
        omega
      · rintro ⟨hbq, hcop⟩
        refine ⟨⟨?_, hbq.le⟩, hcop⟩
        by_contra hb0; have hb_eq : b = 0 := by omega
        subst hb_eq; have : q = 1 := by simpa [Nat.Coprime] using hcop
        omega
  rw [hsum]; exact ZMod.norm_ramanujanSum_intCast_le_gcd n

end CircleMethod

/-! ### Part 2: Vaughan--Wooley multiplicative quadruples factorization -/

namespace Nat

/-- **Vaughan--Wooley multiplicative quadruple factorization**: every positive solution
$m_1 m_3 = m_2 m_4$ (note $1 \le m_1, m_3$ with $m_1 m_3 = m_2 m_4$ implies $1 \le m_2, m_4$)
admits a factorization $m_1 = a_1 a_3$, $m_2 = a_1 a_4$, $m_3 = a_2 a_4$, $m_4 = a_2 a_3$ into
positive integers with $\gcd(a_3, a_4) = 1$, given canonically by $a_1 = \gcd(m_1, m_2)$,
$a_3 = m_1 / a_1$, $a_4 = m_2 / a_1$, and $a_2 = m_4 / a_3$. -/
theorem exists_vaughanWooley_factor {m₁ m₂ m₃ m₄ : ℕ}
    (hm₁ : 1 ≤ m₁) (hm₃ : 1 ≤ m₃) (hmul : m₁ * m₃ = m₂ * m₄) :
    ∃ a₁ a₂ a₃ a₄ : ℕ,
      1 ≤ a₁ ∧ 1 ≤ a₂ ∧ 1 ≤ a₃ ∧ 1 ≤ a₄ ∧
      m₁ = a₁ * a₃ ∧ m₂ = a₁ * a₄ ∧ m₃ = a₂ * a₄ ∧ m₄ = a₂ * a₃ ∧
      a₃.Coprime a₄ := by
  let a₁ := m₁.gcd m₂; let a₃ := m₁ / a₁; let a₄ := m₂ / a₁; let a₂ := m₄ / a₃
  have ha₁_pos : 0 < a₁ := Nat.gcd_pos_of_pos_left m₂ hm₁
  have h1 : m₁ = a₁ * a₃ := (Nat.mul_div_cancel' (Nat.gcd_dvd_left m₁ m₂)).symm
  have h2 : m₂ = a₁ * a₄ := (Nat.mul_div_cancel' (Nat.gcd_dvd_right m₁ m₂)).symm
  have hm₂ : 1 ≤ m₂ := Nat.pos_of_ne_zero fun h0 ↦ by
    have := Nat.mul_pos hm₁ hm₃; rw [hmul, h0, zero_mul] at this; omega
  have ha₃_pos : 0 < a₃ := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at h1; omega
  have ha₄_pos : 0 < a₄ := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at h2; omega
  have hcop : a₃.Coprime a₄ := Nat.coprime_div_gcd_div_gcd ha₁_pos
  have hcross : a₃ * m₃ = a₄ * m₄ := Nat.mul_left_cancel ha₁_pos <| by
    calc a₁ * (a₃ * m₃) = m₁ * m₃ := by rw [← mul_assoc, ← h1]
      _ = m₂ * m₄ := hmul
      _ = a₁ * (a₄ * m₄) := by rw [h2, mul_assoc]
  have h4 : m₄ = a₂ * a₃ := by
    rw [mul_comm, Nat.mul_div_cancel' (hcop.dvd_of_dvd_mul_left ⟨m₃, hcross.symm⟩)]
  have h3 : m₃ = a₂ * a₄ := Nat.mul_left_cancel ha₃_pos <| by
    calc a₃ * m₃ = a₄ * m₄ := hcross
      _ = a₃ * (a₂ * a₄) := by rw [h4]; ring
  have ha₂_pos : 0 < a₂ := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at h3; omega
  exact ⟨a₁, a₂, a₃, a₄, ha₁_pos, ha₂_pos, ha₃_pos, ha₄_pos, h1, h2, h3, h4, hcop⟩

/-- Uniqueness of the coprime Vaughan--Wooley factorization: if $m_1 = a_1 a_3$, $m_2 = a_1 a_4$,
$m_4 = a_2 a_3$ with $1 \le a_1$, $1 \le a_3$, and $\gcd(a_3, a_4) = 1$, then
$(a_1, a_2, a_3, a_4)$ is uniquely determined by $(m_1, m_2, m_4)$. -/
theorem vaughanWooley_factor_unique {m₁ m₂ m₄ a₁ a₂ a₃ a₄ : ℕ}
    (ha₁ : 1 ≤ a₁) (ha₃ : 1 ≤ a₃) (h1 : m₁ = a₁ * a₃) (h2 : m₂ = a₁ * a₄) (h4 : m₄ = a₂ * a₃)
    (hcop : a₃.Coprime a₄) :
    a₁ = m₁.gcd m₂ ∧ a₃ = m₁ / m₁.gcd m₂ ∧ a₄ = m₂ / m₁.gcd m₂ ∧
      a₂ = m₄ / (m₁ / m₁.gcd m₂) := by
  have hgcd : m₁.gcd m₂ = a₁ := by rw [h1, h2, Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]
  have ha₃_eq : m₁ / m₁.gcd m₂ = a₃ := by rw [hgcd, h1, Nat.mul_div_cancel_left _ ha₁]
  exact ⟨hgcd.symm, ha₃_eq.symm, by rw [hgcd, h2, Nat.mul_div_cancel_left _ ha₁],
    by rw [ha₃_eq, h4, Nat.mul_div_cancel _ ha₃]⟩

/-- Off-diagonal preservation under Vaughan--Wooley factorization: if $m_1 = a_1 a_3$,
$m_2 = a_1 a_4$, and $m_1 \ne m_2$, then $a_3 \ne a_4$. -/
theorem vaughanWooley_factor_ne_of_ne {m₁ m₂ a₁ a₃ a₄ : ℕ}
    (h1 : m₁ = a₁ * a₃) (h2 : m₂ = a₁ * a₄) (hne : m₁ ≠ m₂) : a₃ ≠ a₄ := by
  rintro rfl; exact hne (h1.trans h2.symm)

private lemma div_gcd_dvd_of_dvd_mul_int {a d : ℕ} (hd : 1 ≤ d) {z : ℤ}
    (h : (d : ℤ) ∣ (a : ℤ) * z) : ((d / a.gcd d : ℕ) : ℤ) ∣ z := by
  have hg_pos : 0 < a.gcd d := Nat.gcd_pos_of_pos_right a hd
  have hcop : (d / a.gcd d).Coprime (a / a.gcd d) := (Nat.coprime_div_gcd_div_gcd hg_pos).symm
  have hmul : ((a.gcd d : ℕ) : ℤ) * ((d / a.gcd d : ℕ) : ℤ) ∣
      ((a.gcd d : ℕ) : ℤ) * (((a / a.gcd d : ℕ) : ℤ) * z) := by
    rwa [← Nat.cast_mul, Nat.mul_div_cancel' (Nat.gcd_dvd_right a d), ← mul_assoc, ← Nat.cast_mul,
      Nat.mul_div_cancel' (Nat.gcd_dvd_left a d)]
  have hdvd' : ((d / a.gcd d : ℕ) : ℤ) ∣ ((a / a.gcd d : ℕ) : ℤ) * z :=
    (mul_dvd_mul_iff_left (by exact_mod_cast hg_pos.ne' : ((a.gcd d : ℕ) : ℤ) ≠ 0)).mp hmul
  rw [Int.ofNat_dvd_left] at hdvd' ⊢
  rw [Int.natAbs_mul, Int.natAbs_natCast] at hdvd'
  exact hcop.dvd_of_dvd_mul_left hdvd'

/-- Congruence transfer under Vaughan--Wooley factorization: if $m_1 = a_1 a_3$, $m_2 = a_1 a_4$,
$m_3 = a_2 a_4$, $m_4 = a_2 a_3$, $d_1 \mid m_1 - m_2$, and $d_2 \mid m_3 - m_4$ with
$1 \le d_1, d_2$, then $\mathrm{lcm}(d_1 / \gcd(a_1, d_1),\, d_2 / \gcd(a_2, d_2)) \mid a_3 - a_4$.
-/
theorem vaughanWooley_factor_lcm_dvd_sub {m₁ m₂ m₃ m₄ a₁ a₂ a₃ a₄ d₁ d₂ : ℕ}
    (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (h1 : m₁ = a₁ * a₃) (h2 : m₂ = a₁ * a₄) (h3 : m₃ = a₂ * a₄) (h4 : m₄ = a₂ * a₃)
    (hdiv₁ : (d₁ : ℤ) ∣ (m₁ : ℤ) - m₂) (hdiv₂ : (d₂ : ℤ) ∣ (m₃ : ℤ) - m₄) :
    (Nat.lcm (d₁ / a₁.gcd d₁) (d₂ / a₂.gcd d₂) : ℤ) ∣ (a₃ : ℤ) - a₄ := by
  have hm₁₂ : (m₁ : ℤ) - m₂ = (a₁ : ℤ) * ((a₃ : ℤ) - a₄) := by rw [h1, h2]; push_cast; ring
  have hm₃₄ : (m₃ : ℤ) - m₄ = -((a₂ : ℤ) * ((a₃ : ℤ) - a₄)) := by rw [h3, h4]; push_cast; ring
  have hq₁ := div_gcd_dvd_of_dvd_mul_int hd₁ (hm₁₂ ▸ hdiv₁)
  have hq₂ := div_gcd_dvd_of_dvd_mul_int hd₂ (dvd_neg.mp (hm₃₄ ▸ hdiv₂))
  rw [Int.ofNat_dvd_left] at hq₁ hq₂ ⊢
  exact Nat.lcm_dvd hq₁ hq₂

/-- Bundled Vaughan--Wooley factorization with off-diagonal and congruence transfer: combines
`Nat.exists_vaughanWooley_factor`, `Nat.vaughanWooley_factor_ne_of_ne`, and
`Nat.vaughanWooley_factor_lcm_dvd_sub`. -/
theorem exists_vaughanWooley_factor_of_dvd {m₁ m₂ m₃ m₄ d₁ d₂ : ℕ}
    (hm₁ : 1 ≤ m₁) (hm₃ : 1 ≤ m₃) (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (hmul : m₁ * m₃ = m₂ * m₄)
    (hdiv₁ : (d₁ : ℤ) ∣ (m₁ : ℤ) - m₂) (hdiv₂ : (d₂ : ℤ) ∣ (m₃ : ℤ) - m₄) :
    ∃ a₁ a₂ a₃ a₄ : ℕ,
      1 ≤ a₁ ∧ 1 ≤ a₂ ∧ 1 ≤ a₃ ∧ 1 ≤ a₄ ∧
      m₁ = a₁ * a₃ ∧ m₂ = a₁ * a₄ ∧ m₃ = a₂ * a₄ ∧ m₄ = a₂ * a₃ ∧
      a₃.Coprime a₄ ∧ (m₁ ≠ m₂ → a₃ ≠ a₄) ∧
      (Nat.lcm (d₁ / a₁.gcd d₁) (d₂ / a₂.gcd d₂) : ℤ) ∣ (a₃ : ℤ) - a₄ := by
  obtain ⟨a₁, a₂, a₃, a₄, ha₁, ha₂, ha₃, ha₄, h1, h2, h3, h4, hcop⟩ :=
    exists_vaughanWooley_factor hm₁ hm₃ hmul
  exact ⟨a₁, a₂, a₃, a₄, ha₁, ha₂, ha₃, ha₄, h1, h2, h3, h4, hcop,
    vaughanWooley_factor_ne_of_ne h1 h2,
    vaughanWooley_factor_lcm_dvd_sub hd₁ hd₂ h1 h2 h3 h4 hdiv₁ hdiv₂⟩

/-! ### Part 3: Elementary harmonic/reciprocal-square helpers and totient-squared progression sum -/

private lemma sum_le_sum_of_injOn {α β : Type*}
    {s : Finset α} {t : Finset β} {f : α → ℝ} {g : β → ℝ} (e : α → β)
    (he_mem : ∀ a ∈ s, e a ∈ t) (he_inj : Set.InjOn e s)
    (hg_nn : ∀ b ∈ t, 0 ≤ g b) (hle : ∀ a ∈ s, f a ≤ g (e a)) :
    ∑ a ∈ s, f a ≤ ∑ b ∈ t, g b := by
  classical
  calc ∑ a ∈ s, f a ≤ ∑ a ∈ s, g (e a) := Finset.sum_le_sum hle
    _ = ∑ b ∈ s.image e, g b := (Finset.sum_image he_inj).symm
    _ ≤ ∑ b ∈ t, g b := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.image_subset_iff.mpr he_mem) fun b hb _ ↦ hg_nn b hb

private lemma eq_of_div_eq {x y g h : ℕ} (hx : g ∣ x) (hy : h ∣ y)
    (hg : g = h) (hq : x / g = y / h) : x = y := by
  have hx' := (Nat.mul_div_cancel' hx).symm
  have hy' := (Nat.mul_div_cancel' hy).symm
  exact hx'.trans ((congrArg₂ (· * ·) hg hq).trans hy'.symm)

private lemma sum_Icc_inv_sq_le_two_sub {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 - 1 / (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hn1R : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hstep : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) := by
      rw [show 1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) = 1 / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) by
        push_cast; field_simp [hnR.ne', (by linarith : (n : ℝ) + 1 ≠ 0)]; ring]
      exact one_div_le_one_div_of_le (mul_pos hnR hn1R) (by push_cast; nlinarith)
    linarith

private lemma sum_Icc_inv_sq_le_two (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · linarith [sum_Icc_inv_sq_le_two_sub (Nat.one_le_iff_ne_zero.mpr hN),
      show (0 : ℝ) ≤ 1 / (N : ℝ) by positivity]

private lemma sum_Icc_dvd_eq_sum_div (N L : ℕ) (hL : 1 ≤ L) (f : ℕ → ℝ) :
    ∑ q ∈ (Finset.Icc 1 N).filter (L ∣ ·), f q = ∑ k ∈ Finset.Icc 1 (N / L), f (L * k) := by
  symm
  refine Finset.sum_bij (fun k _ ↦ L * k) ?_ (fun _ _ _ _ h ↦ Nat.mul_left_cancel hL h) ?_
    fun _ _ ↦ rfl
  · intro k hk; rcases Finset.mem_Icc.mp hk with ⟨hk1, hkN⟩
    have hmul : L * k ≤ N := by have := (Nat.le_div_iff_mul_le hL).mp hkN; rwa [mul_comm] at this
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hL hk1, hmul⟩, dvd_mul_right L k⟩
  · intro q hq; rcases Finset.mem_filter.mp hq with ⟨hqIcc, ⟨k, rfl⟩⟩
    rcases Finset.mem_Icc.mp hqIcc with ⟨h1, hN⟩
    refine ⟨k, Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at h1,
      (Nat.le_div_iff_mul_le hL).mpr (by rwa [mul_comm])⟩, rfl⟩

private lemma sum_Icc_dvd_inv_sq_le (N L : ℕ) (hL : 1 ≤ L) :
    ∑ q ∈ (Finset.Icc 1 N).filter (L ∣ ·), (1 : ℝ) / (q : ℝ) ^ 2 ≤ 2 / (L : ℝ) ^ 2 := by
  rw [sum_Icc_dvd_eq_sum_div N L hL, show ∑ k ∈ Finset.Icc 1 (N / L),
      (1 : ℝ) / ((L * k : ℕ) : ℝ) ^ 2 =
      (1 / (L : ℝ) ^ 2) * ∑ k ∈ Finset.Icc 1 (N / L), (1 : ℝ) / (k : ℝ) ^ 2 by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring]
  calc (1 / (L : ℝ) ^ 2) * ∑ k ∈ Finset.Icc 1 (N / L), (1 : ℝ) / (k : ℝ) ^ 2
      ≤ (1 / (L : ℝ) ^ 2) * 2 :=
        mul_le_mul_of_nonneg_left (sum_Icc_inv_sq_le_two (N / L)) (by positivity)
    _ = 2 / (L : ℝ) ^ 2 := by ring

private lemma sum_Icc_inv_le_one_add_log (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  have h := harmonic_le_one_add_log N
  rw [harmonic_eq_sum_Icc, Rat.cast_sum] at h
  simpa only [Rat.cast_inv, Rat.cast_natCast, one_div] using h

private lemma two_le_log_of_eight_le {Q : ℕ} (hQ : 8 ≤ Q) : 2 ≤ Real.log (Q : ℝ) := by
  have he2 : Real.exp 2 ≤ (8 : ℝ) := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) (he2.trans (by exact_mod_cast hQ))

/-- **Reciprocal totient-squared progression sum**: for all $Q \ge 8$ and $L \ge 1$,
$$\sum_{\substack{1 \le q \le Q \\ L \mid q}} \frac{1}{\varphi(q)^2}
  \le \frac{2 e^{22}\,(1 + \log\log Q)^2}{L^2}.$$ -/
theorem sum_Icc_dvd_inv_totient_sq_le {Q L : ℕ} (hQ : 8 ≤ Q) (hL : 1 ≤ L) :
    ∑ q ∈ (Finset.Icc 1 Q).filter (L ∣ ·), 1 / (q.totient : ℝ) ^ 2 ≤
      2 * Real.exp 22 * (1 + Real.log (Real.log (Q : ℝ))) ^ 2 / (L : ℝ) ^ 2 := by
  have hlogQ : 2 ≤ Real.log (Q : ℝ) := two_le_log_of_eight_le hQ
  have hllQ : 0 ≤ Real.log (Real.log (Q : ℝ)) := Real.log_nonneg (by linarith)
  have hpoint : ∀ q ∈ (Finset.Icc 1 Q).filter (L ∣ ·),
      1 / (q.totient : ℝ) ^ 2 ≤
        Real.exp 22 * (1 + Real.log (Real.log (Q : ℝ))) ^ 2 * (1 / (q : ℝ) ^ 2) := by
    intro q hq; rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1 with ⟨hq1, hqQ⟩
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
    have hphi_pos : (0 : ℝ) < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq1)
    have hratio : (q : ℝ) / (q.totient : ℝ) ≤
        Real.exp 11 * (1 + Real.log (Real.log (Q : ℝ))) := by
      by_cases hq8 : 8 ≤ q
      · have hlogq : 2 ≤ Real.log (q : ℝ) := two_le_log_of_eight_le hq8
        have hll_le : Real.log (Real.log (q : ℝ)) ≤ Real.log (Real.log (Q : ℝ)) :=
          Real.log_le_log (by linarith) (Real.log_le_log hq_pos (by exact_mod_cast hqQ))
        exact (Nat.div_totient_le_const_mul_log_log hq8).trans
          (mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos 11).le)
      · have hq7 : (q : ℝ) ≤ 7 := by exact_mod_cast (by omega : q ≤ 7)
        have hphi1 : (1 : ℝ) ≤ (q.totient : ℝ) := by exact_mod_cast (Nat.totient_pos.mpr hq1)
        exact ((_root_.div_le_self hq_pos.le hphi1).trans
          (hq7.trans (by linarith [Real.add_one_le_exp (11 : ℝ)]))).trans
          (le_mul_of_one_le_right (Real.exp_pos 11).le (by linarith))
    have hinv : 1 / (q.totient : ℝ) ≤
        Real.exp 11 * (1 + Real.log (Real.log (Q : ℝ))) / (q : ℝ) := by
      rw [div_le_div_iff₀ hphi_pos hq_pos, one_mul]; exact (div_le_iff₀ hphi_pos).mp hratio
    have hexp22 : (Real.exp 11) ^ 2 = Real.exp 22 := by rw [sq, ← Real.exp_add]; norm_num
    calc 1 / (q.totient : ℝ) ^ 2 = (1 / (q.totient : ℝ)) ^ 2 := by ring
      _ ≤ (Real.exp 11 * (1 + Real.log (Real.log (Q : ℝ))) / (q : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hinv 2
      _ = Real.exp 22 * (1 + Real.log (Real.log (Q : ℝ))) ^ 2 * (1 / (q : ℝ) ^ 2) := by
          rw [div_pow, mul_pow, hexp22]; ring
  calc ∑ q ∈ (Finset.Icc 1 Q).filter (L ∣ ·), 1 / (q.totient : ℝ) ^ 2
      ≤ ∑ q ∈ (Finset.Icc 1 Q).filter (L ∣ ·),
          Real.exp 22 * (1 + Real.log (Real.log (Q : ℝ))) ^ 2 * (1 / (q : ℝ) ^ 2) :=
        Finset.sum_le_sum hpoint
    _ = Real.exp 22 * (1 + Real.log (Real.log (Q : ℝ))) ^ 2 *
          ∑ q ∈ (Finset.Icc 1 Q).filter (L ∣ ·), 1 / (q : ℝ) ^ 2 := (Finset.mul_sum _ _ _).symm
    _ ≤ Real.exp 22 * (1 + Real.log (Real.log (Q : ℝ))) ^ 2 * (2 / (L : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (sum_Icc_dvd_inv_sq_le Q L hL) (by positivity)
    _ = 2 * Real.exp 22 * (1 + Real.log (Real.log (Q : ℝ))) ^ 2 / (L : ℝ) ^ 2 := by ring

/-! ### Part 4: Vaughan--Wooley quadruple LCM arithmetic sum bound -/

private lemma sum_Icc_inv_sqrt_le (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / Real.sqrt (k : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hs1 : 0 < Real.sqrt ((n + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hmul : 2 * Real.sqrt (n : ℝ) * Real.sqrt ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) + 1 := by
      nlinarith [sq_nonneg (Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ)),
        Real.sq_sqrt (Nat.cast_nonneg n), Real.sq_sqrt (Nat.cast_nonneg (n + 1)),
        show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
    have hstep : 1 / Real.sqrt ((n + 1 : ℕ) : ℝ) ≤
        2 * Real.sqrt ((n + 1 : ℕ) : ℝ) - 2 * Real.sqrt (n : ℝ) := by
      rw [div_le_iff₀ hs1]
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg (n + 1)),
        show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
    linarith

private lemma dvd_mul_iff_div_gcd_dvd {R g E : ℕ} (hR : 1 ≤ R) :
    R ∣ E * g ↔ R / R.gcd g ∣ E := by
  have hg_pos : 0 < R.gcd g := Nat.gcd_pos_of_pos_left g hR
  have hcop : (R / R.gcd g).Coprime (g / R.gcd g) := Nat.coprime_div_gcd_div_gcd hg_pos
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' : R.gcd g * (R / R.gcd g) ∣ R.gcd g * (E * (g / R.gcd g)) := by
      rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_left R g), ← mul_left_comm,
        Nat.mul_div_cancel' (Nat.gcd_dvd_right R g)]
    exact hcop.dvd_of_dvd_mul_right ((Nat.mul_dvd_mul_iff_left hg_pos).mp h')
  · have hmul := mul_dvd_mul h (Nat.gcd_dvd_right R g)
    rwa [Nat.div_mul_cancel (Nat.gcd_dvd_left R g)] at hmul

private lemma mul_sum_mul_sum {α β : Type*} (s : Finset α) (t : Finset β)
    (c : ℝ) (f : α → ℝ) (g : β → ℝ) :
    c * (∑ a ∈ s, f a) * (∑ b ∈ t, g b) = ∑ a ∈ s, ∑ b ∈ t, c * f a * g b := by
  rw [Finset.mul_sum (s := s), Finset.sum_mul (s := s)]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.mul_sum _ _ _

private lemma mul_sum_mul_sum_mul_sum {α β γ : Type*} (s : Finset α) (t : Finset β) (u : Finset γ)
    (c : ℝ) (f : α → ℝ) (g : β → ℝ) (h : γ → ℝ) :
    c * (∑ a ∈ s, f a) * (∑ b ∈ t, g b) * (∑ d ∈ u, h d) =
      ∑ a ∈ s, ∑ b ∈ t, ∑ d ∈ u, c * f a * g b * h d := by
  rw [mul_sum_mul_sum s t c f g, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun b _ ↦ Finset.mul_sum _ _ _

private lemma sum_Icc_inv_lcm_sq_le (B : ℕ) :
    ∑ t₁ ∈ Finset.Icc 1 B, ∑ t₂ ∈ Finset.Icc 1 B, (1 : ℝ) / (Nat.lcm t₁ t₂ : ℝ) ^ 2 ≤ 8 := by
  have hstep1 : ∑ t₁ ∈ Finset.Icc 1 B, ∑ t₂ ∈ Finset.Icc 1 B, (1 : ℝ) / (Nat.lcm t₁ t₂ : ℝ) ^ 2 ≤
      ∑ u ∈ Finset.Icc 1 B, ∑ x₁ ∈ Finset.Icc 1 B, ∑ x₂ ∈ Finset.Icc 1 B,
        (1 : ℝ) / ((u : ℝ) * (x₁ : ℝ) * (x₂ : ℝ)) ^ 2 := by
    rw [← Finset.sum_product']
    have hrhs : ∑ u ∈ Finset.Icc 1 B, ∑ x₁ ∈ Finset.Icc 1 B, ∑ x₂ ∈ Finset.Icc 1 B,
          (1 : ℝ) / ((u : ℝ) * (x₁ : ℝ) * (x₂ : ℝ)) ^ 2 =
        ∑ q ∈ (Finset.Icc 1 B) ×ˢ ((Finset.Icc 1 B) ×ˢ (Finset.Icc 1 B)),
          (1 : ℝ) / ((q.1 : ℝ) * (q.2.1 : ℝ) * (q.2.2 : ℝ)) ^ 2 := by
      symm; rw [Finset.sum_product]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_product _ _ _
    rw [hrhs]
    refine sum_le_sum_of_injOn
      (fun p ↦ (p.1.gcd p.2, (p.1 / p.1.gcd p.2, p.2 / p.1.gcd p.2))) ?_ ?_
      (fun _ _ ↦ by positivity) ?_
    · rintro ⟨t₁, t₂⟩ hp; rcases Finset.mem_product.mp hp with ⟨ht₁, ht₂⟩
      rcases Finset.mem_Icc.mp ht₁ with ⟨ht₁1, ht₁B⟩
      rcases Finset.mem_Icc.mp ht₂ with ⟨ht₂1, ht₂B⟩
      have hu_pos : 0 < t₁.gcd t₂ := Nat.gcd_pos_of_pos_left t₂ ht₁1
      exact Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨hu_pos, (Nat.gcd_le_left t₂ ht₁1).trans ht₁B⟩,
          Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr
              ⟨Nat.div_pos (Nat.gcd_le_left t₂ ht₁1) hu_pos, (Nat.div_le_self _ _).trans ht₁B⟩,
            Finset.mem_Icc.mpr
              ⟨Nat.div_pos (Nat.gcd_le_right t₁ ht₂1) hu_pos, (Nat.div_le_self _ _).trans ht₂B⟩⟩⟩
    · rintro ⟨t₁, t₂⟩ _ ⟨s₁, s₂⟩ _ h
      exact Prod.ext
        (eq_of_div_eq (Nat.gcd_dvd_left t₁ t₂) (Nat.gcd_dvd_left s₁ s₂)
          (congrArg Prod.fst h) (congrArg (fun z ↦ z.2.1) h))
        (eq_of_div_eq (Nat.gcd_dvd_right t₁ t₂) (Nat.gcd_dvd_right s₁ s₂)
          (congrArg Prod.fst h) (congrArg (fun z ↦ z.2.2) h))
    · rintro ⟨t₁, t₂⟩ hp
      have hu_pos : 0 < t₁.gcd t₂ :=
        Nat.gcd_pos_of_pos_left t₂ (Finset.mem_Icc.mp (Finset.mem_product.mp hp).1).1
      have hlcm : Nat.lcm t₁ t₂ = t₁.gcd t₂ * (t₁ / t₁.gcd t₂) * (t₂ / t₁.gcd t₂) :=
        Nat.mul_left_cancel hu_pos <| by
          calc t₁.gcd t₂ * Nat.lcm t₁ t₂ = t₁ * t₂ := Nat.gcd_mul_lcm t₁ t₂
            _ = (t₁.gcd t₂ * (t₁ / t₁.gcd t₂)) * (t₁.gcd t₂ * (t₂ / t₁.gcd t₂)) := by
              rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left t₁ t₂),
                Nat.mul_div_cancel' (Nat.gcd_dvd_right t₁ t₂)]
            _ = t₁.gcd t₂ * (t₁.gcd t₂ * (t₁ / t₁.gcd t₂) * (t₂ / t₁.gcd t₂)) := by ring
      rw [hlcm]; push_cast; exact le_rfl
  have hfac : ∑ u ∈ Finset.Icc 1 B, ∑ x₁ ∈ Finset.Icc 1 B, ∑ x₂ ∈ Finset.Icc 1 B,
        (1 : ℝ) / ((u : ℝ) * (x₁ : ℝ) * (x₂ : ℝ)) ^ 2 =
      (∑ k ∈ Finset.Icc 1 B, (1 : ℝ) / (k : ℝ) ^ 2) ^ 3 := by
    have h := mul_sum_mul_sum_mul_sum (Finset.Icc 1 B) (Finset.Icc 1 B) (Finset.Icc 1 B) 1
      (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ 2) (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ 2)
      (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ 2)
    calc _ = ∑ u ∈ Finset.Icc 1 B, ∑ x₁ ∈ Finset.Icc 1 B, ∑ x₂ ∈ Finset.Icc 1 B,
              1 * ((1 : ℝ) / (u : ℝ) ^ 2) * ((1 : ℝ) / (x₁ : ℝ) ^ 2) * ((1 : ℝ) / (x₂ : ℝ) ^ 2) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
              Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = _ := by rw [← h]; ring
  calc _ ≤ (∑ k ∈ Finset.Icc 1 B, (1 : ℝ) / (k : ℝ) ^ 2) ^ 3 := hstep1.trans_eq hfac
    _ ≤ 2 ^ 3 := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity)
        (sum_Icc_inv_sq_le_two B) 3
    _ = 8 := by norm_num

private lemma sum_Icc_gcd_sq_div_le (B g₁ g₂ : ℕ)
    (hg₁ : g₁ ∈ Finset.Icc 1 B) (hg₂ : g₂ ∈ Finset.Icc 1 B) :
    ∑ E₁ ∈ Finset.Icc 1 B, ∑ E₂ ∈ Finset.Icc 1 B,
        ((Nat.gcd (E₁ * g₁) (E₂ * g₂) : ℝ) ^ 2) / ((E₁ : ℝ) ^ 2 * (E₂ : ℝ) ^ 2) ≤
      4 * ∑ R ∈ Finset.Icc 1 (B ^ 2),
        ((Nat.gcd R g₁ : ℝ) ^ 2 * (Nat.gcd R g₂ : ℝ) ^ 2) / (R : ℝ) ^ 2 := by
  have hg₁1 : 1 ≤ g₁ := (Finset.mem_Icc.mp hg₁).1
  have hg₁B : g₁ ≤ B := (Finset.mem_Icc.mp hg₁).2
  have hg₂1 : 1 ≤ g₂ := (Finset.mem_Icc.mp hg₂).1
  have h1 : ∀ E₁ ∈ Finset.Icc 1 B, ∀ E₂ ∈ Finset.Icc 1 B,
      ((Nat.gcd (E₁ * g₁) (E₂ * g₂) : ℝ) ^ 2) / ((E₁ : ℝ) ^ 2 * (E₂ : ℝ) ^ 2) ≤
        ∑ R ∈ Finset.Icc 1 (B ^ 2),
          (if R ∣ E₁ * g₁ ∧ R ∣ E₂ * g₂ then (R : ℝ) ^ 2 else 0) /
            ((E₁ : ℝ) ^ 2 * (E₂ : ℝ) ^ 2) := by
    intro E₁ hE₁ E₂ _
    rw [← Finset.sum_div]; refine div_le_div_of_nonneg_right ?_ (by positivity)
    set r := Nat.gcd (E₁ * g₁) (E₂ * g₂)
    have hr_mem : r ∈ Finset.Icc 1 (B ^ 2) := Finset.mem_Icc.mpr
      ⟨Nat.gcd_pos_of_pos_left _ (Nat.mul_pos (Finset.mem_Icc.mp hE₁).1 hg₁1),
       (Nat.gcd_le_left _ (Nat.mul_pos (Finset.mem_Icc.mp hE₁).1 hg₁1)).trans
         ((Nat.mul_le_mul (Finset.mem_Icc.mp hE₁).2 hg₁B).trans_eq (sq B).symm)⟩
    have hle := Finset.single_le_sum (f := fun R : ℕ ↦
        if R ∣ E₁ * g₁ ∧ R ∣ E₂ * g₂ then (R : ℝ) ^ 2 else 0)
      (fun _ _ ↦ by split_ifs <;> positivity) hr_mem
    have hr_dvd : r ∣ E₁ * g₁ ∧ r ∣ E₂ * g₂ := ⟨Nat.gcd_dvd_left _ _, Nat.gcd_dvd_right _ _⟩
    simpa [hr_dvd] using hle
  have hswap : ∑ E₁ ∈ Finset.Icc 1 B, ∑ E₂ ∈ Finset.Icc 1 B, ∑ R ∈ Finset.Icc 1 (B ^ 2),
        (if R ∣ E₁ * g₁ ∧ R ∣ E₂ * g₂ then (R : ℝ) ^ 2 else 0) /
          ((E₁ : ℝ) ^ 2 * (E₂ : ℝ) ^ 2) =
      ∑ R ∈ Finset.Icc 1 (B ^ 2), (R : ℝ) ^ 2 *
        (∑ E₁ ∈ (Finset.Icc 1 B).filter (fun E ↦ R ∣ E * g₁), (1 : ℝ) / (E₁ : ℝ) ^ 2) *
        (∑ E₂ ∈ (Finset.Icc 1 B).filter (fun E ↦ R ∣ E * g₂), (1 : ℝ) / (E₂ : ℝ) ^ 2) := by
    calc _ = ∑ E₁ ∈ Finset.Icc 1 B, ∑ R ∈ Finset.Icc 1 (B ^ 2), ∑ E₂ ∈ Finset.Icc 1 B,
              (if R ∣ E₁ * g₁ ∧ R ∣ E₂ * g₂ then (R : ℝ) ^ 2 else 0) /
                ((E₁ : ℝ) ^ 2 * (E₂ : ℝ) ^ 2) := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ R ∈ Finset.Icc 1 (B ^ 2), ∑ E₁ ∈ Finset.Icc 1 B, ∑ E₂ ∈ Finset.Icc 1 B,
            (if R ∣ E₁ * g₁ ∧ R ∣ E₂ * g₂ then (R : ℝ) ^ 2 else 0) /
              ((E₁ : ℝ) ^ 2 * (E₂ : ℝ) ^ 2) := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun R _ ↦ ?_
          rw [Finset.sum_filter, Finset.sum_filter, mul_sum_mul_sum]
          refine Finset.sum_congr rfl fun E₁ _ ↦ Finset.sum_congr rfl fun E₂ _ ↦ ?_
          by_cases h1 : R ∣ E₁ * g₁
          · by_cases h2 : R ∣ E₂ * g₂ <;> simp [h1, h2]; ring
          · simp [h1]
  have hinner : ∀ R ∈ Finset.Icc 1 (B ^ 2), ∀ g : ℕ, 1 ≤ g →
      ∑ E ∈ (Finset.Icc 1 B).filter (fun E ↦ R ∣ E * g), (1 : ℝ) / (E : ℝ) ^ 2 ≤
        2 * (Nat.gcd R g : ℝ) ^ 2 / (R : ℝ) ^ 2 := by
    intro R hR g _
    have hR1 : 1 ≤ R := (Finset.mem_Icc.mp hR).1
    have hL1 : 1 ≤ R / R.gcd g :=
      Nat.div_pos (Nat.gcd_le_left g hR1) (Nat.gcd_pos_of_pos_left g hR1)
    have hfilt : (Finset.Icc 1 B).filter (fun E ↦ R ∣ E * g) =
        (Finset.Icc 1 B).filter (fun E ↦ R / R.gcd g ∣ E) := by
      ext E; simp only [Finset.mem_filter, dvd_mul_iff_div_gcd_dvd hR1]
    rw [hfilt]
    have hle := sum_Icc_dvd_inv_sq_le B (R / R.gcd g) hL1
    have hdiv_cast : ((R / R.gcd g : ℕ) : ℝ) = (R : ℝ) / (Nat.gcd R g : ℝ) :=
      Nat.cast_div (Nat.gcd_dvd_left R g) (Nat.cast_ne_zero.mpr (Nat.gcd_pos_of_pos_left g hR1).ne')
    rw [hdiv_cast] at hle; refine hle.trans_eq ?_
    have hR_ne : (R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hg_ne : (Nat.gcd R g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.gcd_pos_of_pos_left g hR1).ne'
    field_simp [hR_ne, hg_ne]
  calc _ ≤ _ := Finset.sum_le_sum fun E₁ hE₁ ↦ Finset.sum_le_sum fun E₂ hE₂ ↦ h1 E₁ hE₁ E₂ hE₂
    _ = _ := hswap
    _ ≤ ∑ R ∈ Finset.Icc 1 (B ^ 2),
          4 * (((Nat.gcd R g₁ : ℝ) ^ 2 * (Nat.gcd R g₂ : ℝ) ^ 2) / (R : ℝ) ^ 2) := by
        refine Finset.sum_le_sum fun R hR ↦ ?_
        have hR1 : 1 ≤ R := (Finset.mem_Icc.mp hR).1
        have hR_ne : (R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        calc (R : ℝ) ^ 2 *
              (∑ E₁ ∈ (Finset.Icc 1 B).filter (fun E ↦ R ∣ E * g₁), (1 : ℝ) / (E₁ : ℝ) ^ 2) *
              (∑ E₂ ∈ (Finset.Icc 1 B).filter (fun E ↦ R ∣ E * g₂), (1 : ℝ) / (E₂ : ℝ) ^ 2)
            ≤ (R : ℝ) ^ 2 * (2 * (Nat.gcd R g₁ : ℝ) ^ 2 / (R : ℝ) ^ 2) *
                (2 * (Nat.gcd R g₂ : ℝ) ^ 2 / (R : ℝ) ^ 2) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hinner R hR g₁ hg₁1) (sq_nonneg _))
                (hinner R hR g₂ hg₂1) (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
          _ = 4 * (((Nat.gcd R g₁ : ℝ) ^ 2 * (Nat.gcd R g₂ : ℝ) ^ 2) / (R : ℝ) ^ 2) := by
              field_simp [hR_ne]; ring
    _ = _ := (Finset.mul_sum _ _ _).symm

private lemma sum_Icc_g_R_gcd_le (B : ℕ) :
    ∑ g₁ ∈ Finset.Icc 1 B, ∑ g₂ ∈ Finset.Icc 1 B,
      (1 / ((g₁ : ℝ) ^ 2 * (g₂ : ℝ) ^ 2)) *
        ∑ R ∈ Finset.Icc 1 (B ^ 2),
          ((Nat.gcd R g₁ : ℝ) ^ 2 * (Nat.gcd R g₂ : ℝ) ^ 2) / (R : ℝ) ^ 2 ≤ 64 := by
  have hgcd_le : ∀ R : ℕ, ∀ g ∈ Finset.Icc 1 B,
      (Nat.gcd R g : ℝ) ^ 2 ≤
        ∑ t ∈ Finset.Icc 1 B, if t ∣ R ∧ t ∣ g then (t : ℝ) ^ 2 else 0 := by
    intro R g hg; have hg1 : 1 ≤ g := (Finset.mem_Icc.mp hg).1
    have hmem : Nat.gcd R g ∈ Finset.Icc 1 B := Finset.mem_Icc.mpr
      ⟨Nat.gcd_pos_of_pos_right R hg1, (Nat.gcd_le_right R hg1).trans (Finset.mem_Icc.mp hg).2⟩
    have hle := Finset.single_le_sum (f := fun t : ℕ ↦ if t ∣ R ∧ t ∣ g then (t : ℝ) ^ 2 else 0)
      (fun _ _ ↦ by split_ifs <;> positivity) hmem
    have hdvd : Nat.gcd R g ∣ R ∧ Nat.gcd R g ∣ g := ⟨Nat.gcd_dvd_left _ _, Nat.gcd_dvd_right _ _⟩
    simpa [hdvd] using hle
  let G := ((Finset.Icc 1 B) ×ˢ (Finset.Icc 1 B)) ×ˢ (Finset.Icc 1 (B ^ 2))
  let T := (Finset.Icc 1 B) ×ˢ (Finset.Icc 1 B)
  let K : ((ℕ × ℕ) × ℕ) → (ℕ × ℕ) → ℝ := fun x y ↦
    (if y.1 ∣ x.2 ∧ y.1 ∣ x.1.1 then (y.1 : ℝ) ^ 2 else 0) *
    (if y.2 ∣ x.2 ∧ y.2 ∣ x.1.2 then (y.2 : ℝ) ^ 2 else 0) /
    ((x.1.1 : ℝ) ^ 2 * (x.1.2 : ℝ) ^ 2 * (x.2 : ℝ) ^ 2)
  have hstep1 : ∑ g₁ ∈ Finset.Icc 1 B, ∑ g₂ ∈ Finset.Icc 1 B,
        (1 / ((g₁ : ℝ) ^ 2 * (g₂ : ℝ) ^ 2)) *
          ∑ R ∈ Finset.Icc 1 (B ^ 2),
            ((Nat.gcd R g₁ : ℝ) ^ 2 * (Nat.gcd R g₂ : ℝ) ^ 2) / (R : ℝ) ^ 2 ≤
      ∑ x ∈ G, ∑ y ∈ T, K x y := by
    have hrhs : ∑ x ∈ G, ∑ y ∈ T, K x y =
        ∑ g₁ ∈ Finset.Icc 1 B, ∑ g₂ ∈ Finset.Icc 1 B, ∑ R ∈ Finset.Icc 1 (B ^ 2),
          ∑ t₁ ∈ Finset.Icc 1 B, ∑ t₂ ∈ Finset.Icc 1 B, K ((g₁, g₂), R) (t₁, t₂) := by
      simp only [G, T, Finset.sum_product]
    rw [hrhs]
    refine Finset.sum_le_sum fun g₁ hg₁ ↦ Finset.sum_le_sum fun g₂ hg₂ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun R _ ↦ ?_
    have hmul := mul_le_mul (hgcd_le R g₁ hg₁) (hgcd_le R g₂ hg₂)
      (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)
    calc (1 / ((g₁ : ℝ) ^ 2 * (g₂ : ℝ) ^ 2)) *
            (((Nat.gcd R g₁ : ℝ) ^ 2 * (Nat.gcd R g₂ : ℝ) ^ 2) / (R : ℝ) ^ 2)
        = (Nat.gcd R g₁ : ℝ) ^ 2 * (Nat.gcd R g₂ : ℝ) ^ 2 /
            ((g₁ : ℝ) ^ 2 * (g₂ : ℝ) ^ 2 * (R : ℝ) ^ 2) := by ring
      _ ≤ (∑ t₁ ∈ Finset.Icc 1 B, if t₁ ∣ R ∧ t₁ ∣ g₁ then (t₁ : ℝ) ^ 2 else 0) *
            (∑ t₂ ∈ Finset.Icc 1 B, if t₂ ∣ R ∧ t₂ ∣ g₂ then (t₂ : ℝ) ^ 2 else 0) /
            ((g₁ : ℝ) ^ 2 * (g₂ : ℝ) ^ 2 * (R : ℝ) ^ 2) :=
          div_le_div_of_nonneg_right hmul (by positivity)
      _ = _ := by simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_div]; rfl
  have hswap : ∑ x ∈ G, ∑ y ∈ T, K x y =
      ∑ t₁ ∈ Finset.Icc 1 B, ∑ t₂ ∈ Finset.Icc 1 B,
        ((t₁ : ℝ) ^ 2 * (t₂ : ℝ) ^ 2) *
          (∑ g₁ ∈ (Finset.Icc 1 B).filter (t₁ ∣ ·), (1 : ℝ) / (g₁ : ℝ) ^ 2) *
          (∑ g₂ ∈ (Finset.Icc 1 B).filter (t₂ ∣ ·), (1 : ℝ) / (g₂ : ℝ) ^ 2) *
          (∑ R ∈ (Finset.Icc 1 (B ^ 2)).filter (Nat.lcm t₁ t₂ ∣ ·), (1 : ℝ) / (R : ℝ) ^ 2) := by
    rw [Finset.sum_comm]; simp only [G, T, Finset.sum_product]
    refine Finset.sum_congr rfl fun t₁ _ ↦ Finset.sum_congr rfl fun t₂ _ ↦ ?_
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, mul_sum_mul_sum_mul_sum]
    refine Finset.sum_congr rfl fun g₁ _ ↦ Finset.sum_congr rfl fun g₂ _ ↦
      Finset.sum_congr rfl fun R _ ↦ ?_
    dsimp only [K]
    have hlcm_iff : Nat.lcm t₁ t₂ ∣ R ↔ t₁ ∣ R ∧ t₂ ∣ R := Nat.lcm_dvd_iff
    by_cases hR : t₁ ∣ R ∧ t₂ ∣ R
    · rcases hR with ⟨hR1, hR2⟩
      have hlcm : Nat.lcm t₁ t₂ ∣ R := hlcm_iff.mpr ⟨hR1, hR2⟩
      by_cases hg1 : t₁ ∣ g₁
      · by_cases hg2 : t₂ ∣ g₂ <;> simp [hlcm, hR1, hR2, hg1, hg2]; ring
      · simp [hlcm, hR1, hR2, hg1]
    · have hnlcm : ¬ Nat.lcm t₁ t₂ ∣ R := mt hlcm_iff.mp hR
      by_cases hR1 : t₁ ∣ R
      · have hR2 : ¬ t₂ ∣ R := fun h2 ↦ hR ⟨hR1, h2⟩
        simp [hnlcm, hR1, hR2]
      · simp [hnlcm, hR1]
  have hstep2 : ∑ t₁ ∈ Finset.Icc 1 B, ∑ t₂ ∈ Finset.Icc 1 B,
        ((t₁ : ℝ) ^ 2 * (t₂ : ℝ) ^ 2) *
          (∑ g₁ ∈ (Finset.Icc 1 B).filter (t₁ ∣ ·), (1 : ℝ) / (g₁ : ℝ) ^ 2) *
          (∑ g₂ ∈ (Finset.Icc 1 B).filter (t₂ ∣ ·), (1 : ℝ) / (g₂ : ℝ) ^ 2) *
          (∑ R ∈ (Finset.Icc 1 (B ^ 2)).filter (Nat.lcm t₁ t₂ ∣ ·), (1 : ℝ) / (R : ℝ) ^ 2) ≤
      8 * ∑ t₁ ∈ Finset.Icc 1 B, ∑ t₂ ∈ Finset.Icc 1 B, (1 : ℝ) / (Nat.lcm t₁ t₂ : ℝ) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun t₁ ht₁ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun t₂ ht₂ ↦ ?_
    have ht₁1 : 1 ≤ t₁ := (Finset.mem_Icc.mp ht₁).1
    have ht₂1 : 1 ≤ t₂ := (Finset.mem_Icc.mp ht₂).1
    have hlcm1 : 1 ≤ Nat.lcm t₁ t₂ := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
    have ht₁_ne : (t₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have ht₂_ne : (t₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hg1 := sum_Icc_dvd_inv_sq_le B t₁ ht₁1
    have hg2 := sum_Icc_dvd_inv_sq_le B t₂ ht₂1
    have hR := sum_Icc_dvd_inv_sq_le (B ^ 2) (Nat.lcm t₁ t₂) hlcm1
    have hnn1 : 0 ≤ ∑ g₁ ∈ (Finset.Icc 1 B).filter (t₁ ∣ ·), (1 : ℝ) / (g₁ : ℝ) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    have hnn2 : 0 ≤ ∑ g₂ ∈ (Finset.Icc 1 B).filter (t₂ ∣ ·), (1 : ℝ) / (g₂ : ℝ) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    have hnnR :
        0 ≤ ∑ R ∈ (Finset.Icc 1 (B ^ 2)).filter (Nat.lcm t₁ t₂ ∣ ·), (1 : ℝ) / (R : ℝ) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    calc _ ≤ ((t₁ : ℝ) ^ 2 * (t₂ : ℝ) ^ 2) * (2 / (t₁ : ℝ) ^ 2) * (2 / (t₂ : ℝ) ^ 2) *
            (2 / (Nat.lcm t₁ t₂ : ℝ) ^ 2) := by gcongr
      _ = 8 * ((1 : ℝ) / (Nat.lcm t₁ t₂ : ℝ) ^ 2) := by field_simp [ht₁_ne, ht₂_ne]; ring
  calc _ ≤ _ := hstep1.trans_eq hswap
    _ ≤ 8 * ∑ t₁ ∈ Finset.Icc 1 B, ∑ t₂ ∈ Finset.Icc 1 B, (1 : ℝ) / (Nat.lcm t₁ t₂ : ℝ) ^ 2 :=
        hstep2
    _ ≤ 8 * 8 := mul_le_mul_of_nonneg_left (sum_Icc_inv_lcm_sq_le B) (by norm_num)
    _ = 64 := by norm_num

private lemma sum_Icc_D_gcd_le (B g₁ g₂ : ℕ) :
    ∑ D₁ ∈ Finset.Icc 1 B, ∑ D₂ ∈ Finset.Icc 1 B,
        ((Nat.gcd D₁ D₂ : ℝ) * (Nat.gcd (D₁ * g₁) (D₂ * g₂) : ℝ) ^ 2) /
          ((D₁ : ℝ) ^ 2 * (D₂ : ℝ) ^ 2) ≤
      (∑ h ∈ Finset.Icc 1 B, (1 : ℝ) / (h : ℝ)) *
        ∑ E₁ ∈ Finset.Icc 1 B, ∑ E₂ ∈ Finset.Icc 1 B,
          ((Nat.gcd (E₁ * g₁) (E₂ * g₂) : ℝ) ^ 2) / ((E₁ : ℝ) ^ 2 * (E₂ : ℝ) ^ 2) := by
  have hprod_rhs : (∑ h ∈ Finset.Icc 1 B, (1 : ℝ) / (h : ℝ)) *
        ∑ E₁ ∈ Finset.Icc 1 B, ∑ E₂ ∈ Finset.Icc 1 B,
          ((Nat.gcd (E₁ * g₁) (E₂ * g₂) : ℝ) ^ 2) / ((E₁ : ℝ) ^ 2 * (E₂ : ℝ) ^ 2) =
      ∑ p ∈ (Finset.Icc 1 B) ×ˢ ((Finset.Icc 1 B) ×ˢ (Finset.Icc 1 B)),
        (1 / (p.1 : ℝ)) * (((Nat.gcd (p.2.1 * g₁) (p.2.2 * g₂) : ℝ) ^ 2) /
          ((p.2.1 : ℝ) ^ 2 * (p.2.2 : ℝ) ^ 2)) := by
    rw [Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [Finset.sum_product, Finset.mul_sum]
    exact Finset.sum_congr rfl fun E₁ _ ↦ Finset.mul_sum _ _ _
  rw [hprod_rhs, ← Finset.sum_product']
  refine sum_le_sum_of_injOn
    (fun p ↦ (p.1.gcd p.2, (p.1 / p.1.gcd p.2, p.2 / p.1.gcd p.2))) ?_ ?_
    (fun _ _ ↦ by positivity) ?_
  · rintro ⟨D₁, D₂⟩ hp; rcases Finset.mem_product.mp hp with ⟨hD₁, hD₂⟩
    rcases Finset.mem_Icc.mp hD₁ with ⟨hD₁1, hD₁B⟩
    rcases Finset.mem_Icc.mp hD₂ with ⟨hD₂1, hD₂B⟩
    have hh_pos : 0 < D₁.gcd D₂ := Nat.gcd_pos_of_pos_left D₂ hD₁1
    exact Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨hh_pos, (Nat.gcd_le_left D₂ hD₁1).trans hD₁B⟩,
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr
            ⟨Nat.div_pos (Nat.gcd_le_left D₂ hD₁1) hh_pos, (Nat.div_le_self _ _).trans hD₁B⟩,
          Finset.mem_Icc.mpr
            ⟨Nat.div_pos (Nat.gcd_le_right D₁ hD₂1) hh_pos, (Nat.div_le_self _ _).trans hD₂B⟩⟩⟩
  · rintro ⟨D₁, D₂⟩ _ ⟨D₁', D₂'⟩ _ h
    exact Prod.ext
      (eq_of_div_eq (Nat.gcd_dvd_left D₁ D₂) (Nat.gcd_dvd_left D₁' D₂')
        (congrArg Prod.fst h) (congrArg (fun z ↦ z.2.1) h))
      (eq_of_div_eq (Nat.gcd_dvd_right D₁ D₂) (Nat.gcd_dvd_right D₁' D₂')
        (congrArg Prod.fst h) (congrArg (fun z ↦ z.2.2) h))
  · rintro ⟨D₁, D₂⟩ hp
    set h := D₁.gcd D₂; set E₁ := D₁ / h; set E₂ := D₂ / h
    have hh_pos : 0 < h :=
      Nat.gcd_pos_of_pos_left D₂ (Finset.mem_Icc.mp (Finset.mem_product.mp hp).1).1
    have hD₁_eq : D₁ = h * E₁ := (Nat.mul_div_cancel' (Nat.gcd_dvd_left D₁ D₂)).symm
    have hD₂_eq : D₂ = h * E₂ := (Nat.mul_div_cancel' (Nat.gcd_dvd_right D₁ D₂)).symm
    have hgcd_eq : Nat.gcd (D₁ * g₁) (D₂ * g₂) = h * Nat.gcd (E₁ * g₁) (E₂ * g₂) := by
      rw [hD₁_eq, hD₂_eq, mul_assoc, mul_assoc, Nat.gcd_mul_left]
    have hh_ne : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hh_pos.ne'
    apply le_of_eq; dsimp only; rw [hgcd_eq, hD₁_eq, hD₂_eq]; push_cast; field_simp [hh_ne]

private lemma rpow_three_halves_eq_mul_sqrt {x : ℝ} (hx : 0 ≤ x) :
    x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp [Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
  · rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hx_pos, Real.rpow_one,
      Real.sqrt_eq_rpow]

private lemma vaughanWooley_term_eq {d₁ d₂ a₁ a₂ : ℕ}
    (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) (ha₁ : 1 ≤ a₁) (ha₂ : 1 ≤ a₂) :
    ((d₁ : ℝ) * d₂ / (Nat.lcm d₁ d₂ : ℝ) ^ 2) *
      (1 / ((a₁ : ℝ) ^ (3 / 2 : ℝ) * (a₂ : ℝ) ^ (1 / 2 : ℝ) *
        (Nat.lcm (d₁ / a₁.gcd d₁) (d₂ / a₂.gcd d₂) : ℝ))) =
    let g₁ := a₁.gcd d₁; let g₂ := a₂.gcd d₂
    let D₁ := d₁ / g₁; let D₂ := d₂ / g₂; let A₁ := a₁ / g₁; let A₂ := a₂ / g₂
    (((Nat.gcd D₁ D₂ : ℝ) * (Nat.gcd (D₁ * g₁) (D₂ * g₂) : ℝ) ^ 2) /
      ((D₁ : ℝ) ^ 2 * (D₂ : ℝ) ^ 2)) /
      (((g₁ : ℝ) ^ 2 * Real.sqrt (g₁ : ℝ)) * ((A₁ : ℝ) * Real.sqrt (A₁ : ℝ)) *
        ((g₂ : ℝ) * Real.sqrt (g₂ : ℝ)) * Real.sqrt (A₂ : ℝ)) := by
  set g₁ := a₁.gcd d₁; set g₂ := a₂.gcd d₂
  set D₁ := d₁ / g₁; set D₂ := d₂ / g₂; set A₁ := a₁ / g₁; set A₂ := a₂ / g₂
  have hg₁_pos : 0 < g₁ := Nat.gcd_pos_of_pos_left d₁ ha₁
  have hg₂_pos : 0 < g₂ := Nat.gcd_pos_of_pos_left d₂ ha₂
  have hD₁_pos : 0 < D₁ := Nat.div_pos (Nat.gcd_le_right a₁ hd₁) hg₁_pos
  have hD₂_pos : 0 < D₂ := Nat.div_pos (Nat.gcd_le_right a₂ hd₂) hg₂_pos
  have hd₁_eq : d₁ = D₁ * g₁ := (Nat.div_mul_cancel (Nat.gcd_dvd_right a₁ d₁)).symm
  have hd₂_eq : d₂ = D₂ * g₂ := (Nat.div_mul_cancel (Nat.gcd_dvd_right a₂ d₂)).symm
  have ha₁_eq : a₁ = A₁ * g₁ := (Nat.div_mul_cancel (Nat.gcd_dvd_left a₁ d₁)).symm
  have ha₂_eq : a₂ = A₂ * g₂ := (Nat.div_mul_cancel (Nat.gcd_dvd_left a₂ d₂)).symm
  have hlcm_d : (Nat.gcd d₁ d₂ : ℝ) * (Nat.lcm d₁ d₂ : ℝ) = (d₁ : ℝ) * (d₂ : ℝ) := by
    exact_mod_cast Nat.gcd_mul_lcm d₁ d₂
  have hlcm_D : (Nat.gcd D₁ D₂ : ℝ) * (Nat.lcm D₁ D₂ : ℝ) = (D₁ : ℝ) * (D₂ : ℝ) := by
    exact_mod_cast Nat.gcd_mul_lcm D₁ D₂
  have hd_ratio : (d₁ : ℝ) * (d₂ : ℝ) / (Nat.lcm d₁ d₂ : ℝ) ^ 2 =
      (Nat.gcd (D₁ * g₁) (D₂ * g₂) : ℝ) ^ 2 /
        ((D₁ : ℝ) * (g₁ : ℝ) * ((D₂ : ℝ) * (g₂ : ℝ))) := by
    have hd₁_ne : (d₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hd₂_ne : (d₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hlcm_ne : (Nat.lcm d₁ d₂ : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.lcm_ne_zero (by omega) (by omega))
    have hsq : ((d₁ : ℝ) * (d₂ : ℝ)) ^ 2 = (Nat.gcd d₁ d₂ : ℝ) ^ 2 * (Nat.lcm d₁ d₂ : ℝ) ^ 2 := by
      rw [← mul_pow, hlcm_d]
    have hstep : (d₁ : ℝ) * (d₂ : ℝ) / (Nat.lcm d₁ d₂ : ℝ) ^ 2 =
        (Nat.gcd d₁ d₂ : ℝ) ^ 2 / ((d₁ : ℝ) * (d₂ : ℝ)) := by
      rw [div_eq_div_iff (pow_ne_zero 2 hlcm_ne) (mul_ne_zero hd₁_ne hd₂_ne)]
      linarith [hsq]
    rw [hstep, hd₁_eq, hd₂_eq]; push_cast; rfl
  have hD_inv : (1 : ℝ) / (Nat.lcm D₁ D₂ : ℝ) = (Nat.gcd D₁ D₂ : ℝ) / ((D₁ : ℝ) * (D₂ : ℝ)) := by
    have hD₁_ne : (D₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD₁_pos.ne'
    have hD₂_ne : (D₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD₂_pos.ne'
    have hlcm_ne : (Nat.lcm D₁ D₂ : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.lcm_ne_zero hD₁_pos.ne' hD₂_pos.ne')
    rw [div_eq_div_iff hlcm_ne (mul_ne_zero hD₁_ne hD₂_ne), one_mul]
    linarith [hlcm_D]
  have ha₁_pow : (a₁ : ℝ) ^ (3 / 2 : ℝ) =
      (A₁ : ℝ) * (g₁ : ℝ) * Real.sqrt (A₁ : ℝ) * Real.sqrt (g₁ : ℝ) := by
    rw [rpow_three_halves_eq_mul_sqrt (Nat.cast_nonneg a₁), ha₁_eq, Nat.cast_mul,
      Real.sqrt_mul (Nat.cast_nonneg A₁)]; ring
  have ha₂_pow : (a₂ : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt (A₂ : ℝ) * Real.sqrt (g₂ : ℝ) := by
    rw [← Real.sqrt_eq_rpow, ha₂_eq, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg A₂)]
  rw [hd_ratio, ha₁_pow, ha₂_pow,
    show 1 / (((A₁ : ℝ) * (g₁ : ℝ) * Real.sqrt (A₁ : ℝ) * Real.sqrt (g₁ : ℝ)) *
      (Real.sqrt (A₂ : ℝ) * Real.sqrt (g₂ : ℝ)) * (Nat.lcm D₁ D₂ : ℝ)) =
      (1 / (Nat.lcm D₁ D₂ : ℝ)) /
        (((A₁ : ℝ) * (g₁ : ℝ) * Real.sqrt (A₁ : ℝ) * Real.sqrt (g₁ : ℝ)) *
          (Real.sqrt (A₂ : ℝ) * Real.sqrt (g₂ : ℝ))) by ring, hD_inv]
  ring

private lemma sum_A1_A2_le (B g₁ g₂ : ℕ) (hg₁ : 1 ≤ g₁) (hg₂ : 1 ≤ g₂) :
    ∑ A₁ ∈ Finset.Icc 1 B,
      (1 / (((g₁ : ℝ) ^ 2 * Real.sqrt (g₁ : ℝ)) * ((A₁ : ℝ) * Real.sqrt (A₁ : ℝ)) *
        ((g₂ : ℝ) * Real.sqrt (g₂ : ℝ)))) *
      ∑ A₂ ∈ Finset.Icc 1 ((A₁ * g₁) / g₂), (1 : ℝ) / Real.sqrt (A₂ : ℝ) ≤
    2 * (∑ A₁ ∈ Finset.Icc 1 B, (1 : ℝ) / (A₁ : ℝ)) * (1 / ((g₁ : ℝ) ^ 2 * (g₂ : ℝ) ^ 2)) := by
  have hg₁_pos : (0 : ℝ) < (g₁ : ℝ) := Nat.cast_pos.mpr hg₁
  have hg₂_pos : (0 : ℝ) < (g₂ : ℝ) := Nat.cast_pos.mpr hg₂
  have hsq_g₁ : Real.sqrt (g₁ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hg₁_pos).ne'
  have hsq_g₂ : Real.sqrt (g₂ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hg₂_pos).ne'
  calc _ ≤ ∑ A₁ ∈ Finset.Icc 1 B,
          2 * ((1 : ℝ) / (A₁ : ℝ)) * (1 / ((g₁ : ℝ) ^ 2 * (g₂ : ℝ) ^ 2)) := by
        refine Finset.sum_le_sum fun A₁ hA₁ ↦ ?_
        have hA₁_pos : (0 : ℝ) < (A₁ : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hA₁).1
        have hsq_A₁ : Real.sqrt (A₁ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hA₁_pos).ne'
        have hdiv_le : (((A₁ * g₁) / g₂ : ℕ) : ℝ) ≤ (A₁ : ℝ) * (g₁ : ℝ) / (g₂ : ℝ) := by
          rw [le_div_iff₀ hg₂_pos]; exact_mod_cast Nat.div_mul_le_self (A₁ * g₁) g₂
        have hA₂_le : ∑ A₂ ∈ Finset.Icc 1 ((A₁ * g₁) / g₂), (1 : ℝ) / Real.sqrt (A₂ : ℝ) ≤
            2 * (Real.sqrt (A₁ : ℝ) * Real.sqrt (g₁ : ℝ) / Real.sqrt (g₂ : ℝ)) := by
          calc _ ≤ 2 * Real.sqrt (((A₁ * g₁) / g₂ : ℕ) : ℝ) := sum_Icc_inv_sqrt_le _
            _ ≤ 2 * Real.sqrt ((A₁ : ℝ) * (g₁ : ℝ) / (g₂ : ℝ)) :=
                mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdiv_le) zero_le_two
            _ = _ := by rw [Real.sqrt_div (by positivity), Real.sqrt_mul hA₁_pos.le]
        calc _ ≤ (1 / (((g₁ : ℝ) ^ 2 * Real.sqrt (g₁ : ℝ)) * ((A₁ : ℝ) * Real.sqrt (A₁ : ℝ)) *
                ((g₂ : ℝ) * Real.sqrt (g₂ : ℝ)))) *
              (2 * (Real.sqrt (A₁ : ℝ) * Real.sqrt (g₁ : ℝ) / Real.sqrt (g₂ : ℝ))) :=
              mul_le_mul_of_nonneg_left hA₂_le (by positivity)
          _ = 2 * ((1 : ℝ) / (A₁ : ℝ)) * (1 / ((g₁ : ℝ) ^ 2 * (g₂ : ℝ) ^ 2)) := by
              have hsq2 : Real.sqrt (g₂ : ℝ) * Real.sqrt (g₂ : ℝ) = (g₂ : ℝ) :=
                Real.mul_self_sqrt hg₂_pos.le
              field_simp [hsq_g₁, hsq_g₂, hsq_A₁, hg₁_pos.ne', hg₂_pos.ne', hA₁_pos.ne']
              nlinarith [hsq2]
    _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum]

private lemma sum_vaughanWooley_step1 (B : ℕ) :
    ∑ d₁ ∈ Finset.Icc 1 B, ∑ d₂ ∈ Finset.Icc 1 B,
      ((d₁ : ℝ) * d₂ / (Nat.lcm d₁ d₂ : ℝ) ^ 2) *
        ∑ a₁ ∈ Finset.Icc 1 B, ∑ a₂ ∈ Finset.Icc 1 a₁,
          1 / ((a₁ : ℝ) ^ (3 / 2 : ℝ) * (a₂ : ℝ) ^ (1 / 2 : ℝ) *
            (Nat.lcm (d₁ / Nat.gcd a₁ d₁) (d₂ / Nat.gcd a₂ d₂) : ℝ)) ≤
      2 * (∑ A₁ ∈ Finset.Icc 1 B, (1 : ℝ) / (A₁ : ℝ)) *
        ∑ g₁ ∈ Finset.Icc 1 B, ∑ g₂ ∈ Finset.Icc 1 B,
          (1 / ((g₁ : ℝ) ^ 2 * (g₂ : ℝ) ^ 2)) *
            ∑ D₁ ∈ Finset.Icc 1 B, ∑ D₂ ∈ Finset.Icc 1 B,
              ((Nat.gcd D₁ D₂ : ℝ) * (Nat.gcd (D₁ * g₁) (D₂ * g₂) : ℝ) ^ 2) /
                ((D₁ : ℝ) ^ 2 * (D₂ : ℝ) ^ 2) := by
  let S_dom := ((Finset.Icc 1 B) ×ˢ (Finset.Icc 1 B)).sigma fun _ ↦
    (Finset.Icc 1 B).sigma fun a₁ ↦ Finset.Icc 1 a₁
  let T_dom := (((Finset.Icc 1 B) ×ˢ (Finset.Icc 1 B)) ×ˢ
      ((Finset.Icc 1 B) ×ˢ (Finset.Icc 1 B))).sigma fun q ↦
    ((Finset.Icc 1 B).sigma fun A₁ ↦ Finset.Icc 1 ((A₁ * q.1.1) / q.1.2))
  let F_lhs : (Σ _ : ℕ × ℕ, Σ _ : ℕ, ℕ) → ℝ := fun x ↦
    ((x.1.1 : ℝ) * (x.1.2 : ℝ) / (Nat.lcm x.1.1 x.1.2 : ℝ) ^ 2) *
      (1 / ((x.2.1 : ℝ) ^ (3 / 2 : ℝ) * (x.2.2 : ℝ) ^ (1 / 2 : ℝ) *
        (Nat.lcm (x.1.1 / Nat.gcd x.2.1 x.1.1) (x.1.2 / Nat.gcd x.2.2 x.1.2) : ℝ)))
  let F_rhs : (Σ _ : (ℕ × ℕ) × (ℕ × ℕ), Σ _ : ℕ, ℕ) → ℝ := fun z ↦
    let g₁ := z.1.1.1; let g₂ := z.1.1.2; let D₁ := z.1.2.1; let D₂ := z.1.2.2
    let A₁ := z.2.1; let A₂ := z.2.2
    (((Nat.gcd D₁ D₂ : ℝ) * (Nat.gcd (D₁ * g₁) (D₂ * g₂) : ℝ) ^ 2) /
      ((D₁ : ℝ) ^ 2 * (D₂ : ℝ) ^ 2)) /
      (((g₁ : ℝ) ^ 2 * Real.sqrt (g₁ : ℝ)) * ((A₁ : ℝ) * Real.sqrt (A₁ : ℝ)) *
        ((g₂ : ℝ) * Real.sqrt (g₂ : ℝ)) * Real.sqrt (A₂ : ℝ))
  have hlhs_eq : ∑ d₁ ∈ Finset.Icc 1 B, ∑ d₂ ∈ Finset.Icc 1 B,
        ((d₁ : ℝ) * d₂ / (Nat.lcm d₁ d₂ : ℝ) ^ 2) *
          ∑ a₁ ∈ Finset.Icc 1 B, ∑ a₂ ∈ Finset.Icc 1 a₁,
            1 / ((a₁ : ℝ) ^ (3 / 2 : ℝ) * (a₂ : ℝ) ^ (1 / 2 : ℝ) *
              (Nat.lcm (d₁ / Nat.gcd a₁ d₁) (d₂ / Nat.gcd a₂ d₂) : ℝ)) =
      ∑ x ∈ S_dom, F_lhs x := by
    simp only [S_dom, Finset.sum_sigma, Finset.sum_product, F_lhs]
    refine Finset.sum_congr rfl fun d₁ _ ↦ Finset.sum_congr rfl fun d₂ _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a₁ _ ↦ Finset.mul_sum _ _ _
  have hstep_inj : ∑ x ∈ S_dom, F_lhs x ≤ ∑ z ∈ T_dom, F_rhs z := by
    refine sum_le_sum_of_injOn
      (fun x ↦
        let d₁ := x.1.1; let d₂ := x.1.2; let a₁ := x.2.1; let a₂ := x.2.2
        let g₁ := a₁.gcd d₁; let g₂ := a₂.gcd d₂
        ⟨⟨⟨g₁, g₂⟩, ⟨d₁ / g₁, d₂ / g₂⟩⟩, ⟨a₁ / g₁, a₂ / g₂⟩⟩)
      ?_ ?_ (fun _ _ ↦ by dsimp only [F_rhs]; positivity) ?_
    · rintro ⟨⟨d₁, d₂⟩, ⟨a₁, a₂⟩⟩ hx
      simp only [S_dom, T_dom, Finset.mem_sigma, Finset.mem_product, Finset.mem_Icc] at hx ⊢
      rcases hx with ⟨⟨⟨hd₁1, hd₁B⟩, ⟨hd₂1, hd₂B⟩⟩, ⟨⟨ha₁1, ha₁B⟩, ⟨ha₂1, ha₂a₁⟩⟩⟩
      set g₁ := a₁.gcd d₁; set g₂ := a₂.gcd d₂
      have hg₁_pos : 0 < g₁ := Nat.gcd_pos_of_pos_left d₁ ha₁1
      have hg₂_pos : 0 < g₂ := Nat.gcd_pos_of_pos_left d₂ ha₂1
      have hA₂_le : a₂ / g₂ ≤ a₁ / g₁ * g₁ / g₂ := by
        rw [Nat.div_mul_cancel (Nat.gcd_dvd_left a₁ d₁)]; exact Nat.div_le_div_right ha₂a₁
      exact ⟨⟨⟨⟨hg₁_pos, (Nat.gcd_le_left d₁ ha₁1).trans ha₁B⟩,
          ⟨hg₂_pos, ((Nat.gcd_le_left d₂ ha₂1).trans ha₂a₁).trans ha₁B⟩⟩,
        ⟨⟨Nat.div_pos (Nat.gcd_le_right a₁ hd₁1) hg₁_pos, (Nat.div_le_self _ _).trans hd₁B⟩,
          ⟨Nat.div_pos (Nat.gcd_le_right a₂ hd₂1) hg₂_pos, (Nat.div_le_self _ _).trans hd₂B⟩⟩⟩,
        ⟨⟨Nat.div_pos (Nat.gcd_le_left d₁ ha₁1) hg₁_pos, (Nat.div_le_self _ _).trans ha₁B⟩,
          ⟨Nat.div_pos (Nat.gcd_le_left d₂ ha₂1) hg₂_pos, hA₂_le⟩⟩⟩
    · rintro ⟨⟨d₁, d₂⟩, ⟨a₁, a₂⟩⟩ _ ⟨⟨d₁', d₂'⟩, ⟨a₁', a₂'⟩⟩ _ h
      have hd₁ : d₁ = d₁' := eq_of_div_eq (Nat.gcd_dvd_right a₁ d₁) (Nat.gcd_dvd_right a₁' d₁')
        (congrArg (fun z ↦ z.1.1.1) h) (congrArg (fun z ↦ z.1.2.1) h)
      have hd₂ : d₂ = d₂' := eq_of_div_eq (Nat.gcd_dvd_right a₂ d₂) (Nat.gcd_dvd_right a₂' d₂')
        (congrArg (fun z ↦ z.1.1.2) h) (congrArg (fun z ↦ z.1.2.2) h)
      have ha₁ : a₁ = a₁' := eq_of_div_eq (Nat.gcd_dvd_left a₁ d₁) (Nat.gcd_dvd_left a₁' d₁')
        (congrArg (fun z ↦ z.1.1.1) h) (congrArg (fun z ↦ z.2.1) h)
      have ha₂ : a₂ = a₂' := eq_of_div_eq (Nat.gcd_dvd_left a₂ d₂) (Nat.gcd_dvd_left a₂' d₂')
        (congrArg (fun z ↦ z.1.1.2) h) (congrArg (fun z ↦ z.2.2) h)
      subst hd₁ hd₂ ha₁ ha₂; rfl
    · rintro ⟨⟨d₁, d₂⟩, ⟨a₁, a₂⟩⟩ hx
      simp only [S_dom, Finset.mem_sigma, Finset.mem_product, Finset.mem_Icc] at hx
      exact le_of_eq (vaughanWooley_term_eq hx.1.1.1 hx.1.2.1 hx.2.1.1 hx.2.2.1)
  have hT_expand : ∑ z ∈ T_dom, F_rhs z =
      ∑ g₁ ∈ Finset.Icc 1 B, ∑ g₂ ∈ Finset.Icc 1 B,
        (∑ D₁ ∈ Finset.Icc 1 B, ∑ D₂ ∈ Finset.Icc 1 B,
          ((Nat.gcd D₁ D₂ : ℝ) * (Nat.gcd (D₁ * g₁) (D₂ * g₂) : ℝ) ^ 2) /
            ((D₁ : ℝ) ^ 2 * (D₂ : ℝ) ^ 2)) *
        (∑ A₁ ∈ Finset.Icc 1 B,
          (1 / (((g₁ : ℝ) ^ 2 * Real.sqrt (g₁ : ℝ)) * ((A₁ : ℝ) * Real.sqrt (A₁ : ℝ)) *
            ((g₂ : ℝ) * Real.sqrt (g₂ : ℝ)))) *
          ∑ A₂ ∈ Finset.Icc 1 ((A₁ * g₁) / g₂), (1 : ℝ) / Real.sqrt (A₂ : ℝ)) := by
    simp only [T_dom, Finset.sum_sigma, Finset.sum_product, F_rhs]
    refine Finset.sum_congr rfl fun g₁ _ ↦ Finset.sum_congr rfl fun g₂ _ ↦ ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun D₁ _ ↦ ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun D₂ _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun A₁ _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun A₂ _ ↦ by ring
  calc _ = ∑ x ∈ S_dom, F_lhs x := hlhs_eq
    _ ≤ ∑ z ∈ T_dom, F_rhs z := hstep_inj
    _ = _ := hT_expand
    _ ≤ ∑ g₁ ∈ Finset.Icc 1 B, ∑ g₂ ∈ Finset.Icc 1 B,
          (∑ D₁ ∈ Finset.Icc 1 B, ∑ D₂ ∈ Finset.Icc 1 B,
            ((Nat.gcd D₁ D₂ : ℝ) * (Nat.gcd (D₁ * g₁) (D₂ * g₂) : ℝ) ^ 2) /
              ((D₁ : ℝ) ^ 2 * (D₂ : ℝ) ^ 2)) *
          (2 * (∑ A₁ ∈ Finset.Icc 1 B, (1 : ℝ) / (A₁ : ℝ)) *
            (1 / ((g₁ : ℝ) ^ 2 * (g₂ : ℝ) ^ 2))) :=
        Finset.sum_le_sum fun g₁ hg₁ ↦ Finset.sum_le_sum fun g₂ hg₂ ↦
          mul_le_mul_of_nonneg_left
            (sum_A1_A2_le B g₁ g₂ (Finset.mem_Icc.mp hg₁).1 (Finset.mem_Icc.mp hg₂).1)
            (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
    _ = _ := by
        symm; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun g₁ _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun g₂ _ ↦ by ring

/-- **Vaughan--Wooley quadruple arithmetic LCM sum bound**: for every $B \in \mathbb{N}$,
$$\sum_{d_1 = 1}^{B} \sum_{d_2 = 1}^{B} \frac{d_1 d_2}{[d_1, d_2]^2}
  \sum_{a_1 = 1}^{B} \sum_{a_2 = 1}^{a_1}
    \frac{1}{a_1^{3/2} a_2^{1/2}\,[d_1 / (a_1, d_1),\, d_2 / (a_2, d_2)]}
  \le 512\,(1 + \log B)^2.$$ -/
theorem sum_vaughanWooley_lcm_bound (B : ℕ) :
    ∑ d₁ ∈ Finset.Icc 1 B, ∑ d₂ ∈ Finset.Icc 1 B,
      ((d₁ : ℝ) * d₂ / (Nat.lcm d₁ d₂ : ℝ) ^ 2) *
        ∑ a₁ ∈ Finset.Icc 1 B, ∑ a₂ ∈ Finset.Icc 1 a₁,
          1 / ((a₁ : ℝ) ^ (3 / 2 : ℝ) * (a₂ : ℝ) ^ (1 / 2 : ℝ) *
            (Nat.lcm (d₁ / Nat.gcd a₁ d₁) (d₂ / Nat.gcd a₂ d₂) : ℝ)) ≤
      512 * (1 + Real.log (B : ℝ)) ^ 2 := by
  have hH_nn : 0 ≤ ∑ k ∈ Finset.Icc 1 B, (1 : ℝ) / (k : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have hstep23 : ∑ g₁ ∈ Finset.Icc 1 B, ∑ g₂ ∈ Finset.Icc 1 B,
        (1 / ((g₁ : ℝ) ^ 2 * (g₂ : ℝ) ^ 2)) *
          ∑ D₁ ∈ Finset.Icc 1 B, ∑ D₂ ∈ Finset.Icc 1 B,
            ((Nat.gcd D₁ D₂ : ℝ) * (Nat.gcd (D₁ * g₁) (D₂ * g₂) : ℝ) ^ 2) /
              ((D₁ : ℝ) ^ 2 * (D₂ : ℝ) ^ 2) ≤
      4 * (∑ h ∈ Finset.Icc 1 B, (1 : ℝ) / (h : ℝ)) * 64 := by
    calc _ ≤ ∑ g₁ ∈ Finset.Icc 1 B, ∑ g₂ ∈ Finset.Icc 1 B,
            (1 / ((g₁ : ℝ) ^ 2 * (g₂ : ℝ) ^ 2)) *
              ((∑ h ∈ Finset.Icc 1 B, (1 : ℝ) / (h : ℝ)) *
                (4 * ∑ R ∈ Finset.Icc 1 (B ^ 2),
                  ((Nat.gcd R g₁ : ℝ) ^ 2 * (Nat.gcd R g₂ : ℝ) ^ 2) / (R : ℝ) ^ 2)) :=
          Finset.sum_le_sum fun g₁ hg₁ ↦ Finset.sum_le_sum fun g₂ hg₂ ↦
            mul_le_mul_of_nonneg_left
              ((sum_Icc_D_gcd_le B g₁ g₂).trans
                (mul_le_mul_of_nonneg_left (sum_Icc_gcd_sq_div_le B g₁ g₂ hg₁ hg₂) hH_nn))
              (by positivity)
      _ = 4 * (∑ h ∈ Finset.Icc 1 B, (1 : ℝ) / (h : ℝ)) *
            ∑ g₁ ∈ Finset.Icc 1 B, ∑ g₂ ∈ Finset.Icc 1 B,
              (1 / ((g₁ : ℝ) ^ 2 * (g₂ : ℝ) ^ 2)) *
                ∑ R ∈ Finset.Icc 1 (B ^ 2),
                  ((Nat.gcd R g₁ : ℝ) ^ 2 * (Nat.gcd R g₂ : ℝ) ^ 2) / (R : ℝ) ^ 2 := by
          symm; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun g₁ _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun g₂ _ ↦ by ring
      _ ≤ 4 * (∑ h ∈ Finset.Icc 1 B, (1 : ℝ) / (h : ℝ)) * 64 :=
          mul_le_mul_of_nonneg_left (sum_Icc_g_R_gcd_le B) (by positivity)
  calc _ ≤ _ := sum_vaughanWooley_step1 B
    _ ≤ 2 * (∑ A₁ ∈ Finset.Icc 1 B, (1 : ℝ) / (A₁ : ℝ)) *
          (4 * (∑ h ∈ Finset.Icc 1 B, (1 : ℝ) / (h : ℝ)) * 64) :=
        mul_le_mul_of_nonneg_left hstep23 (by positivity)
    _ = 512 * (∑ k ∈ Finset.Icc 1 B, (1 : ℝ) / (k : ℝ)) ^ 2 := by ring
    _ ≤ 512 * (1 + Real.log (B : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hH_nn (sum_Icc_inv_le_one_add_log B) 2)
          (by norm_num)

/-- Specialization of `Nat.sum_vaughanWooley_lcm_bound` with weight $a_1^{-2}$ in place of
$a_1^{-3/2} a_2^{-1/2}$ (since $a_2 \le a_1$ implies $a_1^{3/2} a_2^{1/2} \le a_1^2$). -/
theorem sum_vaughanWooley_lcm_bound_sq (B : ℕ) :
    ∑ d₁ ∈ Finset.Icc 1 B, ∑ d₂ ∈ Finset.Icc 1 B,
      ((d₁ : ℝ) * d₂ / (Nat.lcm d₁ d₂ : ℝ) ^ 2) *
        ∑ a₁ ∈ Finset.Icc 1 B, ∑ a₂ ∈ Finset.Icc 1 a₁,
          1 / ((a₁ : ℝ) ^ 2 *
            (Nat.lcm (d₁ / Nat.gcd a₁ d₁) (d₂ / Nat.gcd a₂ d₂) : ℝ)) ≤
      512 * (1 + Real.log (B : ℝ)) ^ 2 := by
  refine (Finset.sum_le_sum fun d₁ hd₁ ↦ Finset.sum_le_sum fun d₂ hd₂ ↦
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a₁ ha₁ ↦ Finset.sum_le_sum fun a₂ ha₂ ↦ ?_)
      (by positivity)).trans (sum_vaughanWooley_lcm_bound B)
  have ha₁_pos : (0 : ℝ) < (a₁ : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp ha₁).1
  have ha₂_pos : (0 : ℝ) < (a₂ : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp ha₂).1
  have hD₁_pos : 0 < d₁ / Nat.gcd a₁ d₁ :=
    Nat.div_pos (Nat.gcd_le_right a₁ (Finset.mem_Icc.mp hd₁).1)
      (Nat.gcd_pos_of_pos_left d₁ (Finset.mem_Icc.mp ha₁).1)
  have hD₂_pos : 0 < d₂ / Nat.gcd a₂ d₂ :=
    Nat.div_pos (Nat.gcd_le_right a₂ (Finset.mem_Icc.mp hd₂).1)
      (Nat.gcd_pos_of_pos_left d₂ (Finset.mem_Icc.mp ha₂).1)
  have hlcm_pos : (0 : ℝ) < (Nat.lcm (d₁ / Nat.gcd a₁ d₁) (d₂ / Nat.gcd a₂ d₂) : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.lcm_ne_zero hD₁_pos.ne' hD₂_pos.ne'))
  refine one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right ?_ hlcm_pos.le)
  calc (a₁ : ℝ) ^ (3 / 2 : ℝ) * (a₂ : ℝ) ^ (1 / 2 : ℝ)
      ≤ (a₁ : ℝ) ^ (3 / 2 : ℝ) * (a₁ : ℝ) ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow ha₂_pos.le (Nat.cast_le.mpr (Finset.mem_Icc.mp ha₂).2) (by norm_num))
          (by positivity)
    _ = (a₁ : ℝ) ^ ((3 / 2 : ℝ) + (1 / 2 : ℝ)) := (Real.rpow_add ha₁_pos _ _).symm
    _ = (a₁ : ℝ) ^ (2 : ℕ) := by norm_num

/-! ### Part 5: Squarefree counting asymptotic -/

private def sqPart (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2)

private lemma sqPart_ne_zero (n : ℕ) : sqPart n ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ hp ↦ pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero

private lemma factorization_sqPart (n p : ℕ) :
    (sqPart n).factorization p = n.factorization p / 2 := by
  rw [sqPart, Nat.factorization_prod_apply (fun _ hq ↦ pow_ne_zero _
    (Nat.prime_of_mem_primeFactors hq).ne_zero)]
  simp only [Nat.factorization_pow, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hp : p ∈ n.primeFactors
  · rw [Finset.sum_eq_single p]
    · rw [(Nat.prime_of_mem_primeFactors hp).factorization_self, mul_one]
    · intro q hq hqp
      rw [(Nat.prime_of_mem_primeFactors hq).factorization, Finsupp.single_eq_of_ne hqp.symm,
        mul_zero]
    · exact fun hnp ↦ absurd hp hnp
  · rw [Finset.sum_eq_zero]
    · have h0 : n.factorization p = 0 :=
        Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hp)
      simp [h0]
    · intro q hq
      have hqp : p ≠ q := fun h ↦ hp (h ▸ hq)
      rw [(Nat.prime_of_mem_primeFactors hq).factorization, Finsupp.single_eq_of_ne hqp, mul_zero]

private lemma sq_dvd_iff_dvd_sqPart {n d : ℕ} (hn : n ≠ 0) : d ^ 2 ∣ n ↔ d ∣ sqPart n := by
  rcases eq_or_ne d 0 with rfl | hd0
  · simp [hn, sqPart_ne_zero n]
  · rw [← Nat.factorization_le_iff_dvd (pow_ne_zero 2 hd0) hn,
      ← Nat.factorization_le_iff_dvd hd0 (sqPart_ne_zero n)]
    refine ⟨fun h p ↦ ?_, fun h p ↦ ?_⟩
    · have hp := h p
      rw [Nat.factorization_pow, smul_apply, smul_eq_mul] at hp
      rw [factorization_sqPart n]; omega
    · have hp := h p
      rw [factorization_sqPart n] at hp
      rw [Nat.factorization_pow, smul_apply, smul_eq_mul]; omega

private lemma sqPart_eq_one_iff_squarefree {n : ℕ} (hn : n ≠ 0) :
    sqPart n = 1 ↔ Squarefree n := by
  rw [Nat.squarefree_iff_factorization_le_one hn]
  refine ⟨fun h p ↦ ?_, fun h ↦ ?_⟩
  · have h0 : (sqPart n).factorization p = 0 := by rw [h, Nat.factorization_one]; rfl
    rw [factorization_sqPart n] at h0; omega
  · refine Nat.eq_of_factorization_eq (sqPart_ne_zero n) one_ne_zero fun p ↦ ?_
    rw [factorization_sqPart n, Nat.factorization_one]
    have hp := h p; simp only [FunLike.coe_zero, Pi.zero_apply]; omega

/-- **Möbius square-divisor indicator identity**: for every positive integer $n \ge 1$,
$$\sum_{\substack{d \mid n \\ d^2 \mid n}} \mu(d) = \mathbf{1}_{\mathrm{Squarefree}(n)}.$$ -/
theorem sum_moebius_sq_dvd {n : ℕ} (hn : 1 ≤ n) :
    ∑ d ∈ n.divisors.filter (fun d ↦ d ^ 2 ∣ n), μ d = if Squarefree n then (1 : ℤ) else 0 := by
  have hn0 : n ≠ 0 := by omega
  have hfilt : n.divisors.filter (fun d ↦ d ^ 2 ∣ n) = (sqPart n).divisors := by
    ext d; simp only [Finset.mem_filter, Nat.mem_divisors, hn0, sqPart_ne_zero n, ne_eq,
      not_false_eq_true, and_true, sq_dvd_iff_dvd_sqPart hn0]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨(dvd_pow_self d (by decide : 2 ≠ 0)).trans
      ((sq_dvd_iff_dvd_sqPart hn0).mpr h), h⟩⟩
  have hite : (if Squarefree n then (1 : ℤ) else 0) = if sqPart n = 1 then 1 else 0 := by
    by_cases h : Squarefree n
    · simp [h, (sqPart_eq_one_iff_squarefree hn0).mpr h]
    · simp [h, mt (sqPart_eq_one_iff_squarefree hn0).mp h]
  rw [hfilt, hite]
  have h := congrArg (fun f : ArithmeticFunction ℤ ↦ f (sqPart n))
    ArithmeticFunction.moebius_mul_coe_zeta
  rwa [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h

private lemma card_squarefree_Icc_eq_sum_moebius (M : ℕ) :
    (((Finset.Icc 1 M).filter Squarefree).card : ℝ) =
      ∑ d ∈ Finset.Icc 1 (Nat.sqrt M), (μ d : ℝ) * ((M / d ^ 2 : ℕ) : ℝ) := by
  have hZ : (((Finset.Icc 1 M).filter Squarefree).card : ℤ) =
      ∑ d ∈ Finset.Icc 1 (Nat.sqrt M), μ d * ((M / d ^ 2 : ℕ) : ℤ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    have hstep1 : ∑ n ∈ Finset.Icc 1 M, ((if Squarefree n then 1 else 0 : ℕ) : ℤ) =
        ∑ n ∈ Finset.Icc 1 M, ∑ d ∈ Finset.Icc 1 (Nat.sqrt M),
          if d ^ 2 ∣ n then μ d else 0 := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rcases Finset.mem_Icc.mp hn with ⟨hn1, hnM⟩
      rw [show ((if Squarefree n then 1 else 0 : ℕ) : ℤ) = if Squarefree n then 1 else 0 by
        split_ifs <;> rfl, ← sum_moebius_sq_dvd hn1, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext d; simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
      exact ⟨fun ⟨⟨hdn, _⟩, hd2n⟩ ↦ ⟨⟨Nat.pos_of_dvd_of_pos hdn hn1,
          Nat.le_sqrt.mpr (by simpa [sq] using (Nat.le_of_dvd hn1 hd2n).trans hnM)⟩, hd2n⟩,
        fun ⟨_, hd2n⟩ ↦ ⟨⟨(dvd_pow_self d (by decide : 2 ≠ 0)).trans hd2n, by omega⟩, hd2n⟩⟩
    rw [hstep1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd2_pos : 1 ≤ d ^ 2 := Nat.one_le_pow 2 d (Finset.mem_Icc.mp hd).1
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]; congr 1
    have h1 := sum_Icc_dvd_eq_sum_div M (d ^ 2) hd2_pos (fun _ ↦ (1 : ℝ))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc, Nat.add_sub_cancel] at h1
    have hcard : ((Finset.Icc 1 M).filter (fun n ↦ d ^ 2 ∣ n)).card = M / d ^ 2 := by
      exact_mod_cast h1
    exact_mod_cast hcard
  have hR := congrArg (Int.cast : ℤ → ℝ) hZ
  rw [Int.cast_natCast, Int.cast_sum] at hR
  simp_rw [Int.cast_mul, Int.cast_natCast] at hR
  exact hR

private lemma abs_tsum_moebius_div_sq_tail_le {K : ℕ} (_hK : 1 ≤ K) :
    |∑' k : ℕ, (μ (k + (K + 1)) : ℝ) / ((k + (K + 1) : ℕ) : ℝ) ^ 2| ≤ (K : ℝ)⁻¹ := by
  have hnorm_sum : Summable fun k : ℕ ↦
      ‖(μ (k + (K + 1)) : ℝ) / ((k + (K + 1) : ℕ) : ℝ) ^ 2‖ :=
    (summable_nat_add_iff (K + 1)).mpr ArithmeticFunction.summable_norm_moebius_div_sq
  have hbound : |∑' k : ℕ, (μ (k + (K + 1)) : ℝ) / ((k + (K + 1) : ℕ) : ℝ) ^ 2| ≤
      ∑' k : ℕ, ‖(μ (k + (K + 1)) : ℝ) / ((k + (K + 1) : ℕ) : ℝ) ^ 2‖ := by
    rw [← Real.norm_eq_abs]; exact norm_tsum_le_tsum_norm hnorm_sum
  refine hbound.trans ?_
  have htel : HasSum (fun k : ℕ ↦ ((K + k : ℕ) : ℝ)⁻¹ - ((K + k + 1 : ℕ) : ℝ)⁻¹) ((K : ℝ)⁻¹) := by
    refine (hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ ?_) _).mpr ?_
    · exact sub_nonneg.mpr (inv_anti₀ (by positivity) (by exact_mod_cast Nat.le_succ _))
    · have hpart : ∀ m : ℕ,
          ∑ k ∈ Finset.range m, (((K + k : ℕ) : ℝ)⁻¹ - ((K + k + 1 : ℕ) : ℝ)⁻¹) =
            (K : ℝ)⁻¹ - ((K + m : ℕ) : ℝ)⁻¹ := fun m ↦ by
        induction m with
        | zero => simp
        | succ m ih => rw [Finset.sum_range_succ, ih]; simp [Nat.cast_add]; ring
      simp_rw [hpart]
      have ht : Filter.Tendsto (fun m : ℕ ↦ ((K + m : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
        simpa only [Nat.cast_add] using
          Filter.tendsto_atTop_add_const_left Filter.atTop (K : ℝ) tendsto_natCast_atTop_atTop
      simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp ht)
  rw [← htel.tsum_eq]
  refine Summable.tsum_le_tsum (fun k ↦ ?_) hnorm_sum htel.summable
  have hk_nn : (0 : ℝ) ≤ ((k + (K + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_nonneg hk_nn]
  have hmu : |(μ (k + (K + 1)) : ℝ)| ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := k + (K + 1))
  have h1 : (0 : ℝ) < ((K + k : ℕ) : ℝ) := by positivity
  have h2 : (0 : ℝ) < ((K + k + 1 : ℕ) : ℝ) := by positivity
  rw [show ((K + k : ℕ) : ℝ)⁻¹ - ((K + k + 1 : ℕ) : ℝ)⁻¹ =
      1 / (((K + k : ℕ) : ℝ) * ((K + k + 1 : ℕ) : ℝ)) by
    have hdiff : ((K + k + 1 : ℕ) : ℝ) - ((K + k : ℕ) : ℝ) = 1 := by push_cast; ring
    field_simp [h1.ne', h2.ne']; linarith]
  refine (div_le_div_of_nonneg_right hmu (sq_nonneg _)).trans
    (one_div_le_one_div_of_le (mul_pos h1 h2) ?_)
  have ha : ((K + k : ℕ) : ℝ) ≤ ((k + (K + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega)
  have hb : ((K + k + 1 : ℕ) : ℝ) ≤ ((k + (K + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega)
  nlinarith

/-- **Quantitative squarefree counting asymptotic**: for every $M \in \mathbb{N}$,
$$\Bigl|\#\{1 \le n \le M : \mathrm{Squarefree}(n)\} - \frac{6}{\pi^2} M\Bigr|
  \le 3\sqrt{M} + 1.$$ -/
theorem abs_card_squarefree_Icc_sub_le (M : ℕ) :
    |(((Finset.Icc 1 M).filter Squarefree).card : ℝ) - (6 / Real.pi ^ 2) * (M : ℝ)| ≤
      3 * Real.sqrt (M : ℝ) + 1 := by
  rcases eq_or_ne M 0 with rfl | hM0
  · simp
  have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr hM0
  set K : ℕ := Nat.sqrt M
  have hK1 : 1 ≤ K := Nat.sqrt_pos.mpr hM1
  have hK_le_sqrt : (K : ℝ) ≤ Real.sqrt (M : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg K) (Nat.cast_nonneg M)]
    exact_mod_cast (by simpa [sq] using Nat.sqrt_le M : K ^ 2 ≤ M)
  have hM_le : (M : ℝ) ≤ (K : ℝ) * ((K : ℝ) + 2) := by
    have hM_lt : M < (K + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt M
    have hsq_eq : (K + 1) ^ 2 = K * (K + 2) + 1 := by ring
    have hnat : M ≤ K * (K + 2) := by omega
    exact_mod_cast hnat
  have hsplit := ArithmeticFunction.summable_moebius_div_sq.sum_add_tsum_nat_add (K + 1)
  have hrange : ∑ d ∈ Finset.range (K + 1), (μ d : ℝ) / (d : ℝ) ^ 2 =
      ∑ d ∈ Finset.Icc 1 K, (μ d : ℝ) / (d : ℝ) ^ 2 := by
    rw [show Finset.range (K + 1) = insert 0 (Finset.Icc 1 K) by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
      Finset.sum_insert (by simp)]; simp
  rw [hrange, ArithmeticFunction.tsum_moebius_div_sq] at hsplit
  have hdiff_eq : (((Finset.Icc 1 M).filter Squarefree).card : ℝ) - (6 / Real.pi ^ 2) * (M : ℝ) =
      (∑ d ∈ Finset.Icc 1 K, (μ d : ℝ) * (((M / d ^ 2 : ℕ) : ℝ) - (M : ℝ) / (d : ℝ) ^ 2)) -
        (M : ℝ) * ∑' k : ℕ, (μ (k + (K + 1)) : ℝ) / ((k + (K + 1) : ℕ) : ℝ) ^ 2 := by
    rw [card_squarefree_Icc_eq_sum_moebius M, ← hsplit, add_mul, Finset.sum_mul,
      sub_add_eq_sub_sub, show Finset.Icc 1 M.sqrt = Finset.Icc 1 K from rfl,
      ← Finset.sum_sub_distrib]
    congr 1; · exact Finset.sum_congr rfl fun d _ ↦ by ring
    · ring
  have hA : |∑ d ∈ Finset.Icc 1 K, (μ d : ℝ) * (((M / d ^ 2 : ℕ) : ℝ) - (M : ℝ) / (d : ℝ) ^ 2)| ≤
      (K : ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun d hd ↦ ?_).trans_eq (by simp : ∑ _d ∈ Finset.Icc 1 K, (1 : ℝ) = K))
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hd2_pos : (0 : ℝ) < (d : ℝ) ^ 2 := by positivity
    have hmu : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    have hlo : ((M / d ^ 2 : ℕ) : ℝ) ≤ (M : ℝ) / (d : ℝ) ^ 2 := by
      rw [le_div_iff₀ hd2_pos]; exact_mod_cast Nat.div_mul_le_self M (d ^ 2)
    have hhi : (M : ℝ) / (d : ℝ) ^ 2 < ((M / d ^ 2 : ℕ) : ℝ) + 1 := by
      rw [div_lt_iff₀ hd2_pos]
      exact_mod_cast (by linarith [Nat.lt_div_mul_add (a := M) (b := d ^ 2) (by positivity)] :
        M < (M / d ^ 2 + 1) * d ^ 2)
    rw [abs_mul]
    exact (mul_le_mul hmu (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _)
      zero_le_one).trans_eq (one_mul 1)
  have hB : |(M : ℝ) * ∑' k : ℕ, (μ (k + (K + 1)) : ℝ) / ((k + (K + 1) : ℕ) : ℝ) ^ 2| ≤
      Real.sqrt (M : ℝ) + 2 := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg M)]
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
    calc (M : ℝ) * |∑' k : ℕ, (μ (k + (K + 1)) : ℝ) / ((k + (K + 1) : ℕ) : ℝ) ^ 2|
        ≤ (M : ℝ) * (K : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_left (abs_tsum_moebius_div_sq_tail_le hK1) (Nat.cast_nonneg M)
      _ ≤ (K : ℝ) * ((K : ℝ) + 2) * (K : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right hM_le (inv_nonneg.mpr hK_pos.le)
      _ = (K : ℝ) + 2 := by field_simp [hK_pos.ne']
      _ ≤ Real.sqrt (M : ℝ) + 2 := by linarith
  have h1_le_sqrt : (1 : ℝ) ≤ Real.sqrt (M : ℝ) := by
    rw [Real.le_sqrt zero_le_one (Nat.cast_nonneg M)]; norm_num; exact_mod_cast hM1
  rw [hdiff_eq]
  exact (abs_sub _ _).trans ((_root_.add_le_add hA hB).trans (by linarith))

end Nat

/-! ### Part 6: Concrete non-vacuity witnesses -/

namespace ZMod

/-- Concrete sharpness witness for `ZMod.norm_ramanujanSum_intCast_le_gcd`: at $q = 4$ and
$n = 2$, $c_4(2) = -2$, so $\|c_4(2)\| = 2 = \gcd(2, 4)$. -/
theorem norm_ramanujanSum_four_two :
    ‖ZMod.ramanujanSum 4 ((2 : ℤ) : ZMod 4)‖ = (Int.gcd 2 4 : ℝ) := by
  rw [ZMod.ramanujanSum_intCast_eq_holder]
  have hgcd : Int.gcd 2 4 = 2 := by decide
  have hphi4 : (4 : ℕ).totient = 2 := by decide
  have hphi2 : (2 : ℕ).totient = 1 := by decide
  have hmu2 : μ 2 = -1 := by simpa using ArithmeticFunction.moebius_apply_prime Nat.prime_two
  simp [hgcd, hphi4, hphi2, hmu2]

end ZMod

namespace Nat

/-- Concrete non-diagonal witness for `Nat.exists_vaughanWooley_factor_of_dvd`: for
$(m_1, m_2, m_3, m_4) = (10, 4, 6, 15)$ with $10 \cdot 6 = 4 \cdot 15$, $d_1 = 6 \mid 10 - 4$,
and $d_2 = 9 \mid 6 - 15$, the canonical factors $(a_1, a_2, a_3, a_4) = (2, 3, 5, 2)$ satisfy
$\gcd(5, 2) = 1$, $5 \ne 2$, and $\mathrm{lcm}(6 / \gcd(2, 6),\, 9 / \gcd(3, 9)) = 3 \mid 5 - 2$.
-/
theorem vaughanWooley_factor_witness :
    (10 : ℕ) * 6 = 4 * 15 ∧
    (6 : ℤ) ∣ (10 : ℤ) - 4 ∧ (9 : ℤ) ∣ (6 : ℤ) - 15 ∧
    (10 : ℕ) = 2 * 5 ∧ (4 : ℕ) = 2 * 2 ∧ (6 : ℕ) = 3 * 2 ∧ (15 : ℕ) = 3 * 5 ∧
    Nat.Coprime 5 2 ∧
    Nat.lcm (6 / Nat.gcd 2 6) (9 / Nat.gcd 3 9) = 3 ∧
    ((3 : ℕ) : ℤ) ∣ (5 : ℤ) - 2 := by
  decide

/-- Concrete squarefree-count witness: there are exactly $7$ squarefree integers in $[1, 10]$
(namely $1, 2, 3, 5, 6, 7, 10$). -/
theorem card_squarefree_Icc_ten : ((Finset.Icc 1 10).filter Squarefree).card = 7 := by
  have hsf6 : Squarefree (6 : ℕ) := by
    rw [show (6 : ℕ) = 2 * 3 by norm_num]
    exact (Nat.squarefree_mul (by decide)).mpr
      ⟨Nat.prime_two.squarefree, Nat.prime_three.squarefree⟩
  have hsf10 : Squarefree (10 : ℕ) := by
    rw [show (10 : ℕ) = 2 * 5 by norm_num]
    exact (Nat.squarefree_mul (by decide)).mpr ⟨Nat.prime_two.squarefree, Nat.prime_five.squarefree⟩
  have hnsf4 : ¬ Squarefree (4 : ℕ) := fun h ↦ by have := h 2 ⟨1, by norm_num⟩; norm_num at this
  have hnsf8 : ¬ Squarefree (8 : ℕ) := fun h ↦ by have := h 2 ⟨2, by norm_num⟩; norm_num at this
  have hnsf9 : ¬ Squarefree (9 : ℕ) := fun h ↦ by have := h 3 ⟨1, by norm_num⟩; norm_num at this
  have hset : (Finset.Icc 1 10).filter Squarefree = {1, 2, 3, 5, 6, 7, 10} := by
    ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨⟨h1, h10⟩, hsf⟩ ↦ ?_, ?_⟩
    · interval_cases n
      · simp
      · simp
      · simp
      · exact absurd hsf hnsf4
      · simp
      · simp
      · simp
      · exact absurd hsf hnsf8
      · exact absurd hsf hnsf9
      · simp
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨⟨by omega, by omega⟩, squarefree_one⟩
      · exact ⟨⟨by omega, by omega⟩, Nat.prime_two.squarefree⟩
      · exact ⟨⟨by omega, by omega⟩, Nat.prime_three.squarefree⟩
      · exact ⟨⟨by omega, by omega⟩, Nat.prime_five.squarefree⟩
      · exact ⟨⟨by omega, by omega⟩, hsf6⟩
      · exact ⟨⟨by omega, by omega⟩, (by decide : Nat.Prime 7).squarefree⟩
      · exact ⟨⟨by omega, by omega⟩, hsf10⟩
  rw [hset]; decide

/-- Concrete witness for the Vaughan--Wooley quadruple LCM sum at $B = 1$: the sum evaluates
exactly to $1 \le 512\,(1 + \log 1)^2 = 512$. -/
theorem sum_vaughanWooley_lcm_one :
    ∑ d₁ ∈ Finset.Icc (1 : ℕ) 1, ∑ d₂ ∈ Finset.Icc (1 : ℕ) 1,
      ((d₁ : ℝ) * d₂ / (Nat.lcm d₁ d₂ : ℝ) ^ 2) *
        ∑ a₁ ∈ Finset.Icc (1 : ℕ) 1, ∑ a₂ ∈ Finset.Icc (1 : ℕ) a₁,
          1 / ((a₁ : ℝ) ^ (3 / 2 : ℝ) * (a₂ : ℝ) ^ (1 / 2 : ℝ) *
            (Nat.lcm (d₁ / Nat.gcd a₁ d₁) (d₂ / Nat.gcd a₂ d₂) : ℝ)) = 1 := by
  norm_num

end Nat
