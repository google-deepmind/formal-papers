module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.LSeries.Dirichlet
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import TauCeti.NumberTheory.LSeries.RiemannZeta.Basic
public import PaperLib.NumberTheory.QuadraticForm.BinaryRepresentation.DivisorSum

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# Ramanujan Sums, Kluyver's Divisor Formula, and Dirichlet Series Identities

This module develops the arithmetic and analytic theory of Ramanujan's trigonometrical sums
$$c_n(m) = \sum_{\substack{1 \le k \le n \\ \gcd(k, n) = 1}} e^{2\pi i k m / n}
  = \sum_{d \mid \gcd(n, m)} d \, \mu(n / d)$$
for $n, m \in \mathbb{N}$.

## Main declarations

- `ArithmeticFunction.ramanujanSum`: Kluyver's arithmetic function `n ↦ c_n(m)` in
  `ArithmeticFunction ℤ`.
- `ArithmeticFunction.ramanujanSum_eq_sum_exp`: equivalence between `ramanujanSum m n` and the
  exponential sum over primitive $n$-th roots of unity for $n \ge 1$.
- `ArithmeticFunction.ramanujanSum_one_right`, `ArithmeticFunction.ramanujanSum_zero_right`,
  `ArithmeticFunction.sum_divisors_ramanujanSum`,
  `ArithmeticFunction.natAbs_ramanujanSum_le_self`,
  `ArithmeticFunction.natAbs_ramanujanSum_le_sum_divisors`: fundamental evaluations, divisor-sum
  identity, and uniform magnitude bounds.
- `ArithmeticFunction.hasSum_ramanujanSum_div_rpow`,
  `ArithmeticFunction.riemannZeta_re_mul_tsum_ramanujanSum_div_rpow`: Ramanujan's Dirichlet series
  identity $\zeta(s) \sum_{i \ge 1} c_i(n) i^{-s} = \sum_{d \mid n} d^{1 - s}$ for real $s > 1$.
- `ArithmeticFunction.abs_sum_Icc_moebius_div_le_two`,
  `ArithmeticFunction.sum_Icc_ramanujanSum_div_eq`,
  `ArithmeticFunction.abs_sum_Icc_ramanujanSum_div_le`,
  `ArithmeticFunction.sum_range_alternating_odd_ramanujanSum_div_eq`: exact finite partial-sum
  rearrangements via Kluyver's formula and the elementary Mertens reciprocal bound.
- `ArithmeticFunction.MoebiusReciprocalSumZero`,
  `ArithmeticFunction.OddMoebiusAlternatingReciprocalSumEq`,
  `ArithmeticFunction.moebiusReciprocalSumZero_iff_forall_ramanujanSum_tendsto`,
  `ArithmeticFunction.oddMoebiusAlternatingReciprocalSumEq_iff_forall_ramanujanSum_tendsto`:
  canonical PNT-equivalent Möbius reciprocal convergence predicates and their equivalences with
  Ramanujan's identities $\sum_{n \ge 1} c_n(m) / n = 0$ and
  $\sum_{i \ge 0} (-1)^i c_{2i+1}(n) / (2i + 1) = (4/\pi) \sum_{d \mid n,\, d \text{ odd}}
  (-1)^{(d-1)/2}$.

## References

* Hartosh Singh Bal, *Constancy of an Infinite Cyclotomic Product via Ramanujan Sums*,
  arXiv:2511.16975 (2026) (source licensed under CC BY 4.0).
-/

public section

open Finset Filter Complex
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta Topology

namespace ArithmeticFunction

/-! ### Definition and elementary evaluations -/

/-- **Ramanujan's trigonometrical sum** `c_n(m)`, defined as an integer-valued arithmetic
function of `n` via Kluyver's divisor formula
`c_n(m) = ∑ d ∈ (Nat.gcd n m).divisors, d * μ(n / d)` (with `c_0(m) = 0`). -/
@[expose] def ramanujanSum (m : ℕ) : ArithmeticFunction ℤ where
  toFun n := ∑ d ∈ (Nat.gcd n m).divisors, (d : ℤ) * (μ (n / d) : ℤ)
  map_zero' := by simp

/-- Definitional formula for `ArithmeticFunction.ramanujanSum`. -/
theorem ramanujanSum_def (m : ℕ) :
    ramanujanSum m =
      ⟨fun n ↦ ∑ d ∈ (Nat.gcd n m).divisors, (d : ℤ) * (μ (n / d) : ℤ), by simp⟩ := rfl

/-- Pointwise evaluation of `ArithmeticFunction.ramanujanSum`. -/
@[simp, grind =] theorem ramanujanSum_apply (m n : ℕ) :
    ramanujanSum m n = ∑ d ∈ (Nat.gcd n m).divisors, (d : ℤ) * (μ (n / d) : ℤ) := rfl

/-- At `n = 1`, `c_1(m) = 1` for every `m : ℕ`. -/
theorem ramanujanSum_one_left (m : ℕ) : ramanujanSum m 1 = 1 := by
  simp

/-- At `m = 1`, `c_n(1) = μ(n)` for every `n : ℕ`. -/
theorem ramanujanSum_one_right (n : ℕ) : ramanujanSum 1 n = (μ n : ℤ) := by
  simp

private theorem sum_divisorsAntidiagonal_eq {M : Type*} [AddCommMonoid M] (n : ℕ) {f : ℕ × ℕ → M} :
    ∑ x ∈ n.divisorsAntidiagonal, f x = ∑ d ∈ n.divisors, f (d, n / d) := by
  refine Finset.sum_bij (fun x _ ↦ x.1) (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ h ↦ ?_)
    (fun d hd ↦ ?_) (fun x hx ↦ ?_)
  · obtain ⟨hprod, hn0⟩ := Nat.mem_divisorsAntidiagonal.mp hx
    exact Nat.mem_divisors.mpr ⟨⟨x.2, hprod.symm⟩, hn0⟩
  · obtain ⟨h1, _⟩ := Nat.mem_divisorsAntidiagonal.mp hx₁
    obtain ⟨h2, _⟩ := Nat.mem_divisorsAntidiagonal.mp hx₂
    have hx1_pos : 0 < x₁.1 := by
      rcases Nat.eq_zero_or_pos x₁.1 with h0 | hp
      · rw [h0, zero_mul] at h1; omega
      · exact hp
    exact Prod.ext h (Nat.eq_of_mul_eq_mul_left hx1_pos (h1.trans (h ▸ h2).symm))
  · obtain ⟨hdn, hn0⟩ := Nat.mem_divisors.mp hd
    exact ⟨(d, n / d), Nat.mem_divisorsAntidiagonal.mpr ⟨Nat.mul_div_cancel' hdn, hn0⟩, rfl⟩
  · obtain ⟨hprod, _⟩ := Nat.mem_divisorsAntidiagonal.mp hx
    have hx1_pos : 0 < x.1 := by
      rcases Nat.eq_zero_or_pos x.1 with h0 | hp
      · rw [h0, zero_mul] at hprod; omega
      · exact hp
    congr 1
    exact Prod.ext rfl (by rw [← hprod, Nat.mul_div_cancel_left _ hx1_pos])

/-- At `m = 0`, `c_n(0) = φ(n)` for every `n : ℕ`. -/
theorem ramanujanSum_zero_right (n : ℕ) :
    ramanujanSum 0 n = (Nat.totient n : ℤ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [ramanujanSum_apply, Nat.gcd_zero_right]
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq_on (R := ℤ)
    (f := fun d ↦ (Nat.totient d : ℤ)) (g := fun d ↦ (d : ℤ))
    (s := n.divisors) (fun y _ hy h ↦ Nat.mem_divisors.mpr
      ⟨dvd_trans hy (Nat.dvd_of_mem_divisors (Finset.mem_coe.mp h)), hn.ne'⟩)).1
    (fun d _ _ ↦ by exact_mod_cast Nat.sum_totient d)
  have h1 := hinv n hn (Finset.mem_coe.mpr (Nat.mem_divisors.mpr ⟨dvd_rfl, hn.ne'⟩))
  simp only [sum_divisorsAntidiagonal_eq] at h1
  rw [← Nat.sum_div_divisors] at h1
  refine Eq.trans ?_ h1
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hn.ne', mul_comm]
  rfl

/-! ### Divisor sum and Kluyver's exponential identity -/

/-- Summing `c_d(m)` over the divisors `d` of `n` yields `n` if `n ∣ m` and `0` otherwise. -/
theorem sum_divisors_ramanujanSum (m n : ℕ) :
    ∑ d ∈ n.divisors, ramanujanSum m d = if n ∣ m then (n : ℤ) else 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hrew : ∀ d ∈ n.divisors,
      ramanujanSum m d = ∑ a ∈ d.divisors, (if a ∣ m then (a : ℤ) else 0) * (μ (d / a) : ℤ) := by
    intro d hd
    rw [ramanujanSum_apply]
    simp_rw [ite_mul, zero_mul]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun a _ ↦ rfl
    ext a
    simp only [Nat.mem_divisors, Finset.mem_filter]
    constructor
    · rintro ⟨hdvd, _⟩
      have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
      exact ⟨⟨dvd_trans hdvd (Nat.gcd_dvd_left d m), hd0⟩, dvd_trans hdvd (Nat.gcd_dvd_right d m)⟩
    · rintro ⟨⟨had, hd0⟩, ham⟩
      exact ⟨Nat.dvd_gcd had ham, Nat.gcd_ne_zero_left hd0⟩
  rw [Finset.sum_congr rfl hrew]
  let g : ℕ → ℤ := fun a ↦ if a ∣ m then (a : ℤ) else 0
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq_on (R := ℤ)
    (f := fun d ↦ ∑ a ∈ d.divisors, g a * (μ (d / a) : ℤ)) (g := g)
    (s := n.divisors) (fun y _ hy h ↦ Nat.mem_divisors.mpr
      ⟨dvd_trans hy (Nat.dvd_of_mem_divisors (Finset.mem_coe.mp h)), hn.ne'⟩)).2
  exact hinv (fun d hd _ ↦ by
    simp only [sum_divisorsAntidiagonal_eq]
    rw [← Nat.sum_div_divisors]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [Nat.div_div_self (Nat.dvd_of_mem_divisors ha) hd.ne', mul_comm]
    rfl)
    n hn (Finset.mem_coe.mpr (Nat.mem_divisors.mpr ⟨dvd_rfl, hn.ne'⟩))

private noncomputable def expPrimSum (m n : ℕ) : ℂ :=
  ∑ k ∈ (Finset.Icc 1 n).filter (fun k ↦ Nat.Coprime k n),
    Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (m : ℂ) / (n : ℂ))

private theorem sum_Icc_exp_eq_ite {d : ℕ} (hd : 1 ≤ d) (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 d, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (m : ℂ) / (d : ℂ)) =
      if d ∣ m then (d : ℂ) else 0 := by
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let z : ℂ := Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (d : ℂ))
  have hterm : ∀ k : ℕ,
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (m : ℂ) / (d : ℂ)) = z ^ k := by
    intro k
    rw [← exp_natCast_mul]
    congr 1
    ring
  have hrange : ∑ k ∈ Finset.Icc 1 d, z ^ k = ∑ j ∈ Finset.range d, z ^ (j + 1) := by
    refine Finset.sum_bij (fun k _ ↦ k - 1) (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ h ↦ ?_)
      (fun j hj ↦ ?_) (fun k hk ↦ ?_)
    · rw [Finset.mem_Icc] at hk; exact Finset.mem_range.mpr (by omega)
    · rw [Finset.mem_Icc] at hk₁ hk₂; omega
    · rw [Finset.mem_range] at hj
      exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · rw [Finset.mem_Icc] at hk
      congr 1; omega
  simp_rw [hterm]
  rw [hrange]
  have hzd : z ^ d = 1 := by
    rw [← exp_natCast_mul]
    have harg : (d : ℂ) * (2 * Real.pi * Complex.I * (m : ℂ) / (d : ℂ)) =
        ((m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [Int.cast_natCast]; field_simp [hd0]
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  by_cases hdm : d ∣ m
  · simp only [hdm, ↓reduceIte]
    obtain ⟨q, rfl⟩ := hdm
    have hz1 : z = 1 := by
      have harg : 2 * Real.pi * Complex.I * ((d * q : ℕ) : ℂ) / (d : ℂ) =
          ((q : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        rw [Int.cast_natCast]; push_cast; field_simp [hd0]
      simp only [z, harg, Complex.exp_int_mul_two_pi_mul_I]
    simp [hz1]
  · simp only [hdm, ↓reduceIte]
    have hzne : z ≠ 1 := by
      intro hz1
      rw [Complex.exp_eq_one_iff] at hz1
      obtain ⟨q, hq⟩ := hz1
      have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hmd : (m : ℂ) = (q : ℂ) * (d : ℂ) := by
        have h1 : (2 * Real.pi * Complex.I) * ((m : ℂ) / (d : ℂ)) =
            (2 * Real.pi * Complex.I) * (q : ℂ) := by
          calc (2 * Real.pi * Complex.I) * ((m : ℂ) / (d : ℂ))
              = 2 * Real.pi * Complex.I * (m : ℂ) / (d : ℂ) := by ring
            _ = (q : ℂ) * (2 * Real.pi * Complex.I) := hq
            _ = (2 * Real.pi * Complex.I) * (q : ℂ) := by ring
        have h2 := mul_left_cancel₀ h2pi h1
        exact (div_eq_iff hd0).mp h2
      have hmdZ : (m : ℤ) = q * (d : ℤ) := by exact_mod_cast hmd
      exact hdm (Int.natCast_dvd_natCast.mp ⟨q, by linarith⟩)
    have hgeom : (∑ j ∈ Finset.range d, z ^ (j + 1)) = z * ∑ j ∈ Finset.range d, z ^ j := by
      simp_rw [pow_succ', ← Finset.mul_sum]
    rw [hgeom, geom_sum_eq hzne, hzd, sub_self, zero_div, mul_zero]

private theorem sum_divisors_expPrimSum (m n : ℕ) (hn : 1 ≤ n) :
    ∑ d ∈ n.divisors, expPrimSum m d = ∑ k ∈ Finset.Icc 1 n,
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (m : ℂ) / (n : ℂ)) := by
  have hn0 : n ≠ 0 := by omega
  simp only [expPrimSum]
  have hdisj : (n.divisors : Set ℕ).PairwiseDisjoint
      (fun d ↦ Finset.image (fun j ↦ (n / d) * j)
        ((Finset.Icc 1 d).filter (fun j ↦ Nat.Coprime j d))) := by
    intro d₁ hd₁ d₂ hd₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro k hk₁ hk₂
    obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_image.mp hk₁
    obtain ⟨j₂, hj₂, heq⟩ := Finset.mem_image.mp hk₂
    rw [Finset.mem_filter, Finset.mem_Icc] at hj₁ hj₂
    obtain ⟨hd₁n, _⟩ := Nat.mem_divisors.mp hd₁
    obtain ⟨hd₂n, _⟩ := Nat.mem_divisors.mp hd₂
    have hg₁ : Nat.gcd ((n / d₁) * j₁) n = n / d₁ := by
      have hnd₁ : (n / d₁) * d₁ = n := Nat.div_mul_cancel hd₁n
      calc Nat.gcd ((n / d₁) * j₁) n = Nat.gcd ((n / d₁) * j₁) ((n / d₁) * d₁) := by rw [hnd₁]
        _ = (n / d₁) * Nat.gcd j₁ d₁ := Nat.gcd_mul_left _ _ _
        _ = n / d₁ := by rw [hj₁.2.gcd_eq_one, mul_one]
    have hg₂ : Nat.gcd ((n / d₂) * j₂) n = n / d₂ := by
      have hnd₂ : (n / d₂) * d₂ = n := Nat.div_mul_cancel hd₂n
      calc Nat.gcd ((n / d₂) * j₂) n = Nat.gcd ((n / d₂) * j₂) ((n / d₂) * d₂) := by rw [hnd₂]
        _ = (n / d₂) * Nat.gcd j₂ d₂ := Nat.gcd_mul_left _ _ _
        _ = n / d₂ := by rw [hj₂.2.gcd_eq_one, mul_one]
    have hdiv : n / d₁ = n / d₂ := by rw [← hg₁, ← heq, hg₂]
    have h1 : d₁ * (n / d₁) = d₂ * (n / d₂) := by
      rw [Nat.mul_div_cancel' hd₁n, Nat.mul_div_cancel' hd₂n]
    rw [hdiv] at h1
    have hpos : 0 < n / d₂ := Nat.div_pos (Nat.le_of_dvd (by omega) hd₂n)
      (Nat.pos_of_mem_divisors hd₂)
    exact hne (Nat.eq_of_mul_eq_mul_right hpos h1)
  have hunion : n.divisors.biUnion
      (fun d ↦ Finset.image (fun j ↦ (n / d) * j)
        ((Finset.Icc 1 d).filter (fun j ↦ Nat.Coprime j d))) =
      Finset.Icc 1 n := by
    ext k
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨d, hd, j, ⟨⟨hj1, hjd⟩, _⟩, rfl⟩
      obtain ⟨hdn, _⟩ := Nat.mem_divisors.mp hd
      have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
      have hndpos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdn) hdpos
      refine ⟨Nat.mul_pos hndpos hj1, ?_⟩
      calc (n / d) * j ≤ (n / d) * d := Nat.mul_le_mul_left _ hjd
        _ = n := Nat.div_mul_cancel hdn
    · rintro ⟨hk1, hkn⟩
      set g := Nat.gcd k n
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right k (by omega)
      have hgn : g ∣ n := Nat.gcd_dvd_right k n
      set d := n / g
      have hd_pos : 0 < d := Nat.div_pos (Nat.le_of_dvd (by omega) hgn) hg_pos
      have hd_mem : d ∈ n.divisors := Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hgn, hn0⟩
      have hnd_eq : n / d = g := Nat.div_div_self hgn hn0
      set j := k / g
      have hgj : g * j = k := Nat.mul_div_cancel' (Nat.gcd_dvd_left k n)
      have hj_pos : 1 ≤ j := by
        by_contra h0
        have hj0 : j = 0 := Nat.eq_zero_of_not_pos h0
        rw [hj0, mul_zero] at hgj; omega
      have hj_le : j ≤ d := by
        apply Nat.le_of_mul_le_mul_left _ hg_pos
        rw [hgj, Nat.mul_div_cancel' hgn]; exact hkn
      have hj_cop : Nat.Coprime j d := by
        have hgcd : g * Nat.gcd j d = g * 1 := by
          rw [← Nat.gcd_mul_left, hgj, Nat.mul_div_cancel' hgn, mul_one]
        exact Nat.eq_of_mul_eq_mul_left hg_pos hgcd
      exact ⟨d, hd_mem, j, ⟨⟨hj_pos, hj_le⟩, hj_cop⟩, by rw [hnd_eq, hgj]⟩
  rw [← hunion, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  obtain ⟨hdn, _⟩ := Nat.mem_divisors.mp hd
  have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
  have hndpos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdn) hdpos
  rw [Finset.sum_image (fun _ _ _ _ h ↦ Nat.eq_of_mul_eq_mul_left hndpos h)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hdpos.ne'
  have hnd0 : ((n / d : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hndpos.ne'
  have hcast : ((n / d : ℕ) : ℂ) * (d : ℂ) = (n : ℂ) := by exact_mod_cast Nat.div_mul_cancel hdn
  congr 1
  calc 2 * Real.pi * Complex.I * (j : ℂ) * (m : ℂ) / (d : ℂ)
      = 2 * Real.pi * Complex.I * (((n / d : ℕ) : ℂ) * (j : ℂ)) * (m : ℂ) /
          (((n / d : ℕ) : ℂ) * (d : ℂ)) := by field_simp [hd0, hnd0]
    _ = 2 * Real.pi * Complex.I * (((n / d) * j : ℕ) : ℂ) * (m : ℂ) / (n : ℂ) := by
          push_cast; rw [hcast]

/-- **Kluyver's identity for Ramanujan sums**: for every `n ≥ 1` and `m : ℕ`, the integer-valued
divisor sum `ramanujanSum m n` equals the exponential sum over primitive `n`-th roots of unity. -/
theorem ramanujanSum_eq_sum_exp {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    (ramanujanSum m n : ℂ) =
      ∑ k ∈ (Finset.Icc 1 n).filter (fun k ↦ Nat.Coprime k n),
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (m : ℂ) / (n : ℂ)) := by
  have h1 : ∀ d > 0, d ∈ (n.divisors : Set ℕ) → ∑ a ∈ d.divisors, (ramanujanSum m a : ℂ) =
      ∑ a ∈ d.divisors, expPrimSum m a := by
    intro d _ hd
    have hdpos : 1 ≤ d := Nat.pos_of_mem_divisors (Finset.mem_coe.mp hd)
    rw [← Int.cast_sum, sum_divisors_ramanujanSum, sum_divisors_expPrimSum m d hdpos,
      sum_Icc_exp_eq_ite hdpos m]
    split_ifs <;> simp
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq_on (R := ℂ)
    (f := fun d ↦ (ramanujanSum m d : ℂ)) (g := fun d ↦ ∑ a ∈ d.divisors, expPrimSum m a)
    (s := n.divisors) (fun _ _ hy h ↦ Nat.mem_divisors.mpr
      ⟨dvd_trans hy (Nat.dvd_of_mem_divisors (Finset.mem_coe.mp h)),
        (Nat.mem_divisors.mp (Finset.mem_coe.mp h)).2⟩)).1 h1
  have h2 := hinv n hn (Finset.mem_coe.mpr (Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩))
  have hinv2 := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq_on (R := ℂ)
    (f := expPrimSum m) (g := fun d ↦ ∑ a ∈ d.divisors, expPrimSum m a)
    (s := n.divisors) (fun _ _ hy h ↦ Nat.mem_divisors.mpr
      ⟨dvd_trans hy (Nat.dvd_of_mem_divisors (Finset.mem_coe.mp h)),
        (Nat.mem_divisors.mp (Finset.mem_coe.mp h)).2⟩)).1
    (fun _ _ _ ↦ rfl) n hn (Finset.mem_coe.mpr (Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩))
  exact h2.symm.trans hinv2

/-! ### Magnitude bounds -/

/-- The Ramanujan sum `c_n(m)` satisfies `|c_n(m)| ≤ n` uniformly in `m`. -/
theorem natAbs_ramanujanSum_le_self (m n : ℕ) : (ramanujanSum m n).natAbs ≤ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hnorm : ((ramanujanSum m n).natAbs : ℝ) ≤ (n : ℝ) := by
    have habs : ((ramanujanSum m n).natAbs : ℝ) = ‖(ramanujanSum m n : ℂ)‖ := by
      rw [Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [habs, ramanujanSum_eq_sum_exp hn m]
    refine (norm_sum_le _ _).trans ?_
    have hnorm1 : ∀ k ∈ (Finset.Icc 1 n).filter (fun k ↦ Nat.Coprime k n),
        ‖Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (m : ℂ) / (n : ℂ))‖ = 1 := by
      intro k _
      rw [Complex.norm_exp]
      have harg : 2 * Real.pi * Complex.I * (k : ℂ) * (m : ℂ) / (n : ℂ) =
          ((2 * Real.pi * (k : ℝ) * (m : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.mul_I_re, Complex.ofReal_im, neg_zero, Real.exp_zero]
    rw [Finset.sum_congr rfl hnorm1, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
  exact_mod_cast hnorm

/-- For `m ≥ 1`, `|c_n(m)| ≤ σ_1(m)` uniformly in `n`. -/
theorem natAbs_ramanujanSum_le_sum_divisors {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    (ramanujanSum m n).natAbs ≤ ∑ d ∈ m.divisors, d := by
  rw [ramanujanSum_apply]
  refine (Int.natAbs_sum_le _ _).trans ?_
  calc ∑ d ∈ (Nat.gcd n m).divisors, ((d : ℤ) * (μ (n / d) : ℤ)).natAbs
      ≤ ∑ d ∈ (Nat.gcd n m).divisors, d := by
        refine Finset.sum_le_sum fun d _ ↦ ?_
        rw [Int.natAbs_mul, Int.natAbs_natCast]
        have hmu : (μ (n / d) : ℤ).natAbs ≤ 1 := by
          rcases ArithmeticFunction.moebius_eq_or (n / d) with h | h | h <;> simp [h]
        calc d * (μ (n / d) : ℤ).natAbs ≤ d * 1 := Nat.mul_le_mul_left d hmu
          _ = d := mul_one d
    _ ≤ ∑ d ∈ m.divisors, d :=
        Finset.sum_le_sum_of_subset (Nat.divisors_subset_of_dvd (by omega) (Nat.gcd_dvd_right n m))

/-! ### Dirichlet series identity for `s > 1` -/

/-- **Ramanujan's Dirichlet series identity**: for real `s > 1` and `n ≥ 1`,
`ζ(s) * ∑_{i ≥ 1} c_i(n) / i^s = ∑_{d ∣ n} d^{1 - s}`. -/
theorem hasSum_ramanujanSum_div_rpow {s : ℝ} (hs : 1 < s) {n : ℕ} (hn : 1 ≤ n) :
    HasSum (fun i : ℕ ↦ (ramanujanSum n (i + 1) : ℝ) / ((i + 1 : ℕ) : ℝ) ^ s)
      ((∑ d ∈ n.divisors, (d : ℝ) ^ (1 - s)) / (riemannZeta (s : ℂ)).re) := by
  have hζ_pos : 0 < (riemannZeta (s : ℂ)).re := riemannZeta_re_pos_of_one_lt hs
  have hmoeb : HasSum (fun k : ℕ ↦ (μ (k + 1) : ℝ) / ((k + 1 : ℕ) : ℝ) ^ s)
      ((riemannZeta (s : ℂ)).re)⁻¹ := by
    have hL := _root_.LSeries_one_mul_Lseries_moebius (s := (s : ℂ)) (by simpa using hs)
    rw [_root_.LSeries_one_eq_riemannZeta (by simpa using hs)] at hL
    have hre_prod : (riemannZeta (s : ℂ) * LSeries (fun k ↦ (μ k : ℂ)) (s : ℂ)).re = 1 := by
      simpa using congrArg Complex.re hL
    have hζ_im : (riemannZeta (s : ℂ)).im = 0 := by
      rw [← _root_.LSeries_one_eq_riemannZeta (by simpa using hs), LSeries,
        Complex.im_tsum (_root_.LSeriesSummable_one_iff.mpr (by simpa using hs))]
      have h0 : (fun j : ℕ ↦ (LSeries.term 1 (s : ℂ) j).im) = fun _ ↦ (0 : ℝ) := by
        funext j
        rcases Nat.eq_zero_or_pos j with rfl | hj
        · simp
        · simp only [LSeries.term_of_ne_zero hj.ne', Pi.one_apply]
          have hcpow : ((j : ℂ) ^ (s : ℂ)) = (((j : ℝ) ^ s : ℝ) : ℂ) := by
            rw [← Complex.ofReal_natCast, Complex.ofReal_cpow (by positivity)]
          rw [hcpow, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_im]
      rw [h0, tsum_zero]
    rw [Complex.mul_re, hζ_im, zero_mul, sub_zero] at hre_prod
    have hL_re : (LSeries (fun k ↦ (μ k : ℂ)) (s : ℂ)).re = ((riemannZeta (s : ℂ)).re)⁻¹ :=
      eq_inv_of_mul_eq_one_right hre_prod
    have hsumC := ((ArithmeticFunction.LSeriesSummable_moebius_iff (s := (s : ℂ))).mpr
      (by simpa using hs)).hasSum
    have hsumR := Complex.reCLM.hasSum hsumC
    rw [← hasSum_nat_add_iff' 1] at hsumR
    simp only [Finset.sum_range_one, LSeries.term_zero, Complex.reCLM_apply,
      LSeries.term_of_ne_zero (Nat.succ_ne_zero _)] at hsumR
    change HasSum (fun k ↦ ((μ (k + 1) : ℂ) / ((k + 1 : ℕ) : ℂ) ^ (s : ℂ)).re)
      ((LSeries (fun k ↦ (μ k : ℂ)) (s : ℂ)).re - 0) at hsumR
    rw [hL_re, sub_zero] at hsumR
    refine hsumR.congr_fun fun k ↦ ?_
    have hcpow : (((k + 1 : ℕ) : ℂ) ^ (s : ℂ)) = ((((k + 1 : ℕ) : ℝ) ^ s : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, Complex.ofReal_cpow (by positivity)]
    rw [hcpow, ← Complex.ofReal_intCast, ← Complex.ofReal_div, Complex.ofReal_re]
  have hfinite : HasSum
      (fun i : ℕ ↦ ∑ d ∈ n.divisors,
        if d ∣ i + 1 then (d : ℝ) ^ (1 - s) * ((μ ((i + 1) / d) : ℝ) / (((i + 1) / d : ℕ) : ℝ) ^ s)
        else 0)
      (∑ d ∈ n.divisors, (d : ℝ) ^ (1 - s) * ((riemannZeta (s : ℂ)).re)⁻¹) := by
    refine hasSum_sum fun d hd ↦ ?_
    have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
    have hshift : HasSum
        (fun k : ℕ ↦ (d : ℝ) ^ (1 - s) * ((μ (k + 1) : ℝ) / ((k + 1 : ℕ) : ℝ) ^ s))
        ((d : ℝ) ^ (1 - s) * ((riemannZeta (s : ℂ)).re)⁻¹) :=
      hmoeb.mul_left _
    have hinj : Function.Injective (fun k : ℕ ↦ d * (k + 1) - 1) := by
      intro a b hab
      dsimp only at hab
      have ha1 : 1 ≤ d * (a + 1) := Nat.mul_pos hdpos (Nat.succ_pos a)
      have hb1 : 1 ≤ d * (b + 1) := Nat.mul_pos hdpos (Nat.succ_pos b)
      have hmul : d * (a + 1) = d * (b + 1) := by omega
      exact Nat.succ_inj.mp (Nat.eq_of_mul_eq_mul_left hdpos hmul)
    refine (hinj.hasSum_iff ?_).mp ?_
    · intro i hi
      by_cases hdi : d ∣ i + 1
      · obtain ⟨q, hq⟩ := hdi
        have hqpos : 1 ≤ q := by
          by_contra h0
          have hq0 : q = 0 := Nat.eq_zero_of_not_pos h0
          rw [hq0, mul_zero] at hq; omega
        have hsub : d * (q - 1 + 1) - 1 = i := by
          rw [Nat.sub_add_cancel hqpos, ← hq]; omega
        exact absurd ⟨q - 1, hsub⟩ hi
      · simp [hdi]
    · refine hshift.congr_fun fun k ↦ ?_
      have hk1 : d * (k + 1) - 1 + 1 = d * (k + 1) := by
        have : 1 ≤ d * (k + 1) := Nat.mul_pos hdpos (Nat.succ_pos k)
        omega
      dsimp only [Function.comp_apply]
      simp [hk1, Nat.mul_div_cancel_left _ hdpos]
  rw [← Finset.sum_mul, ← div_eq_mul_inv] at hfinite
  refine hfinite.congr_fun fun i ↦ ?_
  rw [ramanujanSum_apply, Int.cast_sum, Finset.sum_div]
  have hfilter : ∑ d ∈ (Nat.gcd (i + 1) n).divisors,
      (((d : ℤ) * (μ ((i + 1) / d) : ℤ) : ℤ) : ℝ) / ((i + 1 : ℕ) : ℝ) ^ s =
      ∑ d ∈ n.divisors, if d ∣ i + 1 then
        (d : ℝ) ^ (1 - s) * ((μ ((i + 1) / d) : ℝ) / (((i + 1) / d : ℕ) : ℝ) ^ s) else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun d hd ↦ ?_
    · ext d
      simp only [Nat.mem_divisors, Finset.mem_filter]
      constructor
      · rintro ⟨hdg, _⟩
        exact ⟨⟨dvd_trans hdg (Nat.gcd_dvd_right _ _), by omega⟩,
          dvd_trans hdg (Nat.gcd_dvd_left _ _)⟩
      · rintro ⟨⟨hdn, _⟩, hdi⟩
        exact ⟨Nat.dvd_gcd hdi hdn, Nat.gcd_ne_zero_left (Nat.succ_ne_zero i)⟩
    · have hdn : d ∈ n.divisors := (Finset.mem_filter.mp hd).1
      have hdi : d ∣ i + 1 := (Finset.mem_filter.mp hd).2
      have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_mem_divisors hdn)
      have hqpos : (0 : ℝ) < ((i + 1) / d : ℕ) :=
        Nat.cast_pos.mpr (Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos i) hdi)
          (Nat.pos_of_mem_divisors hdn))
      have hmul : ((i + 1 : ℕ) : ℝ) = (d : ℝ) * (((i + 1) / d : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mul_div_cancel' hdi).symm
      rw [Int.cast_mul, Int.cast_natCast, hmul, Real.mul_rpow hdpos.le hqpos.le,
        Real.rpow_sub hdpos, Real.rpow_one]
      field_simp [hdpos.ne', (Real.rpow_pos_of_pos hdpos s).ne',
        (Real.rpow_pos_of_pos hqpos s).ne']
  exact hfilter

/-- Product form of Ramanujan's Dirichlet series identity for `s > 1` and `n ≥ 1`. -/
theorem riemannZeta_re_mul_tsum_ramanujanSum_div_rpow {s : ℝ} (hs : 1 < s) {n : ℕ} (hn : 1 ≤ n) :
    (riemannZeta (s : ℂ)).re *
      (∑' i : ℕ, (ramanujanSum n (i + 1) : ℝ) / ((i + 1 : ℕ) : ℝ) ^ s) =
      ∑ d ∈ n.divisors, (d : ℝ) ^ (1 - s) := by
  rw [(hasSum_ramanujanSum_div_rpow hs hn).tsum_eq]
  exact mul_div_cancel₀ _ (riemannZeta_re_pos_of_one_lt hs).ne'

/-! ### Partial-sum identities and PNT-equivalent Möbius series -/

/-- Elementary Mertens-type uniform bound: `|∑_{k=1}^N μ(k) / k| ≤ 2` for every `N : ℕ`. -/
theorem abs_sum_Icc_moebius_div_le_two (N : ℕ) :
    |∑ k ∈ Finset.Icc 1 N, (μ k : ℝ) / (k : ℝ)| ≤ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hfloor : ∑ k ∈ Finset.Icc 1 N, (μ k : ℝ) * ((N / k : ℕ) : ℝ) = 1 := by
    have hZ : ∑ k ∈ Finset.Icc 1 N, (μ k : ℤ) * ((N / k : ℕ) : ℤ) = 1 := by
      have hcard : ∀ k ∈ Finset.Icc 1 N,
          ((Finset.Icc 1 N).filter (fun m ↦ k ∣ m)).card = N / k := by
        intro k hk
        rw [Finset.mem_Icc] at hk
        have hkpos : 0 < k := by omega
        have h1 : ((Finset.Icc 1 (N / k)).card) =
            ((Finset.Icc 1 N).filter (fun m ↦ k ∣ m)).card := by
          refine Finset.card_bij (fun j _ ↦ k * j) (fun j hj ↦ ?_)
            (fun _ _ _ _ h ↦ Nat.eq_of_mul_eq_mul_left hkpos h) (fun m hm ↦ ?_)
          · rw [Finset.mem_Icc] at hj
            rw [Finset.mem_filter, Finset.mem_Icc]
            refine ⟨⟨Nat.mul_pos hkpos hj.1, ?_⟩, dvd_mul_right k j⟩
            calc k * j ≤ k * (N / k) := Nat.mul_le_mul_left k hj.2
              _ ≤ N := Nat.mul_div_le N k
          · rw [Finset.mem_filter, Finset.mem_Icc] at hm
            obtain ⟨j, rfl⟩ := hm.2
            refine ⟨j, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
            · by_contra h0
              have hj0 : j = 0 := Nat.eq_zero_of_not_pos h0
              rw [hj0, mul_zero] at hm; omega
            · exact (Nat.le_div_iff_mul_le hkpos).mpr (by linarith [hm.1.2])
        simp only [Nat.card_Icc, Nat.add_sub_cancel] at h1
        exact h1.symm
      calc ∑ k ∈ Finset.Icc 1 N, (μ k : ℤ) * ((N / k : ℕ) : ℤ)
          = ∑ k ∈ Finset.Icc 1 N,
              ∑ m ∈ (Finset.Icc 1 N).filter (fun m ↦ k ∣ m), (μ k : ℤ) := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            rw [Finset.sum_const, nsmul_eq_mul, hcard k hk, mul_comm]
        _ = ∑ m ∈ Finset.Icc 1 N, ∑ k ∈ (Finset.Icc 1 N).filter (fun k ↦ k ∣ m), (μ k : ℤ) := by
            simp_rw [Finset.sum_filter]
            exact Finset.sum_comm
        _ = ∑ m ∈ Finset.Icc 1 N, ∑ k ∈ m.divisors, (μ k : ℤ) := by
            refine Finset.sum_congr rfl fun m hm ↦ ?_
            rw [Finset.mem_Icc] at hm
            refine Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext k
            simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
            refine ⟨fun ⟨_, hkm⟩ ↦ ⟨hkm, by omega⟩, fun ⟨hkm, _⟩ ↦ ⟨⟨?_, ?_⟩, hkm⟩⟩
            · exact Nat.pos_of_dvd_of_pos hkm (by omega)
            · exact (Nat.le_of_dvd (by omega) hkm).trans hm.2
        _ = ∑ m ∈ Finset.Icc 1 N, (if m = 1 then (1 : ℤ) else 0) := by
            refine Finset.sum_congr rfl fun m hm ↦ ?_
            rw [Finset.mem_Icc] at hm
            by_cases hm1 : m = 1
            · subst hm1; simp
            · rw [ite_eq_right]
              · have hconv := congrArg (fun f : ArithmeticFunction ℤ ↦ f m)
                  (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℤ))
                rw [ArithmeticFunction.one_apply_ne hm1, ArithmeticFunction.mul_apply] at hconv
                simp only [sum_divisorsAntidiagonal_eq] at hconv
                refine Eq.trans ?_ hconv
                refine Finset.sum_congr rfl fun k hk ↦ ?_
                have hdiv0 : m / k ≠ 0 :=
                  (Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hk))
                    (Nat.pos_of_mem_divisors hk)).ne'
                simp [hdiv0]
              · intro h; exact absurd h hm1
        _ = 1 := by
            rw [Finset.sum_ite_eq' (Finset.Icc 1 N) 1 (fun _ ↦ (1 : ℤ))]
            simp [Finset.mem_Icc]; omega
    have hcast : ((∑ k ∈ Finset.Icc 1 N, (μ k : ℤ) * ((N / k : ℕ) : ℤ) : ℤ) : ℝ) = (1 : ℝ) := by
      rw [hZ, Int.cast_one]
    simpa only [Int.cast_sum, Int.cast_mul, Int.cast_natCast] using hcast
  have hdiff : |(N : ℝ) * (∑ k ∈ Finset.Icc 1 N, (μ k : ℝ) / (k : ℝ)) - 1| ≤ (N : ℝ) := by
    rw [← hfloor, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k ∈ Finset.Icc 1 N, |(N : ℝ) * ((μ k : ℝ) / (k : ℝ)) - (μ k : ℝ) * ((N / k : ℕ) : ℝ)|
        ≤ ∑ _k ∈ Finset.Icc 1 N, (1 : ℝ) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [Finset.mem_Icc] at hk
          have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
          have hfac : (N : ℝ) * ((μ k : ℝ) / (k : ℝ)) - (μ k : ℝ) * ((N / k : ℕ) : ℝ) =
              (μ k : ℝ) * ((N : ℝ) / (k : ℝ) - ((N / k : ℕ) : ℝ)) := by ring
          rw [hfac, abs_mul]
          have hmu1 : |(μ k : ℝ)| ≤ 1 := by
            rcases ArithmeticFunction.moebius_eq_or k with h | h | h <;> simp [h]
          have hrem0 : 0 ≤ (N : ℝ) / (k : ℝ) - ((N / k : ℕ) : ℝ) :=
            sub_nonneg.mpr Nat.cast_div_le
          have hrem1 : (N : ℝ) / (k : ℝ) - ((N / k : ℕ) : ℝ) ≤ 1 := by
            rw [sub_le_iff_le_add, div_le_iff₀ hkpos]
            have hlt : N < N / k * k + k := Nat.lt_div_mul_add (by omega : 0 < k)
            have hltR : (N : ℝ) ≤ ((N / k * k + k : ℕ) : ℝ) := Nat.cast_le.mpr hlt.le
            push_cast at hltR
            linarith
          calc |(μ k : ℝ)| * |(N : ℝ) / (k : ℝ) - ((N / k : ℕ) : ℝ)|
              ≤ 1 * 1 := mul_le_mul hmu1 (by rwa [abs_of_nonneg hrem0]) (abs_nonneg _) zero_le_one
            _ = 1 := mul_one 1
      _ = (N : ℝ) := by simp
  have hmul_le : (N : ℝ) * |∑ k ∈ Finset.Icc 1 N, (μ k : ℝ) / (k : ℝ)| ≤ 2 * (N : ℝ) := by
    have htri : (N : ℝ) * |∑ k ∈ Finset.Icc 1 N, (μ k : ℝ) / (k : ℝ)| ≤
        |(N : ℝ) * (∑ k ∈ Finset.Icc 1 N, (μ k : ℝ) / (k : ℝ)) - 1| + 1 := by
      have h1 := abs_add_le ((N : ℝ) * (∑ k ∈ Finset.Icc 1 N, (μ k : ℝ) / (k : ℝ)) - 1) 1
      rw [sub_add_cancel, abs_mul, abs_of_pos hNpos, abs_one] at h1
      exact h1
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
    linarith
  have hdiv := (le_div_iff₀' hNpos).mpr hmul_le
  rwa [mul_div_cancel_right₀ _ hNpos.ne'] at hdiv

/-- Exact finite rearrangement of `∑_{n=1}^N c_n(m) / n` in terms of Möbius partial sums. -/
theorem sum_Icc_ramanujanSum_div_eq {m : ℕ} (hm : 1 ≤ m) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (ramanujanSum m n : ℝ) / (n : ℝ) =
      ∑ d ∈ m.divisors, ∑ k ∈ Finset.Icc 1 (N / d), (μ k : ℝ) / (k : ℝ) := by
  have hm0 : m ≠ 0 := by omega
  have hrew : ∀ n ∈ Finset.Icc 1 N,
      (ramanujanSum m n : ℝ) / (n : ℝ) =
        ∑ d ∈ m.divisors, if d ∣ n then (μ (n / d) : ℝ) / ((n / d : ℕ) : ℝ) else 0 := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    rw [ramanujanSum_apply, Int.cast_sum, Finset.sum_div, ← Finset.sum_filter]
    refine Finset.sum_bij (fun d _ ↦ d) (fun d hd ↦ ?_) (fun _ _ _ _ h ↦ h) (fun d hd ↦ ?_)
      (fun d hd ↦ ?_)
    · rw [Finset.mem_filter]
      exact ⟨Nat.divisors_subset_of_dvd hm0 (Nat.gcd_dvd_right n m) hd,
        dvd_trans (Nat.dvd_of_mem_divisors hd) (Nat.gcd_dvd_left n m)⟩
    · obtain ⟨hdm, hdn⟩ := Finset.mem_filter.mp hd
      exact ⟨d, Nat.mem_divisors.mpr ⟨Nat.dvd_gcd hdn (Nat.dvd_of_mem_divisors hdm),
        Nat.gcd_ne_zero_left (by omega)⟩, rfl⟩
    · have hdn : d ∣ n := dvd_trans (Nat.dvd_of_mem_divisors hd) (Nat.gcd_dvd_left n m)
      have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_mem_divisors hd)
      have hqpos : (0 : ℝ) < ((n / d : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (Nat.div_pos (Nat.le_of_dvd (by omega) hdn)
          (Nat.pos_of_mem_divisors hd))
      have hmul : (n : ℝ) = (d : ℝ) * ((n / d : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mul_div_cancel' hdn).symm
      rw [Int.cast_mul, Int.cast_natCast, hmul]
      field_simp [hdpos.ne', hqpos.ne']
  rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun k _ ↦ d * k) (fun k hk ↦ ?_)
    (fun _ _ _ _ h ↦ Nat.eq_of_mul_eq_mul_left hdpos h) (fun n hn ↦ ?_) (fun k _ ↦ ?_)
  · rw [Finset.mem_Icc] at hk
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨Nat.mul_pos hdpos hk.1, ?_⟩, dvd_mul_right d k⟩
    calc d * k ≤ d * (N / d) := Nat.mul_le_mul_left d hk.2
      _ ≤ N := Nat.mul_div_le N d
  · rw [Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨k, rfl⟩ := hn.2
    refine ⟨k, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
    · by_contra h0
      have hk0 : k = 0 := Nat.eq_zero_of_not_pos h0
      rw [hk0, mul_zero] at hn; omega
    · exact (Nat.le_div_iff_mul_le hdpos).mpr (by linarith [hn.1.2])
  · simp [Nat.mul_div_cancel_left _ hdpos]

/-- Exact finite rearrangement of `∑_{i=0}^M (-1)^i c_{2i+1}(n) / (2i+1)` via Kluyver's formula
and the complete multiplicativity of `i ↦ (-1)^i` on odd integers `2i + 1`. -/
theorem sum_range_alternating_odd_ramanujanSum_div_eq {n : ℕ} (hn : 1 ≤ n) (M : ℕ) :
    ∑ i ∈ Finset.range (M + 1), (-1 : ℝ) ^ i * (ramanujanSum n (2 * i + 1) : ℝ) / (2 * i + 1 : ℝ) =
      ∑ d ∈ n.divisors.filter Odd, (-1 : ℝ) ^ ((d - 1) / 2) *
        ∑ j ∈ (Finset.range (M + 1)).filter (fun j ↦ (2 * j + 1) * d ≤ 2 * M + 1),
          (-1 : ℝ) ^ j * (μ (2 * j + 1) : ℝ) / (2 * j + 1 : ℝ) := by
  have hn0 : n ≠ 0 := by omega
  have hrew : ∀ i ∈ Finset.range (M + 1),
      (-1 : ℝ) ^ i * (ramanujanSum n (2 * i + 1) : ℝ) / (2 * i + 1 : ℝ) =
        ∑ d ∈ n.divisors.filter Odd,
          if d ∣ 2 * i + 1 then
            (-1 : ℝ) ^ ((d - 1) / 2) *
              ((-1 : ℝ) ^ (((2 * i + 1) / d - 1) / 2) *
                (μ ((2 * i + 1) / d) : ℝ) / (((2 * i + 1) / d : ℕ) : ℝ))
          else 0 := by
    intro i _
    rw [ramanujanSum_apply, Int.cast_sum, Finset.mul_sum, Finset.sum_div, ← Finset.sum_filter]
    refine Finset.sum_bij (fun d _ ↦ d) (fun d hd ↦ ?_) (fun _ _ _ _ h ↦ h) (fun d hd ↦ ?_)
      (fun d hd ↦ ?_)
    · rw [Finset.mem_filter, Finset.mem_filter]
      have hd1 : d ∣ 2 * i + 1 := dvd_trans (Nat.dvd_of_mem_divisors hd) (Nat.gcd_dvd_left _ _)
      have hdodd : Odd d := (Nat.odd_iff.mpr (by omega : (2 * i + 1) % 2 = 1)).of_dvd_nat hd1
      exact ⟨⟨Nat.divisors_subset_of_dvd hn0 (Nat.gcd_dvd_right _ _) hd, hdodd⟩, hd1⟩
    · obtain ⟨hdn_odd, hd1⟩ := Finset.mem_filter.mp hd
      have hdn : d ∈ n.divisors := (Finset.mem_filter.mp hdn_odd).1
      exact ⟨d, Nat.mem_divisors.mpr ⟨Nat.dvd_gcd hd1 (Nat.dvd_of_mem_divisors hdn),
        Nat.gcd_ne_zero_left (by omega)⟩, rfl⟩
    · have hd1 : d ∣ 2 * i + 1 := dvd_trans (Nat.dvd_of_mem_divisors hd) (Nat.gcd_dvd_left _ _)
      have hdodd : Odd d := (Nat.odd_iff.mpr (by omega : (2 * i + 1) % 2 = 1)).of_dvd_nat hd1
      set q := (2 * i + 1) / d
      have hdq : d * q = 2 * i + 1 := Nat.mul_div_cancel' hd1
      have hqodd : Odd q := (Nat.odd_iff.mpr (by omega : (2 * i + 1) % 2 = 1)).of_dvd_nat
        ⟨d, by linarith⟩
      obtain ⟨a, ha⟩ := hdodd
      obtain ⟨b, hb⟩ := hqodd
      have hi_eq : i = 2 * (a * b) + (a + b) := by
        have hmul_ab : (2 * a + 1) * (2 * b + 1) = 2 * (2 * (a * b) + (a + b)) + 1 := by ring
        nlinarith
      have hsign : (-1 : ℝ) ^ i = (-1 : ℝ) ^ ((d - 1) / 2) * (-1 : ℝ) ^ ((q - 1) / 2) := by
        rw [hi_eq, pow_add, pow_mul, show ((-1 : ℝ) ^ 2) = 1 by norm_num, one_pow, one_mul,
          pow_add, show (d - 1) / 2 = a by omega, show (q - 1) / 2 = b by omega]
      have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_mem_divisors hd)
      have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.div_pos (Nat.le_of_dvd (by omega) hd1)
        (Nat.pos_of_mem_divisors hd))
      have hmul : ((2 * i + 1 : ℕ) : ℝ) = (d : ℝ) * (q : ℝ) := by exact_mod_cast hdq.symm
      rw [Int.cast_mul, Int.cast_natCast,
        show 2 * (i : ℝ) + 1 = ((2 * i + 1 : ℕ) : ℝ) by push_cast; ring, hmul, hsign]
      field_simp [hdpos.ne', hqpos.ne']
  rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [Finset.mem_filter] at hd
  obtain ⟨a, ha⟩ := hd.2
  have hdpos : 0 < d := by omega
  rw [← Finset.sum_filter, Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun j _ ↦ j * d + a) (fun j hj ↦ ?_)
    (fun j₁ _ j₂ _ h ↦ Nat.eq_of_mul_eq_mul_right hdpos (by omega))
    (fun i hi ↦ ?_) (fun j _ ↦ ?_)
  · rw [Finset.mem_filter, Finset.mem_range] at hj
    rw [Finset.mem_filter, Finset.mem_range]
    have hprod : 2 * (j * d + a) + 1 = (2 * j + 1) * d := by
      calc 2 * (j * d + a) + 1 = 2 * j * d + (2 * a + 1) := by ring
        _ = 2 * j * d + d := by rw [ha]
        _ = (2 * j + 1) * d := by ring
    refine ⟨?_, ⟨2 * j + 1, by linarith⟩⟩
    have h1 : (2 * j + 1) * 1 ≤ (2 * j + 1) * d := Nat.mul_le_mul_left _ hdpos
    nlinarith
  · rw [Finset.mem_filter, Finset.mem_range] at hi
    obtain ⟨q, hq⟩ := hi.2
    have hqodd : Odd q := (Nat.odd_iff.mpr (by omega : (2 * i + 1) % 2 = 1)).of_dvd_nat
      ⟨d, by linarith⟩
    obtain ⟨j, rfl⟩ := hqodd
    have hprod : (2 * j + 1) * d = 2 * (j * d + a) + 1 := by
      calc (2 * j + 1) * d = 2 * j * d + d := by ring
        _ = 2 * j * d + (2 * a + 1) := by rw [ha]
        _ = 2 * (j * d + a) + 1 := by ring
    have hj_le : j ≤ M := by
      have h1 : 2 * j + 1 ≤ (2 * j + 1) * d := Nat.le_mul_of_pos_right _ hdpos
      nlinarith
    have hjd : (2 * j + 1) * d ≤ 2 * M + 1 := by linarith
    refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hjd⟩, by linarith⟩
  · have hprod : 2 * (j * d + a) + 1 = (2 * j + 1) * d := by
      calc 2 * (j * d + a) + 1 = 2 * j * d + (2 * a + 1) := by ring
        _ = 2 * j * d + d := by rw [ha]
        _ = (2 * j + 1) * d := by ring
    have hdiv : (2 * (j * d + a) + 1) / d = 2 * j + 1 := by
      rw [hprod, Nat.mul_div_cancel _ hdpos]
    rw [hdiv, show (2 * j + 1 - 1) / 2 = j by omega,
      show ((2 * j + 1 : ℕ) : ℝ) = 2 * (j : ℝ) + 1 by push_cast; ring]

/-- Uniform bound `|∑_{n=1}^N c_n(m) / n| ≤ 2 d(m)` for every `m ≥ 1` and `N : ℕ`. -/
theorem abs_sum_Icc_ramanujanSum_div_le {m : ℕ} (hm : 1 ≤ m) (N : ℕ) :
    |∑ n ∈ Finset.Icc 1 N, (ramanujanSum m n : ℝ) / (n : ℝ)| ≤ 2 * (m.divisors.card : ℝ) := by
  rw [sum_Icc_ramanujanSum_div_eq hm N]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ d ∈ m.divisors, |∑ k ∈ Finset.Icc 1 (N / d), (μ k : ℝ) / (k : ℝ)|
      ≤ ∑ _d ∈ m.divisors, (2 : ℝ) :=
        Finset.sum_le_sum fun d _ ↦ abs_sum_Icc_moebius_div_le_two (N / d)
    _ = 2 * (m.divisors.card : ℝ) := by simp [mul_comm]

/-- **Euler–Landau Möbius reciprocal convergence predicate** (equivalent to the Prime Number
Theorem; Euler 1748, von Mangoldt 1897, Landau 1899): the partial sums `∑_{k=1}^N μ(k) / k`
converge to `0` as `N → ∞`. -/
@[expose] def MoebiusReciprocalSumZero : Prop :=
  Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N, (μ k : ℝ) / (k : ℝ)) atTop (𝓝 0)

/-- Definitional unfolding lemma for `ArithmeticFunction.MoebiusReciprocalSumZero`. -/
theorem MoebiusReciprocalSumZero_def :
    MoebiusReciprocalSumZero =
      Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N, (μ k : ℝ) / (k : ℝ)) atTop (𝓝 0) := rfl

/-- **Modulo-4 alternating Möbius reciprocal convergence predicate** (equivalent to the Prime
Number Theorem in arithmetic progressions modulo `4`; Landau 1899): the odd-indexed alternating
partial sums `∑_{j=0}^J (-1)^j μ(2j + 1) / (2j + 1)` converge to `4 / π` as `J → ∞`. -/
@[expose] def OddMoebiusAlternatingReciprocalSumEq : Prop :=
  Tendsto (fun J : ℕ ↦ ∑ j ∈ Finset.range (J + 1),
    (-1 : ℝ) ^ j * (μ (2 * j + 1) : ℝ) / (2 * j + 1 : ℝ)) atTop (𝓝 (4 / Real.pi))

/-- Definitional unfolding lemma for `ArithmeticFunction.OddMoebiusAlternatingReciprocalSumEq`. -/
theorem OddMoebiusAlternatingReciprocalSumEq_def :
    OddMoebiusAlternatingReciprocalSumEq =
      Tendsto (fun J : ℕ ↦ ∑ j ∈ Finset.range (J + 1),
        (-1 : ℝ) ^ j * (μ (2 * j + 1) : ℝ) / (2 * j + 1 : ℝ)) atTop (𝓝 (4 / Real.pi)) := rfl

private theorem tendsto_div_const_atTop {d : ℕ} (hd : 0 < d) :
    Tendsto (fun N : ℕ ↦ N / d) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro B
  refine ⟨B * d, fun N hN ↦ (Nat.le_div_iff_mul_le hd).mpr hN⟩

/-- **Equivalence with Ramanujan's vanishing identity**: `∑_{k=1}^∞ μ(k) / k = 0` holds if and
only if `∑_{n=1}^∞ c_n(m) / n = 0` for every integer `m ≥ 1`. -/
theorem moebiusReciprocalSumZero_iff_forall_ramanujanSum_tendsto :
    MoebiusReciprocalSumZero ↔
      ∀ m : ℕ, 1 ≤ m →
        Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, (ramanujanSum m n : ℝ) / (n : ℝ))
          atTop (𝓝 0) := by
  constructor
  · intro hPNT m hm
    have hrew : (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, (ramanujanSum m n : ℝ) / (n : ℝ)) =
        fun N : ℕ ↦ ∑ d ∈ m.divisors, ∑ k ∈ Finset.Icc 1 (N / d), (μ k : ℝ) / (k : ℝ) :=
      funext (sum_Icc_ramanujanSum_div_eq hm)
    rw [hrew]
    have hdiv : ∀ d ∈ m.divisors,
        Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 (N / d), (μ k : ℝ) / (k : ℝ)) atTop (𝓝 0) :=
      fun d hd ↦ hPNT.comp (tendsto_div_const_atTop (Nat.pos_of_mem_divisors hd))
    suffices ∀ s : Finset ℕ,
        (∀ d ∈ s, Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 (N / d), (μ k : ℝ) / (k : ℝ))
          atTop (𝓝 0)) →
        Tendsto (fun N : ℕ ↦ ∑ d ∈ s, ∑ k ∈ Finset.Icc 1 (N / d), (μ k : ℝ) / (k : ℝ))
          atTop (𝓝 0) from this m.divisors hdiv
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | @insert d s hd ih =>
      intro hs
      simp only [Finset.sum_insert hd]
      simpa using (hs d (Finset.mem_insert_self d s)).add
        (ih fun x hx ↦ hs x (Finset.mem_insert_of_mem hx))
  · intro hRam
    have h1 := hRam 1 le_rfl
    simpa [MoebiusReciprocalSumZero_def] using h1

private theorem oddFilter_eq_range (M d : ℕ) (hd : Odd d) :
    (Finset.range (M + 1)).filter (fun j ↦ (2 * j + 1) * d ≤ 2 * M + 1) =
      Finset.range (((2 * M + 1) / d + 1) / 2) := by
  obtain ⟨a, ha⟩ := hd
  have hdpos : 0 < d := by omega
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨_, hle⟩
    have hdiv : 2 * j + 1 ≤ (2 * M + 1) / d := (Nat.le_div_iff_mul_le hdpos).mpr hle
    omega
  · intro hlt
    have hdiv : 2 * j + 1 ≤ (2 * M + 1) / d := by omega
    have hle : (2 * j + 1) * d ≤ 2 * M + 1 := (Nat.le_div_iff_mul_le hdpos).mp hdiv
    have hjM : j ≤ M := by
      have : 2 * j + 1 ≤ (2 * j + 1) * d := Nat.le_mul_of_pos_right _ hdpos
      omega
    exact ⟨by omega, hle⟩

private theorem tendsto_oddHalfDiv_atTop {d : ℕ} (hd : 0 < d) :
    Tendsto (fun M : ℕ ↦ ((2 * M + 1) / d + 1) / 2) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro B
  refine ⟨B * d, fun M hM ↦ ?_⟩
  have h1 : 2 * B ≤ (2 * M + 1) / d := by
    refine (Nat.le_div_iff_mul_le hd).mpr ?_
    calc 2 * B * d = 2 * (B * d) := by ring
      _ ≤ 2 * M + 1 := by omega
  omega

/-- **Modulo-4 equivalence with Ramanujan's two-squares sum**:
`∑_{j=0}^∞ (-1)^j μ(2j + 1) / (2j + 1) = 4 / π` holds if and only if for every `n ≥ 1`,
`∑_{i=0}^∞ (-1)^i c_{2i+1}(n) / (2i + 1) = (4 / π) ∑_{d ∣ n, d odd} (-1)^{(d-1)/2}`. -/
theorem oddMoebiusAlternatingReciprocalSumEq_iff_forall_ramanujanSum_tendsto :
    OddMoebiusAlternatingReciprocalSumEq ↔
      ∀ n : ℕ, 1 ≤ n →
        Tendsto (fun M : ℕ ↦ ∑ i ∈ Finset.range (M + 1),
            (-1 : ℝ) ^ i * (ramanujanSum n (2 * i + 1) : ℝ) / (2 * i + 1 : ℝ))
          atTop (𝓝 ((∑ d ∈ n.divisors.filter Odd, (-1 : ℝ) ^ ((d - 1) / 2)) * (4 / Real.pi))) := by
  constructor
  · intro hMod4 n hn
    have hrange : Tendsto (fun K : ℕ ↦ ∑ j ∈ Finset.range K,
          (-1 : ℝ) ^ j * (μ (2 * j + 1) : ℝ) / (2 * j + 1 : ℝ)) atTop (𝓝 (4 / Real.pi)) := by
      rw [OddMoebiusAlternatingReciprocalSumEq_def, tendsto_atTop'] at hMod4
      rw [tendsto_atTop']
      intro s hs
      obtain ⟨N₀, hN₀⟩ := hMod4 s hs
      refine ⟨N₀ + 1, fun K hK ↦ ?_⟩
      obtain ⟨J, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
      exact hN₀ J (by omega)
    have hrew : (fun M : ℕ ↦ ∑ i ∈ Finset.range (M + 1),
          (-1 : ℝ) ^ i * (ramanujanSum n (2 * i + 1) : ℝ) / (2 * i + 1 : ℝ)) =
        fun M : ℕ ↦ ∑ d ∈ n.divisors.filter Odd, (-1 : ℝ) ^ ((d - 1) / 2) *
          ∑ j ∈ Finset.range (((2 * M + 1) / d + 1) / 2),
            (-1 : ℝ) ^ j * (μ (2 * j + 1) : ℝ) / (2 * j + 1 : ℝ) := by
      funext M
      rw [sum_range_alternating_odd_ramanujanSum_div_eq hn M]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      rw [oddFilter_eq_range M d (Finset.mem_filter.mp hd).2]
    rw [hrew, Finset.sum_mul]
    have hterm : ∀ d ∈ n.divisors.filter Odd,
        Tendsto (fun M : ℕ ↦ (-1 : ℝ) ^ ((d - 1) / 2) *
            ∑ j ∈ Finset.range (((2 * M + 1) / d + 1) / 2),
              (-1 : ℝ) ^ j * (μ (2 * j + 1) : ℝ) / (2 * j + 1 : ℝ))
          atTop (𝓝 ((-1 : ℝ) ^ ((d - 1) / 2) * (4 / Real.pi))) := by
      intro d hd
      have hdpos : 0 < d := (Finset.mem_filter.mp hd).2.pos
      exact (hrange.comp (tendsto_oddHalfDiv_atTop hdpos)).const_mul _
    suffices ∀ s : Finset ℕ,
        (∀ d ∈ s, Tendsto (fun M : ℕ ↦ (-1 : ℝ) ^ ((d - 1) / 2) *
            ∑ j ∈ Finset.range (((2 * M + 1) / d + 1) / 2),
              (-1 : ℝ) ^ j * (μ (2 * j + 1) : ℝ) / (2 * j + 1 : ℝ))
          atTop (𝓝 ((-1 : ℝ) ^ ((d - 1) / 2) * (4 / Real.pi)))) →
        Tendsto (fun M : ℕ ↦ ∑ d ∈ s, (-1 : ℝ) ^ ((d - 1) / 2) *
            ∑ j ∈ Finset.range (((2 * M + 1) / d + 1) / 2),
              (-1 : ℝ) ^ j * (μ (2 * j + 1) : ℝ) / (2 * j + 1 : ℝ))
          atTop (𝓝 (∑ d ∈ s, (-1 : ℝ) ^ ((d - 1) / 2) * (4 / Real.pi))) from
      this (n.divisors.filter Odd) hterm
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | @insert d s hd ih =>
      intro hs
      simp only [Finset.sum_insert hd]
      exact (hs d (Finset.mem_insert_self d s)).add
        (ih fun x hx ↦ hs x (Finset.mem_insert_of_mem hx))
  · intro hRam
    have h1 := hRam 1 le_rfl
    simpa [OddMoebiusAlternatingReciprocalSumEq_def, Finset.filter_singleton] using h1

end ArithmeticFunction
