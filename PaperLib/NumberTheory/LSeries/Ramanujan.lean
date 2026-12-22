module

public import PaperLib.NumberTheory.DirichletCharacter.RamanujanSum
public import PaperLib.NumberTheory.LSeries.Conditional
public import PaperLib.NumberTheory.LSeries.Continuation
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.LSeries.Linearity
import TauCeti.Data.ZMod.FinEquiv

/-!
# Dirichlet Series of Ramanujan's Trigonometric Sums in Modulus and Shift Variables

This module formalizes Ramanujan's two classical Dirichlet-series generating functions for the
trigonometric sum $c_N(a)$ (`ZMod.ramanujanSum` / `ZMod.intRamanujanSum`), together with the entire
analytic continuation and von Mangoldt evaluation at $s = 1$ of the shift-variable series:
* the complex divisor-power sum `ArithmeticFunction.complexSigma`
  ($\sigma_w(m) = \sum_{d \mid m} d^w$), extending `ArithmeticFunction.sigma` to complex exponents
  $w \in \mathbb{C}$ while preserving multiplicativity;
* the **modulus-variable Ramanujan Dirichlet series** ($N \mapsto c_N(a)$ for fixed $a \ne 0$),
  converging absolutely iff $\mathrm{Re}(s) > 1$ ($\sigma_a = 1$) with closed form
  $\sum_{N=1}^\infty c_N(a) / N^s = \sigma_{1 - s}(\lvert a \rvert) / \zeta(s)$ and $s = 2$
  evaluation $(6 / \pi^2)\,\sigma_{-1}(a)$;
* the **shift-variable Ramanujan Dirichlet series** ($n \mapsto c_N(n)$ for fixed modulus
  $N \ge 1$),
  decomposed as a finite linear combination of `LSeries.dilate d 1` over $d \mid N$, with
  $\sigma_a(c_N) = 1$, $\sigma_c(c_N) \le 0$ for $N \ge 2$, and closed form
  $\zeta(s) \sum_{d \mid N} \mu(N / d)\,d^{1 - s}$ on $\mathrm{Re}(s) > 1$;
* **entire continuation and conditional evaluation at $s = 1$** for $N \ge 2$:
  `LSeries.entireExtension` of $n \mapsto c_N(n)$ takes value $-\Lambda(N)$ at $s = 1$, and by
  Abel's radial limit theorem the conditionally convergent series $\sum_{n=1}^\infty c_N(n) / n$
  converges in natural order to $-\Lambda(N)$ (yielding $-\log p$ at primes $p$ and $0$ at $N = 6$).

## Main declarations

- `ArithmeticFunction.complexSigma`, `ArithmeticFunction.isMultiplicative_complexSigma`: complex
  divisor-power sum $\sigma_w(m) = \sum_{d \mid m} d^w$ and its multiplicativity.
- `ZMod.LSeriesSummable_intRamanujanSum_left_iff`, `ZMod.abscissaOfAbsConv_intRamanujanSum_left`,
  `ZMod.LSeries_intRamanujanSum_left`, `ZMod.LSeries_intRamanujanSum_natCast_left`,
  `ZMod.hasSum_ramanujanSum_div_cpow_left`, `ZMod.LSeries_intRamanujanSum_natCast_left_two`:
  modulus-variable Ramanujan Dirichlet series, exact abscissa $\sigma_a = 1$, and $s = 2$ formula.
- `ZMod.ramanujanSum_natCast_eq_sum_dilate`, `ZMod.LSeriesSummable_ramanujanSum_right_iff`,
  `ZMod.abscissaOfAbsConv_ramanujanSum_right`, `ZMod.abscissaOfConv_ramanujanSum_right`,
  `ZMod.LSeries_ramanujanSum_right`, `ZMod.LSeries_intRamanujanSum_right`: shift-variable Ramanujan
  Dirichlet series and abscissae.
- `ZMod.hasEntireExtension_ramanujanSum_right`,
  `ZMod.entireExtension_ramanujanSum_right_of_ne_one`,
  `ZMod.entireExtension_ramanujanSum_right_one`,
  `ZMod.LSeriesConverges_ramanujanSum_right_one`, `ZMod.orderedSum_ramanujanSum_right_one`,
  `ZMod.tendsto_sum_ramanujanSum_div_one`: entire continuation and $-\Lambda(N)$ evaluation at
  $s = 1$ for $N \ge 2$.
- `ZMod.LSeries_intRamanujanSum_six_two`, `ZMod.orderedSum_ramanujanSum_prime_one`,
  `ZMod.tendsto_sum_ramanujanSum_prime_div_one`, `ZMod.orderedSum_ramanujanSum_six_one`: explicit
  special values at $a = 6$, prime $p$, and composite non-prime-power $N = 6$.
-/

@[expose] public section

open Filter Finset
open scoped Topology

/-! ### Complex Divisor-Power Sum `ArithmeticFunction.complexSigma` -/

namespace ArithmeticFunction

/-- Complex divisor-power sum $\sigma_w(m) = \sum_{d \mid m} d^w$ as a `ℂ`-valued arithmetic
function (`complexSigma w 0 = 0`). -/
noncomputable def complexSigma (w : ℂ) : ArithmeticFunction ℂ :=
  ⟨fun m ↦ ∑ d ∈ m.divisors, (d : ℂ) ^ w, by simp⟩

/-- `ZeroHom` constructor characterization of `ArithmeticFunction.complexSigma`. -/
theorem complexSigma_def (w : ℂ) :
    complexSigma w = ⟨fun m ↦ ∑ d ∈ m.divisors, (d : ℂ) ^ w, by simp⟩ :=
  rfl

/-- Pointwise evaluation of `ArithmeticFunction.complexSigma w` as `∑ d ∈ m.divisors, (d : ℂ) ^ w`.
-/
@[grind =]
theorem complexSigma_apply (w : ℂ) (m : ℕ) :
    complexSigma w m = ∑ d ∈ m.divisors, (d : ℂ) ^ w :=
  rfl

open scoped ArithmeticFunction.sigma in
/-- At a natural-number exponent `k : ℕ`, `complexSigma k m` agrees with `σ k m`. -/
@[simp]
theorem complexSigma_natCast (k m : ℕ) :
    complexSigma (k : ℂ) m = (σ k m : ℂ) := by
  simp [complexSigma_apply, sigma_apply]

/-- Evaluating `complexSigma w` at `1` yields `1` for every `w : ℂ`. -/
@[simp]
theorem complexSigma_one_right (w : ℂ) : complexSigma w 1 = 1 := by
  simp [complexSigma_apply]

open scoped ArithmeticFunction.zeta in
/-- `ArithmeticFunction.complexSigma w` is multiplicative for every `w : ℂ`. -/
@[arith_mult]
theorem isMultiplicative_complexSigma (w : ℂ) : (complexSigma w).IsMultiplicative := by
  let pw : ArithmeticFunction ℂ := ⟨fun d ↦ if d = 0 then 0 else (d : ℂ) ^ w, rfl⟩
  have hpw : pw.IsMultiplicative := by
    rw [IsMultiplicative.iff_ne_zero]
    refine ⟨by simp [pw], fun {m n} hm hn _ ↦ ?_⟩
    simp [pw, hm, hn, mul_ne_zero hm hn, Nat.cast_mul, Complex.natCast_mul_cpow]
  have heq : complexSigma w = (ζ : ArithmeticFunction ℂ) * pw := by
    ext m
    rw [complexSigma_apply, coe_zeta_mul_apply]
    exact Finset.sum_congr rfl fun d hd ↦ by simp [pw, (Nat.pos_of_mem_divisors hd).ne']
  rw [heq]
  exact isMultiplicative_zeta.natCast.mul hpw

end ArithmeticFunction

/-! ### Modulus-Variable and Shift-Variable Ramanujan Dirichlet Series -/

namespace ZMod

open scoped ArithmeticFunction.Moebius LSeries.notation

section ModulusVariable

private def dvdIdComplex (a : ℤ) (d : ℕ) : ℂ :=
  if d ≠ 0 ∧ (d : ℤ) ∣ a then (d : ℂ) else 0

private lemma dvdIdComplex_eq_zero_of_notMem_divisors {a : ℤ} (ha : a ≠ 0) {d : ℕ}
    (hd : d ∉ a.natAbs.divisors) :
    dvdIdComplex a d = 0 := by
  rw [dvdIdComplex, ite_eq_right]
  rintro ⟨_, hda⟩
  exact hd (Nat.mem_divisors.mpr ⟨Int.ofNat_dvd_left.mp hda, Int.natAbs_ne_zero.mpr ha⟩)

private lemma LSeriesSummable_dvdIdComplex {a : ℤ} (ha : a ≠ 0) (s : ℂ) :
    LSeriesSummable (dvdIdComplex a) s := by
  refine summable_of_ne_finset_zero (s := a.natAbs.divisors) fun n hn ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · rw [LSeries.term_of_ne_zero hn0, dvdIdComplex_eq_zero_of_notMem_divisors ha hn, zero_div]

private lemma LSeries_dvdIdComplex {a : ℤ} (ha : a ≠ 0) (s : ℂ) :
    LSeries (dvdIdComplex a) s = ArithmeticFunction.complexSigma (1 - s) a.natAbs := by
  rw [LSeries, tsum_eq_sum (s := a.natAbs.divisors) fun n hn ↦ by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · rw [LSeries.term_of_ne_zero hn0, dvdIdComplex_eq_zero_of_notMem_divisors ha hn, zero_div]]
  rw [ArithmeticFunction.complexSigma_apply]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
  have hda : (d : ℤ) ∣ a := Int.ofNat_dvd_left.mpr (Nat.dvd_of_mem_divisors hd)
  rw [LSeries.term_of_ne_zero hd0, dvdIdComplex, ite_eq_left ⟨hd0, hda⟩, div_eq_mul_inv,
    ← Complex.cpow_neg, sub_eq_add_neg, Complex.cpow_add 1 (-s) (Nat.cast_ne_zero.mpr hd0),
    Complex.cpow_one]

private lemma dvdIdComplex_convolution_moebius (a : ℤ) (N : ℕ) :
    (dvdIdComplex a ⍟ ↗μ) N = (ZMod.intRamanujanSum N a : ℂ) := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  rw [congrFun (LSeries.convolution_def _ _) N,
    Nat.sum_divisorsAntidiagonal (f := fun x y ↦ dvdIdComplex a x * (μ y : ℂ)),
    ZMod.intRamanujanSum_def, Int.cast_sum]
  have hsub : (Int.gcd a N).divisors ⊆ N.divisors :=
    Nat.divisors_subset_of_dvd hN (Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right a N))
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
    have hda : (d : ℤ) ∣ a :=
      Int.ofNat_dvd_left.mpr ((Nat.dvd_gcd_iff.mp (Nat.dvd_of_mem_divisors hd)).1)
    simp [dvdIdComplex, hd0, hda]
  · intro d hdN hd_not
    have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hdN).ne'
    have hgcd0 : Int.gcd a N ≠ 0 := Int.gcd_ne_zero_right (Nat.cast_ne_zero.mpr hN)
    have hnot_dvd : ¬ (d : ℤ) ∣ a := fun hda ↦ hd_not <|
      Nat.mem_divisors.mpr
        ⟨Nat.dvd_gcd (Int.ofNat_dvd_left.mp hda) (Nat.dvd_of_mem_divisors hdN), hgcd0⟩
    simp [dvdIdComplex, hnot_dvd]

private lemma not_LSeriesSummable_intRamanujanSum_left_at_one {a : ℤ} (ha : a ≠ 0) :
    ¬ LSeriesSummable (fun N ↦ (ZMod.intRamanujanSum N a : ℂ)) 1 := by
  intro hsum
  have hnorm : Summable (fun N : ℕ ↦ ‖LSeries.term (fun N ↦ (ZMod.intRamanujanSum N a : ℂ)) 1 N‖) :=
    hsum.norm
  let S : Set ℕ := {p : ℕ | p.Prime ∧ p ∉ a.natAbs.primeFactors}
  have hle : Summable (S.indicator fun n : ℕ ↦ (1 : ℝ) / n) := by
    refine Summable.of_nonneg_of_le (fun n ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) n)
      (fun n ↦ ?_) hnorm
    by_cases hn : n ∈ S
    · have ⟨hp, hnot⟩ := hn
      have hndvd : ¬ n ∣ a.natAbs :=
        fun hdvd ↦ hnot (Nat.mem_primeFactors.mpr ⟨hp, hdvd, Int.natAbs_ne_zero.mpr ha⟩)
      have hcop : a.natAbs.Coprime n := (hp.coprime_iff_not_dvd.mpr hndvd).symm
      have hgcd : Int.gcd a n = 1 := by simpa [Int.gcd_def] using hcop
      rw [Set.indicator_of_mem hn, LSeries.norm_term_eq, ite_eq_right hp.ne_zero,
        ZMod.intRamanujanSum_of_coprime hgcd, ArithmeticFunction.moebius_apply_prime hp]
      simp
    · rw [Set.indicator_of_notMem hn]
      exact norm_nonneg _
  have hprime_sum : Summable ({p : ℕ | p.Prime}.indicator fun n : ℕ ↦ (1 : ℝ) / n) := by
    refine hle.congr_cofinite ?_
    filter_upwards [a.natAbs.primeFactors.finite_toSet.compl_mem_cofinite] with n hn
    by_cases hp : n.Prime
    · have hnS : n ∈ S := ⟨hp, hn⟩
      rw [Set.indicator_of_mem hnS, Set.indicator_of_mem hp]
    · have hnS : n ∉ S := fun h ↦ hp h.1
      rw [Set.indicator_of_notMem hnS, Set.indicator_of_notMem hp]
  exact not_summable_one_div_on_primes hprime_sum

/-- For fixed nonzero shift `a : ℤ` and `1 < s.re`, the modulus-variable Ramanujan Dirichlet series
`N ↦ c_N(a)` is unconditionally summable. -/
theorem LSeriesSummable_intRamanujanSum_left {a : ℤ} (ha : a ≠ 0) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun N ↦ (ZMod.intRamanujanSum N a : ℂ)) s := by
  have hconv := (LSeriesSummable_dvdIdComplex ha s).convolution
    (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs)
  exact (LSeriesSummable_congr s fun {_} _ ↦ dvdIdComplex_convolution_moebius a _).mp hconv

/-- For fixed nonzero shift `a : ℤ`, the modulus-variable Ramanujan Dirichlet series `N ↦ c_N(a)`
converges absolutely at `s` if and only if `1 < s.re`. -/
@[simp]
theorem LSeriesSummable_intRamanujanSum_left_iff {a : ℤ} (ha : a ≠ 0) {s : ℂ} :
    LSeriesSummable (fun N ↦ (ZMod.intRamanujanSum N a : ℂ)) s ↔ 1 < s.re := by
  refine ⟨fun h ↦ ?_, LSeriesSummable_intRamanujanSum_left ha⟩
  by_contra! hle
  exact not_LSeriesSummable_intRamanujanSum_left_at_one ha
    (h.of_re_le_re (by simpa using hle))

/-- For fixed nonzero shift `a : ℤ`, the modulus-variable Ramanujan sequence `N ↦ c_N(a)` has
abscissa of absolute convergence equal to `1`. -/
@[simp]
theorem abscissaOfAbsConv_intRamanujanSum_left {a : ℤ} (ha : a ≠ 0) :
    LSeries.abscissaOfAbsConv (fun N ↦ (ZMod.intRamanujanSum N a : ℂ)) = 1 := by
  rw [← LSeries.abscissaOfAbsConv_one]
  exact congrArg sInf <| congrArg _ <| Set.ext fun x ↦ by
    simp only [Set.mem_ofPred_eq, LSeriesSummable_intRamanujanSum_left_iff ha,
      LSeriesSummable_one_iff]

/-- **Ramanujan's modulus-variable Dirichlet series** (`ℤ` shift): for `a ≠ 0` and `1 < s.re`,
`LSeries (fun N ↦ intRamanujanSum N a) s = complexSigma (1 - s) a.natAbs / riemannZeta s`. -/
theorem LSeries_intRamanujanSum_left {a : ℤ} (ha : a ≠ 0) {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun N ↦ (ZMod.intRamanujanSum N a : ℂ)) s =
      ArithmeticFunction.complexSigma (1 - s) a.natAbs / riemannZeta s := by
  have heq : (fun N ↦ (ZMod.intRamanujanSum N a : ℂ)) = dvdIdComplex a ⍟ ↗μ :=
    funext fun N ↦ (dvdIdComplex_convolution_moebius a N).symm
  have hmoeb : LSeries ↗μ s = (riemannZeta s)⁻¹ :=
    eq_inv_of_mul_eq_one_right (LSeries_one_eq_riemannZeta hs ▸ LSeries_one_mul_Lseries_moebius hs)
  rw [heq, LSeries_convolution' (LSeriesSummable_dvdIdComplex ha s)
      (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs),
    LSeries_dvdIdComplex ha s, hmoeb, div_eq_mul_inv]

/-- **Ramanujan's modulus-variable Dirichlet series** (`ℕ` shift `a ≥ 1`): for `1 < s.re`,
`LSeries (fun N ↦ intRamanujanSum N a) s = complexSigma (1 - s) a / riemannZeta s`. -/
theorem LSeries_intRamanujanSum_natCast_left {a : ℕ} (ha : 1 ≤ a) {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun N ↦ (ZMod.intRamanujanSum N a : ℂ)) s =
      ArithmeticFunction.complexSigma (1 - s) a / riemannZeta s := by
  have ha0 : (a : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simpa using LSeries_intRamanujanSum_left ha0 hs

/-- Infinite-series (`∑'`) form of Ramanujan's modulus-variable Dirichlet series over `N : ℕ` for
`a ≠ 0` and `1 < s.re`. -/
theorem tsum_intRamanujanSum_div_cpow_left {a : ℤ} (ha : a ≠ 0) {s : ℂ} (hs : 1 < s.re) :
    (∑' N : ℕ, (ZMod.intRamanujanSum N a : ℂ) / (N : ℂ) ^ s) =
      ArithmeticFunction.complexSigma (1 - s) a.natAbs / riemannZeta s := by
  have h0 : ((ZMod.intRamanujanSum 0 a : ℤ) : ℂ) = 0 := by simp
  rw [← LSeries_def₀ (f := fun N ↦ (ZMod.intRamanujanSum N a : ℂ)) h0 s,
    LSeries_intRamanujanSum_left ha hs]

/-- `HasSum` over positive moduli `N : ℕ+` for `ZMod.ramanujanSum N (a : ZMod N) / N ^ s` when
`a ≠ 0` and `1 < s.re`. -/
theorem hasSum_ramanujanSum_div_cpow_left {a : ℤ} (ha : a ≠ 0) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun N : ℕ+ ↦ ZMod.ramanujanSum (N : ℕ) (a : ZMod N) / ((N : ℕ) : ℂ) ^ s)
      (ArithmeticFunction.complexSigma (1 - s) a.natAbs / riemannZeta s) := by
  have hL : LSeriesHasSum (fun N ↦ (ZMod.intRamanujanSum N a : ℂ)) s
      (ArithmeticFunction.complexSigma (1 - s) a.natAbs / riemannZeta s) :=
    LSeries_intRamanujanSum_left ha hs ▸ (LSeriesSummable_intRamanujanSum_left ha hs).LSeriesHasSum
  have hinj : Function.Injective (fun N : ℕ+ ↦ (N : ℕ)) := PNat.coe_injective
  have hsupp : ∀ n ∉ Set.range (fun N : ℕ+ ↦ (N : ℕ)),
      LSeries.term (fun N ↦ (ZMod.intRamanujanSum N a : ℂ)) s n = 0 := by
    intro n hn
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · exact absurd ⟨⟨n, Nat.pos_of_ne_zero hn0⟩, rfl⟩ hn
  have hcomp := (hinj.hasSum_iff hsupp).mpr hL
  refine hcomp.congr_fun fun N ↦ ?_
  simp only [Function.comp_apply, LSeries.term_of_ne_zero N.ne_zero,
    ZMod.ramanujanSum_intCast_eq_intRamanujanSum]

/-- At `s = 2`, the modulus-variable Ramanujan series for `a ≥ 1` evaluates to
`(6 / π ^ 2) * complexSigma (-1) a`. -/
theorem LSeries_intRamanujanSum_natCast_left_two {a : ℕ} (ha : 1 ≤ a) :
    LSeries (fun N ↦ (ZMod.intRamanujanSum N a : ℂ)) 2 =
      6 / (Real.pi : ℂ) ^ 2 * ArithmeticFunction.complexSigma (-1) a := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [LSeries_intRamanujanSum_natCast_left ha (by norm_num),
    show (1 : ℂ) - 2 = -1 by norm_num, riemannZeta_two]
  field_simp

end ModulusVariable

section ShiftVariable

/-- Decomposition of `ZMod.ramanujanSum N (n : ZMod N)` (`n ≠ 0`) as a divisor linear combination
of `LSeries.dilate d 1`. -/
theorem ramanujanSum_natCast_eq_sum_dilate (N : ℕ) [NeZero N] {n : ℕ} (hn : n ≠ 0) :
    ZMod.ramanujanSum N (n : ZMod N) =
      ∑ d ∈ N.divisors, (d : ℂ) * (μ (N / d) : ℂ) * LSeries.dilate d (1 : ℕ → ℂ) n := by
  rw [ZMod.ramanujanSum_natCast_eq_intRamanujanSum, ZMod.intRamanujanSum_def,
    Int.gcd_natCast_natCast, Int.cast_sum]
  have hsub : (Nat.gcd n N).divisors ⊆ N.divisors :=
    Nat.divisors_subset_of_dvd (NeZero.ne N) (Nat.gcd_dvd_right n N)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hdn : d ∣ n := (Nat.dvd_gcd_iff.mp (Nat.dvd_of_mem_divisors hd)).1
    rw [LSeries.dilate_of_dvd hn hdn, Pi.one_apply, mul_one, Int.cast_mul, Int.cast_natCast]
  · intro d hdN hd_not
    have hndvd : ¬ d ∣ n := fun hdn ↦ hd_not <|
      Nat.mem_divisors.mpr
        ⟨Nat.dvd_gcd hdn (Nat.dvd_of_mem_divisors hdN),
          Nat.gcd_ne_zero_right (NeZero.ne N)⟩
    rw [LSeries.dilate_of_not_dvd hndvd, mul_zero]

/-- For fixed modulus `N ≥ 1` and `1 < s.re`, the shift-variable Ramanujan Dirichlet series
`n ↦ c_N(n)` is unconditionally summable. -/
theorem LSeriesSummable_ramanujanSum_right (N : ℕ) [NeZero N] {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n : ℕ ↦ ZMod.ramanujanSum N (n : ZMod N)) s := by
  have hlin : LSeriesSummable
      (∑ d ∈ N.divisors, ((d : ℂ) * (μ (N / d) : ℂ)) • LSeries.dilate d (1 : ℕ → ℂ)) s :=
    LSeriesSummable.sum fun d hd ↦
      ((LSeriesSummable_one_iff.mpr hs).dilate (Nat.pos_of_mem_divisors hd).ne').smul _
  refine (LSeriesSummable_congr s fun {n} hn ↦ ?_).mpr hlin
  rw [ramanujanSum_natCast_eq_sum_dilate N hn, Finset.sum_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ rfl

/-- For fixed modulus `N ≥ 1`, the shift-variable Ramanujan Dirichlet series `n ↦ c_N(n)` converges
absolutely at `s` if and only if `1 < s.re`. -/
@[simp]
theorem LSeriesSummable_ramanujanSum_right_iff (N : ℕ) [NeZero N] {s : ℂ} :
    LSeriesSummable (fun n : ℕ ↦ ZMod.ramanujanSum N (n : ZMod N)) s ↔ 1 < s.re := by
  refine ⟨fun h ↦ ?_, LSeriesSummable_ramanujanSum_right N⟩
  have hphi_ne : (N.totient : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos N)).ne'
  have hdom : LSeriesSummable ((N.totient : ℂ) • LSeries.dilate N (1 : ℕ → ℂ)) s := by
    refine Summable.of_norm <| h.norm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    refine LSeries.norm_term_le s ?_
    by_cases hNn : N ∣ n
    · have hz : (n : ZMod N) = 0 := by obtain ⟨_, rfl⟩ := hNn; simp
      rw [Pi.smul_apply, LSeries.dilate_of_dvd hn hNn, Pi.one_apply, smul_eq_mul, mul_one,
        hz, ZMod.ramanujanSum_zero]
    · rw [Pi.smul_apply, LSeries.dilate_of_not_dvd hNn, smul_zero, norm_zero]
      exact norm_nonneg _
  exact LSeriesSummable_one_iff.mp
    ((LSeriesSummable_dilate_iff (NeZero.ne N)).mp (hdom.of_smul hphi_ne))

/-- For fixed modulus `N ≥ 1`, the shift-variable Ramanujan sequence `n ↦ c_N(n)` has abscissa of
absolute convergence equal to `1`. -/
@[simp]
theorem abscissaOfAbsConv_ramanujanSum_right (N : ℕ) [NeZero N] :
    LSeries.abscissaOfAbsConv (fun n : ℕ ↦ ZMod.ramanujanSum N (n : ZMod N)) = 1 := by
  rw [← LSeries.abscissaOfAbsConv_one]
  exact congrArg sInf <| congrArg _ <| Set.ext fun x ↦ by
    simp only [Set.mem_ofPred_eq, LSeriesSummable_ramanujanSum_right_iff N,
      LSeriesSummable_one_iff]

/-- Upper bound `σ_a(c_N) ≤ 1` for the shift-variable Ramanujan sequence (`N ≥ 1`). -/
theorem abscissaOfAbsConv_ramanujanSum_right_le (N : ℕ) [NeZero N] :
    LSeries.abscissaOfAbsConv (fun n : ℕ ↦ ZMod.ramanujanSum N (n : ZMod N)) ≤ 1 :=
  (abscissaOfAbsConv_ramanujanSum_right N).le

/-- When `N ≥ 2`, the complete residue sum of `ZMod.ramanujanSum N` vanishes, so the shift-variable
Ramanujan sequence has abscissa of ordinary convergence `σ_c(c_N) ≤ 0`. -/
theorem abscissaOfConv_ramanujanSum_right {N : ℕ} [NeZero N] (hN : 2 ≤ N) :
    TauCeti.LSeries.abscissaOfConv (fun n : ℕ ↦ ZMod.ramanujanSum N (n : ZMod N)) ≤ 0 := by
  let g : ℕ → ℂ := fun n ↦ ZMod.ramanujanSum N (n : ZMod N)
  have hper (k : ℕ) : g (N + k) = g k := by
    simp [g, Nat.cast_add]
  have hsumN : ∑ k ∈ Finset.range N, g k = 0 := by
    have hval : ∑ a : ZMod N, g a.val = ∑ k ∈ Finset.range N, g k :=
      ZMod.sum_val_eq_sum_range g
    simp only [g, ZMod.natCast_zmod_val] at hval
    rw [← hval, ZMod.sum_ramanujanSum N, ite_eq_right (by omega)]
  have hdiv_mod (q r : ℕ) : ∑ k ∈ Finset.range (N * q + r), g k = ∑ k ∈ Finset.range r, g k := by
    induction q with
    | zero => simp
    | succ q ih =>
      have heq : N * (q + 1) + r = N + (N * q + r) := by ring
      rw [heq, Finset.sum_range_add, hsumN, zero_add]
      simpa only [hper] using ih
  let C : ℝ := (∑ k ∈ Finset.range N, ‖g k‖) + ‖g 0‖
  have hbd (M : ℕ) : ‖∑ k ∈ Finset.Icc 1 M, g k‖ ≤ C := by
    have hsplit : ∑ k ∈ Finset.Icc 1 M, g k = (∑ k ∈ Finset.range (M + 1), g k) - g 0 := by
      rw [Nat.range_succ_eq_Icc_zero, ← Finset.insert_Icc_add_one_left_eq_Icc M.zero_le,
        Finset.sum_insert (by simp), zero_add, add_sub_cancel_left]
    rw [hsplit]
    have hmod_eq : ∑ k ∈ Finset.range (M + 1), g k = ∑ k ∈ Finset.range ((M + 1) % N), g k := by
      conv_lhs => rw [← Nat.div_add_mod (M + 1) N]
      exact hdiv_mod ((M + 1) / N) ((M + 1) % N)
    have hsub : Finset.range ((M + 1) % N) ⊆ Finset.range N :=
      Finset.range_mono (Nat.mod_lt (M + 1) (NeZero.pos N)).le
    calc
      ‖(∑ k ∈ Finset.range (M + 1), g k) - g 0‖
        ≤ ‖∑ k ∈ Finset.range (M + 1), g k‖ + ‖g 0‖ := norm_sub_le _ _
      _ = ‖∑ k ∈ Finset.range ((M + 1) % N), g k‖ + ‖g 0‖ := by rw [hmod_eq]
      _ ≤ (∑ k ∈ Finset.range ((M + 1) % N), ‖g k‖) + ‖g 0‖ :=
          add_le_add (norm_sum_le _ _) le_rfl
      _ ≤ (∑ k ∈ Finset.range N, ‖g k‖) + ‖g 0‖ :=
          add_le_add (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ norm_nonneg _) le_rfl
  have hO : (fun M : ℕ ↦ ∑ k ∈ Finset.Icc 1 M, g k) =O[atTop] fun M : ℕ ↦ (M : ℝ) ^ (0 : ℝ) :=
    Asymptotics.IsBigO.of_bound C (.of_forall fun M ↦ by simpa using hbd M)
  exact_mod_cast TauCeti.LSeries.abscissaOfConv_le_of_sum_isBigO hO

/-- **Ramanujan's shift-variable Dirichlet series**: for `N ≥ 1` and `1 < s.re`,
`LSeries (fun n ↦ ramanujanSum N n) s = riemannZeta s * ∑ d ∈ N.divisors, μ(N / d) * d ^ (1 - s)`.
-/
theorem LSeries_ramanujanSum_right (N : ℕ) [NeZero N] {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n : ℕ ↦ ZMod.ramanujanSum N (n : ZMod N)) s =
      riemannZeta s * ∑ d ∈ N.divisors, (μ (N / d) : ℂ) * (d : ℂ) ^ (1 - s) := by
  have hcongr : LSeries (fun n : ℕ ↦ ZMod.ramanujanSum N (n : ZMod N)) s =
      LSeries (∑ d ∈ N.divisors, ((d : ℂ) * (μ (N / d) : ℂ)) • LSeries.dilate d (1 : ℕ → ℂ)) s :=
    LSeries_congr (fun {n} hn ↦ by
      rw [ramanujanSum_natCast_eq_sum_dilate N hn, Finset.sum_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ rfl) s
  rw [hcongr, LSeries_sum fun d hd ↦
      ((LSeriesSummable_one_iff.mpr hs).dilate (Nat.pos_of_mem_divisors hd).ne').smul _,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
  rw [LSeries_smul, LSeries_dilate hd0, LSeries_one_eq_riemannZeta hs]
  have hpow : (d : ℂ) * (d : ℂ) ^ (-s) = (d : ℂ) ^ (1 - s) := by
    rw [sub_eq_add_neg, Complex.cpow_add 1 (-s) (Nat.cast_ne_zero.mpr hd0), Complex.cpow_one]
  calc
    (d : ℂ) * (μ (N / d) : ℂ) * ((d : ℂ) ^ (-s) * riemannZeta s)
      = riemannZeta s * ((μ (N / d) : ℂ) * ((d : ℂ) * (d : ℂ) ^ (-s))) := by ring
    _ = riemannZeta s * ((μ (N / d) : ℂ) * (d : ℂ) ^ (1 - s)) := by rw [hpow]

/-- Integer-form shift-variable Ramanujan Dirichlet series for `N ≥ 1` and `1 < s.re`. -/
theorem LSeries_intRamanujanSum_right (N : ℕ) [NeZero N] {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n : ℕ ↦ (ZMod.intRamanujanSum N n : ℂ)) s =
      riemannZeta s * ∑ d ∈ N.divisors, (μ (N / d) : ℂ) * (d : ℂ) ^ (1 - s) := by
  rw [← LSeries_congr (fun {n} _ ↦ ZMod.ramanujanSum_natCast_eq_intRamanujanSum N n) s,
    LSeries_ramanujanSum_right N hs]

end ShiftVariable

/-! ### Entire Continuation and Von Mangoldt Evaluation at `s = 1` -/

section ContinuationAndVonMangoldt

private noncomputable def ramanujanDirichletPoly (N : ℕ) (s : ℂ) : ℂ :=
  ∑ d ∈ N.divisors, (μ (N / d) : ℂ) * (d : ℂ) ^ (1 - s)

private lemma hasDerivAt_ramanujanDirichletPoly (N : ℕ) (z : ℂ) :
    HasDerivAt (ramanujanDirichletPoly N)
      (∑ d ∈ N.divisors, -((μ (N / d) : ℂ) * ((d : ℂ) ^ (1 - z) * Complex.log d))) z := by
  refine HasDerivAt.fun_sum fun d hd ↦ ?_
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hd).ne'
  have h1 : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := by
    simpa using (hasDerivAt_id z).const_sub (1 : ℂ)
  have h2 : HasDerivAt (fun w : ℂ ↦ (d : ℂ) ^ (1 - w))
      ((d : ℂ) ^ (1 - z) * Complex.log d * (-1)) z :=
    h1.const_cpow (Or.inl hd0)
  simpa [mul_assoc] using h2.const_mul (μ (N / d) : ℂ)

private lemma ramanujanDirichletPoly_one {N : ℕ} (hN : 2 ≤ N) :
    ramanujanDirichletPoly N 1 = 0 := by
  simp only [ramanujanDirichletPoly, sub_self, Complex.cpow_zero, mul_one]
  rw [Nat.sum_div_divisors N fun e ↦ (μ e : ℂ), ← Int.cast_sum]
  have h0 : ∑ e ∈ N.divisors, μ e = 0 := by
    have hmul := congrArg (fun f : ArithmeticFunction ℤ ↦ f N)
      ArithmeticFunction.moebius_mul_coe_zeta
    rw [ArithmeticFunction.coe_mul_zeta_apply,
      ArithmeticFunction.one_apply_ne (by omega)] at hmul
    exact hmul
  rw [h0, Int.cast_zero]

private lemma deriv_ramanujanDirichletPoly_one_eq_neg_sum (N : ℕ) :
    deriv (ramanujanDirichletPoly N) 1 =
      -∑ d ∈ N.divisors, (μ (N / d) : ℂ) * (Real.log d : ℂ) := by
  rw [(hasDerivAt_ramanujanDirichletPoly N 1).deriv, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [sub_self, Complex.cpow_zero, one_mul, Complex.natCast_log]

private lemma sum_moebius_div_mul_log_eq_vonMangoldt (N : ℕ) :
    ∑ d ∈ N.divisors, (μ (N / d) : ℂ) * (Real.log d : ℂ) =
      (ArithmeticFunction.vonMangoldt N : ℂ) := by
  have hΛ := congrArg (fun f : ArithmeticFunction ℝ ↦ f N)
    ArithmeticFunction.log_mul_moebius_eq_vonMangoldt
  simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.intCoe_apply] at hΛ
  rw [Nat.sum_divisorsAntidiagonal (f := fun x y ↦ ArithmeticFunction.log x * (μ y : ℝ))] at hΛ
  rw [← hΛ, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  simp [ArithmeticFunction.log_apply, mul_comm]

private noncomputable def ramanujanShiftEntire (N : ℕ) (s : ℂ) : ℂ :=
  dslope (ramanujanDirichletPoly N) 1 s * riemannZeta₁ s

private lemma differentiable_ramanujanShiftEntire (N : ℕ) :
    Differentiable ℂ (ramanujanShiftEntire N) := by
  have hp_diff : Differentiable ℂ (ramanujanDirichletPoly N) :=
    fun z ↦ (hasDerivAt_ramanujanDirichletPoly N z).differentiableAt
  have hp_an : AnalyticOnNhd ℂ (ramanujanDirichletPoly N) Set.univ :=
    Complex.analyticOnNhd_univ_iff_differentiable.mpr hp_diff
  exact (Complex.analyticOnNhd_univ_iff_differentiable.mp (hp_an.dslope 1)).mul
    differentiable_riemannZeta₁

private lemma ramanujanShiftEntire_of_ne_one {N : ℕ} (hN : 2 ≤ N) {s : ℂ} (hs : s ≠ 1) :
    ramanujanShiftEntire N s =
      riemannZeta s * ∑ d ∈ N.divisors, (μ (N / d) : ℂ) * (d : ℂ) ^ (1 - s) := by
  rw [ramanujanShiftEntire, dslope_of_ne _ hs, slope_def_field,
    ramanujanDirichletPoly_one hN, sub_zero, riemannZeta_eq_inv_sub_mul hs,
    ramanujanDirichletPoly]
  ring

/-- For every modulus `N ≥ 2`, the shift-variable Ramanujan sequence `n ↦ c_N(n)` has an entire
extension. -/
theorem hasEntireExtension_ramanujanSum_right {N : ℕ} [NeZero N] (hN : 2 ≤ N) :
    LSeries.HasEntireExtension (fun n : ℕ ↦ ZMod.ramanujanSum N (n : ZMod N)) := by
  have hfin : LSeries.abscissaOfAbsConv (fun n : ℕ ↦ ZMod.ramanujanSum N (n : ZMod N)) < ⊤ := by
    rw [abscissaOfAbsConv_ramanujanSum_right N]
    exact EReal.coe_lt_top 1
  refine .of_extension_of_eq_on_lt_re (F := ramanujanShiftEntire N) (c := 1) hfin
    (differentiable_ramanujanShiftEntire N) fun {s} hs ↦ ?_
  have hs1 : s ≠ 1 := fun hEq ↦ by simp [hEq] at hs
  rw [ramanujanShiftEntire_of_ne_one hN hs1, LSeries_ramanujanSum_right N hs]

private lemma entireExtension_ramanujanSum_right_eq {N : ℕ} [NeZero N] (hN : 2 ≤ N) :
    LSeries.entireExtension (fun n : ℕ ↦ ZMod.ramanujanSum N (n : ZMod N)) =
      ramanujanShiftEntire N := by
  refine (hasEntireExtension_ramanujanSum_right hN).entireExtension_eq_of_eq_on_lt_re (c := 1)
    (differentiable_ramanujanShiftEntire N) fun s hs ↦ ?_
  have hs1 : s ≠ 1 := fun hEq ↦ by simp [hEq] at hs
  rw [ramanujanShiftEntire_of_ne_one hN hs1, LSeries_ramanujanSum_right N hs]

/-- Away from `s = 1`, the canonical entire extension of `n ↦ c_N(n)` (`N ≥ 2`) equals
`riemannZeta s * ∑ d ∈ N.divisors, μ(N / d) * d ^ (1 - s)`. -/
theorem entireExtension_ramanujanSum_right_of_ne_one {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {s : ℂ} (hs : s ≠ 1) :
    LSeries.entireExtension (fun n : ℕ ↦ ZMod.ramanujanSum N (n : ZMod N)) s =
      riemannZeta s * ∑ d ∈ N.divisors, (μ (N / d) : ℂ) * (d : ℂ) ^ (1 - s) := by
  rw [entireExtension_ramanujanSum_right_eq hN, ramanujanShiftEntire_of_ne_one hN hs]

/-- At `s = 1`, the canonical entire extension of `n ↦ c_N(n)` (`N ≥ 2`) equals
`-∑ d ∈ N.divisors, μ(N / d) * Real.log d`. -/
theorem entireExtension_ramanujanSum_right_one_eq_neg_sum {N : ℕ} [NeZero N] (hN : 2 ≤ N) :
    LSeries.entireExtension (fun n : ℕ ↦ ZMod.ramanujanSum N (n : ZMod N)) 1 =
      -∑ d ∈ N.divisors, (μ (N / d) : ℂ) * (Real.log d : ℂ) := by
  rw [entireExtension_ramanujanSum_right_eq hN, ramanujanShiftEntire, dslope_same,
    riemannZeta₁_one, mul_one, deriv_ramanujanDirichletPoly_one_eq_neg_sum]

/-- At `s = 1`, the canonical entire extension of `n ↦ c_N(n)` (`N ≥ 2`) evaluates to
`-Λ(N)`. -/
theorem entireExtension_ramanujanSum_right_one {N : ℕ} [NeZero N] (hN : 2 ≤ N) :
    LSeries.entireExtension (fun n : ℕ ↦ ZMod.ramanujanSum N (n : ZMod N)) 1 =
      -(ArithmeticFunction.vonMangoldt N : ℂ) := by
  rw [entireExtension_ramanujanSum_right_one_eq_neg_sum hN, sum_moebius_div_mul_log_eq_vonMangoldt]

/-- For `N ≥ 2`, the shift-variable Ramanujan Dirichlet series converges ordinarily at `s = 1`. -/
theorem LSeriesConverges_ramanujanSum_right_one {N : ℕ} [NeZero N] (hN : 2 ≤ N) :
    TauCeti.LSeriesConverges (fun n : ℕ ↦ ZMod.ramanujanSum N (n : ZMod N)) 1 :=
  TauCeti.LSeriesConverges_of_abscissaOfConv_lt_re <|
    (abscissaOfConv_ramanujanSum_right hN).trans_lt
      (by rw [Complex.one_re]; exact_mod_cast zero_lt_one)

/-- **Conditional evaluation of the shift-variable Ramanujan series at `s = 1`**: for `N ≥ 2`, the
ordered sum of `n ↦ c_N(n) / n` equals `-Λ(N)`. -/
theorem orderedSum_ramanujanSum_right_one {N : ℕ} [NeZero N] (hN : 2 ≤ N) :
    LSeries.orderedSum (fun n : ℕ ↦ ZMod.ramanujanSum N (n : ZMod N)) 1 =
      -(ArithmeticFunction.vonMangoldt N : ℂ) := by
  let cN : ℕ → ℂ := fun n ↦ ZMod.ramanujanSum N (n : ZMod N)
  have hconv : TauCeti.LSeriesConverges cN 1 := LSeriesConverges_ramanujanSum_right_one hN
  have hent : LSeries.HasEntireExtension cN := hasEntireExtension_ramanujanSum_right hN
  have hlim1 : Tendsto (fun t : ℝ ↦ LSeries.orderedSum cN (1 + (t : ℂ))) (𝓝[>] 0)
      (𝓝 (LSeries.orderedSum cN 1)) :=
    hconv.tendsto_orderedSum_add_ofReal_nhdsGT
  have hcont : Continuous (fun t : ℝ ↦ LSeries.entireExtension cN (1 + (t : ℂ))) :=
    hent.differentiable_entireExtension.continuous.comp
      (continuous_const.add Complex.continuous_ofReal)
  have hlim2 : Tendsto (fun t : ℝ ↦ LSeries.entireExtension cN (1 + (t : ℂ))) (𝓝[>] 0)
      (𝓝 (-(ArithmeticFunction.vonMangoldt N : ℂ))) := by
    simpa [cN, entireExtension_ramanujanSum_right_one hN] using
      (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hev : (fun t : ℝ ↦ LSeries.orderedSum cN (1 + (t : ℂ))) =ᶠ[𝓝[>] 0]
      fun t : ℝ ↦ LSeries.entireExtension cN (1 + (t : ℂ)) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hre : 1 < (1 + (t : ℂ)).re := by simp [ht]
    have hsum : LSeriesSummable cN (1 + (t : ℂ)) := LSeriesSummable_ramanujanSum_right N hre
    have habs : LSeries.abscissaOfAbsConv cN < (1 + (t : ℂ)).re := by
      rw [abscissaOfAbsConv_ramanujanSum_right N]
      exact_mod_cast hre
    rw [hsum.orderedSum_eq_LSeries, hent.entireExtension_eq_LSeries habs]
  exact tendsto_nhds_unique hlim1 (hlim2.congr' hev.symm)

/-- Partial-sum limit form: for `N ≥ 2`, `∑ n ∈ Finset.Icc 1 M, c_N(n) / n` tends to `-Λ(N)` as
`M → ∞`. -/
theorem tendsto_sum_ramanujanSum_div_one {N : ℕ} [NeZero N] (hN : 2 ≤ N) :
    Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.Icc 1 M, ZMod.ramanujanSum N (n : ZMod N) / (n : ℂ))
      atTop (nhds (-(ArithmeticFunction.vonMangoldt N : ℂ))) := by
  let cN : ℕ → ℂ := fun n ↦ ZMod.ramanujanSum N (n : ZMod N)
  have h := (tendsto_add_atTop_iff_nat 1).mpr
    (LSeriesConverges_ramanujanSum_right_one hN).tendsto_sum_term_orderedSum
  rw [orderedSum_ramanujanSum_right_one hN] at h
  refine h.congr fun M ↦ ?_
  rw [Nat.range_succ_eq_Icc_zero, ← Finset.insert_Icc_add_one_left_eq_Icc M.zero_le,
    Finset.sum_insert (by simp), LSeries.term_zero, zero_add, zero_add]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
  rw [LSeries.term_of_ne_zero hn0, Complex.cpow_one]

end ContinuationAndVonMangoldt

/-! ### Explicit Special Values and Prime / Composite Contrasts -/

section SpecialValues

/-- At shift `a = 6` and `s = 2`, the modulus-variable Ramanujan Dirichlet series evaluates to
`12 / π ^ 2` (since `σ_{-1}(6) = 1 + 1/2 + 1/3 + 1/6 = 2`). -/
theorem LSeries_intRamanujanSum_six_two :
    LSeries (fun N ↦ (ZMod.intRamanujanSum N 6 : ℂ)) 2 = 12 / (Real.pi : ℂ) ^ 2 := by
  have h6 : ((6 : ℕ) : ℤ) = 6 := rfl
  rw [← h6, LSeries_intRamanujanSum_natCast_left_two (by decide)]
  have hdiv : (6 : ℕ).divisors = {1, 2, 3, 6} := by decide
  have hsig : ArithmeticFunction.complexSigma (-1) 6 = 2 := by
    rw [ArithmeticFunction.complexSigma_apply, hdiv]
    simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
      or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, Nat.cast_one,
      Nat.cast_ofNat, Complex.cpow_neg_one]
    norm_num
  rw [hsig]
  ring

/-- For any prime `p`, the conditionally convergent shift-variable Ramanujan series at `s = 1` has
ordered sum `-Real.log p`. -/
theorem orderedSum_ramanujanSum_prime_one {p : ℕ} [Fact p.Prime] :
    LSeries.orderedSum (fun n : ℕ ↦ ZMod.ramanujanSum p (n : ZMod p)) 1 = -Real.log p := by
  have hp : p.Prime := Fact.out
  rw [orderedSum_ramanujanSum_right_one hp.two_le, ArithmeticFunction.vonMangoldt_apply_prime hp]

/-- For any prime `p`, the partial sums `∑ n ∈ Finset.Icc 1 M, c_p(n) / n` tend to `-Real.log p` as
`M → ∞`. -/
theorem tendsto_sum_ramanujanSum_prime_div_one {p : ℕ} [Fact p.Prime] :
    Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.Icc 1 M, ZMod.ramanujanSum p (n : ZMod p) / (n : ℂ))
      atTop (nhds (-Real.log p)) := by
  have hp : p.Prime := Fact.out
  simpa [ArithmeticFunction.vonMangoldt_apply_prime hp] using
    tendsto_sum_ramanujanSum_div_one hp.two_le

/-- At the composite non-prime-power modulus `N = 6`, the conditionally convergent shift-variable
Ramanujan series at `s = 1` has ordered sum `0`. -/
theorem orderedSum_ramanujanSum_six_one :
    LSeries.orderedSum (fun n : ℕ ↦ ZMod.ramanujanSum 6 (n : ZMod 6)) 1 = 0 := by
  rw [orderedSum_ramanujanSum_right_one (by decide),
    ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr (by decide), Complex.ofReal_zero, neg_zero]

end SpecialValues

end ZMod
