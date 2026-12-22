module

public import TauCeti.NumberTheory.ArithmeticFunction.DedekindPsi
public import TauCeti.NumberTheory.ArithmeticFunction.JordanTotient
public import TauCeti.NumberTheory.ArithmeticFunction.DilateSq
public import Mathlib.NumberTheory.ArithmeticFunction.Totient
public import Mathlib.NumberTheory.ArithmeticFunction.Liouville
public import Mathlib.NumberTheory.EulerProduct.DirichletLSeries

import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import TauCeti.NumberTheory.ArithmeticFunction.Moebius
import TauCeti.NumberTheory.LSeries.Moebius
import TauCeti.NumberTheory.LSeries.Twist

/-!
# Classical Arithmetic Generating Functions, Abscissae, and Euler Products

Building on the upstream arithmetic functions `ArithmeticFunction.jordanTotient`,
`ArithmeticFunction.dedekindPsi`, `ArithmeticFunction.dilateSq` (from `TauCeti`), and
`ArithmeticFunction.pow`, `ArithmeticFunction.sigma`, `ArithmeticFunction.totient`,
`ArithmeticFunction.liouville` (from `Mathlib`), this module defines the $\mathbb{N}$-valued
squarefree indicator `ArithmeticFunction.sqfree` ($\mu^2$) and develops the convolution identities,
Dirichlet series, abscissae of absolute convergence, Euler products, and special values for these
classical multiplicative arithmetic functions.

## Main declarations

- `ArithmeticFunction.sqfree`, `ArithmeticFunction.isMultiplicative_sqfree`,
  `ArithmeticFunction.sqfree_apply_prime_pow`, `ArithmeticFunction.sqfree_apply_prime`
- `ArithmeticFunction.sqfree_mul_liouville`, `ArithmeticFunction.sqfree_mul_dilateSq_zeta`,
  `ArithmeticFunction.dedekindPsi_mul_liouville`
- `ArithmeticFunction.LSeries_pow`, `ArithmeticFunction.LSeries_sigma`,
  `ArithmeticFunction.LSeries_jordanTotient`, `ArithmeticFunction.LSeries_totient`,
  `ArithmeticFunction.abscissaOfAbsConv_dilateSq_zeta`, `ArithmeticFunction.LSeries_liouville`,
  `ArithmeticFunction.LSeries_sqfree`, `ArithmeticFunction.LSeries_dedekindPsi`
- `ArithmeticFunction.LSeries_sqfree_two`, `ArithmeticFunction.LSeries_liouville_two`,
  `ArithmeticFunction.LSeries_totient_three`, `ArithmeticFunction.LSeries_dedekindPsi_three`

## References

* Taylor Daniels, *Bounds on the Möbius-signed partition numbers*, arXiv:2310.10609 (2023)
  (source licensed under CC BY 4.0).
-/

public section

namespace ArithmeticFunction

open Finset Nat
open scoped Moebius zeta sigma Omega LSeries.notation Topology

/-! ### Definition of the squarefree indicator -/

section Defs

/-- The squarefree indicator $\mathrm{sqfree}(n) = \lvert\mu(n)\rvert^2$ in `ArithmeticFunction
ℕ`. -/
def sqfree : ArithmeticFunction ℕ := ⟨fun n ↦ (μ n).natAbs ^ 2, by simp⟩

/-- `ZeroHom` constructor definition of `ArithmeticFunction.sqfree`. -/
theorem sqfree_def : sqfree = ⟨fun n ↦ (μ n).natAbs ^ 2, by simp⟩ := by rfl

/-- Pointwise evaluation $\mathrm{sqfree}(n) = \lvert\mu(n)\rvert^2$. -/
@[simp, grind =] theorem sqfree_apply (n : ℕ) : sqfree n = (μ n).natAbs ^ 2 := by rfl

/-- Integer-cast evaluation $(\mathrm{sqfree}(n) : \mathbb{Z}) = \mu(n)^2$. -/
theorem intCast_sqfree_apply (n : ℕ) : (sqfree n : ℤ) = μ n ^ 2 := by
  rw [sqfree_apply, Int.natCast_pow, Int.natCast_natAbs, sq_abs]

/-- Complex-cast evaluation $(\mathrm{sqfree}(n) : \mathbb{C}) = \mu(n)^2$. -/
theorem complexCast_sqfree_apply (n : ℕ) : (sqfree n : ℂ) = (μ n : ℂ) ^ 2 := by
  exact_mod_cast intCast_sqfree_apply n

/-- Characterization of `ArithmeticFunction.sqfree` as the `{0, 1}`-indicator of `Squarefree n`. -/
theorem sqfree_eq_ite_squarefree (n : ℕ) : sqfree n = if Squarefree n then 1 else 0 := by
  have h := (intCast_sqfree_apply n).trans moebius_sq
  split_ifs at h ⊢ <;> exact_mod_cast h

end Defs

/-! ### Multiplicativity, prime-power formulas, and convolution identities -/

section ArithmeticProperties

private lemma coe_sqfree_eq_pmul_moebius :
    (sqfree : ArithmeticFunction ℤ) = pmul μ μ := by
  ext n
  rw [natCoe_apply, intCast_sqfree_apply, pmul_apply, sq]

/-- The squarefree indicator `ArithmeticFunction.sqfree` is multiplicative. -/
@[arith_mult] theorem isMultiplicative_sqfree : sqfree.IsMultiplicative :=
  ⟨by simp, fun hmn ↦ by
    rw [sqfree_apply, sqfree_apply, sqfree_apply, isMultiplicative_moebius.map_mul_of_coprime hmn,
      Int.natAbs_mul, mul_pow]⟩

/-- At a prime power $p^e$ ($e \ge 1$), $\mathrm{sqfree}(p^e)$ equals $1$ if $e = 1$ else $0$. -/
theorem sqfree_apply_prime_pow {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    sqfree (p ^ e) = if e = 1 then 1 else 0 := by
  rw [sqfree_apply, moebius_apply_prime_pow hp (by omega)]
  split_ifs <;> simp

/-- At any prime $p$, $\mathrm{sqfree}(p) = 1$. -/
theorem sqfree_apply_prime {p : ℕ} (hp : p.Prime) : sqfree p = 1 := by
  simpa using sqfree_apply_prime_pow hp le_rfl

/-! #### Dirichlet convolution identities in `ArithmeticFunction ℤ` -/

/-- Dirichlet-inverse identity $\mathrm{sqfree} \ast \lambda = 1$ in `ArithmeticFunction ℤ`. -/
theorem sqfree_mul_liouville : (sqfree : ArithmeticFunction ℤ) * liouville = 1 := by
  rw [IsMultiplicative.eq_iff_eq_on_prime_powers _
    (isMultiplicative_sqfree.natCast.mul isMultiplicative_liouville) _ isMultiplicative_one]
  intro p i hp
  have hliouv : ∀ k : ℕ, liouville (p ^ k) = (-1 : ℤ) ^ k := fun k ↦ by
    rw [liouville_apply (pow_ne_zero k hp.ne_zero), cardFactors_apply_prime_pow hp]
  rcases i with _ | _ | r
  · simp [liouville_apply_one]
  · rw [pow_one, ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal (fun a b ↦ (sqfree : ArithmeticFunction ℤ) a * liouville b),
      hp.divisors, Finset.sum_pair hp.ne_one.symm]
    have hlp : liouville p = -1 := by simpa using hliouv 1
    rw [Nat.div_one, Nat.div_self hp.pos, natCoe_apply, natCoe_apply,
      isMultiplicative_sqfree.map_one, sqfree_apply_prime hp, hlp, liouville_apply_one,
      one_apply_ne hp.ne_one]
    norm_num
  · rw [ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal (fun a b ↦ (sqfree : ArithmeticFunction ℤ) a * liouville b),
      Nat.divisors_prime_pow hp]
    simp only [Finset.sum_map, Function.Embedding.coeFn_mk]
    rw [Finset.sum_range_succ' _ (r + 2), Finset.sum_range_succ' _ (r + 1)]
    have hzero : ∑ k ∈ Finset.range (r + 1), (sqfree : ArithmeticFunction ℤ) (p ^ (k + 1 + 1)) *
        liouville (p ^ (r + 1 + 1) / p ^ (k + 1 + 1)) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        rw [natCoe_apply, sqfree_apply_prime_pow hp (by omega), ite_eq_right (by omega),
          Nat.cast_zero, zero_mul]
    have hdiv0 : p ^ (r + 1 + 1) / p ^ 0 = p ^ (r + 2) := by simp
    have hdiv1 : p ^ (r + 1 + 1) / p ^ (0 + 1) = p ^ (r + 1) := Nat.pow_div (by omega) hp.pos
    have hne1 : p ^ (r + 1 + 1) ≠ 1 := (Nat.one_lt_pow (by omega) hp.one_lt).ne'
    rw [hzero, zero_add, hdiv0, hdiv1, pow_zero, zero_add, pow_one, natCoe_apply, natCoe_apply,
      isMultiplicative_sqfree.map_one, sqfree_apply_prime hp, hliouv (r + 2), hliouv (r + 1),
      one_apply_ne hne1]
    push_cast
    rw [pow_succ (-1 : ℤ) (r + 1)]
    ring

/-- Square-core identity $\mathrm{sqfree} \ast \zeta_{\square} = \zeta$ in
`ArithmeticFunction ℤ`. -/
theorem sqfree_mul_dilateSq_zeta :
    (sqfree : ArithmeticFunction ℤ) * dilateSq (ζ : ArithmeticFunction ℤ) =
      (ζ : ArithmeticFunction ℤ) := by
  have hsq : (sqfree : ArithmeticFunction ℤ) = (ζ : ArithmeticFunction ℤ) * dilateSq μ := by
    ext n
    simpa [natCoe_apply, intCast_sqfree_apply] using
      (coe_zeta_mul_dilateSq_moebius_apply (R := ℤ) n).symm
  rw [hsq, mul_assoc, ← dilateSq_mul, moebius_mul_coe_zeta, dilateSq_one, mul_one]

/-- Convolution identity $\psi \ast \lambda = \mathrm{id}_1$ in `ArithmeticFunction ℤ`. -/
theorem dedekindPsi_mul_liouville :
    dedekindPsi * liouville = (ArithmeticFunction.id : ArithmeticFunction ℤ) := by
  rw [dedekindPsi_def, ← coe_sqfree_eq_pmul_moebius, mul_comm (sqfree : ArithmeticFunction ℤ),
    mul_assoc, sqfree_mul_liouville, mul_one]

end ArithmeticProperties

/-! ### Dirichlet series, abscissae of absolute convergence, and Euler products -/

section LSeriesIdentities

private lemma one_sub_prime_cpow_neg_ne_zero {s : ℂ} (hs : 1 < s.re) (p : Nat.Primes) :
    1 - (p : ℂ) ^ (-s) ≠ 0 := by
  rw [sub_ne_zero, ne_comm]
  intro h
  have hnorm : ‖(p : ℂ) ^ (-s)‖ < 1 := by
    rw [Complex.norm_natCast_cpow_of_pos p.prop.pos, Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.prop.one_lt) (by linarith)
  rw [h, norm_one] at hnorm
  exact lt_irrefl 1 hnorm

private lemma one_sub_prime_cpow_neg_two_mul (s : ℂ) (p : Nat.Primes) :
    1 - (p : ℂ) ^ (-(2 * s)) = (1 - (p : ℂ) ^ (-s)) * (1 + (p : ℂ) ^ (-s)) := by
  rw [show -(2 * s) = (2 : ℕ) * (-s) by push_cast; ring, Complex.cpow_nat_mul]
  ring

/-! #### (i) Power sequence `pow k` and divisor-power sum `σ k` -/

private lemma term_pow_eq_term_one_sub (k : ℕ) (s : ℂ) (n : ℕ) :
    LSeries.term ↗(pow k) s n = LSeries.term 1 (s - k) n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [sub_eq_add_neg, ← TauCeti.LSeries.term_mul_natCast_cpow_neg 1 (-(k : ℂ)) s n]
    simp [hn, Complex.cpow_natCast]

/-- `L(pow k, s)` converges absolutely if and only if $\mathrm{Re}(s) > k + 1$. -/
theorem LSeriesSummable_pow_iff {k : ℕ} {s : ℂ} :
    LSeriesSummable ↗(pow k) s ↔ (k : ℝ) + 1 < s.re := by
  rw [LSeriesSummable, funext (term_pow_eq_term_one_sub k s), ← LSeriesSummable,
    LSeriesSummable_one_iff, Complex.sub_re, Complex.natCast_re]
  constructor <;> intro h <;> linarith

/-- The abscissa of absolute convergence of `ArithmeticFunction.pow k` is $k + 1$. -/
theorem abscissaOfAbsConv_pow (k : ℕ) : LSeries.abscissaOfAbsConv ↗(pow k) = k + 1 := by
  simpa only [LSeries.abscissaOfAbsConv, LSeriesSummable_pow_iff, Complex.ofReal_re, Set.Ioi_def,
    EReal.image_coe_Ioi, EReal.coe_add, EReal.coe_natCast, EReal.coe_one]
    using csInf_Ioo (EReal.coe_lt_top ((k : ℝ) + 1))

/-- For $\mathrm{Re}(s) > k + 1$, $L(\mathrm{id}_k, s) = \zeta(s - k)$. -/
theorem LSeries_pow {k : ℕ} {s : ℂ} (hs : (k : ℝ) + 1 < s.re) :
    LSeries ↗(pow k) s = riemannZeta (s - k) := by
  have hs' : 1 < (s - k).re := by rw [Complex.sub_re, Complex.natCast_re]; linarith
  rw [LSeries, tsum_congr (term_pow_eq_term_one_sub k s), ← LSeries, LSeries_one_eq_riemannZeta hs']

/-- `L(σ k, s)` converges absolutely if and only if $\mathrm{Re}(s) > k + 1$. -/
theorem LSeriesSummable_sigma_iff {k : ℕ} {s : ℂ} :
    LSeriesSummable ↗(σ k) s ↔ (k : ℝ) + 1 < s.re := by
  refine ⟨fun h ↦ LSeriesSummable_pow_iff.mp (Summable.of_norm <|
      h.norm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ LSeries.norm_term_le s ?_),
    fun hs ↦ ?_⟩
  · rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hle : pow k n ≤ σ k n := by
        rw [pow_apply, ite_eq_right (by simp [hn]), sigma_apply]
        exact Finset.single_le_sum (f := fun d : ℕ ↦ d ^ k) (fun _ _ ↦ Nat.zero_le _)
          (Nat.mem_divisors_self n hn)
      simpa only [Complex.norm_natCast] using (Nat.cast_le (α := ℝ)).mpr hle
  · have h1 : 1 < s.re := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hmul := ArithmeticFunction.LSeriesSummable_mul
      (f := (ζ : ArithmeticFunction ℂ)) (g := (pow k : ArithmeticFunction ℂ))
      (LSeriesSummable_zeta_iff.mpr h1) (LSeriesSummable_pow_iff.mpr hs)
    rwa [← natCoe_mul, zeta_mul_pow_eq_sigma] at hmul

/-- The abscissa of absolute convergence of `σ k` is $k + 1$. -/
theorem abscissaOfAbsConv_sigma (k : ℕ) : LSeries.abscissaOfAbsConv ↗(σ k) = k + 1 := by
  simpa only [LSeries.abscissaOfAbsConv, LSeriesSummable_sigma_iff, Complex.ofReal_re, Set.Ioi_def,
    EReal.image_coe_Ioi, EReal.coe_add, EReal.coe_natCast, EReal.coe_one]
    using csInf_Ioo (EReal.coe_lt_top ((k : ℝ) + 1))

/-- For $\mathrm{Re}(s) > k + 1$, $L(\sigma_k, s) = \zeta(s)\,\zeta(s - k)$. -/
theorem LSeries_sigma {k : ℕ} {s : ℂ} (hs : (k : ℝ) + 1 < s.re) :
    LSeries ↗(σ k) s = riemannZeta s * riemannZeta (s - k) := by
  have h1 : 1 < s.re := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hmul := ArithmeticFunction.LSeries_mul'
    (f := (ζ : ArithmeticFunction ℂ)) (g := (pow k : ArithmeticFunction ℂ))
    (LSeriesSummable_zeta_iff.mpr h1) (LSeriesSummable_pow_iff.mpr hs)
  rw [← natCoe_mul, zeta_mul_pow_eq_sigma] at hmul
  exact hmul.trans (congr_arg₂ (· * ·) (LSeries_zeta_eq_riemannZeta h1) (LSeries_pow hs))

/-- Euler product (`HasProd`) for `σ k` on $\mathrm{Re}(s) > k + 1$. -/
theorem LSeries_sigma_eulerProduct_hasProd {k : ℕ} {s : ℂ} (hs : (k : ℝ) + 1 < s.re) :
    HasProd (fun p : Nat.Primes ↦ ((1 - (p : ℂ) ^ (-s)) * (1 - (p : ℂ) ^ ((k : ℂ) - s)))⁻¹)
      (LSeries ↗(σ k) s) := by
  have h1 : 1 < s.re := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have h2 : 1 < (s - k).re := by rw [Complex.sub_re, Complex.natCast_re]; linarith
  rw [LSeries_sigma hs]
  exact ((riemannZeta_eulerProduct_hasProd h1).mul (riemannZeta_eulerProduct_hasProd h2)).congr_fun
    fun _ ↦ by rw [neg_sub, mul_inv]

/-- Euler product (`∏'`) for `σ k` on $\mathrm{Re}(s) > k + 1$. -/
theorem LSeries_sigma_eulerProduct_tprod {k : ℕ} {s : ℂ} (hs : (k : ℝ) + 1 < s.re) :
    ∏' p : Nat.Primes, ((1 - (p : ℂ) ^ (-s)) * (1 - (p : ℂ) ^ ((k : ℂ) - s)))⁻¹ =
      LSeries ↗(σ k) s := (LSeries_sigma_eulerProduct_hasProd hs).tprod_eq

/-! #### (ii) Jordan's totient `jordanTotient k` and Euler's totient `totient` -/

/-- For every $k \in \mathbb{N}$ and $\mathrm{Re}(s) > k + 1$, $L(J_k, s)$ converges absolutely. -/
theorem LSeriesSummable_jordanTotient {k : ℕ} {s : ℂ} (hs : (k : ℝ) + 1 < s.re) :
    LSeriesSummable ↗(jordanTotient k) s := by
  have h1 : 1 < s.re := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hmul := ArithmeticFunction.LSeriesSummable_mul
    (f := (μ : ArithmeticFunction ℂ))
    (g := ((pow k : ArithmeticFunction ℤ) : ArithmeticFunction ℂ))
    (LSeriesSummable_moebius_iff.mpr h1) (by simpa using LSeriesSummable_pow_iff.mpr hs)
  rwa [← intCoe_mul, ← jordanTotient_def] at hmul

/-- For $k \ge 1$, $L(J_k, s)$ converges absolutely if and only if $\mathrm{Re}(s) > k + 1$. -/
theorem LSeriesSummable_jordanTotient_iff {k : ℕ} (hk : 1 ≤ k) {s : ℂ} :
    LSeriesSummable ↗(jordanTotient k) s ↔ (k : ℝ) + 1 < s.re := by
  refine ⟨fun hJ ↦ ?_, LSeriesSummable_jordanTotient⟩
  by_contra! hle
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  let x : ℝ := max s.re (3 / 2)
  have hx_le : x ≤ (k : ℝ) + 1 := max_le hle (by linarith)
  have hJx : LSeriesSummable ↗(jordanTotient k) x := hJ.of_re_le_re (by simp [x])
  have hzx : LSeriesSummable ↗(ζ : ArithmeticFunction ℤ) x := LSeriesSummable_zeta_iff.mpr (by
    rw [Complex.ofReal_re]; exact lt_of_lt_of_le (by norm_num) (le_max_right s.re (3 / 2)))
  have hpow : LSeriesSummable ↗(pow k) x := by
    have hmul := ArithmeticFunction.LSeriesSummable_mul
      (f := (jordanTotient k : ArithmeticFunction ℂ))
      (g := ((ζ : ArithmeticFunction ℤ) : ArithmeticFunction ℂ)) hJx hzx
    rw [← intCoe_mul, jordanTotient_mul_coe_zeta] at hmul
    simpa using hmul
  have hgt : (k : ℝ) + 1 < x := by simpa using LSeriesSummable_pow_iff.mp hpow
  linarith

/-- For $k \ge 1$, the abscissa of absolute convergence of Jordan's totient $J_k$ is $k + 1$. -/
theorem abscissaOfAbsConv_jordanTotient {k : ℕ} (hk : 1 ≤ k) :
    LSeries.abscissaOfAbsConv ↗(jordanTotient k) = k + 1 := by
  simpa only [LSeries.abscissaOfAbsConv, LSeriesSummable_jordanTotient_iff hk, Complex.ofReal_re,
    Set.Ioi_def, EReal.image_coe_Ioi, EReal.coe_add, EReal.coe_natCast, EReal.coe_one]
    using csInf_Ioo (EReal.coe_lt_top ((k : ℝ) + 1))

/-- For $\mathrm{Re}(s) > k + 1$, $L(J_k, s) = \zeta(s - k) / \zeta(s)$. -/
theorem LSeries_jordanTotient {k : ℕ} {s : ℂ} (hs : (k : ℝ) + 1 < s.re) :
    LSeries ↗(jordanTotient k) s = riemannZeta (s - k) / riemannZeta s := by
  have h1 : 1 < s.re := by linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [eq_div_iff (riemannZeta_ne_zero_of_one_lt_re h1), ← LSeries_zeta_eq_riemannZeta h1]
  have hmul := ArithmeticFunction.LSeries_mul'
    (f := (jordanTotient k : ArithmeticFunction ℂ))
    (g := ((ζ : ArithmeticFunction ℤ) : ArithmeticFunction ℂ))
    (LSeriesSummable_jordanTotient hs)
    (show LSeriesSummable ↗(ζ : ArithmeticFunction ℤ) s from LSeriesSummable_zeta_iff.mpr h1)
  rw [← intCoe_mul, jordanTotient_mul_coe_zeta] at hmul
  have hpow : LSeries ↗((pow k : ArithmeticFunction ℤ)) s = riemannZeta (s - k) := by
    simpa using LSeries_pow hs
  exact hmul.symm.trans hpow

/-- Euler product (`HasProd`) for Jordan's totient $J_k$ on $\mathrm{Re}(s) > k + 1$. -/
theorem LSeries_jordanTotient_eulerProduct_hasProd {k : ℕ} {s : ℂ} (hs : (k : ℝ) + 1 < s.re) :
    HasProd (fun p : Nat.Primes ↦ (1 - (p : ℂ) ^ (-s)) / (1 - (p : ℂ) ^ ((k : ℂ) - s)))
      (LSeries ↗(jordanTotient k) s) := by
  have h1 : 1 < s.re := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have h2 : 1 < (s - k).re := by rw [Complex.sub_re, Complex.natCast_re]; linarith
  rw [LSeries_jordanTotient hs]
  exact ((riemannZeta_eulerProduct_hasProd h2).div₀ (riemannZeta_eulerProduct_hasProd h1)
    (riemannZeta_ne_zero_of_one_lt_re h1)).congr_fun fun _ ↦ by rw [neg_sub, inv_div_inv]

/-- Euler product (`∏'`) for Jordan's totient $J_k$ on $\mathrm{Re}(s) > k + 1$. -/
theorem LSeries_jordanTotient_eulerProduct_tprod {k : ℕ} {s : ℂ} (hs : (k : ℝ) + 1 < s.re) :
    ∏' p : Nat.Primes, (1 - (p : ℂ) ^ (-s)) / (1 - (p : ℂ) ^ ((k : ℂ) - s)) =
      LSeries ↗(jordanTotient k) s := (LSeries_jordanTotient_eulerProduct_hasProd hs).tprod_eq

private lemma coe_totient_eq_coe_jordanTotient_one : (↗totient : ℕ → ℂ) = ↗(jordanTotient 1) := by
  ext n
  simp [jordanTotient_one_apply]

/-- `L(totient, s)` converges absolutely if and only if $\mathrm{Re}(s) > 2$. -/
theorem LSeriesSummable_totient_iff {s : ℂ} : LSeriesSummable ↗totient s ↔ 2 < s.re := by
  rw [coe_totient_eq_coe_jordanTotient_one, LSeriesSummable_jordanTotient_iff le_rfl]; norm_num

/-- The abscissa of absolute convergence of Euler's totient `ArithmeticFunction.totient` is $2$. -/
theorem abscissaOfAbsConv_totient : LSeries.abscissaOfAbsConv ↗totient = 2 := by
  simpa only [LSeries.abscissaOfAbsConv, LSeriesSummable_totient_iff, Complex.ofReal_re,
    Set.Ioi_def, EReal.image_coe_Ioi] using
    (csInf_Ioo (EReal.coe_lt_top (2 : ℝ))).trans (by norm_cast)

/-- For $\mathrm{Re}(s) > 2$, $L(\varphi, s) = \zeta(s - 1) / \zeta(s)$. -/
theorem LSeries_totient {s : ℂ} (hs : 2 < s.re) :
    LSeries ↗totient s = riemannZeta (s - 1) / riemannZeta s := by
  rw [coe_totient_eq_coe_jordanTotient_one]
  simpa using LSeries_jordanTotient (k := 1) (by norm_num; linarith)

/-- Euler product (`HasProd`) for Euler's totient $\varphi$ on $\mathrm{Re}(s) > 2$. -/
theorem LSeries_totient_eulerProduct_hasProd {s : ℂ} (hs : 2 < s.re) :
    HasProd (fun p : Nat.Primes ↦ (1 - (p : ℂ) ^ (-s)) / (1 - (p : ℂ) ^ (1 - s)))
      (LSeries ↗totient s) := by
  rw [coe_totient_eq_coe_jordanTotient_one]
  simpa using LSeries_jordanTotient_eulerProduct_hasProd (k := 1) (by norm_num; linarith)

/-- Euler product (`∏'`) for Euler's totient $\varphi$ on $\mathrm{Re}(s) > 2$. -/
theorem LSeries_totient_eulerProduct_tprod {s : ℂ} (hs : 2 < s.re) :
    ∏' p : Nat.Primes, (1 - (p : ℂ) ^ (-s)) / (1 - (p : ℂ) ^ (1 - s)) = LSeries ↗totient s :=
  (LSeries_totient_eulerProduct_hasProd hs).tprod_eq

/-! #### (iii) Squares `dilateSq ζ`, Liouville `liouville`, `sqfree` ($\mu^2$), and `dedekindPsi` -/

private lemma term_dilateSq_zeta_sq (s : ℂ) (m : ℕ) :
    LSeries.term ↗(dilateSq (ζ : ArithmeticFunction ℤ)) s (m ^ 2) = LSeries.term 1 (2 * s) m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · have hm2 : m ^ 2 ≠ 0 := pow_ne_zero 2 hm
    rw [LSeries.term_of_ne_zero hm2, LSeries.term_of_ne_zero hm, dilateSq_apply_sq,
      natCoe_apply, zeta_apply_ne hm, Nat.cast_one, Int.cast_one, Pi.one_apply, Nat.cast_pow,
      ← Complex.natCast_cpow_natCast_mul, Nat.cast_ofNat]

private lemma term_dilateSq_zeta_eq_zero_of_notMem_range {s : ℂ} {n : ℕ}
    (hn : n ∉ Set.range (fun m : ℕ ↦ m ^ 2)) :
    LSeries.term ↗(dilateSq (ζ : ArithmeticFunction ℤ)) s n = 0 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hnsq : ¬ IsSquare n := fun ⟨m, hm⟩ ↦ hn ⟨m, hm.trans (sq m).symm ▸ rfl⟩
    rw [LSeries.term_of_ne_zero hn0, dilateSq_apply_of_not_isSquare _ hnsq, Int.cast_zero, zero_div]

private lemma LSeriesSummable_dilateSq_zeta_iff {s : ℂ} :
    LSeriesSummable ↗(dilateSq (ζ : ArithmeticFunction ℤ)) s ↔ 1 / 2 < s.re := by
  have hinj : Function.Injective (fun m : ℕ ↦ m ^ 2) := Nat.pow_left_injective (by norm_num)
  rw [LSeriesSummable,
    ← hinj.summable_iff (fun _ hn ↦ term_dilateSq_zeta_eq_zero_of_notMem_range hn),
    Function.comp_def]
  simp_rw [term_dilateSq_zeta_sq]
  rw [← LSeriesSummable, LSeriesSummable_one_iff]
  have hre : (2 * s).re = 2 * s.re := by simp
  rw [hre]; constructor <;> intro h <;> linarith

/-- The abscissa of absolute convergence of the positive square indicator
`dilateSq (ζ : ArithmeticFunction ℤ)` is $1 / 2$. -/
theorem abscissaOfAbsConv_dilateSq_zeta :
    LSeries.abscissaOfAbsConv ↗(dilateSq (ζ : ArithmeticFunction ℤ)) = 1 / 2 := by
  simpa only [LSeries.abscissaOfAbsConv, LSeriesSummable_dilateSq_zeta_iff, Complex.ofReal_re,
    Set.Ioi_def, EReal.image_coe_Ioi] using
    (csInf_Ioo (EReal.coe_lt_top (1 / 2 : ℝ))).trans (by rw [EReal.coe_div]; norm_cast)

private lemma LSeries_dilateSq_zeta {s : ℂ} (hs : 1 / 2 < s.re) :
    LSeries ↗(dilateSq (ζ : ArithmeticFunction ℤ)) s = riemannZeta (2 * s) := by
  have hinj : Function.Injective (fun m : ℕ ↦ m ^ 2) := Nat.pow_left_injective (by norm_num)
  have hsupp : Function.support (LSeries.term ↗(dilateSq (ζ : ArithmeticFunction ℤ)) s) ⊆
      Set.range (fun m : ℕ ↦ m ^ 2) :=
    fun _ hn ↦ by_contra fun hnr ↦ hn (term_dilateSq_zeta_eq_zero_of_notMem_range hnr)
  have hs2 : 1 < (2 * s).re := by simp; linarith
  rw [LSeries, ← hinj.tsum_eq hsupp]
  simp_rw [term_dilateSq_zeta_sq]
  exact LSeries_one_eq_riemannZeta hs2

/-- `L(liouville, s)` converges absolutely if and only if $\mathrm{Re}(s) > 1$. -/
theorem LSeriesSummable_liouville_iff {s : ℂ} : LSeriesSummable ↗liouville s ↔ 1 < s.re := by
  have hnorm : ∀ n, ‖LSeries.term ↗liouville s n‖ = ‖LSeries.term 1 s n‖ := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [hn, liouville_apply hn]
  rw [LSeriesSummable, ← summable_norm_iff, funext hnorm, summable_norm_iff,
    ← LSeriesSummable, LSeriesSummable_one_iff]

/-- For $\mathrm{Re}(s) > 1$, $L(\lambda, s) = \zeta(2 s) / \zeta(s)$. -/
theorem LSeries_liouville {s : ℂ} (hs : 1 < s.re) :
    LSeries ↗liouville s = riemannZeta (2 * s) / riemannZeta s := by
  have hconv : liouville * (ζ : ArithmeticFunction ℤ) = dilateSq (ζ : ArithmeticFunction ℤ) := by
    calc liouville * (ζ : ArithmeticFunction ℤ)
      _ = liouville * ((sqfree : ArithmeticFunction ℤ) * dilateSq (ζ : ArithmeticFunction ℤ)) := by
          rw [sqfree_mul_dilateSq_zeta]
      _ = ((sqfree : ArithmeticFunction ℤ) * liouville) * dilateSq (ζ : ArithmeticFunction ℤ) := by
          rw [← mul_assoc, mul_comm liouville]
      _ = dilateSq (ζ : ArithmeticFunction ℤ) := by rw [sqfree_mul_liouville, one_mul]
  rw [eq_div_iff (riemannZeta_ne_zero_of_one_lt_re hs), ← LSeries_zeta_eq_riemannZeta hs]
  have hmul := ArithmeticFunction.LSeries_mul'
    (f := (liouville : ArithmeticFunction ℂ))
    (g := ((ζ : ArithmeticFunction ℤ) : ArithmeticFunction ℂ))
    (LSeriesSummable_liouville_iff.mpr hs)
    (show LSeriesSummable ↗(ζ : ArithmeticFunction ℤ) s from LSeriesSummable_zeta_iff.mpr hs)
  rw [← intCoe_mul, hconv] at hmul
  exact hmul.symm.trans (LSeries_dilateSq_zeta (by linarith))

/-- Euler product (`HasProd`) for Liouville's function $\lambda$ on $\mathrm{Re}(s) > 1$. -/
theorem LSeries_liouville_eulerProduct_hasProd {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes ↦ (1 + (p : ℂ) ^ (-s))⁻¹) (LSeries ↗liouville s) := by
  have hs2 : 1 < (2 * s).re := by simp; linarith
  rw [LSeries_liouville hs]
  refine ((riemannZeta_eulerProduct_hasProd hs2).div₀ (riemannZeta_eulerProduct_hasProd hs)
    (riemannZeta_ne_zero_of_one_lt_re hs)).congr_fun fun p ↦ ?_
  rw [inv_div_inv, one_sub_prime_cpow_neg_two_mul, div_mul_eq_div_div,
    div_self (one_sub_prime_cpow_neg_ne_zero hs p), one_div]

/-- Euler product (`∏'`) for Liouville's function $\lambda$ on $\mathrm{Re}(s) > 1$. -/
theorem LSeries_liouville_eulerProduct_tprod {s : ℂ} (hs : 1 < s.re) :
    ∏' p : Nat.Primes, (1 + (p : ℂ) ^ (-s))⁻¹ = LSeries ↗liouville s :=
  (LSeries_liouville_eulerProduct_hasProd hs).tprod_eq

private lemma coe_sqfree_eq_moebius_sq : (↗sqfree : ℕ → ℂ) = fun n ↦ (μ n : ℂ) ^ 2 :=
  funext complexCast_sqfree_apply

/-- `L(sqfree, s)` converges absolutely if and only if $\mathrm{Re}(s) > 1$. -/
theorem LSeriesSummable_sqfree_iff {s : ℂ} : LSeriesSummable ↗sqfree s ↔ 1 < s.re := by
  rw [coe_sqfree_eq_moebius_sq]
  exact TauCeti.LSeriesSummable_moebius_sq_iff

/-- The abscissa of absolute convergence of `ArithmeticFunction.sqfree` is $1$. -/
theorem abscissaOfAbsConv_sqfree : LSeries.abscissaOfAbsConv ↗sqfree = 1 := by
  rw [coe_sqfree_eq_moebius_sq]
  exact TauCeti.abscissaOfAbsConv_moebius_sq

/-- For $\mathrm{Re}(s) > 1$, $L(\mu^2, s) = \zeta(s) / \zeta(2 s)$. -/
theorem LSeries_moebius_sq {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n ↦ (μ n : ℂ) ^ 2) s = riemannZeta s / riemannZeta (2 * s) := by
  have hs2 : 1 < (2 * s).re := by simp; linarith
  rw [eq_div_iff (riemannZeta_ne_zero_of_one_lt_re hs2), mul_comm,
    ← TauCeti.riemannZeta_eq_mul_LSeries_moebius_sq hs]

/-- For $\mathrm{Re}(s) > 1$, $L(\mathrm{sqfree}, s) = \zeta(s) / \zeta(2 s)$. -/
theorem LSeries_sqfree {s : ℂ} (hs : 1 < s.re) :
    LSeries ↗sqfree s = riemannZeta s / riemannZeta (2 * s) := by
  rw [coe_sqfree_eq_moebius_sq]
  exact LSeries_moebius_sq hs

/-- Euler product (`HasProd`) for `ArithmeticFunction.sqfree` on $\mathrm{Re}(s) > 1$. -/
theorem LSeries_sqfree_eulerProduct_hasProd {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes ↦ 1 + (p : ℂ) ^ (-s)) (LSeries ↗sqfree s) := by
  rw [coe_sqfree_eq_moebius_sq]
  exact TauCeti.LSeries_moebius_sq_eulerProduct_hasProd hs

/-- Euler product (`∏'`) for `ArithmeticFunction.sqfree` on $\mathrm{Re}(s) > 1$. -/
theorem LSeries_sqfree_eulerProduct_tprod {s : ℂ} (hs : 1 < s.re) :
    ∏' p : Nat.Primes, (1 + (p : ℂ) ^ (-s)) = LSeries ↗sqfree s :=
  (LSeries_sqfree_eulerProduct_hasProd hs).tprod_eq

/-- `L(μ^2, s)` converges absolutely if and only if $\mathrm{Re}(s) > 1$. -/
theorem LSeriesSummable_moebius_sq_iff {s : ℂ} :
    LSeriesSummable (fun n ↦ (μ n : ℂ) ^ 2) s ↔ 1 < s.re :=
  TauCeti.LSeriesSummable_moebius_sq_iff

/-- The abscissa of absolute convergence of $n \mapsto \mu(n)^2$ is $1$. -/
theorem abscissaOfAbsConv_moebius_sq : LSeries.abscissaOfAbsConv (fun n ↦ (μ n : ℂ) ^ 2) = 1 :=
  TauCeti.abscissaOfAbsConv_moebius_sq

/-- Euler product (`∏'`) for $n \mapsto \mu(n)^2$ on $\mathrm{Re}(s) > 1$. -/
theorem LSeries_moebius_sq_eulerProduct_tprod {s : ℂ} (hs : 1 < s.re) :
    ∏' p : Nat.Primes, (1 + (p : ℂ) ^ (-s)) = LSeries (fun n ↦ (μ n : ℂ) ^ 2) s :=
  (TauCeti.LSeries_moebius_sq_eulerProduct_hasProd hs).tprod_eq

/-- `L(dedekindPsi, s)` converges absolutely if and only if $\mathrm{Re}(s) > 2$. -/
theorem LSeriesSummable_dedekindPsi_iff {s : ℂ} : LSeriesSummable ↗dedekindPsi s ↔ 2 < s.re := by
  refine ⟨fun hpsi ↦ ?_, fun hs ↦ ?_⟩
  · have hpow1 : LSeriesSummable ↗(pow 1) s := Summable.of_norm <|
      hpsi.norm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ LSeries.norm_term_le s <| by
        rcases eq_or_ne n 0 with rfl | hn
        · simp
        · have hle : (n : ℤ) ≤ dedekindPsi n := by
            rw [dedekindPsi_apply]
            have hterm : (n : ℤ) = μ 1 ^ 2 * ((n / 1 : ℕ) : ℤ) := by simp
            exact hterm.trans_le (Finset.single_le_sum
              (f := fun d : ℕ ↦ μ d ^ 2 * ((n / d : ℕ) : ℤ))
              (fun d _ ↦ mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
              (Nat.one_mem_divisors.mpr hn))
          have hpos : (0 : ℤ) ≤ dedekindPsi n := (Nat.cast_nonneg n).trans hle
          rw [pow_apply, ite_eq_right (by simp [hn]), pow_one, Complex.norm_natCast,
            Complex.norm_intCast, abs_of_nonneg (by exact_mod_cast hpos)]
          exact_mod_cast hle
    have hgt := LSeriesSummable_pow_iff.mp hpow1
    norm_num at hgt; exact hgt
  · have hmul := ArithmeticFunction.LSeriesSummable_mul
      (f := (sqfree : ArithmeticFunction ℂ)) (g := (pow 1 : ArithmeticFunction ℂ))
      (LSeriesSummable_sqfree_iff.mpr (by linarith))
      (LSeriesSummable_pow_iff.mpr (by norm_num; linarith))
    have hpsi : (sqfree : ArithmeticFunction ℂ) * (pow 1 : ArithmeticFunction ℂ) =
        (dedekindPsi : ArithmeticFunction ℂ) := by
      rw [← natCoe_mul, pow_one_eq_id, ← coe_coe (f := sqfree * ArithmeticFunction.id),
        natCoe_mul, coe_sqfree_eq_pmul_moebius, ← dedekindPsi_def]
    rwa [hpsi] at hmul

/-- The abscissa of absolute convergence of Dedekind's psi function `dedekindPsi` is $2$. -/
theorem abscissaOfAbsConv_dedekindPsi : LSeries.abscissaOfAbsConv ↗dedekindPsi = 2 := by
  simpa only [LSeries.abscissaOfAbsConv, LSeriesSummable_dedekindPsi_iff, Complex.ofReal_re,
    Set.Ioi_def, EReal.image_coe_Ioi] using
    (csInf_Ioo (EReal.coe_lt_top (2 : ℝ))).trans (by norm_cast)

/-- For $\mathrm{Re}(s) > 2$, $L(\psi, s) = \zeta(s)\,\zeta(s - 1) / \zeta(2 s)$. -/
theorem LSeries_dedekindPsi {s : ℂ} (hs : 2 < s.re) :
    LSeries ↗dedekindPsi s = riemannZeta s * riemannZeta (s - 1) / riemannZeta (2 * s) := by
  have hp1 : ((1 : ℕ) : ℝ) + 1 < s.re := by norm_num; linarith
  have h1 : 1 < s.re := by linarith
  have hmul := ArithmeticFunction.LSeries_mul'
    (f := (sqfree : ArithmeticFunction ℂ)) (g := (pow 1 : ArithmeticFunction ℂ))
    (LSeriesSummable_sqfree_iff.mpr h1) (LSeriesSummable_pow_iff.mpr hp1)
  have hpsi : (sqfree : ArithmeticFunction ℂ) * (pow 1 : ArithmeticFunction ℂ) =
      (dedekindPsi : ArithmeticFunction ℂ) := by
    rw [← natCoe_mul, pow_one_eq_id, ← coe_coe (f := sqfree * ArithmeticFunction.id),
      natCoe_mul, coe_sqfree_eq_pmul_moebius, ← dedekindPsi_def]
  rw [hpsi] at hmul
  exact hmul.trans ((congr_arg₂ (· * ·) (LSeries_sqfree h1) (LSeries_pow hp1)).trans
    (by rw [Nat.cast_one]; ring))

/-- Euler product (`HasProd`) for Dedekind's psi function $\psi$ on $\mathrm{Re}(s) > 2$. -/
theorem LSeries_dedekindPsi_eulerProduct_hasProd {s : ℂ} (hs : 2 < s.re) :
    HasProd (fun p : Nat.Primes ↦ (1 + (p : ℂ) ^ (-s)) / (1 - (p : ℂ) ^ (1 - s)))
      (LSeries ↗dedekindPsi s) := by
  have h1 : 1 < s.re := by linarith
  have hs1 : 1 < (s - 1).re := by rw [Complex.sub_re, Complex.one_re]; linarith
  rw [LSeries_dedekindPsi hs, show riemannZeta s * riemannZeta (s - 1) / riemannZeta (2 * s) =
      (riemannZeta s / riemannZeta (2 * s)) * riemannZeta (s - 1) by ring, ← LSeries_sqfree h1]
  exact ((LSeries_sqfree_eulerProduct_hasProd h1).mul
    (riemannZeta_eulerProduct_hasProd hs1)).congr_fun fun _ ↦ by rw [neg_sub, div_eq_mul_inv]

/-- Euler product (`∏'`) for Dedekind's psi function $\psi$ on $\mathrm{Re}(s) > 2$. -/
theorem LSeries_dedekindPsi_eulerProduct_tprod {s : ℂ} (hs : 2 < s.re) :
    ∏' p : Nat.Primes, (1 + (p : ℂ) ^ (-s)) / (1 - (p : ℂ) ^ (1 - s)) = LSeries ↗dedekindPsi s :=
  (LSeries_dedekindPsi_eulerProduct_hasProd hs).tprod_eq

end LSeriesIdentities

/-! ### Special values and explicit non-vacuity / boundary separation witnesses -/

section SpecialValuesAndWitnesses
/-- Convergent special value $L(\mathrm{sqfree}, 2) = 15 / \pi^2$. -/
theorem LSeries_sqfree_two : LSeries ↗sqfree 2 = 15 / (Real.pi : ℂ) ^ 2 := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [LSeries_sqfree (by norm_num), show (2 : ℂ) * 2 = 4 by norm_num,
    riemannZeta_two, riemannZeta_four]
  field_simp; ring

/-- Convergent special value $L(\mu^2, 2) = 15 / \pi^2$. -/
theorem LSeries_moebius_sq_two : LSeries (fun n ↦ (μ n : ℂ) ^ 2) 2 = 15 / (Real.pi : ℂ) ^ 2 := by
  rw [← coe_sqfree_eq_moebius_sq, LSeries_sqfree_two]

/-- Convergent special value $L(\lambda, 2) = \pi^2 / 15$. -/
theorem LSeries_liouville_two : LSeries ↗liouville 2 = (Real.pi : ℂ) ^ 2 / 15 := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [LSeries_liouville (by norm_num), show (2 : ℂ) * 2 = 4 by norm_num,
    riemannZeta_four, riemannZeta_two]
  field_simp; ring

/-- Convergent special value $L(\varphi, 3) = \zeta(2) / \zeta(3)$. -/
theorem LSeries_totient_three : LSeries ↗totient 3 = riemannZeta 2 / riemannZeta 3 := by
  rw [LSeries_totient (by norm_num), show (3 : ℂ) - 1 = 2 by norm_num]

/-- Convergent special value $L(\psi, 3) = \zeta(3)\,\zeta(2) / \zeta(6)$. -/
theorem LSeries_dedekindPsi_three :
    LSeries ↗dedekindPsi 3 = riemannZeta 3 * riemannZeta 2 / riemannZeta 6 := by
  rw [LSeries_dedekindPsi (by norm_num), show (3 : ℂ) - 1 = 2 by norm_num,
    show (2 : ℂ) * 3 = 6 by norm_num]

/-- Composite positive witness: $6 = 2 \cdot 3$ is squarefree, so $\mathrm{sqfree}(6) = 1$. -/
theorem sqfree_six : sqfree 6 = 1 := by
  rw [show (6 : ℕ) = 2 * 3 by norm_num, isMultiplicative_sqfree.map_mul_of_coprime (by decide),
    sqfree_apply_prime Nat.prime_two, sqfree_apply_prime Nat.prime_three, mul_one]

/-- Composite negative witness: $4 = 2^2$ is not squarefree, so $\mathrm{sqfree}(4) = 0$. -/
theorem sqfree_four : sqfree 4 = 0 := by
  simpa using sqfree_apply_prime_pow Nat.prime_two (e := 2) (by decide)

/-- Boundary non-summability witness: $L(\mathrm{sqfree}, 1)$ does not converge absolutely. -/
theorem not_LSeriesSummable_sqfree_one : ¬ LSeriesSummable ↗sqfree 1 := by
  rw [LSeriesSummable_sqfree_iff]; norm_num

/-- Boundary non-summability witness: $L(\psi, 2)$ does not converge absolutely. -/
theorem not_LSeriesSummable_dedekindPsi_two : ¬ LSeriesSummable ↗dedekindPsi 2 := by
  rw [LSeriesSummable_dedekindPsi_iff]; norm_num

end SpecialValuesAndWitnesses

end ArithmeticFunction
