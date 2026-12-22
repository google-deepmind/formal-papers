module

public import PaperLib.Combinatorics.Enumerative.DerivativePolynomial.Basic
public import PaperLib.Combinatorics.Enumerative.DerivativePolynomial.FramedPerm

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Josuat-Vergès' Combinatorial Formula and André's Exponential Generating Function

This module identifies Hoffman's tangent and secant derivative polynomials $P_n(X), Q_n(X)$ with
Josuat-Vergès' framed peak--valley--run generating polynomials on `Equiv.Perm (Fin n)`, deduces the
exact constant-term and parity evaluations in terms of the Euler zigzag numbers `Nat.eulerZigzag`,
and establishes André's exponential generating function $\sum_{n=0}^{\infty} E_n z^n / n! =
\tan z + (\cos z)^{-1}$ on the sharp open disk $\lvert z \rvert < \pi / 2$, together with its odd,
even, positive-index, and type-B scaled corollaries.

## Main results

* `PaperLib.Polynomial.hoffmanP_eq_josuatVergesP`, `PaperLib.Polynomial.hoffmanP_eq_sum_perm`,
  `PaperLib.Polynomial.aeval_hoffmanP_eq_sum_perm`,
  `PaperLib.Polynomial.hoffmanQ_eq_josuatVergesQ`, `PaperLib.Polynomial.hoffmanQ_eq_sum_perm`,
  `PaperLib.Polynomial.aeval_hoffmanQ_eq_sum_perm`,
  `PaperLib.Polynomial.hoffmanP_zero_ne_josuatVergesP_zero`: Josuat-Vergès' combinatorial formulas
  for $P_n(X)$ ($n \ge 1$) and $Q_n(X)$ ($n \ge 0$), their algebra evaluations, and sharpness at
  $n = 0$.
* `PaperLib.Polynomial.eval_zero_hoffmanP`, `PaperLib.Polynomial.eval_zero_hoffmanQ`,
  `PaperLib.Polynomial.eval_zero_hoffmanP_add_hoffmanQ`, `PaperLib.Polynomial.aeval_zero_hoffmanP`,
  `PaperLib.Polynomial.aeval_zero_hoffmanQ`,
  `PaperLib.Polynomial.aeval_zero_hoffmanP_add_hoffmanQ`: constant-term parity refinements and
  Euler zigzag evaluations $P_n(0) + Q_n(0) = E_n$ for all $n$.
* `PaperLib.Real.hasSum_eulerZigzag_egf`, `PaperLib.Real.summable_eulerZigzag_egf`,
  `PaperLib.Real.tsum_eulerZigzag_egf`, `PaperLib.Real.hasSum_eulerZigzag_odd_egf`,
  `PaperLib.Real.tsum_eulerZigzag_odd_egf`, `PaperLib.Real.hasSum_eulerZigzag_even_egf`,
  `PaperLib.Real.tsum_eulerZigzag_even_egf`, `PaperLib.Real.hasSum_eulerZigzag_pos_egf`,
  `PaperLib.Real.one_add_tsum_eulerZigzag_succ_egf`,
  `PaperLib.Real.hasSum_two_pow_mul_eulerZigzag_pos_egf`,
  `PaperLib.Real.one_add_tsum_two_pow_mul_eulerZigzag_succ_egf`: André's exponential generating
  function and its odd/even subseries, positive-index form, and scaled type-B corollary.
* `PaperLib.Real.not_summable_eulerZigzag_egf_pi_div_two`: boundary divergence sharpness at
  $z = \pi / 2$.

## References

* M. E. Hoffman, *Derivative polynomials for tangent and secant*, Amer. Math. Monthly **102**
  (1995), 23–30, `doi:10.1080/00029890.1995.11990528`.
* D. Foata and M.-P. Schützenberger, *Nombres d'Euler et permutations alternantes*, in *A Survey of
  Combinatorial Theory*, North-Holland, 1973, 173–187, `doi:10.1016/b978-0-7204-2262-7.50021-1`.
* R. P. Stanley, *A survey of alternating permutations*, Contemp. Math. **531** (2010), 165–196,
  `doi:10.1090/conm/531/10466`.
* R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Cambridge Univ. Press, 1999,
  `doi:10.1017/cbo9780511609589`.
* L. Comtet, *Advanced Combinatorics*, D. Reidel, 1974, `doi:10.1007/978-94-010-2196-8`.
* Qiongqiong Pan, *A new combinatorial formula for alternating descent polynomials*,
  arXiv:2207.06212 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped Polynomial

/-! ### Josuat-Vergès' combinatorial formula and constant-term Euler zigzag identities -/

section PolynomialSection

open _root_.Polynomial

namespace PaperLib.Polynomial

/-- Josuat-Vergès' identity for tangent derivative polynomials: for every `1 ≤ n`, Hoffman's
polynomial `hoffmanP n` equals the top-framed peak--valley polynomial
`PaperLib.Equiv.Perm.josuatVergesP n`. -/
theorem hoffmanP_eq_josuatVergesP {n : ℕ} (hn : 1 ≤ n) :
    hoffmanP n = PaperLib.Equiv.Perm.josuatVergesP n := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases m.eq_zero_or_pos with rfl | hm
    · rw [hoffmanP_one, PaperLib.Equiv.Perm.josuatVergesP_one]
    · rw [hoffmanP_succ, ih hm, PaperLib.Equiv.Perm.josuatVergesP_succ hm]

/-- Explicit symmetric-group sum formula for Hoffman's tangent derivative polynomial `hoffmanP n`
when `1 ≤ n`. -/
theorem hoffmanP_eq_sum_perm {n : ℕ} (hn : 1 ≤ n) :
    hoffmanP n =
      ∑ σ : _root_.Equiv.Perm (Fin n),
        X ^ PaperLib.Equiv.Perm.topDoubleMonotone σ *
          (1 + X ^ 2) ^ PaperLib.Equiv.Perm.topValleys σ := by
  rw [hoffmanP_eq_josuatVergesP hn, PaperLib.Equiv.Perm.josuatVergesP_def]

/-- Josuat-Vergès' identity for secant derivative polynomials: for every `n : ℕ`, Hoffman's
polynomial `hoffmanQ n` equals the zero-top-framed polynomial
`PaperLib.Equiv.Perm.josuatVergesQ n`. -/
theorem hoffmanQ_eq_josuatVergesQ (n : ℕ) :
    hoffmanQ n = PaperLib.Equiv.Perm.josuatVergesQ n := by
  induction n with
  | zero => rw [hoffmanQ_zero, PaperLib.Equiv.Perm.josuatVergesQ_zero]
  | succ m ih => rw [hoffmanQ_succ, ih, PaperLib.Equiv.Perm.josuatVergesQ_succ]

/-- Explicit symmetric-group sum formula for Hoffman's secant derivative polynomial `hoffmanQ n`
for every `n : ℕ`. -/
theorem hoffmanQ_eq_sum_perm (n : ℕ) :
    hoffmanQ n =
      ∑ σ : _root_.Equiv.Perm (Fin n),
        X ^ PaperLib.Equiv.Perm.zeroTopDoubleMonotone σ *
          (1 + X ^ 2) ^ PaperLib.Equiv.Perm.zeroTopValleys σ := by
  rw [hoffmanQ_eq_josuatVergesQ, PaperLib.Equiv.Perm.josuatVergesQ_def]

section AlgebraSum

variable {A : Type*} [CommRing A]

/-- Over any commutative ring `A`, evaluating `hoffmanP n` (`1 ≤ n`) at `a : A` expands as the
top-framed permutation sum `∑ σ, a^(dda(σ)) * (1 + a^2)^(val(σ))`. -/
theorem aeval_hoffmanP_eq_sum_perm {n : ℕ} (hn : 1 ≤ n) (a : A) :
    aeval a (hoffmanP n) =
      ∑ σ : _root_.Equiv.Perm (Fin n),
        a ^ PaperLib.Equiv.Perm.topDoubleMonotone σ *
          (1 + a ^ 2) ^ PaperLib.Equiv.Perm.topValleys σ := by
  rw [hoffmanP_eq_sum_perm hn, map_sum]
  simp

/-- Over any commutative ring `A`, evaluating `hoffmanQ n` at `a : A` expands as the
zero-top-framed permutation sum `∑ σ, a^(dda₀(σ)) * (1 + a^2)^(val₀(σ))`. -/
theorem aeval_hoffmanQ_eq_sum_perm (n : ℕ) (a : A) :
    aeval a (hoffmanQ n) =
      ∑ σ : _root_.Equiv.Perm (Fin n),
        a ^ PaperLib.Equiv.Perm.zeroTopDoubleMonotone σ *
          (1 + a ^ 2) ^ PaperLib.Equiv.Perm.zeroTopValleys σ := by
  rw [hoffmanQ_eq_sum_perm, map_sum]
  simp

end AlgebraSum

/-- Sharpness of `1 ≤ n` in `hoffmanP_eq_josuatVergesP`: at `n = 0`, `hoffmanP 0 = X` whereas
`PaperLib.Equiv.Perm.josuatVergesP 0 = 1`. -/
theorem hoffmanP_zero_ne_josuatVergesP_zero :
    hoffmanP 0 ≠ PaperLib.Equiv.Perm.josuatVergesP 0 := by
  intro h
  have he := congrArg (eval 0) h
  rw [hoffmanP_zero, PaperLib.Equiv.Perm.josuatVergesP_zero, eval_X, eval_one] at he
  exact zero_ne_one he

/-- Constant-term parity evaluation of `hoffmanP n`: `(hoffmanP n).eval 0` vanishes for even `n`
and equals `(Nat.eulerZigzag n : ℤ)` for odd `n`. -/
theorem eval_zero_hoffmanP (n : ℕ) :
    (hoffmanP n).eval 0 = if Even n then 0 else (Nat.eulerZigzag n : ℤ) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [hoffmanP_zero, Even.zero]
  · rw [hoffmanP_eq_josuatVergesP hn, PaperLib.Equiv.Perm.eval_zero_josuatVergesP hn]

/-- Constant-term parity evaluation of `hoffmanQ n`: `(hoffmanQ n).eval 0` equals
`(Nat.eulerZigzag n : ℤ)` for even `n` and vanishes for odd `n`. -/
theorem eval_zero_hoffmanQ (n : ℕ) :
    (hoffmanQ n).eval 0 = if Even n then (Nat.eulerZigzag n : ℤ) else 0 := by
  rw [hoffmanQ_eq_josuatVergesQ, PaperLib.Equiv.Perm.eval_zero_josuatVergesQ]

/-- Even-index constant term $P_{2m}(0) = 0$. -/
@[simp, grind =]
theorem eval_zero_hoffmanP_two_mul (m : ℕ) : (hoffmanP (2 * m)).eval 0 = 0 := by
  simp [eval_zero_hoffmanP]

/-- Even-index constant term $Q_{2m}(0) = E_{2m}$. -/
@[simp, grind =]
theorem eval_zero_hoffmanQ_two_mul (m : ℕ) :
    (hoffmanQ (2 * m)).eval 0 = (Nat.eulerZigzag (2 * m) : ℤ) := by
  simp [eval_zero_hoffmanQ]

/-- Odd-index constant term $P_{2m+1}(0) = E_{2m+1}$. -/
@[grind =]
theorem eval_zero_hoffmanP_two_mul_add_one (m : ℕ) :
    (hoffmanP (2 * m + 1)).eval 0 = (Nat.eulerZigzag (2 * m + 1) : ℤ) := by
  rw [eval_zero_hoffmanP]
  have hodd : ¬ Even (2 * m + 1) := by simp
  simp [hodd]

/-- Odd-index constant term $Q_{2m+1}(0) = 0$. -/
@[grind =]
theorem eval_zero_hoffmanQ_two_mul_add_one (m : ℕ) : (hoffmanQ (2 * m + 1)).eval 0 = 0 := by
  rw [eval_zero_hoffmanQ]
  have hodd : ¬ Even (2 * m + 1) := by simp
  simp [hodd]

/-- For every `n : ℕ`, the constant terms of `hoffmanP n` and `hoffmanQ n` sum to the Euler zigzag
number `Nat.eulerZigzag n`. -/
theorem eval_zero_hoffmanP_add_hoffmanQ (n : ℕ) :
    (hoffmanP n).eval 0 + (hoffmanQ n).eval 0 = (Nat.eulerZigzag n : ℤ) := by
  rw [eval_zero_hoffmanP, eval_zero_hoffmanQ]
  split_ifs <;> simp

private lemma aeval_zero_int_poly {A : Type*} [CommRing A] (p : ℤ[X]) :
    aeval (0 : A) p = ((p.eval 0 : ℤ) : A) := by
  induction p using _root_.Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n k =>
    rcases n.eq_zero_or_pos with rfl | hn
    · simp
    · simp [zero_pow (Nat.ne_of_gt hn)]

section AlgebraZeroEval

variable {A : Type*} [CommRing A]

/-- Constant-term evaluation of `hoffmanP n` at `0 : A` in any commutative ring `A`. -/
theorem aeval_zero_hoffmanP (n : ℕ) :
    aeval (0 : A) (hoffmanP n) = if Even n then 0 else (Nat.eulerZigzag n : A) := by
  rw [aeval_zero_int_poly, eval_zero_hoffmanP]
  split_ifs <;> simp

/-- Constant-term evaluation of `hoffmanQ n` at `0 : A` in any commutative ring `A`. -/
theorem aeval_zero_hoffmanQ (n : ℕ) :
    aeval (0 : A) (hoffmanQ n) = if Even n then (Nat.eulerZigzag n : A) else 0 := by
  rw [aeval_zero_int_poly, eval_zero_hoffmanQ]
  split_ifs <;> simp

/-- In any commutative ring `A`, `P_n(0) + Q_n(0) = E_n` for every `n : ℕ`. -/
theorem aeval_zero_hoffmanP_add_hoffmanQ (n : ℕ) :
    aeval (0 : A) (hoffmanP n) + aeval (0 : A) (hoffmanQ n) = (Nat.eulerZigzag n : A) := by
  rw [aeval_zero_int_poly, aeval_zero_int_poly, ← Int.cast_add, eval_zero_hoffmanP_add_hoffmanQ,
    Int.cast_natCast]

end AlgebraZeroEval

end PaperLib.Polynomial

end PolynomialSection

/-! ### André's exponential generating function and parity/type-B corollaries -/

section RealSection

open _root_.Real

namespace PaperLib.Real

private lemma hasSum_hoffmanP_zero_egf {z : ℝ} (hz : |z| < _root_.Real.pi / 2) :
    HasSum
      (fun n : ℕ ↦
        _root_.Polynomial.aeval (0 : ℝ) (PaperLib.Polynomial.hoffmanP n) * z ^ n / n.factorial)
      (tan z) := by
  have hz' : |z| < _root_.Real.pi / 2 - |arctan 0| := by simpa using hz
  have h := hasSum_hoffmanP_egf (x := 0) hz'
  simpa [tan_eq_sin_div_cos] using h

private lemma hasSum_hoffmanQ_zero_egf {z : ℝ} (hz : |z| < _root_.Real.pi / 2) :
    HasSum
      (fun n : ℕ ↦
        _root_.Polynomial.aeval (0 : ℝ) (PaperLib.Polynomial.hoffmanQ n) * z ^ n / n.factorial)
      (cos z)⁻¹ := by
  have hz' : |z| < _root_.Real.pi / 2 - |arctan 0| := by simpa using hz
  have h := hasSum_hoffmanQ_egf (x := 0) hz'
  simpa [one_div] using h

/-- André's exponential generating function (`HasSum` form): for every real `z` with
`|z| < Real.pi / 2`,
`∑_{n ≥ 0} E_n * z^n / n! = tan z + (cos z)⁻¹`. -/
theorem hasSum_eulerZigzag_egf {z : ℝ} (hz : |z| < _root_.Real.pi / 2) :
    HasSum (fun n : ℕ ↦ (Nat.eulerZigzag n : ℝ) * z ^ n / n.factorial)
      (tan z + (cos z)⁻¹) := by
  convert (hasSum_hoffmanP_zero_egf hz).add (hasSum_hoffmanQ_zero_egf hz) using 1
  ext n
  rw [← add_div, ← add_mul, PaperLib.Polynomial.aeval_zero_hoffmanP_add_hoffmanQ]

/-- Summability of the Euler zigzag exponential generating series for `|z| < Real.pi / 2`. -/
theorem summable_eulerZigzag_egf {z : ℝ} (hz : |z| < _root_.Real.pi / 2) :
    Summable fun n : ℕ ↦ (Nat.eulerZigzag n : ℝ) * z ^ n / n.factorial :=
  (hasSum_eulerZigzag_egf hz).summable

/-- André's exponential generating function (`tsum` form): for `|z| < Real.pi / 2`,
`∑' n : ℕ, E_n * z^n / n! = tan z + (cos z)⁻¹`. -/
theorem tsum_eulerZigzag_egf {z : ℝ} (hz : |z| < _root_.Real.pi / 2) :
    (∑' n : ℕ, (Nat.eulerZigzag n : ℝ) * z ^ n / n.factorial) = tan z + (cos z)⁻¹ :=
  (hasSum_eulerZigzag_egf hz).tsum_eq

/-- Odd subseries of André's exponential generating function (`HasSum` form): for
`|z| < Real.pi / 2`, `∑_{m ≥ 0} E_{2m+1} * z^{2m+1} / (2m+1)! = tan z`. -/
theorem hasSum_eulerZigzag_odd_egf {z : ℝ} (hz : |z| < _root_.Real.pi / 2) :
    HasSum
      (fun m : ℕ ↦ (Nat.eulerZigzag (2 * m + 1) : ℝ) * z ^ (2 * m + 1) / (2 * m + 1).factorial)
      (tan z) := by
  let g : ℕ → ℝ := fun n ↦
    _root_.Polynomial.aeval (0 : ℝ) (PaperLib.Polynomial.hoffmanP n) * z ^ n / n.factorial
  have hinj : Function.Injective (fun m : ℕ ↦ 2 * m + 1) := fun _ _ h ↦ by dsimp only at h; omega
  have hvan : ∀ n ∉ Set.range (fun m : ℕ ↦ 2 * m + 1), g n = 0 := by
    intro n hn
    have hev : Even n := by
      rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
      · exact even_two_mul m
      · exact absurd ⟨m, rfl⟩ hn
    simp [g, PaperLib.Polynomial.aeval_zero_hoffmanP, hev]
  have hcomp : g ∘ (fun m : ℕ ↦ 2 * m + 1) = fun m : ℕ ↦
      (Nat.eulerZigzag (2 * m + 1) : ℝ) * z ^ (2 * m + 1) / (2 * m + 1).factorial := by
    ext m
    have hodd : ¬ Even (2 * m + 1) := by simp
    simp [g, Function.comp_apply, PaperLib.Polynomial.aeval_zero_hoffmanP, hodd]
  rw [← hcomp]
  exact (hinj.hasSum_iff hvan).mpr (hasSum_hoffmanP_zero_egf hz)

/-- Odd subseries (`tsum` form): `∑' m, E_{2m+1} * z^{2m+1} / (2m+1)! = tan z` for
`|z| < Real.pi / 2`. -/
theorem tsum_eulerZigzag_odd_egf {z : ℝ} (hz : |z| < _root_.Real.pi / 2) :
    (∑' m : ℕ, (Nat.eulerZigzag (2 * m + 1) : ℝ) * z ^ (2 * m + 1) / (2 * m + 1).factorial) =
      tan z :=
  (hasSum_eulerZigzag_odd_egf hz).tsum_eq

/-- Even subseries of André's exponential generating function (`HasSum` form): for
`|z| < Real.pi / 2`, `∑_{m ≥ 0} E_{2m} * z^{2m} / (2m)! = (cos z)⁻¹`. -/
theorem hasSum_eulerZigzag_even_egf {z : ℝ} (hz : |z| < _root_.Real.pi / 2) :
    HasSum (fun m : ℕ ↦ (Nat.eulerZigzag (2 * m) : ℝ) * z ^ (2 * m) / (2 * m).factorial)
      (cos z)⁻¹ := by
  let g : ℕ → ℝ := fun n ↦
    _root_.Polynomial.aeval (0 : ℝ) (PaperLib.Polynomial.hoffmanQ n) * z ^ n / n.factorial
  have hinj : Function.Injective (fun m : ℕ ↦ 2 * m) := fun _ _ h ↦ by dsimp only at h; omega
  have hvan : ∀ n ∉ Set.range (fun m : ℕ ↦ 2 * m), g n = 0 := by
    intro n hn
    have hodd : ¬ Even n := fun ⟨m, hm⟩ ↦ hn ⟨m, by dsimp only; omega⟩
    simp [g, PaperLib.Polynomial.aeval_zero_hoffmanQ, hodd]
  have hcomp : g ∘ (fun m : ℕ ↦ 2 * m) = fun m : ℕ ↦
      (Nat.eulerZigzag (2 * m) : ℝ) * z ^ (2 * m) / (2 * m).factorial := by
    ext m
    simp [g, Function.comp_apply, PaperLib.Polynomial.aeval_zero_hoffmanQ]
  rw [← hcomp]
  exact (hinj.hasSum_iff hvan).mpr (hasSum_hoffmanQ_zero_egf hz)

/-- Even subseries (`tsum` form): `∑' m, E_{2m} * z^{2m} / (2m)! = (cos z)⁻¹` for
`|z| < Real.pi / 2`. -/
theorem tsum_eulerZigzag_even_egf {z : ℝ} (hz : |z| < _root_.Real.pi / 2) :
    (∑' m : ℕ, (Nat.eulerZigzag (2 * m) : ℝ) * z ^ (2 * m) / (2 * m).factorial) = (cos z)⁻¹ :=
  (hasSum_eulerZigzag_even_egf hz).tsum_eq

/-- Positive-index form of André's exponential generating function (`HasSum` form): for
`|z| < Real.pi / 2`, `∑_{n ≥ 0} E_{n+1} * z^{n+1} / (n+1)! = tan z + (cos z)⁻¹ - 1`. -/
theorem hasSum_eulerZigzag_pos_egf {z : ℝ} (hz : |z| < _root_.Real.pi / 2) :
    HasSum (fun n : ℕ ↦ (Nat.eulerZigzag (n + 1) : ℝ) * z ^ (n + 1) / (n + 1).factorial)
      (tan z + (cos z)⁻¹ - 1) := by
  have h := (hasSum_nat_add_iff' 1).mpr (hasSum_eulerZigzag_egf hz)
  simpa [Finset.sum_range_one, Nat.eulerZigzag_zero] using h

/-- Positive-index `tsum` identity `1 + ∑' n, E_{n+1} * z^{n+1} / (n+1)! = tan z + (cos z)⁻¹`
for `|z| < Real.pi / 2`. -/
theorem one_add_tsum_eulerZigzag_succ_egf {z : ℝ} (hz : |z| < _root_.Real.pi / 2) :
    1 + (∑' n : ℕ, (Nat.eulerZigzag (n + 1) : ℝ) * z ^ (n + 1) / (n + 1).factorial) =
      tan z + (cos z)⁻¹ := by
  rw [(hasSum_eulerZigzag_pos_egf hz).tsum_eq]
  ring

/-- Scaled type-B down-up positive-index exponential generating function (`HasSum` form): for
`|z| < Real.pi / 4`,
`∑_{n ≥ 0} (2^{n+1} * E_{n+1}) * z^{n+1} / (n+1)! = tan (2 * z) + (cos (2 * z))⁻¹ - 1`. -/
theorem hasSum_two_pow_mul_eulerZigzag_pos_egf {z : ℝ} (hz : |z| < _root_.Real.pi / 4) :
    HasSum
      (fun n : ℕ ↦
        ((2 ^ (n + 1) * Nat.eulerZigzag (n + 1) : ℕ) : ℝ) * z ^ (n + 1) / (n + 1).factorial)
      (tan (2 * z) + (cos (2 * z))⁻¹ - 1) := by
  have hz2 : |2 * z| < _root_.Real.pi / 2 := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2)]
    linarith
  convert hasSum_eulerZigzag_pos_egf hz2 using 1
  ext n
  rw [mul_pow]
  push_cast
  ring

/-- Scaled type-B `tsum` identity: for `|z| < Real.pi / 4`,
`1 + ∑' n, (2^{n+1} * E_{n+1}) * z^{n+1} / (n+1)! = tan (2 * z) + (cos (2 * z))⁻¹`. -/
theorem one_add_tsum_two_pow_mul_eulerZigzag_succ_egf {z : ℝ} (hz : |z| < _root_.Real.pi / 4) :
    1 + (∑' n : ℕ,
        ((2 ^ (n + 1) * Nat.eulerZigzag (n + 1) : ℕ) : ℝ) * z ^ (n + 1) / (n + 1).factorial) =
      tan (2 * z) + (cos (2 * z))⁻¹ := by
  rw [(hasSum_two_pow_mul_eulerZigzag_pos_egf hz).tsum_eq]
  ring

/-! ### Boundary divergence sharpness and non-vacuity witnesses -/

/-- Boundary sharpness of `|z| < Real.pi / 2` in André's theorem: at `z = Real.pi / 2`, the Euler
zigzag exponential generating series diverges (`¬ Summable`). -/
theorem not_summable_eulerZigzag_egf_pi_div_two :
    ¬ Summable fun n : ℕ ↦ (Nat.eulerZigzag n : ℝ) * (_root_.Real.pi / 2) ^ n / n.factorial := by
  intro hsum
  set M : ℝ := ∑' n : ℕ, (Nat.eulerZigzag n : ℝ) * (_root_.Real.pi / 2) ^ n / n.factorial
  have hpi2 : 0 < _root_.Real.pi / 2 := pi_div_two_pos
  have hM_nonneg : 0 ≤ M := tsum_nonneg fun n ↦ by positivity
  set δ : ℝ := min (_root_.Real.pi / 4) (1 / (2 * (M + 1)))
  have hδ_pos : 0 < δ := lt_min (by linarith) (by positivity)
  have hδ_le1 : δ ≤ _root_.Real.pi / 4 := min_le_left _ _
  have hδ_le2 : δ ≤ 1 / (2 * (M + 1)) := min_le_right _ _
  set z : ℝ := _root_.Real.pi / 2 - δ with hz_def
  have hz_pos : 0 < z := by linarith [hz_def]
  have hz_lt : z < _root_.Real.pi / 2 := by linarith [hz_def]
  have hz_abs : |z| < _root_.Real.pi / 2 := by rw [abs_of_pos hz_pos]; exact hz_lt
  have hle : (∑' n : ℕ, (Nat.eulerZigzag n : ℝ) * z ^ n / n.factorial) ≤ M :=
    (summable_eulerZigzag_egf hz_abs).tsum_le_tsum
      (fun n ↦ div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz_pos.le hz_lt.le n) (by positivity))
        (by positivity))
      hsum
  rw [tsum_eulerZigzag_egf hz_abs] at hle
  have hcos_pos : 0 < cos z := cos_pos_of_mem_Ioo ⟨by linarith, hz_lt⟩
  have hsin_nonneg : 0 ≤ sin z := sin_nonneg_of_nonneg_of_le_pi hz_pos.le (by linarith)
  have htan_nonneg : 0 ≤ tan z := by
    rw [tan_eq_sin_div_cos]
    exact div_nonneg hsin_nonneg hcos_pos.le
  have hinv_le : (cos z)⁻¹ ≤ M := by linarith
  have hone_le : 1 ≤ M * cos z := (inv_le_iff_one_le_mul₀ hcos_pos).mp hinv_le
  have hcos_le : cos z ≤ δ := by
    have hcos_eq : cos z = sin δ := by rw [hz_def]; exact cos_pi_div_two_sub δ
    rw [hcos_eq]
    exact sin_le hδ_pos.le
  have hmul_le : M * cos z ≤ M * (1 / (2 * (M + 1))) :=
    mul_le_mul_of_nonneg_left (hcos_le.trans hδ_le2) hM_nonneg
  have hlt_one : M * (1 / (2 * (M + 1))) < 1 := by
    rw [mul_one_div, div_lt_one (by positivity)]
    linarith
  linarith

/-- Non-vacuity witness for André's exponential generating function at `z = Real.pi / 6`:
`|Real.pi / 6| < Real.pi / 2` and the series converges to a strictly positive real sum. -/
private theorem exists_andre_egf_witness :
    ∃ z : ℝ, z ≠ 0 ∧ |z| < _root_.Real.pi / 2 ∧
      Summable (fun n : ℕ ↦ (Nat.eulerZigzag n : ℝ) * z ^ n / n.factorial) ∧
      (∑' n : ℕ, (Nat.eulerZigzag n : ℝ) * z ^ n / n.factorial) = tan z + (cos z)⁻¹ := by
  have hpi : 0 < _root_.Real.pi := pi_pos
  have hz : |_root_.Real.pi / 6| < _root_.Real.pi / 2 := by
    rw [abs_of_pos (by positivity)]
    linarith
  exact ⟨_root_.Real.pi / 6, by positivity, hz, summable_eulerZigzag_egf hz,
    tsum_eulerZigzag_egf hz⟩

end PaperLib.Real

end RealSection
