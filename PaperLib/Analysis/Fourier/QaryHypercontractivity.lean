module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Fourier Analysis and Hypercontractivity on `Fin n → ZMod q`

This module develops complex-valued discrete Fourier analysis and `(p, 2)` Bonami–Beckner
hypercontractivity on the finite abelian product group `Fin n → ZMod q` under standard Lean axioms,
including character orthogonality, Fourier inversion, Plancherel and Parseval identities, total
variation bounds, spectral and single-coordinate factorizations of the `q`-ary noise operator,
tensorized hypercontractivity, and sharp low-level Fourier weight bounds for bounded functions.

## Main definitions

- `PaperLib.QaryFourier.rootOfUnity`, `PaperLib.QaryFourier.char`: canonical primitive `q`-th root
  of unity and additive Fourier characters on `Fin n → ZMod q`.
- `PaperLib.QaryFourier.fourierCoeff`, `PaperLib.QaryFourier.hammingWeight`,
  `PaperLib.QaryFourier.fourierWeight`, `PaperLib.QaryFourier.l2NormSq`,
  `PaperLib.QaryFourier.supportCard`, `PaperLib.QaryFourier.lpExpectNorm`: normalized Fourier
  transform, Hamming weight, homogeneous level-`ℓ` Fourier weight, squared `ℓ²` norm, support
  cardinality, and expectation `L^p` functional.
- `PaperLib.QaryFourier.noiseOp`, `PaperLib.QaryFourier.noiseOpOne`,
  `PaperLib.QaryFourier.noiseOpCoord`: spectral, one-dimensional, and single-coordinate `q`-ary
  noise operators.

## Main results

- `PaperLib.QaryFourier.sum_char_eq_ite`, `PaperLib.QaryFourier.fourier_inversion`,
  `PaperLib.QaryFourier.plancherel`, `PaperLib.QaryFourier.parseval`: character orthogonality,
  Fourier inversion, Plancherel's identity, and Parseval's identity.
- `PaperLib.QaryFourier.tv_sq_le_sum_fourierWeight`: total variation distance from uniform bounded
  by nonzero-level Fourier weights.
- `PaperLib.QaryFourier.lpExpectNorm_two_noiseOp_one_le`,
  `PaperLib.QaryFourier.lpExpectNorm_two_noiseOp_le`: one-coordinate and tensorized `q`-ary `(p, 2)`
  hypercontractivity `‖T_ρ f‖₂ ≤ ‖f‖_p` for `q ≥ 2`, `1 < p ≤ 2`, `0 ≤ ρ`, and
  `ρ ^ 2 ≤ (p - 1) / q`.
- `PaperLib.QaryFourier.low_level_fourierWeight_le`,
  `PaperLib.QaryFourier.low_level_fourierWeight_le_of_le`,
  `PaperLib.QaryFourier.exists_low_level_fourierWeight_const`,
  `PaperLib.QaryFourier.not_exists_uniform_low_level_fourierWeight_const`: level-`ℓ` Fourier weight
  concentration with explicit constant `4 * q ^ 2` and sharpness of the `q`-dependence.

## References

- R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014, Chapters 8
  and 10, ISBN 978-1-107-03832-5.
- A. Bonami, *Étude des coefficients de Fourier des fonctions de `L^p(G)`*, Ann. Inst. Fourier
  (Grenoble) 20 (1970), no. 2, 335–402, doi:10.5802/aif.357.
- W. Beckner, *Inequalities in Fourier analysis*, Ann. of Math. (2) 102 (1975), no. 1, 159–182,
  doi:10.2307/1970980.
- P. Wolff, *Hypercontractivity of simple random variables*, Studia Math. 180 (2007), no. 3,
  219–236, doi:10.4064/sm180-3-3.
* Raghuvansh R. Saxena, Noah Singer, Madhu Sudan, Santhoshini Velusamy, *Streaming complexity of
  CSPs with randomly ordered constraints*, arXiv:2207.07158 (2022) (CC BY 4.0).
-/

public section
noncomputable section

namespace PaperLib.QaryFourier

open scoped BigOperators

/-! ### Roots of Unity and Additive Characters on $\mathbb{Z}_q^n$ -/

section Characters

/-- Canonical $q$-th root of unity $\omega_q := \exp(2\pi i / q)$. -/
def rootOfUnity (q : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (q : ℂ))

private lemma rootOfUnity_def (q : ℕ) :
    rootOfUnity q = Complex.exp (2 * Real.pi * Complex.I / (q : ℂ)) := by rfl

/-- The canonical $q$-th root of unity lies on the unit circle. -/
@[simp, grind =]
lemma norm_rootOfUnity (q : ℕ) : ‖rootOfUnity q‖ = 1 := by
  rw [rootOfUnity_def,
    show 2 * (Real.pi : ℂ) * Complex.I / (q : ℂ) =
      (((2 * Real.pi / (q : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Raising `PaperLib.QaryFourier.rootOfUnity q` to the $q$-th power equals $1$ when $q \neq 0$. -/
lemma rootOfUnity_pow_eq_one {q : ℕ} [NeZero q] : rootOfUnity q ^ q = 1 := by
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  rw [rootOfUnity_def, ← Complex.exp_natCast_mul,
    show (q : ℂ) * (2 * Real.pi * Complex.I / (q : ℂ)) = 2 * Real.pi * Complex.I by
      field_simp [hq]]
  exact Complex.exp_two_pi_mul_I

/-- For $q \ge 2$, the canonical $q$-th root of unity is distinct from $1$. -/
lemma rootOfUnity_ne_one {q : ℕ} (hq : 2 ≤ q) : rootOfUnity q ≠ 1 := by
  rw [rootOfUnity_def, show 2 * (Real.pi : ℂ) * Complex.I / (q : ℂ) =
    2 * Real.pi * Complex.I * ((1 : ℕ) : ℂ) / (q : ℂ) by norm_num,
    ne_eq, Complex.exp_two_pi_mul_I_mul_div_eq_one_iff (by omega)]
  exact Nat.not_dvd_of_pos_of_lt Nat.one_pos hq

private lemma exp_zmodVal_eq (q : ℕ) (a : ZMod q) :
    Complex.exp (-2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (q : ℂ)) =
      Complex.exp (((-(2 * Real.pi * (a.val : ℝ) / (q : ℝ)) : ℝ) : ℂ) * Complex.I) := by
  congr 1; push_cast; ring

private lemma exp_zmodVal_add {q : ℕ} [NeZero q] (a b : ZMod q) :
    Complex.exp (-2 * Real.pi * Complex.I * (((a + b).val : ℕ) : ℂ) / (q : ℂ)) =
      Complex.exp (-2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (q : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I * ((b.val : ℕ) : ℂ) / (q : ℂ)) := by
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hdiv : ((a.val : ℕ) : ℂ) + ((b.val : ℕ) : ℂ) =
      (q : ℂ) * (((a.val + b.val) / q : ℕ) : ℂ) + ((a + b).val : ℂ) := by
    have hnat : a.val + b.val = q * ((a.val + b.val) / q) + (a + b).val := by
      rw [ZMod.val_add]; exact (Nat.div_add_mod (a.val + b.val) q).symm
    exact_mod_cast hnat
  have hexp :
      -2 * Real.pi * Complex.I * (((a + b).val : ℕ) : ℂ) / (q : ℂ) =
        (-2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (q : ℂ) +
          -2 * Real.pi * Complex.I * ((b.val : ℕ) : ℂ) / (q : ℂ)) +
          (((a.val + b.val) / q : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
    have hval : ((a + b).val : ℂ) = ((a.val : ℕ) : ℂ) + ((b.val : ℕ) : ℂ) -
        (q : ℂ) * (((a.val + b.val) / q : ℕ) : ℂ) := by linear_combination -hdiv
    rw [hval]; field_simp [hq]; ring
  rw [hexp, Complex.exp_add, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

private lemma exp_zmodVal_sum {ι : Type*} {q : ℕ} [NeZero q] (u : Finset ι)
    (g : ι → ZMod q) :
    Complex.exp (-2 * Real.pi * Complex.I * (((∑ i ∈ u, g i).val : ℕ) : ℂ) / (q : ℂ)) =
      ∏ i ∈ u, Complex.exp (-2 * Real.pi * Complex.I * ((g i).val : ℂ) / (q : ℂ)) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sum_insert hi, exp_zmodVal_add, ih, Finset.prod_insert hi]

/-- Additive Fourier character
$\chi_s(x) := \exp\bigl(-2\pi i \, \mathrm{val}(\sum_j s_j x_j) / q\bigr)$ on `Fin n → ZMod q`. -/
def char (q n : ℕ) (s x : Fin n → ZMod q) : ℂ :=
  Complex.exp (-2 * Real.pi * Complex.I * (((∑ i, s i * x i).val : ℕ) : ℂ) / (q : ℂ))

/-- Exponential formula for `PaperLib.QaryFourier.char q n s x`. -/
lemma char_eq_exp (q n : ℕ) (s x : Fin n → ZMod q) :
    char q n s x =
      Complex.exp (-2 * Real.pi * Complex.I * (((∑ i, s i * x i).val : ℕ) : ℂ) / (q : ℂ)) := by rfl

/-- The character indexed by $s = 0$ is identically $1$. -/
@[simp, grind =]
theorem char_zero_left (q n : ℕ) (x : Fin n → ZMod q) : char q n 0 x = 1 := by
  simp [char_eq_exp]

/-- Every additive character evaluates to $1$ at $x = 0$. -/
@[simp, grind =]
theorem char_zero_right (q n : ℕ) (s : Fin n → ZMod q) : char q n s 0 = 1 := by
  simp [char_eq_exp]

/-- Symmetry of the Fourier character pairing: $\chi_s(x) = \chi_x(s)$. -/
theorem char_symm (q n : ℕ) (s x : Fin n → ZMod q) :
    char q n s x = char q n x s := by simp only [char_eq_exp, mul_comm]

/-- Characters multiply under addition of frequency vectors:
$\chi_{s + t}(x) = \chi_s(x)\,\chi_t(x)$. -/
theorem char_add_left (q n : ℕ) [NeZero q] (s t x : Fin n → ZMod q) :
    char q n (s + t) x = char q n s x * char q n t x := by
  simp only [char_eq_exp, Pi.add_apply, add_mul, Finset.sum_add_distrib, exp_zmodVal_add]

/-- Characters are homomorphisms in the state argument:
$\chi_s(x + y) = \chi_s(x)\,\chi_s(y)$. -/
theorem char_add_right (q n : ℕ) [NeZero q] (s x y : Fin n → ZMod q) :
    char q n s (x + y) = char q n s x * char q n s y := by
  simp only [char_eq_exp, Pi.add_apply, mul_add, Finset.sum_add_distrib, exp_zmodVal_add]

/-- Negating the frequency inverts the character: $\chi_{-s}(x) = \chi_s(x)^{-1}$. -/
theorem char_neg_left (q n : ℕ) [NeZero q] (s x : Fin n → ZMod q) :
    char q n (-s) x = (char q n s x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← char_add_left, neg_add_cancel, char_zero_left])

/-- Negating the state inverts the character: $\chi_s(-x) = \chi_s(x)^{-1}$. -/
theorem char_neg_right (q n : ℕ) [NeZero q] (s x : Fin n → ZMod q) :
    char q n s (-x) = (char q n s x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← char_add_right, neg_add_cancel, char_zero_right])

/-- Every additive character on `Fin n → ZMod q` has unit modulus. -/
@[simp, grind =]
theorem norm_char (q n : ℕ) (s x : Fin n → ZMod q) : ‖char q n s x‖ = 1 := by
  rw [char_eq_exp, exp_zmodVal_eq]; exact Complex.norm_exp_ofReal_mul_I _

/-- Complex conjugation of a character negates its frequency:
$\overline{\chi_s(x)} = \chi_{-s}(x)$. -/
@[simp]
theorem star_char (q n : ℕ) [NeZero q] (s x : Fin n → ZMod q) :
    star (char q n s x) = char q n (-s) x := by
  rw [char_neg_left, char_eq_exp, exp_zmodVal_eq, ← Complex.exp_neg]
  change (starRingEnd ℂ) (Complex.exp _) = Complex.exp _
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, ← neg_mul]

/-- Pointwise unit-circle identity $\chi_s(x)\,\overline{\chi_s(x)} = 1$. -/
lemma char_mul_star_self (q n : ℕ) [NeZero q] (s x : Fin n → ZMod q) :
    char q n s x * star (char q n s x) = 1 := by
  rw [star_char, char_neg_left, mul_inv_cancel₀ (by rw [char_eq_exp]; exact Complex.exp_ne_zero _)]

/-- Pointwise unit-circle identity $\overline{\chi_s(x)}\,\chi_s(x) = 1$. -/
lemma star_char_mul_self (q n : ℕ) [NeZero q] (s x : Fin n → ZMod q) :
    star (char q n s x) * char q n s x = 1 := by rw [mul_comm, char_mul_star_self]

private lemma char_eq_prod (q n : ℕ) [NeZero q] (s x : Fin n → ZMod q) :
    char q n s x = ∏ i : Fin n,
      Complex.exp (-2 * Real.pi * Complex.I * (((s i * x i).val : ℕ) : ℂ) / (q : ℂ)) := by
  rw [char_eq_exp, exp_zmodVal_sum]

private lemma sum_char1_eq_ite {q : ℕ} [NeZero q] (a : ZMod q) :
    ∑ y : ZMod q,
        Complex.exp (-2 * Real.pi * Complex.I * (((a * y).val : ℕ) : ℂ) / (q : ℂ)) =
      if a = 0 then (q : ℂ) else 0 := by
  split_ifs with ha
  · subst ha; simp [ZMod.card]
  · set ω : ℂ := Complex.exp (-2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (q : ℂ))
    have hω_ne : ω ≠ 1 := by
      have hpos : 0 < a.val := Nat.pos_of_ne_zero fun h0 ↦
        ha (by rw [← ZMod.natCast_zmod_val a, h0, Nat.cast_zero])
      have heq : ω⁻¹ = Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (q : ℂ)) := by
        dsimp [ω]; rw [← Complex.exp_neg]; congr 1; ring
      intro h1
      have h1' : ω⁻¹ = 1 := by rw [h1, inv_one]
      rw [heq, Complex.exp_two_pi_mul_I_mul_div_eq_one_iff (NeZero.ne q)] at h1'
      exact Nat.not_dvd_of_pos_of_lt hpos (ZMod.val_lt a) h1'
    have hshift :
        (∑ y : ZMod q,
            Complex.exp (-2 * Real.pi * Complex.I * (((a * y).val : ℕ) : ℂ) / (q : ℂ))) =
          (∑ y : ZMod q,
              Complex.exp (-2 * Real.pi * Complex.I * (((a * y).val : ℕ) : ℂ) / (q : ℂ))) *
            ω := by
      calc (∑ y : ZMod q,
              Complex.exp (-2 * Real.pi * Complex.I * (((a * y).val : ℕ) : ℂ) / (q : ℂ)))
          = ∑ y : ZMod q, Complex.exp
              (-2 * Real.pi * Complex.I * (((a * (y + 1)).val : ℕ) : ℂ) / (q : ℂ)) :=
            (Fintype.sum_equiv (Equiv.addRight (1 : ZMod q)) _ _ fun _ ↦ rfl).symm
        _ = (∑ y : ZMod q, Complex.exp
              (-2 * Real.pi * Complex.I * (((a * y).val : ℕ) : ℂ) / (q : ℂ))) * ω := by
            simp only [mul_add, mul_one, exp_zmodVal_add, ← Finset.sum_mul, ω]
    have hzero :
        (∑ y : ZMod q,
            Complex.exp (-2 * Real.pi * Complex.I * (((a * y).val : ℕ) : ℂ) / (q : ℂ))) *
          (1 - ω) = 0 := by linear_combination hshift
    exact (mul_eq_zero.mp hzero).resolve_right (sub_ne_zero.mpr hω_ne.symm)

/-- Character orthogonality on `Fin n → ZMod q`:
$\sum_{x \in \mathbb{Z}_q^n} \chi_s(x) = q^n$ if $s = 0$, and $0$ otherwise. -/
theorem sum_char_eq_ite (q n : ℕ) [NeZero q] (s : Fin n → ZMod q) :
    ∑ x : Fin n → ZMod q, char q n s x = if s = 0 then (q : ℂ) ^ n else 0 := by
  have hprod : (∑ x : Fin n → ZMod q, char q n s x) = ∏ i : Fin n, ∑ y : ZMod q,
      Complex.exp (-2 * Real.pi * Complex.I * (((s i * y).val : ℕ) : ℂ) / (q : ℂ)) := by
    simp_rw [char_eq_prod]
    exact (Fintype.prod_sum fun i y ↦
      Complex.exp (-2 * Real.pi * Complex.I * (((s i * y).val : ℕ) : ℂ) / (q : ℂ))).symm
  rw [hprod]; simp_rw [sum_char1_eq_ite]
  split_ifs with hs
  · subst hs; simp
  · obtain ⟨i, hi⟩ : ∃ i : Fin n, s i ≠ 0 := by by_contra h; push Not at h; exact hs (funext h)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hi)

/-- Orthogonality of distinct characters: $\sum_x \overline{\chi_t(x)}\,\chi_s(x) = q^n$
if $s = t$, and $0$ otherwise. -/
theorem sum_star_char_mul_char_eq_ite (q n : ℕ) [NeZero q] (s t : Fin n → ZMod q) :
    ∑ x : Fin n → ZMod q, star (char q n t x) * char q n s x =
      if s = t then (q : ℂ) ^ n else 0 := by
  have hmul : ∀ x : Fin n → ZMod q, star (char q n t x) * char q n s x = char q n (s - t) x :=
    fun x ↦ by rw [star_char, ← char_add_left, neg_add_eq_sub]
  simp_rw [hmul, sum_char_eq_ite, sub_eq_zero]

end Characters

/-! ### Fourier Coefficients, Weights, $L^p$ Norms, Inversion, and Parseval -/

section FourierAnalysis

private lemma q_pow_ne_zero {q : ℕ} [NeZero q] (n : ℕ) : ((q : ℂ) ^ n) ≠ 0 :=
  pow_ne_zero n (Nat.cast_ne_zero.mpr (NeZero.ne q))

private lemma q_pow_pos_real {q : ℕ} [NeZero q] (n : ℕ) : (0 : ℝ) < (q : ℝ) ^ n :=
  pow_pos (Nat.cast_pos.mpr (NeZero.pos q)) n

/-- Fourier coefficient $\widehat{f}(s) := q^{-n} \sum_{x \in \mathbb{Z}_q^n} f(x)\,\chi_s(x)$. -/
def fourierCoeff {q n : ℕ} [NeZero q] (f : (Fin n → ZMod q) → ℂ) (s : Fin n → ZMod q) : ℂ :=
  ((q : ℂ) ^ n)⁻¹ * ∑ x : Fin n → ZMod q, f x * char q n s x
/-- Normalized character-sum formula for `PaperLib.QaryFourier.fourierCoeff f s`. -/
lemma fourierCoeff_eq_sum {q n : ℕ} [NeZero q] (f : (Fin n → ZMod q) → ℂ) (s : Fin n →
    ZMod q) :
    fourierCoeff f s = ((q : ℂ) ^ n)⁻¹ * ∑ x : Fin n → ZMod q, f x * char q n s x := by rfl

/-- The Fourier coefficients of the zero function vanish. -/
@[simp, grind =] lemma fourierCoeff_zero {q n : ℕ} [NeZero q] (s : Fin n → ZMod q) :
    fourierCoeff (0 : (Fin n → ZMod q) → ℂ) s = 0 := by simp [fourierCoeff_eq_sum]

/-- Additivity of `fourierCoeff`. -/
lemma fourierCoeff_add {q n : ℕ} [NeZero q] (f g : (Fin n → ZMod q) → ℂ) (s : Fin n → ZMod q) :
    fourierCoeff (fun x ↦ f x + g x) s = fourierCoeff f s + fourierCoeff g s := by
  simp only [fourierCoeff_eq_sum, add_mul, Finset.sum_add_distrib, mul_add]

/-- Subtraction linearity of `fourierCoeff`. -/
lemma fourierCoeff_sub {q n : ℕ} [NeZero q] (f g : (Fin n → ZMod q) → ℂ) (s : Fin n → ZMod q) :
    fourierCoeff (fun x ↦ f x - g x) s = fourierCoeff f s - fourierCoeff g s := by
  simp only [fourierCoeff_eq_sum, sub_mul, Finset.sum_sub_distrib, mul_sub]

/-- Scalar homogeneity of `fourierCoeff`. -/
lemma fourierCoeff_smul {q n : ℕ} [NeZero q] (c : ℂ) (f : (Fin n → ZMod q) → ℂ)
    (s : Fin n → ZMod q) :
    fourierCoeff (fun x ↦ c * f x) s = c * fourierCoeff f s := by
  simp only [fourierCoeff_eq_sum, mul_assoc, ← Finset.mul_sum, mul_left_comm]

/-- Fourier coefficients of a constant function concentrate at frequency `0`. -/
lemma fourierCoeff_const {q n : ℕ} [NeZero q] (c : ℂ) (s : Fin n → ZMod q) :
    fourierCoeff (fun _ : Fin n → ZMod q ↦ c) s = if s = 0 then c else 0 := by
  rw [fourierCoeff_eq_sum, ← Finset.mul_sum, sum_char_eq_ite]
  split_ifs <;> simp [mul_left_comm, inv_mul_cancel₀ (q_pow_ne_zero n)]

/-- Fourier coefficients of a conjugate character form a Kronecker delta. -/
lemma fourierCoeff_star_char {q n : ℕ} [NeZero q] (t s : Fin n → ZMod q) :
    fourierCoeff (fun x ↦ star (char q n t x)) s = if s = t then 1 else 0 := by
  rw [fourierCoeff_eq_sum, sum_star_char_mul_char_eq_ite]
  split_ifs <;> simp [inv_mul_cancel₀ (q_pow_ne_zero n)]

/-- Hamming weight $\mathrm{wt}(s) := |\{i \in \mathrm{Fin}\, n : s_i \neq 0\}|$. -/
def hammingWeight {q n : ℕ} (s : Fin n → ZMod q) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ s i ≠ 0).card
/-- Support-filter cardinality formula for `PaperLib.QaryFourier.hammingWeight s`. -/
lemma hammingWeight_eq_card {q n : ℕ} (s : Fin n → ZMod q) :
    hammingWeight s = (Finset.univ.filter fun i : Fin n ↦ s i ≠ 0).card := by rfl

/-- The zero vector has Hamming weight `0`. -/
@[simp, grind =] lemma hammingWeight_zero {q n : ℕ} :
    hammingWeight (0 : Fin n → ZMod q) = 0 := by simp [hammingWeight_eq_card]

/-- The Hamming weight of `s : Fin n → ZMod q` is at most `n`. -/
lemma hammingWeight_le {q n : ℕ} (s : Fin n → ZMod q) : hammingWeight s ≤ n := by
  simpa [hammingWeight_eq_card] using
    (Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i ↦ s i ≠ 0))

/-- A vector has Hamming weight `0` if and only if it is `0`. -/
@[simp, grind =] lemma hammingWeight_eq_zero_iff {q n : ℕ} {s : Fin n → ZMod q} :
    hammingWeight s = 0 ↔ s = 0 := by
  rw [hammingWeight_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]; simp [funext_iff]

/-- A vector has positive Hamming weight if and only if it is nonzero. -/
lemma hammingWeight_pos_iff {q n : ℕ} {s : Fin n → ZMod q} :
    0 < hammingWeight s ↔ s ≠ 0 := by rw [Nat.pos_iff_ne_zero, ne_eq, hammingWeight_eq_zero_iff]

/-- Level-$\ell$ Fourier weight $W_\ell(f) := \sum_{\mathrm{wt}(s) = \ell} |\widehat{f}(s)|^2$. -/
def fourierWeight {q n : ℕ} [NeZero q] (f : (Fin n → ZMod q) → ℂ) (ℓ : ℕ) : ℝ :=
  ∑ s : Fin n → ZMod q with hammingWeight s = ℓ, ‖fourierCoeff f s‖ ^ 2
/-- Level-sum formula for `PaperLib.QaryFourier.fourierWeight f ℓ`. -/
lemma fourierWeight_eq_sum {q n : ℕ} [NeZero q] (f : (Fin n → ZMod q) → ℂ) (ℓ : ℕ) :
    fourierWeight f ℓ =
      ∑ s : Fin n → ZMod q with hammingWeight s = ℓ, ‖fourierCoeff f s‖ ^ 2 := by rfl

/-- Every level-`ℓ` Fourier weight is nonnegative. -/
lemma fourierWeight_nonneg {q n : ℕ} [NeZero q] (f : (Fin n → ZMod q) → ℂ) (ℓ : ℕ) :
    0 ≤ fourierWeight f ℓ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The level-`0` Fourier weight equals `‖fourierCoeff f 0‖ ^ 2`. -/
@[simp] lemma fourierWeight_zero {q n : ℕ} [NeZero q] (f : (Fin n → ZMod q) → ℂ) :
    fourierWeight f 0 = ‖fourierCoeff f 0‖ ^ 2 := by
  rw [fourierWeight_eq_sum]
  have hfilt : (Finset.univ.filter fun s : Fin n → ZMod q ↦ hammingWeight s = 0) = {0} := by
    ext s; simp
  rw [hfilt, Finset.sum_singleton]

/-- Level-`ℓ` Fourier weights vanish for `n < ℓ`. -/
lemma fourierWeight_eq_zero_of_lt {q n : ℕ} [NeZero q] (f : (Fin n → ZMod q) → ℂ)
    {ℓ : ℕ} (hℓ : n < ℓ) : fourierWeight f ℓ = 0 := by
  rw [fourierWeight_eq_sum]
  exact Finset.sum_eq_zero fun s hs ↦
    absurd ((Finset.mem_filter.mp hs).2 ▸ hammingWeight_le s) (not_le_of_gt hℓ)

/-- Unnormalized squared $\ell^2$ norm $\|f\|_{\ell^2}^2 := \sum_{x} |f(x)|^2$. -/
def l2NormSq {q n : ℕ} [NeZero q] (f : (Fin n → ZMod q) → ℂ) : ℝ :=
  ∑ x : Fin n → ZMod q, ‖f x‖ ^ 2
/-- Coordinate-sum formula for `PaperLib.QaryFourier.l2NormSq f`. -/
lemma l2NormSq_eq_sum {q n : ℕ} [NeZero q] (f : (Fin n → ZMod q) → ℂ) :
    l2NormSq f = ∑ x : Fin n → ZMod q, ‖f x‖ ^ 2 := by rfl

/-- The squared `ℓ²` norm is nonnegative. -/
lemma l2NormSq_nonneg {q n : ℕ} [NeZero q] (f : (Fin n → ZMod q) → ℂ) : 0 ≤ l2NormSq f :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Support cardinality $|\mathrm{supp}(f)| := |\{x \in \mathbb{Z}_q^n : f(x) \neq 0\}|$. -/
def supportCard {q n : ℕ} [NeZero q] (f : (Fin n → ZMod q) → ℂ) : ℕ :=
  by classical exact (Finset.univ.filter fun x : Fin n → ZMod q ↦ f x ≠ 0).card
/-- Characterization of `PaperLib.QaryFourier.supportCard` for any decidable support predicate. -/
lemma supportCard_eq_card_filter {q n : ℕ} [NeZero q] (f : (Fin n → ZMod q) → ℂ)
    [DecidablePred fun x : Fin n → ZMod q ↦ f x ≠ 0] :
    supportCard f = (Finset.univ.filter fun x : Fin n → ZMod q ↦ f x ≠ 0).card := by
  rw [supportCard]; congr 1; exact Finset.filter_congr_decidable _ _ _

/-- The support cardinality of `f` on `Fin n → ZMod q` is at most `q ^ n`. -/
lemma supportCard_le {q n : ℕ} [NeZero q] (f : (Fin n → ZMod q) → ℂ) : supportCard f ≤ q ^ n := by
  classical rw [supportCard_eq_card_filter]
  exact (Finset.card_filter_le _ _).trans_eq (by simp [ZMod.card])

/-- A function has empty support if and only if it is identically `0`. -/
@[simp] lemma supportCard_eq_zero_iff {q n : ℕ} [NeZero q] {f : (Fin n → ZMod q) → ℂ} :
    supportCard f = 0 ↔ f = 0 := by
  classical rw [supportCard_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp [funext_iff]

/-- A function has positive support cardinality if and only if it is nonzero somewhere. -/
lemma supportCard_pos_iff {q n : ℕ} [NeZero q] {f : (Fin n → ZMod q) → ℂ} :
    0 < supportCard f ↔ ∃ x, f x ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, supportCard_eq_zero_iff, funext_iff]; push Not; rfl

/-- Expectation $L^p$ functional
$\|f\|_p := \bigl(q^{-n} \sum_{x \in \mathbb{Z}_q^n} |f(x)|^p\bigr)^{1/p}$. -/
def lpExpectNorm {q n : ℕ} [NeZero q] (p : ℝ) (f : (Fin n → ZMod q) → ℂ) : ℝ :=
  (((q : ℝ) ^ n)⁻¹ * ∑ x : Fin n → ZMod q, ‖f x‖ ^ p) ^ (1 / p)
private lemma lpExpectNorm_def {q n : ℕ} [NeZero q] (p : ℝ) (f : (Fin n → ZMod q) → ℂ) :
    lpExpectNorm p f = (((q : ℝ) ^ n)⁻¹ * ∑ x : Fin n → ZMod q, ‖f x‖ ^ p) ^ (1 / p) := by rfl

/-- The expectation `L^p` functional is nonnegative. -/
lemma lpExpectNorm_nonneg {q n : ℕ} [NeZero q] (p : ℝ) (f : (Fin n → ZMod q) → ℂ) :
    0 ≤ lpExpectNorm p f :=
  Real.rpow_nonneg (mul_nonneg (inv_nonneg.mpr (q_pow_pos_real n).le)
    (Finset.sum_nonneg fun x _ ↦ Real.rpow_nonneg (norm_nonneg (f x)) p)) (1 / p)

/-- The expectation `L^p` functional of `0` vanishes for `0 < p`. -/
@[simp] lemma lpExpectNorm_zero {q n : ℕ} [NeZero q] {p : ℝ} (hp : 0 < p) :
    lpExpectNorm p (0 : (Fin n → ZMod q) → ℂ) = 0 := by simp [lpExpectNorm_def, hp.ne']

/-- Raising `lpExpectNorm p f` to the `p`-th power recovers the normalized `p`-th moment. -/
lemma lpExpectNorm_rpow {q n : ℕ} [NeZero q] {p : ℝ} (hp : 0 < p) (f : (Fin n → ZMod q) → ℂ) :
    lpExpectNorm p f ^ p = ((q : ℝ) ^ n)⁻¹ * ∑ x : Fin n → ZMod q, ‖f x‖ ^ p := by
  have hnn : 0 ≤ ((q : ℝ) ^ n)⁻¹ * ∑ x : Fin n → ZMod q, ‖f x‖ ^ p := mul_nonneg
    (inv_nonneg.mpr (q_pow_pos_real n).le)
    (Finset.sum_nonneg fun x _ ↦ Real.rpow_nonneg (norm_nonneg (f x)) p)
  rw [lpExpectNorm_def, ← Real.rpow_mul hnn, one_div_mul_cancel hp.ne', Real.rpow_one]

/-- Relation between `lpExpectNorm 2 f ^ 2` and `l2NormSq f`. -/
lemma lpExpectNorm_two_sq {q n : ℕ} [NeZero q] (f : (Fin n → ZMod q) → ℂ) :
    lpExpectNorm 2 f ^ 2 = ((q : ℝ) ^ n)⁻¹ * l2NormSq f := by
  simpa only [Real.rpow_two, l2NormSq_eq_sum] using lpExpectNorm_rpow (p := 2) zero_lt_two f

/-- **Fourier inversion** on `Fin n → ZMod q`:
$f(x) = \sum_{s \in \mathbb{Z}_q^n} \widehat{f}(s)\,\overline{\chi_s(x)}$. -/
theorem fourier_inversion {q n : ℕ} [NeZero q] (f : (Fin n → ZMod q) → ℂ)
    (x : Fin n → ZMod q) :
    f x = ∑ s : Fin n → ZMod q, fourierCoeff f s * star (char q n s x) := by
  have hq : ((q : ℂ) ^ n) ≠ 0 := q_pow_ne_zero n
  have hexp : (∑ s : Fin n → ZMod q, fourierCoeff f s * star (char q n s x)) = ((q : ℂ) ^ n)⁻¹ *
      ∑ y : Fin n → ZMod q, f y * ∑ s : Fin n → ZMod q, char q n (y - x) s := by
    simp_rw [fourierCoeff_eq_sum, mul_assoc, Finset.sum_mul, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    congr 1; refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hch : char q n s y * star (char q n s x) = char q n (y - x) s := by
      rw [star_char, char_neg_left, ← char_neg_right, ← char_add_right, sub_eq_add_neg, char_symm]
    rw [← hch]; ring
  rw [hexp]; simp_rw [sum_char_eq_ite, sub_eq_zero]
  rw [Finset.sum_eq_single x (fun y _ hy ↦ by simp [hy]) (fun hx ↦ absurd (Finset.mem_univ x) hx)]
  simp [mul_left_comm, inv_mul_cancel₀ hq]

/-- Uniqueness of Fourier coefficients on `Fin n → ZMod q`. -/
theorem eq_of_fourierCoeff_eq {q n : ℕ} [NeZero q] {f g : (Fin n → ZMod q) → ℂ}
    (h : ∀ s, fourierCoeff f s = fourierCoeff g s) : f = g := by
  funext x; rw [fourier_inversion f x, fourier_inversion g x]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [h s]

/-- **Plancherel's identity** on `Fin n → ZMod q`:
$\sum_x f(x)\,\overline{g(x)} = q^n \sum_s \widehat{f}(s)\,\overline{\widehat{g}(s)}$. -/
theorem plancherel {q n : ℕ} [NeZero q] (f g : (Fin n → ZMod q) → ℂ) :
    ∑ x : Fin n → ZMod q, f x * star (g x) =
      (q : ℂ) ^ n * ∑ s : Fin n → ZMod q, fourierCoeff f s * star (fourierCoeff g s) := by
  have hq : ((q : ℂ) ^ n) ≠ 0 := q_pow_ne_zero n
  have hsub : ∀ x : Fin n → ZMod q, f x * star (g x) =
      ∑ s : Fin n → ZMod q, star (fourierCoeff g s) * (f x * char q n s x) := fun x ↦ by
    conv_lhs => rw [fourier_inversion g x]
    rw [star_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [star_mul', star_star]; ring
  simp_rw [hsub]; rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← Finset.mul_sum, show ∑ x : Fin n → ZMod q, f x * char q n s x =
    (q : ℂ) ^ n * fourierCoeff f s by rw [fourierCoeff_eq_sum, mul_inv_cancel_left₀ hq]]
  ring

/-- Squared $\ell^2$-sum of Fourier coefficients equals $q^{-n}\,\|f\|_{\ell^2}^2$. -/
theorem sum_norm_fourierCoeff_sq {q n : ℕ} [NeZero q] (f : (Fin n → ZMod q) → ℂ) :
    ∑ s : Fin n → ZMod q, ‖fourierCoeff f s‖ ^ 2 = ((q : ℝ) ^ n)⁻¹ * l2NormSq f := by
  have hpl := congr_arg Complex.re (plancherel f f)
  have hterm : ∀ z : ℂ, z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z ↦ by
    change z * (starRingEnd ℂ) z = ((‖z‖ ^ 2 : ℝ) : ℂ)
    rw [Complex.mul_conj', ← Complex.ofReal_pow]
  have hlhs : (∑ x : Fin n → ZMod q, f x * star (f x)).re = l2NormSq f := by
    simp_rw [hterm, ← Complex.ofReal_sum, Complex.ofReal_re, l2NormSq_eq_sum]
  have hrhs : ((q : ℂ) ^ n * ∑ s : Fin n → ZMod q, fourierCoeff f s * star (fourierCoeff f s)).re =
      (q : ℝ) ^ n * ∑ s : Fin n → ZMod q, ‖fourierCoeff f s‖ ^ 2 := by
    simp_rw [hterm, ← Complex.ofReal_sum]
    rw [show (q : ℂ) ^ n = (((q : ℝ) ^ n : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hlhs, hrhs] at hpl
  exact (eq_inv_mul_iff_mul_eq₀ (q_pow_pos_real n).ne').mpr hpl.symm

/-- **Parseval's identity** partitioned by Hamming weight:
$\|f\|_{\ell^2}^2 = q^n \sum_{\ell = 0}^n W_\ell(f)$. -/
theorem parseval {q n : ℕ} [NeZero q] (f : (Fin n → ZMod q) → ℂ) :
    l2NormSq f = (q : ℝ) ^ n * ∑ ℓ ∈ Finset.range (n + 1), fourierWeight f ℓ := by
  have hfib : (∑ s : Fin n → ZMod q, ‖fourierCoeff f s‖ ^ 2) =
      ∑ ℓ ∈ Finset.range (n + 1), fourierWeight f ℓ :=
    (Finset.sum_fiberwise_of_maps_to
      (fun s _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (hammingWeight_le s))) _).symm
  have hsum := sum_norm_fourierCoeff_sq f
  rw [hfib] at hsum
  exact (inv_mul_eq_iff_eq_mul₀ (q_pow_pos_real n).ne').mp hsum.symm

/-- Expectation $L^2$ norm squared equals the total Fourier weight $\sum_{\ell = 0}^n W_\ell(f)$. -/
theorem lpExpectNorm_two_sq_eq_sum_fourierWeight {q n : ℕ} [NeZero q]
    (f : (Fin n → ZMod q) → ℂ) :
    lpExpectNorm 2 f ^ 2 = ∑ ℓ ∈ Finset.range (n + 1), fourierWeight f ℓ := by
  rw [lpExpectNorm_two_sq, parseval, inv_mul_cancel_left₀ (q_pow_pos_real n).ne']

/-- **Total variation to Fourier weight upper bound**: for any real function $\mu$ on
`Fin n → ZMod q` with $\sum_x \mu(x) = 1$ (in particular, any probability distribution),
$\bigl(\frac{1}{2} \sum_x |\mu(x) - q^{-n}|\bigr)^2 \le q^{2n} \sum_{\ell=1}^n W_\ell(\mu)$. -/
theorem tv_sq_le_sum_fourierWeight {q n : ℕ} [NeZero q] (μ : (Fin n → ZMod q) → ℝ)
    (hμ_sum : ∑ x : Fin n → ZMod q, μ x = 1) :
    ((1 / 2 : ℝ) * ∑ x : Fin n → ZMod q, |μ x - ((q : ℝ) ^ n)⁻¹|) ^ 2 ≤
      (q : ℝ) ^ (2 * n) * ∑ ℓ ∈ Finset.Icc 1 n, fourierWeight (fun x ↦ (μ x : ℂ)) ℓ := by
  let g : (Fin n → ZMod q) → ℂ := fun x ↦ ((μ x - ((q : ℝ) ^ n)⁻¹ : ℝ) : ℂ)
  have hg0 : fourierCoeff g 0 = 0 := by
    rw [fourierCoeff_eq_sum]
    have hsum_g : ∑ x : Fin n → ZMod q, g x * char q n 0 x = 0 := by
      simp_rw [g, char_zero_left, mul_one, Complex.ofReal_sub, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_pi_const, ZMod.card, nsmul_eq_mul,
        ← Complex.ofReal_sum, hμ_sum, Complex.ofReal_one]
      push_cast; rw [mul_inv_cancel₀ (q_pow_ne_zero n), sub_self]
    rw [hsum_g, mul_zero]
  have hg_ne : ∀ s : Fin n → ZMod q, s ≠ 0 →
      fourierCoeff g s = fourierCoeff (fun x ↦ (μ x : ℂ)) s := fun s hs ↦ by
    have hg_fn : g = fun x ↦ (μ x : ℂ) - (((q : ℝ) ^ n)⁻¹ : ℂ) := funext fun x ↦ by simp [g]
    rw [hg_fn, fourierCoeff_sub, fourierCoeff_const, ite_eq_right_iff.mpr fun h ↦ absurd h hs,
      sub_zero]
  have hw0 : fourierWeight g 0 = 0 := by rw [fourierWeight_zero, hg0, norm_zero, sq, zero_mul]
  have hw_Icc : ∀ ℓ ∈ Finset.Icc 1 n,
      fourierWeight g ℓ = fourierWeight (fun x ↦ (μ x : ℂ)) ℓ := fun ℓ hℓ ↦
    Finset.sum_congr rfl fun s hs ↦ by
      rw [hg_ne s (hammingWeight_pos_iff.mp
        ((Finset.mem_filter.mp hs).2 ▸ (Finset.mem_Icc.mp hℓ).1))]
  have hrange : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext ℓ; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have hl2_eq : ∑ x : Fin n → ZMod q, (μ x - ((q : ℝ) ^ n)⁻¹) ^ 2 =
      (q : ℝ) ^ n * ∑ ℓ ∈ Finset.Icc 1 n, fourierWeight (fun x ↦ (μ x : ℂ)) ℓ := by
    have hl2_g : l2NormSq g = ∑ x : Fin n → ZMod q, (μ x - ((q : ℝ) ^ n)⁻¹) ^ 2 :=
      Finset.sum_congr rfl fun x _ ↦ by simp only [g, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [← hl2_g, parseval, hrange, Finset.sum_insert (by simp), hw0, zero_add,
      Finset.sum_congr rfl hw_Icc]
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
    (f := fun x : Fin n → ZMod q ↦ |μ x - ((q : ℝ) ^ n)⁻¹|)
  simp only [Finset.card_univ, Fintype.card_pi_const, ZMod.card, Nat.cast_pow, sq_abs] at hcs
  have hquarter : ((1 / 2 : ℝ) * ∑ x : Fin n → ZMod q, |μ x - ((q : ℝ) ^ n)⁻¹|) ^ 2 ≤
      (q : ℝ) ^ n * ∑ x : Fin n → ZMod q, (μ x - ((q : ℝ) ^ n)⁻¹) ^ 2 := by
    have hsq_le : ((1 / 2 : ℝ) * ∑ x : Fin n → ZMod q, |μ x - ((q : ℝ) ^ n)⁻¹|) ^ 2 ≤
        (∑ x : Fin n → ZMod q, |μ x - ((q : ℝ) ^ n)⁻¹|) ^ 2 := by
      rw [mul_pow, show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]
      exact mul_le_of_le_one_left (sq_nonneg _) (by norm_num)
    exact hsq_le.trans hcs
  calc ((1 / 2 : ℝ) * ∑ x : Fin n → ZMod q, |μ x - ((q : ℝ) ^ n)⁻¹|) ^ 2
      ≤ (q : ℝ) ^ n * ∑ x : Fin n → ZMod q, (μ x - ((q : ℝ) ^ n)⁻¹) ^ 2 := hquarter
    _ = (q : ℝ) ^ n * ((q : ℝ) ^ n *
          ∑ ℓ ∈ Finset.Icc 1 n, fourierWeight (fun x ↦ (μ x : ℂ)) ℓ) := by rw [hl2_eq]
    _ = (q : ℝ) ^ (2 * n) * ∑ ℓ ∈ Finset.Icc 1 n, fourierWeight (fun x ↦ (μ x : ℂ)) ℓ := by
        rw [← mul_assoc, ← pow_add, two_mul]

end FourierAnalysis

/-! ### Noise Operator and Single-Coordinate Factorization -/

section NoiseOperator

/-- The $q$-ary noise operator $T_\rho$ at correlation $\rho \in \mathbb{R}$, defined spectrally by
$T_\rho f(x) := \sum_s \rho^{\mathrm{wt}(s)}\,\widehat{f}(s)\,\overline{\chi_s(x)}$. -/
def noiseOp {q n : ℕ} [NeZero q] (ρ : ℝ) (f : (Fin n → ZMod q) → ℂ)
    (x : Fin n → ZMod q) : ℂ :=
  ∑ s : Fin n → ZMod q, (ρ : ℂ) ^ hammingWeight s * fourierCoeff f s * star (char q n s x)

private lemma noiseOp_def {q n : ℕ} [NeZero q] (ρ : ℝ) (f : (Fin n → ZMod q) → ℂ)
    (x : Fin n → ZMod q) :
    noiseOp ρ f x = ∑ s : Fin n → ZMod q,
      (ρ : ℂ) ^ hammingWeight s * fourierCoeff f s * star (char q n s x) := by rfl

/-- One-dimensional $q$-ary noise operator on `ZMod q → ℂ`:
$T_\rho^{(1)} f(x) := (1 - \rho)\,q^{-1}\sum_y f(y) + \rho\,f(x)$. -/
def noiseOpOne {q : ℕ} [NeZero q] (ρ : ℝ) (f : ZMod q → ℂ) (x : ZMod q) : ℂ :=
  ((1 - ρ : ℝ) : ℂ) * ((q : ℂ)⁻¹ * ∑ y : ZMod q, f y) + (ρ : ℂ) * f x

private lemma noiseOpOne_def {q : ℕ} [NeZero q] (ρ : ℝ) (f : ZMod q → ℂ) (x : ZMod q) :
    noiseOpOne ρ f x =
      ((1 - ρ : ℝ) : ℂ) * ((q : ℂ)⁻¹ * ∑ y : ZMod q, f y) + (ρ : ℂ) * f x := by rfl

/-- Single-coordinate $q$-ary noise operator along coordinate $i \in \mathrm{Fin}\,n$:
$T_\rho^{(i)} f(x) := (1 - \rho)\,q^{-1}\sum_{y \in \mathbb{Z}_q} f(x^{i \mapsto y}) +
\rho\,f(x)$. -/
def noiseOpCoord {q n : ℕ} [NeZero q] (i : Fin n) (ρ : ℝ) (f : (Fin n → ZMod q) → ℂ)
    (x : Fin n → ZMod q) : ℂ :=
  ((1 - ρ : ℝ) : ℂ) * ((q : ℂ)⁻¹ * ∑ y : ZMod q, f (Function.update x i y)) + (ρ : ℂ) * f x

private lemma noiseOpCoord_def {q n : ℕ} [NeZero q] (i : Fin n) (ρ : ℝ) (f : (Fin n → ZMod q) → ℂ)
    (x : Fin n → ZMod q) :
    noiseOpCoord i ρ f x = ((1 - ρ : ℝ) : ℂ) * ((q : ℂ)⁻¹ *
      ∑ y : ZMod q, f (Function.update x i y)) + (ρ : ℂ) * f x := by rfl

/-- Fourier coefficients of $T_\rho f$ satisfy
$\widehat{T_\rho f}(s) = \rho^{\mathrm{wt}(s)}\,\widehat{f}(s)$. -/
theorem fourierCoeff_noiseOp {q n : ℕ} [NeZero q] (ρ : ℝ) (f : (Fin n → ZMod q) → ℂ)
    (s : Fin n → ZMod q) :
    fourierCoeff (noiseOp ρ f) s = (ρ : ℂ) ^ hammingWeight s * fourierCoeff f s := by
  rw [fourierCoeff_eq_sum]; simp_rw [noiseOp_def, Finset.sum_mul]; rw [Finset.sum_comm,
    Finset.mul_sum]
  have hterm : ∀ t : Fin n → ZMod q, ((q : ℂ) ^ n)⁻¹ * ∑ x : Fin n → ZMod q,
      ((ρ : ℂ) ^ hammingWeight t * fourierCoeff f t * star (char q n t x)) * char q n s x =
      if s = t then (ρ : ℂ) ^ hammingWeight t * fourierCoeff f t else 0 := fun t ↦ by
    have hpull : (∑ x : Fin n → ZMod q,
        ((ρ : ℂ) ^ hammingWeight t * fourierCoeff f t * star (char q n t x)) * char q n s x) =
        (ρ : ℂ) ^ hammingWeight t * fourierCoeff f t *
          ∑ x : Fin n → ZMod q, star (char q n t x) * char q n s x := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hpull, sum_star_char_mul_char_eq_ite]
    split_ifs
    · rw [mul_comm _ ((q : ℂ) ^ n), ← mul_assoc, inv_mul_cancel₀ (q_pow_ne_zero n), one_mul]
    · simp
  simp_rw [hterm]
  rw [Finset.sum_eq_single s (fun t _ hts ↦ by simp [Ne.symm hts])
    (fun hs ↦ absurd (Finset.mem_univ s) hs)]
  simp

/-- Spectral $L^2$-energy identity for the noise operator:
$\|T_\rho f\|_2^2 = \sum_{\ell = 0}^n \rho^{2\ell}\,W_\ell(f)$. -/
theorem lpExpectNorm_two_noiseOp_sq {q n : ℕ} [NeZero q] (ρ : ℝ)
    (f : (Fin n → ZMod q) → ℂ) :
    lpExpectNorm 2 (noiseOp ρ f) ^ 2 =
      ∑ ℓ ∈ Finset.range (n + 1), ρ ^ (2 * ℓ) * fourierWeight f ℓ := by
  rw [lpExpectNorm_two_sq_eq_sum_fourierWeight]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [fourierWeight_eq_sum, fourierWeight_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hwt : hammingWeight s = ℓ := (Finset.mem_filter.mp hs).2
  rw [fourierCoeff_noiseOp, hwt, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    mul_pow, ← pow_mul, mul_comm ℓ 2, pow_mul, sq_abs, ← pow_mul]

private def splitCoordEquiv {q n : ℕ} (i : Fin n) :
    ZMod q × ({j : Fin n // j ≠ i} → ZMod q) ≃ (Fin n → ZMod q) where
  toFun p j := if h : j = i then p.1 else p.2 ⟨j, h⟩
  invFun x := (x i, fun j ↦ x j.val)
  left_inv p := Prod.ext (by simp) (funext fun j ↦ by simp [j.property])
  right_inv x := funext fun j ↦ by by_cases h : j = i <;> simp [h]

private lemma splitCoordEquiv_update {q n : ℕ} (i : Fin n) (a y : ZMod q)
    (z : {j : Fin n // j ≠ i} → ZMod q) :
    Function.update (splitCoordEquiv i (a, z)) i y = splitCoordEquiv i (y, z) := by
  ext j; by_cases h : j = i <;> simp [splitCoordEquiv, h]

private lemma splitCoordEquiv_add {q n : ℕ} (i : Fin n) (a : ZMod q)
    (z : {j : Fin n // j ≠ i} → ZMod q) :
    splitCoordEquiv i (a, z) = Pi.single i a + splitCoordEquiv i (0, z) := by
  ext j; by_cases h : j = i <;> simp [splitCoordEquiv, h]

private lemma char_pi_single {q n : ℕ} (i : Fin n) (s : Fin n → ZMod q) (a : ZMod q) :
    char q n s (Pi.single i a) =
      Complex.exp (-2 * Real.pi * Complex.I * (((s i * a).val : ℕ) : ℂ) / (q : ℂ)) := by
  rw [char_eq_exp]; congr 4
  rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (fun hi ↦ absurd (Finset.mem_univ i) hi),
    Pi.single_eq_same]

/-- Fourier coefficients of $T_\rho^{(i)}$ satisfy
$\widehat{T_\rho^{(i)} f}(s) = (\mathbf{1}_{s_i = 0} + \rho\,\mathbf{1}_{s_i \neq 0})
\,\widehat{f}(s)$. -/
theorem fourierCoeff_noiseOpCoord {q n : ℕ} [NeZero q] (i : Fin n) (ρ : ℝ)
    (f : (Fin n → ZMod q) → ℂ) (s : Fin n → ZMod q) :
    fourierCoeff (noiseOpCoord i ρ f) s =
      (if s i = 0 then (1 : ℂ) else (ρ : ℂ)) * fourierCoeff f s := by
  have havg_sum : (∑ x : Fin n → ZMod q,
      ((q : ℂ)⁻¹ * ∑ y : ZMod q, f (Function.update x i y)) * char q n s x) =
      if s i = 0 then ∑ x : Fin n → ZMod q, f x * char q n s x else 0 := by
    rw [← (splitCoordEquiv i).sum_comp, Fintype.sum_prod_type]
    simp_rw [splitCoordEquiv_update]
    have hsplit : ∀ a : ZMod q, ∀ z : {j : Fin n // j ≠ i} → ZMod q,
        ((q : ℂ)⁻¹ * ∑ y : ZMod q, f (splitCoordEquiv i (y, z))) *
            char q n s (splitCoordEquiv i (a, z)) =
          ((q : ℂ)⁻¹ * ∑ y : ZMod q, f (splitCoordEquiv i (y, z))) *
            char q n s (splitCoordEquiv i (0, z)) * char q n s (Pi.single i a) := fun a z ↦ by
      rw [splitCoordEquiv_add i a z, char_add_right]; ring
    have hsplit_sum :
        (∑ a : ZMod q, ∑ z : {j : Fin n // j ≠ i} → ZMod q,
          ((q : ℂ)⁻¹ * ∑ y : ZMod q, f (splitCoordEquiv i (y, z))) *
            char q n s (splitCoordEquiv i (a, z))) =
          ∑ a : ZMod q, ∑ z : {j : Fin n // j ≠ i} → ZMod q,
            ((q : ℂ)⁻¹ * ∑ y : ZMod q, f (splitCoordEquiv i (y, z))) *
              char q n s (splitCoordEquiv i (0, z)) * char q n s (Pi.single i a) :=
      Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun z _ ↦ hsplit a z
    rw [hsplit_sum, Finset.sum_comm]
    simp_rw [← Finset.mul_sum, char_pi_single, sum_char1_eq_ite]
    split_ifs with hsi
    · have hconst_z : ∀ y : ZMod q, ∀ z : {j : Fin n // j ≠ i} → ZMod q,
          char q n s (splitCoordEquiv i (0, z)) = char q n s (splitCoordEquiv i (y, z)) :=
        fun y z ↦ by
          rw [splitCoordEquiv_add i y z, char_add_right, char_pi_single, hsi, zero_mul]; simp
      have hre : (∑ z : {j : Fin n // j ≠ i} → ZMod q,
          ((q : ℂ)⁻¹ * ∑ y : ZMod q, f (splitCoordEquiv i (y, z))) *
            char q n s (splitCoordEquiv i (0, z)) * (q : ℂ)) =
          ∑ z : {j : Fin n // j ≠ i} → ZMod q, ∑ y : ZMod q,
            f (splitCoordEquiv i (y, z)) * char q n s (splitCoordEquiv i (y, z)) := by
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
        rw [mul_right_comm ((q : ℂ)⁻¹ * _) (char q n s _) (q : ℂ),
          mul_comm (q : ℂ)⁻¹ _, mul_assoc _ (q : ℂ)⁻¹ (q : ℂ), inv_mul_cancel₀ hqC, mul_one,
          Finset.sum_mul]
        exact Finset.sum_congr rfl fun y _ ↦ by rw [hconst_z y z]
      rw [hre, Finset.sum_comm, ← Fintype.sum_prod_type (f :=
        fun p : ZMod q × ({j : Fin n // j ≠ i} → ZMod q) ↦
          f (splitCoordEquiv i p) * char q n s (splitCoordEquiv i p))]
      exact (splitCoordEquiv i).sum_comp (fun x ↦ f x * char q n s x)
    · simp
  rw [fourierCoeff_eq_sum]; simp_rw [noiseOpCoord_def, add_mul, Finset.sum_add_distrib]
  have h1 : ((q : ℂ) ^ n)⁻¹ * ∑ x : Fin n → ZMod q, (((1 - ρ : ℝ) : ℂ) *
      ((q : ℂ)⁻¹ * ∑ y : ZMod q, f (Function.update x i y))) * char q n s x =
      ((1 - ρ : ℝ) : ℂ) * (if s i = 0 then fourierCoeff f s else 0) := by
    have hp : (∑ x : Fin n → ZMod q, (((1 - ρ : ℝ) : ℂ) *
          ((q : ℂ)⁻¹ * ∑ y : ZMod q, f (Function.update x i y))) * char q n s x) =
        ((1 - ρ : ℝ) : ℂ) * ∑ x : Fin n → ZMod q,
          ((q : ℂ)⁻¹ * ∑ y : ZMod q, f (Function.update x i y)) * char q n s x := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hp, havg_sum]; split_ifs <;> simp only [fourierCoeff_eq_sum, mul_zero]; ring
  have h2 : ((q : ℂ) ^ n)⁻¹ * ∑ x : Fin n → ZMod q, ((ρ : ℂ) * f x) * char q n s x =
      (ρ : ℂ) * fourierCoeff f s := by
    rw [fourierCoeff_eq_sum]
    simp_rw [mul_assoc ((ρ : ℂ)) (f _) (char q n s _), ← Finset.mul_sum]
    ring
  rw [mul_add, h1, h2]; split_ifs <;> push_cast <;> ring

private lemma fourierCoeff_foldl_noiseOpCoord {q n : ℕ} [NeZero q] (ρ : ℝ)
    (L : List (Fin n)) (hL : L.Nodup) (f : (Fin n → ZMod q) → ℂ) (s : Fin n → ZMod q) :
    fourierCoeff (L.foldl (fun g i ↦ noiseOpCoord i ρ g) f) s =
      (∏ i ∈ L.toFinset, if s i = 0 then (1 : ℂ) else (ρ : ℂ)) * fourierCoeff f s := by
  induction L generalizing f with
  | nil => simp
  | cons i L ih =>
    rw [List.nodup_cons] at hL; simp only [List.foldl_cons, List.toFinset_cons]
    rw [ih hL.2 (noiseOpCoord i ρ f), fourierCoeff_noiseOpCoord,
      Finset.prod_insert (by simpa [List.mem_toFinset] using hL.1)]
    ring

/-- Factorization of the noise operator as the composition of single-coordinate noise operators
$T_\rho^{(i)}$ across all coordinates $i \in \mathrm{Fin}\,n$. -/
theorem noiseOp_eq_foldl_noiseOpCoord {q n : ℕ} [NeZero q] (ρ : ℝ)
    (f : (Fin n → ZMod q) → ℂ) :
    noiseOp ρ f = (List.finRange n).foldl (fun g i ↦ noiseOpCoord i ρ g) f := by
  refine eq_of_fourierCoeff_eq fun s ↦ ?_
  rw [fourierCoeff_noiseOp, fourierCoeff_foldl_noiseOpCoord ρ (List.finRange n)
    (List.nodup_finRange n)]
  congr 1
  have hto : (List.finRange n).toFinset = Finset.univ := by ext i; simp
  rw [hto, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n ↦ s i ≠ 0)]
  have h1 : (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ s i ≠ 0),
      if s i = 0 then (1 : ℂ) else (ρ : ℂ)) = (ρ : ℂ) ^ hammingWeight s := by
    rw [hammingWeight_eq_card, ← Finset.prod_const]
    exact Finset.prod_congr rfl fun i hi ↦
      ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (Finset.mem_filter.mp hi).2
  have h2 : (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ s i ≠ 0),
      if s i = 0 then (1 : ℂ) else (ρ : ℂ)) = 1 :=
    Finset.prod_eq_one fun i hi ↦
      ite_eq_left_iff.mpr fun hne ↦ absurd (not_not.mp (Finset.mem_filter.mp hi).2) hne
  rw [h1, h2, mul_one]

/-- One-coordinate identity for the noise operator on `Fin 1 → ZMod q`:
$T_\rho f(x) = (1 - \rho)\,q^{-1}\sum_y f(y) + \rho\,f(x)$. -/
theorem noiseOp_one_coord {q : ℕ} [NeZero q] (ρ : ℝ) (f : (Fin 1 → ZMod q) → ℂ)
    (x : Fin 1 → ZMod q) :
    noiseOp ρ f x =
      ((1 - ρ : ℝ) : ℂ) * ((q : ℂ)⁻¹ * ∑ y : Fin 1 → ZMod q, f y) + (ρ : ℂ) * f x := by
  have heq : noiseOp ρ f = noiseOpCoord 0 ρ f := by
    rw [noiseOp_eq_foldl_noiseOpCoord, List.finRange_succ, List.finRange_zero]; simp
  rw [heq, noiseOpCoord_def]; congr 2; congr 1
  let e : ZMod q ≃ (Fin 1 → ZMod q) :=
    { toFun := fun y _ ↦ y
      invFun := fun z ↦ z 0
      left_inv := fun _ ↦ rfl
      right_inv := fun z ↦ funext fun i ↦ by rw [Fin.eq_zero i] }
  rw [← e.sum_comp]
  exact Finset.sum_congr rfl fun y _ ↦ congr_arg f (funext fun i ↦ by rw [Fin.eq_zero i]; simp [e])

private def consEquiv (q n : ℕ) :
    ZMod q × (Fin n → ZMod q) ≃ (Fin (n + 1) → ZMod q) where
  toFun p := Fin.cons p.1 p.2
  invFun x := (x 0, Fin.tail x)
  left_inv p := Prod.ext (by simp) (by simp)
  right_inv x := Fin.cons_self_tail x

private lemma char_cons {q n : ℕ} [NeZero q] (s₀ a : ZMod q) (s' z : Fin n → ZMod q) :
    char q (n + 1) (Fin.cons s₀ s') (Fin.cons a z) =
      Complex.exp (-2 * Real.pi * Complex.I * (((s₀ * a).val : ℕ) : ℂ) / (q : ℂ)) *
        char q n s' z := by
  rw [char_eq_exp, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_zero]
  simp only [Fin.cons_succ]
  rw [exp_zmodVal_add, char_eq_exp]

private lemma hammingWeight_cons {q n : ℕ} (s₀ : ZMod q) (s' : Fin n → ZMod q) :
    hammingWeight (Fin.cons s₀ s') = (if s₀ = 0 then 0 else 1) + hammingWeight s' := by
  classical
  have hcard : ∀ {m : ℕ} (t : Fin m → ZMod q),
      hammingWeight t = ∑ i : Fin m, if t i ≠ 0 then 1 else 0 := fun t ↦ by
    rw [hammingWeight_eq_card, Finset.card_filter]
  rw [hcard, hcard, Fin.sum_univ_succ, Fin.cons_zero]
  simp only [Fin.cons_succ, ne_eq]
  split_ifs <;> simp

private lemma noiseOp_succ {q n : ℕ} [NeZero q] (ρ : ℝ)
    (f : (Fin (n + 1) → ZMod q) → ℂ) (a : ZMod q) (z : Fin n → ZMod q) :
    noiseOp ρ f (Fin.cons a z) =
      noiseOpOne ρ (fun b ↦ noiseOp ρ (fun w ↦ f (Fin.cons b w)) z) a := by
  let M : (Fin (n + 1) → ZMod q) → ℂ := fun x ↦
    noiseOp ρ (fun w ↦ f (Fin.cons (x 0) w)) (Fin.tail x)
  have hM_coeff : ∀ s : Fin (n + 1) → ZMod q,
      fourierCoeff M s = (ρ : ℂ) ^ hammingWeight (Fin.tail s) * fourierCoeff f s := fun s ↦ by
    have hs_eq : s = Fin.cons (s 0) (Fin.tail s) := (Fin.cons_self_tail s).symm
    rw [fourierCoeff_eq_sum, ← (consEquiv q n).sum_comp, Fintype.sum_prod_type]
    have hpt : ∀ b : ZMod q, ∀ w : Fin n → ZMod q,
        M (consEquiv q n (b, w)) * char q (n + 1) s (consEquiv q n (b, w)) =
          noiseOp ρ (fun v ↦ f (Fin.cons b v)) w * char q n (Fin.tail s) w *
            Complex.exp (-2 * Real.pi * Complex.I * (((s 0 * b).val : ℕ) : ℂ) / (q : ℂ)) := by
      intro b w
      dsimp only [consEquiv, Equiv.coe_fn_mk, M]
      rw [Fin.cons_zero, Fin.tail_cons]
      conv_lhs => rw [hs_eq, char_cons]
      ring
    simp_rw [hpt, ← Finset.sum_mul]
    have hinner : ∀ b : ZMod q, (∑ w : Fin n → ZMod q,
        noiseOp ρ (fun v ↦ f (Fin.cons b v)) w * char q n (Fin.tail s) w) =
        (q : ℂ) ^ n * ((ρ : ℂ) ^ hammingWeight (Fin.tail s) *
          fourierCoeff (fun v ↦ f (Fin.cons b v)) (Fin.tail s)) := fun b ↦ by
      rw [← fourierCoeff_noiseOp (s := Fin.tail s), fourierCoeff_eq_sum,
        mul_inv_cancel_left₀ (q_pow_ne_zero n)]
    simp_rw [hinner]
    have hpow : ((q : ℂ) ^ (n + 1))⁻¹ = (q : ℂ)⁻¹ * ((q : ℂ) ^ n)⁻¹ := by rw [pow_succ', mul_inv]
    have hterm : ∀ b : ZMod q, ((q : ℂ) ^ n * ((ρ : ℂ) ^ hammingWeight (Fin.tail s) *
          fourierCoeff (fun v ↦ f (Fin.cons b v)) (Fin.tail s))) *
          Complex.exp (-2 * Real.pi * Complex.I * (((s 0 * b).val : ℕ) : ℂ) / (q : ℂ)) =
        (ρ : ℂ) ^ hammingWeight (Fin.tail s) *
          ∑ v : Fin n → ZMod q, f (Fin.cons b v) * char q (n + 1) s (Fin.cons b v) := by
      intro b
      rw [fourierCoeff_eq_sum, mul_left_comm ((q : ℂ) ^ n) _,
        ← mul_assoc ((q : ℂ) ^ n) ((q : ℂ) ^ n)⁻¹, mul_inv_cancel₀ (q_pow_ne_zero n), one_mul,
        mul_assoc, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      conv_rhs => rw [hs_eq, char_cons]
      rw [Fin.tail_cons]; ring
    simp_rw [hterm, ← Finset.mul_sum]
    have hsum_f : (∑ b : ZMod q, ∑ v : Fin n → ZMod q,
        f (Fin.cons b v) * char q (n + 1) s (Fin.cons b v)) =
        ∑ x : Fin (n + 1) → ZMod q, f x * char q (n + 1) s x := by
      rw [← (consEquiv q n).sum_comp (fun x ↦ f x * char q (n + 1) s x), Fintype.sum_prod_type]
      rfl
    rw [hsum_f, hpow, fourierCoeff_eq_sum]; ring
  have hop : noiseOp ρ f = noiseOpCoord 0 ρ M := by
    refine eq_of_fourierCoeff_eq fun s ↦ ?_
    rw [fourierCoeff_noiseOp, fourierCoeff_noiseOpCoord, hM_coeff, ← mul_assoc]
    congr 1
    conv_lhs => rw [← Fin.cons_self_tail s, hammingWeight_cons]
    rw [pow_add]
    split_ifs <;> simp
  rw [hop, noiseOpCoord_def, noiseOpOne_def]
  have hsum : (∑ b : ZMod q, M (Function.update (Fin.cons a z) 0 b)) =
      ∑ b : ZMod q, noiseOp ρ (fun w ↦ f (Fin.cons b w)) z :=
    Finset.sum_congr rfl fun b _ ↦ by
      have hupd : Function.update (Fin.cons a z) 0 b = (Fin.cons b z : Fin (n + 1) → ZMod q) := by
        ext j; refine Fin.cases ?_ ?_ j <;> simp
      dsimp [M]; rw [hupd, Fin.cons_zero, Fin.tail_cons]
  rw [hsum]; rfl

end NoiseOperator

/-! ### One-Coordinate and Tensorized $q$-ary Hypercontractivity -/

section Hypercontractivity

private lemma rpow_ge_taylor_quad {q : ℕ} (hq : 2 ≤ q) {p ρ : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hρ : ρ ^ 2 ≤ (p - 1) / (q : ℝ)) {t : ℝ} (ht0 : 0 ≤ t) (htq : t ≤ (q : ℝ)) :
    1 + p * (t - 1) + (p / 2) * ρ ^ 2 * (t - 1) ^ 2 ≤ t ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  let φ : ℝ → ℝ := fun u ↦ u ^ p - 1 - p * (u - 1) - (p / 2) * ρ ^ 2 * (u - 1) ^ 2
  let φ' : ℝ → ℝ := fun u ↦ p * u ^ (p - 1) - p - p * ρ ^ 2 * (u - 1)
  let φ'' : ℝ → ℝ := fun u ↦ p * ((p - 1) * u ^ (p - 2) - ρ ^ 2)
  have hd_φ : ∀ u : ℝ, 0 < u → HasDerivAt φ (φ' u) u := fun u hu ↦ by
    have hd_pow : HasDerivAt (fun x : ℝ ↦ x ^ p) (p * u ^ (p - 1)) u := by
      simpa only [one_mul] using (hasDerivAt_id' u).rpow_const (Or.inl hu.ne')
    have hd_lin : HasDerivAt (fun x : ℝ ↦ 1 + p * (x - 1)) p u := by
      simpa using (((hasDerivAt_id' u).sub_const 1).const_mul p).const_add 1
    have hd_quad : HasDerivAt (fun x : ℝ ↦ (p / 2) * ρ ^ 2 * (x - 1) ^ 2)
        (p * ρ ^ 2 * (u - 1)) u := by
      convert ((((hasDerivAt_id' u).sub_const (1 : ℝ)).pow 2).const_mul
        ((p / 2) * ρ ^ 2)) using 1
      norm_num; ring
    rw [show φ = fun x ↦ x ^ p - (1 + p * (x - 1)) - (p / 2) * ρ ^ 2 * (x - 1) ^ 2 from
      funext fun x ↦ by dsimp [φ]; ring]
    exact (hd_pow.sub hd_lin).sub hd_quad
  have hd_φ' : ∀ u : ℝ, 0 < u → HasDerivAt φ' (φ'' u) u := fun u hu ↦ by
    have hd_pow : HasDerivAt (fun x : ℝ ↦ p * x ^ (p - 1)) (p * ((p - 1) * u ^ (p - 2))) u := by
      convert (((hasDerivAt_id' u).rpow_const (Or.inl hu.ne')).const_mul p) using 1
      rw [one_mul, show p - 1 - 1 = p - 2 by ring]
    have hd_lin : HasDerivAt (fun x : ℝ ↦ p + p * ρ ^ 2 * (x - 1)) (p * ρ ^ 2) u := by
      simpa using (((hasDerivAt_id' u).sub_const 1).const_mul (p * ρ ^ 2)).const_add p
    rw [show φ' = fun x ↦ p * x ^ (p - 1) - (p + p * ρ ^ 2 * (x - 1)) from
      funext fun x ↦ by dsimp [φ']; ring]
    convert hd_pow.sub hd_lin using 1; dsimp [φ'']; ring
  have hφ''_nonneg : ∀ u ∈ Set.Ioo (0 : ℝ) (q : ℝ), 0 ≤ φ'' u := fun u hu ↦ by
    have h1 : (q : ℝ) ^ (p - 2) ≤ u ^ (p - 2) :=
      Real.rpow_le_rpow_of_nonpos hu.1 hu.2.le (by linarith)
    have h2 : (q : ℝ) ^ (-1 : ℝ) ≤ (q : ℝ) ^ (p - 2) :=
      Real.rpow_le_rpow_of_exponent_le hq1.le (by linarith)
    have hge : (p - 1) / (q : ℝ) ≤ (p - 1) * u ^ (p - 2) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one (q : ℝ)]
      exact mul_le_mul_of_nonneg_left (h2.trans h1) (by linarith)
    exact mul_nonneg hp0.le (sub_nonneg.mpr (hρ.trans hge))
  have hcont_φ' : ContinuousOn φ' (Set.Ioc 0 (q : ℝ)) :=
    ((continuousOn_const.mul (continuousOn_id.rpow_const fun _ _ ↦
      Or.inr (by linarith))).sub continuousOn_const).sub
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
  have hcont_φ : ContinuousOn φ (Set.Icc 0 (q : ℝ)) :=
    (((continuousOn_id.rpow_const fun _ _ ↦ Or.inr hp0.le).sub continuousOn_const).sub
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))).sub
      (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).pow 2))
  have hφ'1 : φ' 1 = 0 := by simp [φ']
  have hφ1 : φ 1 = 0 := by simp [φ]
  have hφ'_right : ∀ u ∈ Set.Icc (1 : ℝ) (q : ℝ), 0 ≤ φ' u := by
    have hmono : MonotoneOn φ' (Set.Icc (1 : ℝ) (q : ℝ)) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 1 (q : ℝ))
        (hcont_φ'.mono (Set.Icc_subset_Ioc_left (by norm_num)))
        (fun x hx ↦ by
          rw [interior_Icc] at hx; exact (hd_φ' x (by linarith [hx.1])).hasDerivWithinAt)
        (fun x hx ↦ by rw [interior_Icc] at hx; exact hφ''_nonneg x ⟨by linarith [hx.1], hx.2⟩)
    intro u hu; rw [← hφ'1]; exact hmono ⟨le_rfl, hq1.le⟩ hu hu.1
  have hφ'_left : ∀ u ∈ Set.Ioc (0 : ℝ) 1, φ' u ≤ 0 := by
    have hmono : MonotoneOn φ' (Set.Ioc (0 : ℝ) 1) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioc 0 1)
        (hcont_φ'.mono (Set.Ioc_subset_Ioc_right hq1.le))
        (fun x hx ↦ by rw [interior_Ioc] at hx; exact (hd_φ' x hx.1).hasDerivWithinAt)
        (fun x hx ↦ by rw [interior_Ioc] at hx; exact hφ''_nonneg x ⟨hx.1, hx.2.trans hq1⟩)
    intro u hu; rw [← hφ'1]; exact hmono hu ⟨zero_lt_one, le_rfl⟩ hu.2
  have hφ_nonneg : 0 ≤ φ t := by
    rcases le_or_gt t 1 with ht1 | ht1
    · have hmono_neg : MonotoneOn (fun x ↦ -φ x) (Set.Icc (0 : ℝ) 1) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
          ((hcont_φ.mono (Set.Icc_subset_Icc_right hq1.le)).neg)
          (fun x hx ↦ by rw [interior_Icc] at hx; exact (hd_φ x hx.1).neg.hasDerivWithinAt)
          (fun x hx ↦ by
            rw [interior_Icc] at hx; exact neg_nonneg.mpr (hφ'_left x ⟨hx.1, hx.2.le⟩))
      have hle : -φ t ≤ -φ 1 := hmono_neg ⟨ht0, ht1⟩ ⟨zero_le_one, le_rfl⟩ ht1
      rw [hφ1, neg_zero] at hle; linarith
    · have hmono_pos : MonotoneOn φ (Set.Icc (1 : ℝ) (q : ℝ)) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 1 (q : ℝ))
          (hcont_φ.mono (Set.Icc_subset_Icc_left (by norm_num)))
          (fun x hx ↦ by
            rw [interior_Icc] at hx; exact (hd_φ x (by linarith [hx.1])).hasDerivWithinAt)
          (fun x hx ↦ by
            rw [interior_Icc] at hx; exact hφ'_right x ⟨hx.1.le, hx.2.le⟩)
      rw [← hφ1]; exact hmono_pos ⟨le_rfl, hq1.le⟩ ⟨ht1.le, htq⟩ ht1.le
  dsimp [φ] at hφ_nonneg; linarith

/-- **One-coordinate $q$-ary hypercontractivity**: for $q \ge 2$, $1 < p \le 2$,
$0 \le \rho$ with $\rho^2 \le (p - 1) / q$, and $f \colon \mathbb{Z}_q \to \mathbb{C}$,
$\|T_\rho^{(1)} f\|_2 \le \|f\|_p$. -/
theorem lpExpectNorm_two_noiseOp_one_le {q : ℕ} [NeZero q] (hq : 2 ≤ q) {p ρ : ℝ}
    (hp1 : 1 < p) (hp2 : p ≤ 2) (hρ0 : 0 ≤ ρ) (hρ : ρ ^ 2 ≤ (p - 1) / (q : ℝ))
    (f : ZMod q → ℂ) :
    ((q : ℝ)⁻¹ * ∑ x : ZMod q,
        ‖((1 - ρ : ℝ) : ℂ) * ((q : ℂ)⁻¹ * ∑ y : ZMod q, f y) + (ρ : ℂ) * f x‖ ^ 2) ^
        (1 / 2 : ℝ) ≤
      ((q : ℝ)⁻¹ * ∑ x : ZMod q, ‖f x‖ ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hρ_le_one : ρ ≤ 1 := by
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hsq1 : ρ ^ 2 ≤ 1 := hρ.trans (by rw [div_le_one hq_pos]; linarith)
    nlinarith
  have h1mρ : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ_le_one
  let g : ZMod q → ℝ := fun x ↦ ‖f x‖
  let m : ℝ := (q : ℝ)⁻¹ * ∑ y : ZMod q, g y
  have hg_nn : ∀ x, 0 ≤ g x := fun x ↦ norm_nonneg (f x)
  have hm_nn : 0 ≤ m := mul_nonneg (inv_nonneg.mpr hq_pos.le) (Finset.sum_nonneg fun y _ ↦ hg_nn y)
  have hpt_norm : ∀ x : ZMod q,
      ‖((1 - ρ : ℝ) : ℂ) * ((q : ℂ)⁻¹ * ∑ y : ZMod q, f y) + (ρ : ℂ) * f x‖ ≤
        (1 - ρ) * m + ρ * g x := fun x ↦ by
    have h1 : ‖((1 - ρ : ℝ) : ℂ) * ((q : ℂ)⁻¹ * ∑ y : ZMod q, f y)‖ ≤ (1 - ρ) * m := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h1mρ, norm_mul, norm_inv,
        Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hq_pos.le)) h1mρ
    have h2 : ‖(ρ : ℂ) * f x‖ ≤ ρ * g x := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ0]
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  have hsq_le : ((q : ℝ)⁻¹ * ∑ x : ZMod q,
      ‖((1 - ρ : ℝ) : ℂ) * ((q : ℂ)⁻¹ * ∑ y : ZMod q, f y) + (ρ : ℂ) * f x‖ ^ 2) ^ (1 / 2 : ℝ) ≤
      ((q : ℝ)⁻¹ * ∑ x : ZMod q, ((1 - ρ) * m + ρ * g x) ^ 2) ^ (1 / 2 : ℝ) := by
    refine Real.rpow_le_rpow (mul_nonneg (inv_nonneg.mpr hq_pos.le)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) ?_ (by positivity)
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun x _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hpt_norm x) 2)
      (inv_nonneg.mpr hq_pos.le)
  refine hsq_le.trans ?_
  change ((q : ℝ)⁻¹ * ∑ x : ZMod q, ((1 - ρ) * m + ρ * g x) ^ 2) ^ (1 / 2 : ℝ) ≤
    ((q : ℝ)⁻¹ * ∑ x : ZMod q, g x ^ p) ^ (1 / p)
  rcases eq_or_lt_of_le hm_nn with hm0 | hm_pos
  · have hsum_g : ∑ y : ZMod q, g y = 0 :=
      (mul_eq_zero.mp hm0.symm).resolve_left (inv_ne_zero hq_pos.ne')
    have hg0 : ∀ y : ZMod q, g y = 0 := fun y ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦ hg_nn z).mp hsum_g y (Finset.mem_univ y)
    simp [← hm0, hg0, Real.zero_rpow hp0.ne', Real.zero_rpow (inv_ne_zero hp0.ne')]
  · let u : ZMod q → ℝ := fun x ↦ g x / m
    have hu_nn : ∀ x, 0 ≤ u x := fun x ↦ div_nonneg (hg_nn x) hm_pos.le
    have hu_avg : (q : ℝ)⁻¹ * ∑ x : ZMod q, u x = 1 := by
      simp only [u, ← Finset.sum_div, mul_div_assoc']; exact div_self hm_pos.ne'
    have hu_sum : ∑ x : ZMod q, u x = (q : ℝ) := by
      calc ∑ x : ZMod q, u x = (q : ℝ) * ((q : ℝ)⁻¹ * ∑ x : ZMod q, u x) := by
            rw [← mul_assoc, mul_inv_cancel₀ hq_pos.ne', one_mul]
        _ = (q : ℝ) := by rw [hu_avg, mul_one]
    have hu_le_q : ∀ x : ZMod q, u x ≤ (q : ℝ) := fun x ↦
      (Finset.single_le_sum (fun y _ ↦ hu_nn y) (Finset.mem_univ x)).trans_eq hu_sum
    let V : ℝ := (q : ℝ)⁻¹ * ∑ x : ZMod q, (u x - 1) ^ 2
    have hV_nn : 0 ≤ V := mul_nonneg (inv_nonneg.mpr hq_pos.le)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hdiff_avg : (q : ℝ)⁻¹ * ∑ x : ZMod q, (u x - 1) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
        mul_one, mul_sub, hu_avg, inv_mul_cancel₀ hq_pos.ne', sub_self]
    have havg_quad : ∀ a b : ℝ,
        (q : ℝ)⁻¹ * ∑ x : ZMod q, (1 + a * (u x - 1) + b * (u x - 1) ^ 2) = 1 + b * V :=
      fun a b ↦ by
        simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
          nsmul_eq_mul, mul_one, ← Finset.mul_sum, mul_add]
        rw [inv_mul_cancel₀ hq_pos.ne', mul_left_comm (q : ℝ)⁻¹ a _, hdiff_avg, mul_zero,
          add_zero, mul_left_comm (q : ℝ)⁻¹ b _]
    have hmean_sq : (q : ℝ)⁻¹ * ∑ x : ZMod q, ((1 - ρ) + ρ * u x) ^ 2 = 1 + ρ ^ 2 * V := by
      simp_rw [show ∀ x : ZMod q,
        ((1 - ρ) + ρ * u x) ^ 2 = 1 + (2 * ρ) * (u x - 1) + ρ ^ 2 * (u x - 1) ^ 2 from
        fun x ↦ by ring]
      exact havg_quad (2 * ρ) (ρ ^ 2)
    have hbern : (1 + ρ ^ 2 * V) ^ (p / 2) ≤ 1 + (p / 2) * ρ ^ 2 * V := by
      have h1 : (1 + ρ ^ 2 * V) ^ (p / 2) ≤ 1 + (p / 2) * (ρ ^ 2 * V) :=
        rpow_one_add_le_one_add_mul_self (by nlinarith [sq_nonneg ρ, hV_nn])
          (by positivity) (by linarith)
      linarith
    have havg_u : 1 + (p / 2) * ρ ^ 2 * V ≤ (q : ℝ)⁻¹ * ∑ x : ZMod q, u x ^ p := by
      have hsum_ineq :
          (q : ℝ)⁻¹ * ∑ x : ZMod q, (1 + p * (u x - 1) + (p / 2) * ρ ^ 2 * (u x - 1) ^ 2) ≤
            (q : ℝ)⁻¹ * ∑ x : ZMod q, u x ^ p :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦
          rpow_ge_taylor_quad hq hp1 hp2 hρ (hu_nn x) (hu_le_q x)) (inv_nonneg.mpr hq_pos.le)
      rwa [havg_quad p ((p / 2) * ρ ^ 2)] at hsum_ineq
    have hu_rpow :
        (1 + ρ ^ 2 * V) ^ (1 / 2 : ℝ) ≤ ((q : ℝ)⁻¹ * ∑ x : ZMod q, u x ^ p) ^ (1 / p) := by
      have hr := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) (hbern.trans havg_u)
        (by positivity : 0 ≤ 1 / p)
      rwa [← Real.rpow_mul (by positivity),
        show p / 2 * (1 / p) = 1 / 2 by field_simp [hp0.ne']] at hr
    have hscale_lhs :
        ((q : ℝ)⁻¹ * ∑ x : ZMod q, ((1 - ρ) * m + ρ * g x) ^ 2) ^ (1 / 2 : ℝ) =
          m * (1 + ρ ^ 2 * V) ^ (1 / 2 : ℝ) := by
      have hfac : ∀ x : ZMod q, ((1 - ρ) * m + ρ * g x) ^ 2 = m ^ 2 * ((1 - ρ) + ρ * u x) ^ 2 :=
        fun x ↦ by rw [show g x = m * u x from (mul_div_cancel₀ (g x) hm_pos.ne').symm]; ring
      simp_rw [hfac, ← Finset.mul_sum, mul_left_comm (q : ℝ)⁻¹ (m ^ 2) _, hmean_sq]
      rw [Real.mul_rpow (sq_nonneg m) (by positivity), ← Real.rpow_two m,
        ← Real.rpow_mul hm_pos.le, show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]
    have hscale_rhs : ((q : ℝ)⁻¹ * ∑ x : ZMod q, g x ^ p) ^ (1 / p) =
        m * ((q : ℝ)⁻¹ * ∑ x : ZMod q, u x ^ p) ^ (1 / p) := by
      have hfac : ∀ x : ZMod q, g x ^ p = m ^ p * u x ^ p := fun x ↦ by
        rw [show g x = m * u x from (mul_div_cancel₀ (g x) hm_pos.ne').symm,
          Real.mul_rpow hm_pos.le (hu_nn x)]
      simp_rw [hfac, ← Finset.mul_sum, mul_left_comm (q : ℝ)⁻¹ (m ^ p) _]
      rw [Real.mul_rpow (Real.rpow_nonneg hm_pos.le p) (mul_nonneg (inv_nonneg.mpr hq_pos.le)
        (Finset.sum_nonneg fun x _ ↦ Real.rpow_nonneg (hu_nn x) p)),
        ← Real.rpow_mul hm_pos.le, mul_one_div_cancel hp0.ne', Real.rpow_one]
    rw [hscale_lhs, hscale_rhs]
    exact mul_le_mul_of_nonneg_left hu_rpow hm_pos.le

private lemma finset_sum_rpow_le {α β : Type*} (s : Finset α) (t : Finset β)
    {r : ℝ} (hr : 1 ≤ r) (F : α → β → ℝ) (hF : ∀ a b, 0 ≤ F a b) :
    (∑ b ∈ t, (∑ a ∈ s, F a b) ^ r) ^ (1 / r) ≤ ∑ a ∈ s, (∑ b ∈ t, F a b ^ r) ^ (1 / r) := by
  classical
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow hr0.ne', Real.zero_rpow (inv_ne_zero hr0.ne')]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (Real.Lp_add_le_of_nonneg (s := t) (f := fun b ↦ F a b) (g := fun b ↦ ∑ a' ∈ s, F a' b)
      hr (fun b _ ↦ hF a b) (fun b _ ↦ Finset.sum_nonneg fun a' _ ↦ hF a' b)).trans
      (add_le_add le_rfl ih)

private lemma lpExpectNorm_cons {q n : ℕ} [NeZero q] {p : ℝ} (hp : 0 < p)
    (f : (Fin (n + 1) → ZMod q) → ℂ) :
    lpExpectNorm p f ^ p =
      (q : ℝ)⁻¹ * ∑ a : ZMod q, lpExpectNorm p (fun w ↦ f (Fin.cons a w)) ^ p := by
  rw [lpExpectNorm_rpow hp, ← (consEquiv q n).sum_comp, Fintype.sum_prod_type]
  have hpow : ((q : ℝ) ^ (n + 1))⁻¹ = (q : ℝ)⁻¹ * ((q : ℝ) ^ n)⁻¹ := by rw [pow_succ', mul_inv]
  rw [hpow, mul_assoc, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun a _ ↦ by
    dsimp only [consEquiv, Equiv.coe_fn_mk]; exact (lpExpectNorm_rpow hp _).symm

/-- **Tensorized $n$-coordinate $q$-ary hypercontractivity**: for $q \ge 2$, $1 < p \le 2$,
$0 \le \rho$ with $\rho^2 \le (p - 1) / q$, and any $f \colon \mathbb{Z}_q^n \to \mathbb{C}$,
$\|T_\rho f\|_2 \le \|f\|_p$. -/
theorem lpExpectNorm_two_noiseOp_le {q n : ℕ} [NeZero q] (hq : 2 ≤ q) {p ρ : ℝ}
    (hp1 : 1 < p) (hp2 : p ≤ 2) (hρ0 : 0 ≤ ρ) (hρ : ρ ^ 2 ≤ (p - 1) / (q : ℝ))
    (f : (Fin n → ZMod q) → ℂ) :
    lpExpectNorm 2 (noiseOp ρ f) ≤ lpExpectNorm p f := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  induction n with
  | zero =>
    let z0 : Fin 0 → ZMod q := Fin.elim0
    have hsub : ∀ x : Fin 0 → ZMod q, x = z0 := fun x ↦ Subsingleton.elim x z0
    have hsum0 : ∀ φ : (Fin 0 → ZMod q) → ℝ, ∑ x : Fin 0 → ZMod q, φ x = φ z0 := fun φ ↦
      Finset.sum_eq_single z0 (fun y _ hy ↦ absurd (hsub y) hy)
        (fun h ↦ absurd (Finset.mem_univ z0) h)
    have hcoeff0 : fourierCoeff f z0 = f z0 := by
      rw [fourierCoeff_eq_sum, pow_zero, inv_one, one_mul,
        Finset.sum_eq_single z0 (fun y _ hy ↦ absurd (hsub y) hy)
          (fun h ↦ absurd (Finset.mem_univ z0) h),
        show z0 = 0 from (hsub 0).symm, char_zero_left, mul_one]
    have hnoise0 : noiseOp ρ f z0 = f z0 := by
      rw [noiseOp_def,
        Finset.sum_eq_single z0 (fun y _ hy ↦ absurd (hsub y) hy)
          (fun h ↦ absurd (Finset.mem_univ z0) h),
        show z0 = 0 from (hsub 0).symm, hammingWeight_zero, pow_zero, one_mul, char_zero_left,
        star_one, mul_one, ← show z0 = 0 from (hsub 0).symm, hcoeff0]
    rw [lpExpectNorm_def, lpExpectNorm_def, pow_zero, inv_one, one_mul, one_mul, hsum0, hsum0,
      hnoise0, ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _),
      mul_one_div_cancel two_ne_zero, mul_one_div_cancel hp0.ne']
  | succ n ih =>
    let g : ZMod q → (Fin n → ZMod q) → ℂ := fun a ↦ noiseOp ρ (fun w ↦ f (Fin.cons a w))
    have h1coord : ∀ z : Fin n → ZMod q,
        (q : ℝ)⁻¹ * ∑ a : ZMod q, ‖noiseOp ρ f (Fin.cons a z)‖ ^ 2 ≤
          ((q : ℝ)⁻¹ * ∑ a : ZMod q, ‖g a z‖ ^ p) ^ (2 / p) := fun z ↦ by
      have h1 := lpExpectNorm_two_noiseOp_one_le hq hp1 hp2 hρ0 hρ (fun b ↦ g b z)
      have hsq := pow_le_pow_left₀ (Real.rpow_nonneg (mul_nonneg (inv_nonneg.mpr hq_pos.le)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) _) h1 2
      have hlhs_eq :
          (((q : ℝ)⁻¹ * ∑ a : ZMod q,
              ‖((1 - ρ : ℝ) : ℂ) * ((q : ℂ)⁻¹ * ∑ y : ZMod q, g y z) + (ρ : ℂ) * g a z‖ ^ 2) ^
              (1 / 2 : ℝ)) ^ 2 =
            (q : ℝ)⁻¹ * ∑ a : ZMod q, ‖noiseOp ρ f (Fin.cons a z)‖ ^ 2 := by
        have hnn : 0 ≤ (q : ℝ)⁻¹ * ∑ a : ZMod q, ‖noiseOp ρ f (Fin.cons a z)‖ ^ 2 :=
          mul_nonneg (inv_nonneg.mpr hq_pos.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        have heq : (∑ a : ZMod q,
            ‖((1 - ρ : ℝ) : ℂ) * ((q : ℂ)⁻¹ * ∑ y : ZMod q, g y z) + (ρ : ℂ) * g a z‖ ^ 2) =
            ∑ a : ZMod q, ‖noiseOp ρ f (Fin.cons a z)‖ ^ 2 :=
          Finset.sum_congr rfl fun a _ ↦ by rw [noiseOp_succ, noiseOpOne_def]
        rw [heq, ← Real.rpow_two, ← Real.rpow_mul hnn,
          one_div_mul_cancel two_ne_zero, Real.rpow_one]
      have hrhs_eq : (((q : ℝ)⁻¹ * ∑ a : ZMod q, ‖g a z‖ ^ p) ^ (1 / p)) ^ 2 =
          ((q : ℝ)⁻¹ * ∑ a : ZMod q, ‖g a z‖ ^ p) ^ (2 / p) := by
        have hnn : 0 ≤ (q : ℝ)⁻¹ * ∑ a : ZMod q, ‖g a z‖ ^ p := mul_nonneg
          (inv_nonneg.mpr hq_pos.le)
          (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
        rw [← Real.rpow_two, ← Real.rpow_mul hnn, one_div_mul_eq_div]
      rwa [hlhs_eq, hrhs_eq] at hsq
    have havg_z : lpExpectNorm 2 (noiseOp ρ f) ^ 2 ≤ ((q : ℝ) ^ n)⁻¹ *
        ∑ z : Fin n → ZMod q, ((q : ℝ)⁻¹ * ∑ a : ZMod q, ‖g a z‖ ^ p) ^ (2 / p) := by
      rw [lpExpectNorm_two_sq, l2NormSq_eq_sum, ← (consEquiv q n).sum_comp, Fintype.sum_prod_type,
        Finset.sum_comm]
      have hpow : ((q : ℝ) ^ (n + 1))⁻¹ = ((q : ℝ) ^ n)⁻¹ * (q : ℝ)⁻¹ := by rw [pow_succ, mul_inv]
      rw [hpow, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (q_pow_pos_real n).le)
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun z _ ↦ h1coord z
    let r : ℝ := 2 / p
    have hr1 : 1 ≤ r := (one_le_div hp0).mpr hp2
    have hr0 : 0 < r := zero_lt_one.trans_le hr1
    have hpow_p : lpExpectNorm 2 (noiseOp ρ f) ^ p ≤ (((q : ℝ) ^ n)⁻¹ *
        ∑ z : Fin n → ZMod q, ((q : ℝ)⁻¹ * ∑ a : ZMod q, ‖g a z‖ ^ p) ^ r) ^ (1 / r) := by
      have hrp := Real.rpow_le_rpow (sq_nonneg _) havg_z (by positivity : 0 ≤ 1 / r)
      have hlhs_p : (lpExpectNorm 2 (noiseOp ρ f) ^ 2) ^ (1 / r) =
          lpExpectNorm 2 (noiseOp ρ f) ^ p := by
        rw [← Real.rpow_two, ← Real.rpow_mul (lpExpectNorm_nonneg 2 _)]
        congr 1; dsimp [r]; field_simp [hp0.ne']
      rwa [hlhs_p] at hrp
    have hmink : (((q : ℝ) ^ n)⁻¹ *
        ∑ z : Fin n → ZMod q, ((q : ℝ)⁻¹ * ∑ a : ZMod q, ‖g a z‖ ^ p) ^ r) ^ (1 / r) ≤
        (q : ℝ)⁻¹ * ∑ a : ZMod q, lpExpectNorm 2 (g a) ^ p := by
      have hfac_z : ∀ z : Fin n → ZMod q, ((q : ℝ)⁻¹ * ∑ a : ZMod q, ‖g a z‖ ^ p) ^ r =
          ((q : ℝ)⁻¹) ^ r * (∑ a : ZMod q, ‖g a z‖ ^ p) ^ r := fun z ↦ Real.mul_rpow
        (inv_nonneg.mpr hq_pos.le) (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
      simp_rw [hfac_z, ← Finset.mul_sum]
      rw [mul_left_comm ((q : ℝ) ^ n)⁻¹ ((q : ℝ)⁻¹ ^ r) _,
        Real.mul_rpow (Real.rpow_nonneg (inv_nonneg.mpr hq_pos.le) r) (mul_nonneg
          (inv_nonneg.mpr (q_pow_pos_real n).le) (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg
            (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p) r)),
        ← Real.rpow_mul (inv_nonneg.mpr hq_pos.le), mul_one_div_cancel hr0.ne', Real.rpow_one,
        Real.mul_rpow (inv_nonneg.mpr (q_pow_pos_real n).le) (Finset.sum_nonneg fun _ _ ↦
          Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p) r)]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hq_pos.le)
      have hm := finset_sum_rpow_le (Finset.univ : Finset (ZMod q))
        (Finset.univ : Finset (Fin n → ZMod q)) hr1 (fun a z ↦ ‖g a z‖ ^ p)
        (fun a z ↦ Real.rpow_nonneg (norm_nonneg (g a z)) p)
      calc (((q : ℝ) ^ n)⁻¹) ^ (1 / r) *
              (∑ z : Fin n → ZMod q, (∑ a : ZMod q, ‖g a z‖ ^ p) ^ r) ^ (1 / r)
          ≤ (((q : ℝ) ^ n)⁻¹) ^ (1 / r) *
              ∑ a : ZMod q, (∑ z : Fin n → ZMod q, (‖g a z‖ ^ p) ^ r) ^ (1 / r) :=
            mul_le_mul_of_nonneg_left hm (Real.rpow_nonneg (inv_nonneg.mpr (q_pow_pos_real n).le) _)
        _ = ∑ a : ZMod q, lpExpectNorm 2 (g a) ^ p := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [← Real.mul_rpow (inv_nonneg.mpr (q_pow_pos_real n).le) (Finset.sum_nonneg
              fun _ _ ↦ Real.rpow_nonneg (Real.rpow_nonneg (norm_nonneg _) p) r)]
            have hpow2 : ∀ z : Fin n → ZMod q, (‖g a z‖ ^ p) ^ r = ‖g a z‖ ^ 2 := fun z ↦ by
              rw [← Real.rpow_mul (norm_nonneg _),
                show p * r = 2 by dsimp [r]; field_simp [hp0.ne'], Real.rpow_two]
            simp_rw [hpow2]
            rw [← l2NormSq_eq_sum, ← lpExpectNorm_two_sq, ← Real.rpow_two,
              ← Real.rpow_mul (lpExpectNorm_nonneg 2 (g a))]
            congr 1; dsimp [r]; field_simp [hp0.ne']
    have hih_sum : (q : ℝ)⁻¹ * ∑ a : ZMod q, lpExpectNorm 2 (g a) ^ p ≤ lpExpectNorm p f ^ p := by
      rw [lpExpectNorm_cons hp0 f]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦
        Real.rpow_le_rpow (lpExpectNorm_nonneg 2 _) (ih (fun w ↦ f (Fin.cons a w))) hp0.le)
        (inv_nonneg.mpr hq_pos.le)
    have hfinal := Real.rpow_le_rpow (Real.rpow_nonneg (lpExpectNorm_nonneg 2 _) p)
      (hpow_p.trans (hmink.trans hih_sum)) (by positivity : 0 ≤ 1 / p)
    simpa only [← Real.rpow_mul (lpExpectNorm_nonneg 2 _),
      ← Real.rpow_mul (lpExpectNorm_nonneg p _), mul_one_div_cancel hp0.ne',
      Real.rpow_one] using hfinal

end Hypercontractivity

/-! ### Low-Level Fourier Weight Concentration and Sharpness -/

section LowLevelFourierWeight

/-- **Low-level Fourier weight concentration on $\mathbb{Z}_q^n$**: if $q \ge 2$,
$c \ge 1$, $1 \le \ell \le 4 c$, and $f \colon \mathbb{Z}_q^n \to \mathbb{C}$ satisfies
$\|f(x)\| \le 1$ everywhere and $q^n \le q^c \, |\mathrm{supp}(f)|$, then
$\frac{q^{2n}}{|\mathrm{supp}(f)|^2} W_\ell(f) \le \bigl(\frac{4 q^2 c}{\ell}\bigr)^\ell$. -/
theorem low_level_fourierWeight_le {q n c ℓ : ℕ} [NeZero q] (hq : 2 ≤ q) (hc : 1 ≤ c)
    (hℓ : 1 ≤ ℓ) (hℓc : ℓ ≤ 4 * c) {f : (Fin n → ZMod q) → ℂ} (hf_norm : ∀ x, ‖f x‖ ≤ 1)
    (hf_supp : (q : ℝ) ^ n ≤ (q : ℝ) ^ c * (supportCard f : ℝ)) :
    ((q : ℝ) ^ (2 * n) / (supportCard f : ℝ) ^ 2) * fourierWeight f ℓ ≤
      ((4 * (q : ℝ) ^ 2 * (c : ℝ)) / (ℓ : ℝ)) ^ ℓ := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  have hS_pos : (0 : ℝ) < (supportCard f : ℝ) := by
    have hqn_pos : (0 : ℝ) < (q : ℝ) ^ n := q_pow_pos_real n
    have hqc_pos : (0 : ℝ) < (q : ℝ) ^ c := pow_pos hq_pos c
    nlinarith
  have hrhs_nn : 0 ≤ ((4 * (q : ℝ) ^ 2 * (c : ℝ)) / (ℓ : ℝ)) ^ ℓ := by positivity
  rcases lt_or_ge n ℓ with hnℓ | hℓn
  · rw [fourierWeight_eq_zero_of_lt f hnℓ, mul_zero]; exact hrhs_nn
  · let p : ℝ := 1 + (ℓ : ℝ) / (4 * (c : ℝ))
    let ρ : ℝ := Real.sqrt ((p - 1) / (q : ℝ))
    have hp1 : 1 < p := by
      dsimp [p]; linarith [div_pos hℓ_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hc_pos)]
    have hp2 : p ≤ 2 := by
      dsimp [p]
      have hdiv : (ℓ : ℝ) / (4 * (c : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]; exact_mod_cast hℓc
      linarith
    have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
    have hpm1 : p - 1 = (ℓ : ℝ) / (4 * (c : ℝ)) := by dsimp [p]; ring
    have hρ_sq : ρ ^ 2 = (p - 1) / (q : ℝ) := Real.sq_sqrt (div_nonneg (by linarith) hq_pos.le)
    have hhc := lpExpectNorm_two_noiseOp_le hq hp1 hp2 hρ0 hρ_sq.le f
    have hhc_sq := pow_le_pow_left₀ (lpExpectNorm_nonneg 2 _) hhc 2
    have hsingle : ρ ^ (2 * ℓ) * fourierWeight f ℓ ≤ lpExpectNorm 2 (noiseOp ρ f) ^ 2 := by
      rw [lpExpectNorm_two_noiseOp_sq]
      exact Finset.single_le_sum
        (fun k _ ↦ mul_nonneg (pow_nonneg hρ0 (2 * k)) (fourierWeight_nonneg f k))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hℓn))
    let S : ℝ := (supportCard f : ℝ)
    let N : ℝ := (q : ℝ) ^ n
    have hN_pos : 0 < N := q_pow_pos_real n
    let α : ℝ := S / N
    have hα_pos : 0 < α := div_pos hS_pos hN_pos
    have hp0 : 0 < p := zero_lt_one.trans hp1
    have hsum_fp : ∑ x : Fin n → ZMod q, ‖f x‖ ^ p ≤ S := by
      classical
      have hterm : ∀ x : Fin n → ZMod q, ‖f x‖ ^ p ≤ if f x ≠ 0 then 1 else 0 := fun x ↦ by
        split_ifs with hfx
        · exact Real.rpow_le_one (norm_nonneg _) (hf_norm x) hp0.le
        · have hx0 : f x = 0 := not_not.mp hfx; simp [hx0, Real.zero_rpow hp0.ne']
      calc ∑ x : Fin n → ZMod q, ‖f x‖ ^ p
          ≤ ∑ x : Fin n → ZMod q, (if f x ≠ 0 then (1 : ℝ) else 0) :=
            Finset.sum_le_sum fun x _ ↦ hterm x
        _ = S := by rw [Finset.sum_boole, ← supportCard_eq_card_filter]
    have hfp_sq : lpExpectNorm p f ^ 2 ≤ α ^ (2 / p) := by
      rw [lpExpectNorm_def, ← Real.rpow_two, ← Real.rpow_mul (mul_nonneg
        (inv_nonneg.mpr hN_pos.le)
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p)),
        one_div_mul_eq_div]
      refine Real.rpow_le_rpow (mul_nonneg (inv_nonneg.mpr hN_pos.le)
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p)) ?_ (by positivity)
      rw [← div_eq_inv_mul]; exact div_le_div_of_nonneg_right hsum_fp hN_pos.le
    have hρ_pow_eq : ρ ^ (2 * ℓ) = ((ℓ : ℝ) / (4 * (q : ℝ) * (c : ℝ))) ^ ℓ := by
      rw [pow_mul, hρ_sq, hpm1]; congr 1; ring
    have hρ_pow_pos : 0 < ρ ^ (2 * ℓ) := by
      rw [pow_mul]; exact pow_pos (by rw [hρ_sq]; exact div_pos (by linarith) hq_pos) ℓ
    have hdiv_α : (N ^ 2 / S ^ 2) * (ρ ^ (2 * ℓ) * fourierWeight f ℓ) ≤ α ^ (2 / p - 2) := by
      have hN2S2 : N ^ 2 / S ^ 2 = α ^ (-2 : ℝ) := by
        dsimp [α]; rw [Real.rpow_neg hα_pos.le, Real.rpow_two, div_pow, inv_div]
      calc (N ^ 2 / S ^ 2) * (ρ ^ (2 * ℓ) * fourierWeight f ℓ)
          ≤ (N ^ 2 / S ^ 2) * α ^ (2 / p) := mul_le_mul_of_nonneg_left
            (hsingle.trans (hhc_sq.trans hfp_sq)) (div_nonneg (sq_nonneg N) (sq_nonneg S))
        _ = α ^ (-2 : ℝ) * α ^ (2 / p) := by rw [hN2S2]
        _ = α ^ (2 / p - 2) := by
            rw [← Real.rpow_add hα_pos, show (-2 : ℝ) + 2 / p = 2 / p - 2 by ring]
    have hα_exp : α ^ (2 / p - 2) ≤ (q : ℝ) ^ ℓ := by
      have hα_inv : α⁻¹ ≤ (q : ℝ) ^ c := by
        dsimp [α, S, N]; rw [inv_div, div_le_iff₀ hS_pos]; exact hf_supp
      have hqc_ge1 : (1 : ℝ) ≤ (q : ℝ) ^ c :=
        one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ q))
      have hexp_le : 2 - 2 / p ≤ (ℓ : ℝ) / (c : ℝ) := by
        have h1 : 2 - 2 / p = 2 * (p - 1) / p := by field_simp [hp0.ne']
        have h2 : 2 * (p - 1) / p ≤ 2 * (p - 1) :=
          div_le_self (mul_nonneg (by norm_num) (by linarith)) hp1.le
        have h4 : (ℓ : ℝ) / (2 * (c : ℝ)) ≤ (ℓ : ℝ) / (c : ℝ) :=
          div_le_div_of_nonneg_left hℓ_pos.le hc_pos (by linarith)
        exact h1.symm ▸ (h2.trans ((by rw [hpm1]; ring : 2 * (p - 1) = (ℓ : ℝ) / (2 * c)) ▸ h4))
      have hexp_nn : 0 ≤ 2 - 2 / p := by
        have h2p : 2 / p ≤ 2 := div_le_self (by norm_num) hp1.le
        linarith
      calc α ^ (2 / p - 2) = (α⁻¹) ^ (2 - 2 / p) := by
            rw [Real.inv_rpow hα_pos.le, ← Real.rpow_neg hα_pos.le, neg_sub]
        _ ≤ ((q : ℝ) ^ c) ^ (2 - 2 / p) :=
            Real.rpow_le_rpow (inv_nonneg.mpr hα_pos.le) hα_inv hexp_nn
        _ ≤ ((q : ℝ) ^ c) ^ ((ℓ : ℝ) / (c : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hqc_ge1 hexp_le
        _ = (q : ℝ) ^ ℓ := by
            rw [← Real.rpow_natCast (q : ℝ) c, ← Real.rpow_mul hq_pos.le,
              mul_div_cancel₀ _ hc_pos.ne', Real.rpow_natCast]
    have hmul_bound :
        (N ^ 2 / S ^ 2) * fourierWeight f ℓ ≤ (ρ ^ (2 * ℓ))⁻¹ * (q : ℝ) ^ ℓ := by
      rw [show (N ^ 2 / S ^ 2) * fourierWeight f ℓ =
        (ρ ^ (2 * ℓ))⁻¹ * ((N ^ 2 / S ^ 2) * (ρ ^ (2 * ℓ) * fourierWeight f ℓ)) by
        field_simp [hρ_pow_pos.ne']]
      exact mul_le_mul_of_nonneg_left (hdiv_α.trans hα_exp) (inv_nonneg.mpr hρ_pow_pos.le)
    have hrhs_eq : (ρ ^ (2 * ℓ))⁻¹ * (q : ℝ) ^ ℓ =
        ((4 * (q : ℝ) ^ 2 * (c : ℝ)) / (ℓ : ℝ)) ^ ℓ := by
      rw [hρ_pow_eq, ← inv_pow, inv_div, ← mul_pow]
      congr 1; field_simp [hℓ_pos.ne']
    have hN2_eq : N ^ 2 = (q : ℝ) ^ (2 * n) := by dsimp [N]; rw [← pow_mul, mul_comm n 2]
    simpa only [N, S, hN2_eq, hrhs_eq] using hmul_bound

/-- Subtractive-exponent version of `PaperLib.QaryFourier.low_level_fourierWeight_le` for $c \le n$
and $|\mathrm{supp}(f)| \ge q^{n - c}$. -/
theorem low_level_fourierWeight_le_of_le {q n c ℓ : ℕ} [NeZero q] (hq : 2 ≤ q) (hc : 1 ≤ c)
    (hcn : c ≤ n) (hℓ : 1 ≤ ℓ) (hℓc : ℓ ≤ 4 * c) {f : (Fin n → ZMod q) → ℂ}
    (hf_norm : ∀ x, ‖f x‖ ≤ 1) (hf_supp : (q : ℝ) ^ (n - c) ≤ (supportCard f : ℝ)) :
    ((q : ℝ) ^ (2 * n) / (supportCard f : ℝ) ^ 2) * fourierWeight f ℓ ≤
      ((4 * (q : ℝ) ^ 2 * (c : ℝ)) / (ℓ : ℝ)) ^ ℓ := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hsupp : (q : ℝ) ^ n ≤ (q : ℝ) ^ c * (supportCard f : ℝ) := by
    calc (q : ℝ) ^ n = (q : ℝ) ^ (c + (n - c)) := by rw [Nat.add_sub_of_le hcn]
      _ = (q : ℝ) ^ c * (q : ℝ) ^ (n - c) := pow_add _ _ _
      _ ≤ (q : ℝ) ^ c * (supportCard f : ℝ) := mul_le_mul_of_nonneg_left hf_supp (by positivity)
  exact low_level_fourierWeight_le hq hc hℓ hℓc hf_norm hsupp

/-- Existence of a $q$-dependent constant $\zeta_q > 0$ for the level-$\ell$ Fourier weight
bound on $\mathbb{Z}_q^n$. -/
theorem exists_low_level_fourierWeight_const :
    ∀ (q : ℕ) [NeZero q], 2 ≤ q → ∃ ζ : ℝ, 0 < ζ ∧
      ∀ (n c ℓ : ℕ) (f : (Fin n → ZMod q) → ℂ),
        1 ≤ c → c ≤ n → 1 ≤ ℓ → ℓ ≤ 4 * c → (∀ x, ‖f x‖ ≤ 1) →
          (q : ℝ) ^ (n - c) ≤ (supportCard f : ℝ) →
          ((q : ℝ) ^ (2 * n) / (supportCard f : ℝ) ^ 2) * fourierWeight f ℓ ≤
            ((ζ * (c : ℝ)) / (ℓ : ℝ)) ^ ℓ := by
  intro q _ hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  refine ⟨4 * (q : ℝ) ^ 2, by positivity, fun n c ℓ f hc hcn hℓ hℓc hf_norm hf_supp ↦
    low_level_fourierWeight_le_of_le hq hc hcn hℓ hℓc hf_norm hf_supp⟩

/-- **Sharpness counterexample**: no $q$-independent constant $\zeta \in \mathbb{R}$ can hold
uniformly across all $q \ge 2$ in the low-level Fourier weight bound. -/
theorem not_exists_uniform_low_level_fourierWeight_const :
    ∀ ζ : ℝ, ∃ (q : ℕ) (hq_nz : NeZero q), 2 ≤ q ∧
      ∃ (n c ℓ : ℕ) (f : (Fin n → ZMod q) → ℂ),
        1 ≤ c ∧ c ≤ n ∧ 1 ≤ ℓ ∧ ℓ ≤ 4 * c ∧ (∀ x, ‖f x‖ ≤ 1) ∧
          (q : ℝ) ^ (n - c) ≤ (@supportCard q n hq_nz f : ℝ) ∧
          ((ζ * (c : ℝ)) / (ℓ : ℝ)) ^ ℓ <
            ((q : ℝ) ^ (2 * n) / (@supportCard q n hq_nz f : ℝ) ^ 2) *
              @fourierWeight q n hq_nz f ℓ := by
  intro ζ
  obtain ⟨m, hm⟩ := exists_nat_gt (max ζ 1 + 1)
  have hm2 : 2 ≤ m := by
    have hlt : (2 : ℝ) < m := by have h1 : (1 : ℝ) ≤ max ζ 1 := le_max_right ζ 1; linarith
    exact_mod_cast hlt.le
  have hq_nz : NeZero m := ⟨by omega⟩
  let f : (Fin 1 → ZMod m) → ℂ := fun x ↦ if x 0 = 0 then 1 else 0
  have hf_norm : ∀ x, ‖f x‖ ≤ 1 := fun x ↦ by dsimp [f]; split_ifs <;> norm_num
  have hf_supp : (@supportCard m 1 hq_nz f : ℝ) = 1 := by
    classical
    have hfilt : (Finset.univ.filter fun x : Fin 1 → ZMod m ↦ f x ≠ 0) = {0} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, f]
      exact ⟨fun hx ↦ funext fun i ↦ by
        rw [Fin.eq_zero i]
        exact by_contra fun hne ↦ hx (ite_eq_right_iff.mpr (fun h ↦ absurd h hne)),
        fun hx ↦ by subst hx; simp⟩
    rw [@supportCard_eq_card_filter m 1 hq_nz f _, hfilt, Finset.card_singleton, Nat.cast_one]
  have hfc : ∀ s : Fin 1 → ZMod m, @fourierCoeff m 1 hq_nz f s = (m : ℂ)⁻¹ := fun s ↦ by
    rw [fourierCoeff_eq_sum, pow_one, Finset.sum_eq_single (0 : Fin 1 → ZMod m)]
    · simp [f]
    · intro x _ hx
      have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by rw [Fin.eq_zero i]; exact h0)
      simp [f, hx0]
    · intro hmem; exact absurd (Finset.mem_univ 0) hmem
  have hfw : @fourierWeight m 1 hq_nz f 1 = ((m : ℝ) - 1) / (m : ℝ) ^ 2 := by
    rw [fourierWeight_eq_sum]
    have hcard_wt : (Finset.univ.filter fun s : Fin 1 → ZMod m ↦ hammingWeight s = 1).card =
        m - 1 := by
      have hfilt : (Finset.univ.filter fun s : Fin 1 → ZMod m ↦ hammingWeight s = 1) =
          Finset.univ.erase (0 : Fin 1 → ZMod m) := by
        ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq]
        refine ⟨fun hwt ↦ ⟨fun h0 ↦ by subst h0; simp at hwt, trivial⟩, fun ⟨hs0, _⟩ ↦ ?_⟩
        have hle : hammingWeight s ≤ 1 := hammingWeight_le s
        have hpos : 0 < hammingWeight s := hammingWeight_pos_iff.mpr hs0
        omega
      rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_pi_const, ZMod.card, pow_one]
    have hconst : ∀ s ∈ Finset.univ.filter (fun s : Fin 1 → ZMod m ↦ hammingWeight s = 1),
        ‖@fourierCoeff m 1 hq_nz f s‖ ^ 2 = ((m : ℝ) ^ 2)⁻¹ := fun s _ ↦ by
      rw [hfc s, norm_inv, Complex.norm_natCast, inv_pow]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, hcard_wt, nsmul_eq_mul,
      Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one, div_eq_mul_inv]
  refine ⟨m, hq_nz, hm2, 1, 1, 1, f, le_rfl, le_rfl, le_rfl, by norm_num, hf_norm, ?_, ?_⟩
  · rw [hf_supp, Nat.sub_self, pow_zero]
  · have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    rw [hf_supp, hfw]; simp only [Nat.cast_one, mul_one, div_one, pow_one]
    rw [show ((m : ℝ) ^ 2 / 1 ^ 2) * (((m : ℝ) - 1) / (m : ℝ) ^ 2) = (m : ℝ) - 1 by
      field_simp [hm_pos.ne']]
    have hζ : ζ ≤ max ζ 1 := le_max_left ζ 1
    linarith

private theorem witness_q3_n2 :
    let f : (Fin 2 → ZMod 3) → ℂ := fun x ↦ if x 0 = 0 then 1 else 0
    let μ : (Fin 2 → ZMod 3) → ℝ := fun x ↦ if x 0 = 0 then 1 / 3 else 0
    let p : ℝ := 5 / 4
    let ρ : ℝ := Real.sqrt (1 / 12)
    (1 < p ∧ p ≤ 2 ∧ 0 ≤ ρ ∧ ρ ^ 2 ≤ (p - 1) / (3 : ℝ)) ∧
      (∀ x, ‖f x‖ ≤ 1) ∧
      (supportCard f = 3 ∧ (3 : ℝ) ^ (2 - 1) ≤ (supportCard f : ℝ)) ∧
      ((∀ x, 0 ≤ μ x) ∧ ∑ x : Fin 2 → ZMod 3, μ x = 1) ∧
      lpExpectNorm 2 (noiseOp ρ f) ≤ lpExpectNorm p f ∧
      ((3 : ℝ) ^ (2 * 2) / (supportCard f : ℝ) ^ 2) * fourierWeight f 1 ≤
        ((4 * (3 : ℝ) ^ 2 * (1 : ℝ)) / (1 : ℝ)) ^ 1 ∧
      ((1 / 2 : ℝ) * ∑ x : Fin 2 → ZMod 3, |μ x - ((3 : ℝ) ^ 2)⁻¹|) ^ 2 ≤
        (3 : ℝ) ^ (2 * 2) * ∑ ℓ ∈ Finset.Icc 1 2, fourierWeight (fun x ↦ (μ x : ℂ)) ℓ := by
  intro f μ p ρ
  have hp1 : 1 < p := by dsimp [p]; norm_num
  have hp2 : p ≤ 2 := by dsimp [p]; norm_num
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρ : ρ ^ 2 ≤ (p - 1) / (3 : ℝ) := by
    dsimp [p, ρ]; rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hf_norm : ∀ x : Fin 2 → ZMod 3, ‖f x‖ ≤ 1 := fun x ↦ by
    dsimp [f]; split_ifs <;> norm_num
  have hsupp : supportCard f = 3 := by
    classical
    rw [supportCard_eq_card_filter]
    have hcard : (Finset.univ.filter fun x : Fin 2 → ZMod 3 ↦ f x ≠ 0) =
        Finset.univ.image (fun y : ZMod 3 ↦ Fin.cons 0 (fun _ : Fin 1 ↦ y)) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f]
      refine ⟨fun hx ↦ ⟨x 1, funext fun i ↦ ?_⟩, fun ⟨y, hy⟩ ↦ by subst hy; simp⟩
      fin_cases i
      · exact (by_contra fun hne ↦ hx (ite_eq_right_iff.mpr (fun h ↦ absurd h hne)) : x 0 = 0).symm
      · rfl
    rw [hcard, Finset.card_image_of_injective _ (fun y₁ y₂ h ↦ by simpa using congrFun h 1),
      Finset.card_univ, ZMod.card]
  have hsupp_le : (3 : ℝ) ^ (2 - 1) ≤ (supportCard f : ℝ) := by rw [hsupp]; norm_num
  have hμ_nn : ∀ x : Fin 2 → ZMod 3, 0 ≤ μ x := fun x ↦ by dsimp [μ]; split_ifs <;> norm_num
  have hμ_sum : ∑ x : Fin 2 → ZMod 3, μ x = 1 := by
    let e : ZMod 3 × ZMod 3 ≃ (Fin 2 → ZMod 3) :=
      { toFun := fun p i ↦ if i = 0 then p.1 else p.2
        invFun := fun x ↦ (x 0, x 1)
        left_inv := fun _ ↦ Prod.ext rfl rfl
        right_inv := fun x ↦ funext fun i ↦ by fin_cases i <;> rfl }
    rw [← e.sum_comp, Fintype.sum_prod_type]
    have hrow : ∀ a : ZMod 3, ∑ b : ZMod 3, μ (e (a, b)) = if a = 0 then 1 else 0 := fun a ↦ by
      dsimp [μ, e]; split_ifs with ha
      · simp [ZMod.card]
      · simp
    simp_rw [hrow]; simp
  refine ⟨⟨hp1, hp2, hρ0, hρ⟩, hf_norm, ⟨hsupp, hsupp_le⟩, ⟨hμ_nn, hμ_sum⟩,
    lpExpectNorm_two_noiseOp_le (by norm_num) hp1 hp2 hρ0 hρ f,
    ?_, tv_sq_le_sum_fourierWeight μ hμ_sum⟩
  simpa using low_level_fourierWeight_le_of_le (by norm_num) le_rfl (by norm_num) le_rfl
    (by norm_num) hf_norm hsupp_le

end LowLevelFourierWeight

end PaperLib.QaryFourier
