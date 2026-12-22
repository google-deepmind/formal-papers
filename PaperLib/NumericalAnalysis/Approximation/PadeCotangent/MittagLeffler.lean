module

public import PaperLib.Analysis.SpecialFunctions.HyperbolicCotangent
public import PaperLib.Geometry.Sphere.TriangleScaling

import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.ConditionalInt
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cotangent.Addition
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cotangent.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cotangent.Sign

/-!
# Mittag-Leffler Partial-Fraction Expansions of Cotangent and Tangent Symbols

This module establishes the unit and scaled Mittag-Leffler partial-fraction series and
partial-sum convergence theorems for the regularized cotangent symbol $\psi_{\cot}(z) = z \cot z$
(`Complex.mulCot` and `Real.mulCot`, extended by $1$ at $0$), the hyperbolic cotangent symbol
$\psi_{\coth}(z) = z \coth z$ (`Complex.mulCoth` and `Real.mulCoth`), and the tangent and
hyperbolic tangent symbols $z \tan(a z)$ and $z \tanh(a z)$.

## Main declarations

* `Complex.mulCot`, `Complex.mulCot_def`, `Complex.mulCot_zero`, `Complex.mulCot_of_ne_zero`,
  `Complex.mulCot_neg`, `Complex.even_mulCot`, `Real.even_mulCot`, `Complex.mulCot_ofReal`,
  `Complex.mulCot_mul_I`, `Complex.mulCoth_mul_I`: regularized cotangent symbol and rotation to
  `Complex.mulCoth`.
* `Complex.hasSum_mulCot_sub_one`, `Complex.mulCot_eq_one_add_two_tsum`,
  `Complex.tendsto_sum_mulCot`, `Complex.inv_mul_mulCot_mul_eq_inv_mul_one_add_two_tsum`,
  `Complex.mul_cot_mul_eq_inv_mul_one_add_two_tsum`, `Real.mulCot_mul_eq_inv_mul_one_add_two_tsum`,
  `Real.mul_cot_mul_eq_inv_mul_one_add_two_tsum`, `Real.tendsto_sum_mulCot_mul`: unit and scaled
  Mittag-Leffler expansions for cotangent symbols.
* `Complex.inv_mul_mulCoth_mul_eq_inv_mul_one_add_two_tsum`,
  `Real.mulCoth_mul_eq_inv_mul_one_add_two_tsum`, `Real.mul_coth_mul_eq_inv_mul_one_add_two_tsum`,
  `Real.tendsto_sum_mulCoth_mul`: scaled hyperbolic cotangent Mittag-Leffler series and partial-sum
  convergence on all of $\mathbb{R}$.
* `Complex.cot_sub_pi_div_two`, `Complex.hasSum_mul_tan_mul`,
  `Complex.mul_tan_mul_eq_neg_two_div_mul_tsum`, `Real.mul_tan_mul_eq_neg_two_div_mul_tsum`,
  `Real.tendsto_sum_mul_tan_mul`, `Complex.mul_tanh_mul_eq_two_div_mul_tsum`,
  `Real.mul_tanh_mul_eq_two_div_mul_tsum`, `Real.tendsto_sum_mul_tanh_mul`: quarter-period
  cotangent-tangent shift and Mittag-Leffler expansions for tangent and hyperbolic tangent symbols.
* `Complex.mulCot_pi_div_two`, `Complex.tsum_one_div_four_sq_sub_one`,
  `Real.mul_tan_pi_div_four`, `Complex.tsum_tan_pi_div_four`, `Complex.mulCot_pole_denom_pi`,
  `Complex.tendsto_norm_mulCot_pi`: exact special-value evaluations and pole sharpness at $\pi$.

## References

* Nicolas Marsic, Christophe Geuzaine, Herbert De Gersem, *Transmission operators for the
  non-overlapping Schwarz method for solving Helmholtz problems in rectangular cavities*,
  arXiv:2205.06518 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter
open scoped Real Topology

/-! ### Regularized cotangent symbols and imaginary-axis rotation -/

namespace Real

/-- Even parity of `Real.mulCot`. -/
theorem even_mulCot : Function.Even mulCot :=
  mulCot_neg

end Real

namespace Complex

/-- The complex regularized cotangent product $\psi_{\cot}(z) = z \cot z$ for $z \neq 0$,
extended across the removable singularity at the origin by $\psi_{\cot}(0) = 1$. -/
noncomputable def mulCot (z : ℂ) : ℂ :=
  if z = 0 then 1 else z * cot z

/-- Definitional unfolding of `Complex.mulCot`. -/
theorem mulCot_def (z : ℂ) : mulCot z = if z = 0 then 1 else z * cot z :=
  rfl

/-- Removable-singularity value `Complex.mulCot 0 = 1`. -/
@[simp, grind =]
theorem mulCot_zero : mulCot 0 = 1 := by
  simp [mulCot_def]

/-- Quotient identity `Complex.mulCot z = z * Complex.cot z` away from the origin. -/
theorem mulCot_of_ne_zero {z : ℂ} (hz : z ≠ 0) : mulCot z = z * cot z := by
  simp [mulCot_def, hz]

/-- Even parity of `Complex.mulCot`. -/
@[simp, grind =]
theorem mulCot_neg (z : ℂ) : mulCot (-z) = mulCot z := by
  by_cases hz : z = 0
  · subst hz; simp
  · simp [mulCot_def, hz]

/-- `Complex.mulCot` is an even function on `ℂ`. -/
theorem even_mulCot : Function.Even mulCot :=
  mulCot_neg

/-- Exact agreement of `Complex.mulCot` along the real axis with `Real.mulCot`. -/
@[simp, grind =]
theorem mulCot_ofReal (x : ℝ) : mulCot (x : ℂ) = (Real.mulCot x : ℂ) := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hxC : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx
    rw [mulCot_of_ne_zero hxC, Real.mulCot_eq_mul_cot hx, ofReal_mul, ofReal_cot]

/-- Imaginary-axis rotation `Complex.mulCot (I * z) = Complex.mulCoth z` for all `z : ℂ`. -/
@[simp, grind =]
theorem mulCot_mul_I (z : ℂ) : mulCot (I * z) = mulCoth z := by
  by_cases hz : z = 0
  · subst hz; simp
  · have hIz : I * z ≠ 0 := mul_ne_zero I_ne_zero hz
    rw [mulCot_of_ne_zero hIz, mulCoth_of_ne_zero hz, cot_eq_cos_div_sin, coth_eq_cosh_div_sinh]
    have hcos : cos (I * z) = cosh z := by rw [mul_comm, cos_mul_I]
    have hsin : sin (I * z) = sinh z * I := by rw [mul_comm, sin_mul_I]
    rw [hcos, hsin]
    by_cases hsh : sinh z = 0
    · simp [hsh]
    · field_simp [hsh]

/-- Companion imaginary-axis rotation `Complex.mulCoth (I * z) = Complex.mulCot z`. -/
@[simp, grind =]
theorem mulCoth_mul_I (z : ℂ) : mulCoth (I * z) = mulCot z := by
  have h : I * (I * z) = -z := by
    rw [← mul_assoc, I_mul_I, neg_one_mul]
  rw [← mulCot_mul_I, h, mulCot_neg]

end Complex

/-! ### Unit and scaled Mittag-Leffler series for cotangent and hyperbolic cotangent -/

namespace Complex

private lemma mem_integerComplement_div_pi {z : ℂ} (hz0 : z ≠ 0)
    (hz : ∀ k : ℤ, k ≠ 0 → z ≠ k * π) : z / π ∈ integerComplement := by
  rintro ⟨k, hk⟩
  by_cases hk0 : k = 0
  · apply hz0
    have hdiv : z / π = 0 := by simpa [hk0] using hk.symm
    exact (div_eq_zero_iff.mp hdiv).resolve_right (ofReal_ne_zero.mpr Real.pi_ne_zero)
  · apply hz k hk0
    have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    calc
      z = (z / π) * π := (div_mul_cancel₀ z hpi).symm
      _ = k * π := by rw [hk]

private lemma mul_sq_sub_nat_pi_sq_ne_zero {z : ℂ} (hz : ∀ k : ℤ, k ≠ 0 → z ≠ k * π)
    (n : ℕ) : z ^ 2 - ((n + 1 : ℂ) * π) ^ 2 ≠ 0 := by
  intro hsq
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp hsq) with hpos | hneg
  · exact hz (n + 1 : ℤ) (by positivity) (by push_cast; exact hpos)
  · exact hz (-(n + 1 : ℤ)) (by omega) (by push_cast; linear_combination hneg)

private lemma mul_sq_sub_scaled_pi_sq_ne_zero {a z : ℂ} (ha : a ≠ 0)
    (haz : ∀ k : ℤ, k ≠ 0 → a * z ≠ k * π) (n : ℕ) :
    z ^ 2 - ((n + 1 : ℂ) * π / a) ^ 2 ≠ 0 := by
  intro hsq
  apply mul_sq_sub_nat_pi_sq_ne_zero haz n
  calc
    (a * z) ^ 2 - ((n + 1 : ℂ) * π) ^ 2
        = a ^ 2 * (z ^ 2 - ((n + 1 : ℂ) * π / a) ^ 2) := by field_simp [ha]
    _ = 0 := by rw [hsq, mul_zero]

private lemma div_pi_ne_add_one (z : ℂ) (n : ℕ) (hz : ∀ k : ℤ, k ≠ 0 → z ≠ k * π) :
    z / π + (n + 1 : ℂ) ≠ 0 ∧ z / π - (n + 1 : ℂ) ≠ 0 := by
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  constructor
  · intro h
    apply hz (-(n + 1 : ℤ)) (by omega)
    have h1 : z / π = -((n + 1 : ℂ)) := eq_neg_of_add_eq_zero_left h
    calc
      z = (z / π) * π := (div_mul_cancel₀ z hpi).symm
      _ = ((-(n + 1 : ℤ) : ℤ) : ℂ) * π := by rw [h1]; push_cast; ring
  · intro h
    apply hz (n + 1 : ℤ) (by positivity)
    have h1 : z / π = (n + 1 : ℂ) := sub_eq_zero.mp h
    calc
      z = (z / π) * π := (div_mul_cancel₀ z hpi).symm
      _ = ((n + 1 : ℤ) : ℂ) * π := by rw [h1]; push_cast; ring

/-- **Unit Mittag-Leffler partial-fraction series for `Complex.mulCot`**: for every
$z \in \mathbb{C} \setminus \pi(\mathbb{Z} \setminus \{0\})$,
$\sum_{n=0}^\infty \frac{2 z^2}{z^2 - ((n + 1)\pi)^2} = \psi_{\cot}(z) - 1$. -/
theorem hasSum_mulCot_sub_one {z : ℂ} (hz : ∀ k : ℤ, k ≠ 0 → z ≠ k * π) :
    HasSum (fun n : ℕ ↦ 2 * z ^ 2 / (z ^ 2 - ((n + 1 : ℂ) * π) ^ 2)) (mulCot z - 1) := by
  by_cases hz0 : z = 0
  · subst hz0
    simp [hasSum_zero]
  · have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    have hw : z / π ∈ integerComplement := mem_integerComplement_div_pi hz0 hz
    have hcot0 : HasSum (cotTerm (z / π)) (π * cot (π * (z / π)) - 1 / (z / π)) := by
      rw [cot_series_rep' hw]
      exact (summable_cotTerm hw).hasSum
    have hcot := hcot0.mul_left (z / π)
    have hlim : z / π * (π * cot (π * (z / π)) - 1 / (z / π)) = mulCot z - 1 := by
      rw [mulCot_of_ne_zero hz0]
      field_simp [hz0, hpi]
    rw [hlim] at hcot
    refine hcot.congr_fun fun n ↦ ?_
    obtain ⟨hadd, hsub⟩ := div_pi_ne_add_one z n hz
    have hden : z ^ 2 - ((n + 1 : ℂ) * π) ^ 2 ≠ 0 := mul_sq_sub_nat_pi_sq_ne_zero hz n
    rw [cotTerm_identity hw n]
    field_simp [hpi, hadd, hsub, hden]
    ring

/-- **Unit Mittag-Leffler identity**: for $z \notin \pi(\mathbb{Z} \setminus \{0\})$,
`Complex.mulCot z = 1 + 2 * ∑' n : ℕ, z ^ 2 / (z ^ 2 - ((n + 1) * π) ^ 2)`. -/
theorem mulCot_eq_one_add_two_tsum {z : ℂ} (hz : ∀ k : ℤ, k ≠ 0 → z ≠ k * π) :
    mulCot z = 1 + 2 * ∑' n : ℕ, z ^ 2 / (z ^ 2 - ((n + 1 : ℂ) * π) ^ 2) := by
  have hs := hasSum_mulCot_sub_one hz
  have hts : 2 * ∑' n : ℕ, z ^ 2 / (z ^ 2 - ((n + 1 : ℂ) * π) ^ 2) = mulCot z - 1 := by
    rw [← tsum_mul_left]
    rw [← hs.tsum_eq]
    refine tsum_congr fun n ↦ ?_
    ring
  linear_combination -hts

/-- **Convergence of $N$-term Mittag-Leffler truncations for `Complex.mulCot`**. -/
theorem tendsto_sum_mulCot {z : ℂ} (hz : ∀ k : ℤ, k ≠ 0 → z ≠ k * π) :
    Tendsto
      (fun N : ℕ ↦ 1 + 2 * ∑ n ∈ Finset.range N, z ^ 2 / (z ^ 2 - ((n + 1 : ℂ) * π) ^ 2))
      atTop (𝓝 (mulCot z)) := by
  have hs := (hasSum_mulCot_sub_one hz).tendsto_sum_nat
  have ht : Tendsto
      (fun N : ℕ ↦ 1 + ∑ n ∈ Finset.range N, 2 * z ^ 2 / (z ^ 2 - ((n + 1 : ℂ) * π) ^ 2))
      atTop (𝓝 (1 + (mulCot z - 1))) :=
    tendsto_const_nhds.add hs
  rw [add_sub_cancel] at ht
  refine ht.congr fun N ↦ ?_
  rw [Finset.mul_sum]
  refine congrArg (1 + ·) (Finset.sum_congr rfl fun n _ ↦ ?_)
  ring

/-- **Scaled Mittag-Leffler series for `Complex.mulCot`**: for $a \neq 0$ and
$a z \notin \pi(\mathbb{Z} \setminus \{0\})$,
`(1 / a) * Complex.mulCot (a * z) =`
`(1 / a) * (1 + 2 * ∑' n : ℕ, z ^ 2 / (z ^ 2 - ((n + 1) * π / a) ^ 2))`. -/
theorem inv_mul_mulCot_mul_eq_inv_mul_one_add_two_tsum {a z : ℂ} (ha : a ≠ 0)
    (haz : ∀ k : ℤ, k ≠ 0 → a * z ≠ k * π) :
    (1 / a) * mulCot (a * z) =
      (1 / a) * (1 + 2 * ∑' n : ℕ, z ^ 2 / (z ^ 2 - ((n + 1 : ℂ) * π / a) ^ 2)) := by
  rw [mulCot_eq_one_add_two_tsum haz]
  congr 2
  congr 1
  refine tsum_congr fun n ↦ ?_
  have hden1 : (a * z) ^ 2 - ((n + 1 : ℂ) * π) ^ 2 ≠ 0 := mul_sq_sub_nat_pi_sq_ne_zero haz n
  have hden2 : z ^ 2 - ((n + 1 : ℂ) * π / a) ^ 2 ≠ 0 :=
    mul_sq_sub_scaled_pi_sq_ne_zero ha haz n
  field_simp [ha, hden1, hden2]

/-- **Scaled Mittag-Leffler expansion for `z * Complex.cot (a * z)`**: for $a \neq 0$, $z \neq 0$,
and $a z \notin \pi(\mathbb{Z} \setminus \{0\})$,
`z * Complex.cot (a * z) =`
`(1 / a) * (1 + 2 * ∑' n : ℕ, z ^ 2 / (z ^ 2 - ((n + 1) * π / a) ^ 2))`. -/
theorem mul_cot_mul_eq_inv_mul_one_add_two_tsum {a z : ℂ} (ha : a ≠ 0) (hz : z ≠ 0)
    (haz : ∀ k : ℤ, k ≠ 0 → a * z ≠ k * π) :
    z * cot (a * z) =
      (1 / a) * (1 + 2 * ∑' n : ℕ, z ^ 2 / (z ^ 2 - ((n + 1 : ℂ) * π / a) ^ 2)) := by
  have haz_ne : a * z ≠ 0 := mul_ne_zero ha hz
  have h := inv_mul_mulCot_mul_eq_inv_mul_one_add_two_tsum ha haz
  rw [mulCot_of_ne_zero haz_ne] at h
  have hleft : (1 / a) * (a * z * cot (a * z)) = z * cot (a * z) := by
    field_simp [ha]
  rwa [hleft] at h

/-- **Scaled complex Mittag-Leffler expansion for `Complex.mulCoth`**: for $a \neq 0$ and
$a z \notin i\pi(\mathbb{Z} \setminus \{0\})$,
`(1 / a) * Complex.mulCoth (a * z) =`
`(1 / a) * (1 + 2 * ∑' n : ℕ, z ^ 2 / (z ^ 2 + ((n + 1) * π / a) ^ 2))`. -/
theorem inv_mul_mulCoth_mul_eq_inv_mul_one_add_two_tsum {a z : ℂ} (ha : a ≠ 0)
    (haz : ∀ k : ℤ, k ≠ 0 → a * z ≠ (k : ℂ) * π * I) :
    (1 / a) * mulCoth (a * z) =
      (1 / a) * (1 + 2 * ∑' n : ℕ, z ^ 2 / (z ^ 2 + ((n + 1 : ℂ) * π / a) ^ 2)) := by
  have hIaz : ∀ k : ℤ, k ≠ 0 → I * (a * z) ≠ k * π := by
    intro k hk h
    apply haz (-k) (neg_ne_zero.mpr hk)
    have hmul := congrArg (fun w : ℂ ↦ (-I) * w) h
    simp only [← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul] at hmul
    rw [hmul]
    push_cast
    ring
  have h := mulCot_eq_one_add_two_tsum hIaz
  rw [mulCot_mul_I] at h
  rw [h]
  congr 2
  congr 1
  refine tsum_congr fun n ↦ ?_
  have hnum : (I * (a * z)) ^ 2 = -(a ^ 2 * z ^ 2) := by
    rw [mul_pow, I_sq, mul_pow]
    ring
  have hden : (I * (a * z)) ^ 2 - ((n + 1 : ℂ) * π) ^ 2 =
      -(a ^ 2 * (z ^ 2 + ((n + 1 : ℂ) * π / a) ^ 2)) := by
    rw [hnum]
    field_simp [ha]
    ring
  rw [hden, hnum, neg_div_neg_eq]
  simpa using mul_div_mul_left (z ^ 2) (z ^ 2 + ((n + 1 : ℂ) * π / a) ^ 2) (pow_ne_zero 2 ha)

end Complex

namespace Real

private lemma real_mul_ne_int_pi {a x : ℝ} (hax : ∀ k : ℤ, k ≠ 0 → a * x ≠ k * π) :
    ∀ k : ℤ, k ≠ 0 → ((a : ℂ) * (x : ℂ)) ≠ k * π := by
  intro k hk h
  apply hax k hk
  exact_mod_cast h

private lemma real_mul_ne_int_pi_mul_I {a x : ℝ} :
    ∀ k : ℤ, k ≠ 0 → ((a : ℂ) * (x : ℂ)) ≠ (k : ℂ) * π * Complex.I := by
  intro k hk h
  have him := congrArg Complex.im h
  rw [← Complex.ofReal_mul, Complex.ofReal_im] at him
  have him_rhs : (((k : ℂ) * π * Complex.I).im) = (k : ℝ) * π := by
    have hcast : ((k : ℂ) * π) = (((k : ℝ) * π : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.mul_I_im, Complex.ofReal_re]
  rw [him_rhs] at him
  exact mul_ne_zero (Int.cast_ne_zero.mpr hk) Real.pi_ne_zero him.symm

/-- **Scaled real Mittag-Leffler series for `Real.mulCot`**: for $a \neq 0$ and
$a x \notin \pi(\mathbb{Z} \setminus \{0\})$,
`(1 / a) * Real.mulCot (a * x) =`
`(1 / a) * (1 + 2 * ∑' n : ℕ, x ^ 2 / (x ^ 2 - ((n + 1) * π / a) ^ 2))`. -/
theorem mulCot_mul_eq_inv_mul_one_add_two_tsum {a x : ℝ} (ha : a ≠ 0)
    (hax : ∀ k : ℤ, k ≠ 0 → a * x ≠ k * π) :
    (1 / a) * mulCot (a * x) =
      (1 / a) * (1 + 2 * ∑' n : ℕ, x ^ 2 / (x ^ 2 - ((n + 1 : ℝ) * π / a) ^ 2)) := by
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have hC := Complex.inv_mul_mulCot_mul_eq_inv_mul_one_add_two_tsum haC (real_mul_ne_int_pi hax)
  apply Complex.ofReal_injective
  push_cast
  rw [← Complex.mulCot_ofReal]
  convert hC using 2
  norm_cast

/-- **Scaled real Mittag-Leffler series for `x * Real.cot (a * x)`**: for $a \neq 0$, $x \neq 0$,
and $a x \notin \pi(\mathbb{Z} \setminus \{0\})$,
`x * Real.cot (a * x) =`
`(1 / a) * (1 + 2 * ∑' n : ℕ, x ^ 2 / (x ^ 2 - ((n + 1) * π / a) ^ 2))`. -/
theorem mul_cot_mul_eq_inv_mul_one_add_two_tsum {a x : ℝ} (ha : a ≠ 0) (hx : x ≠ 0)
    (hax : ∀ k : ℤ, k ≠ 0 → a * x ≠ k * π) :
    x * cot (a * x) =
      (1 / a) * (1 + 2 * ∑' n : ℕ, x ^ 2 / (x ^ 2 - ((n + 1 : ℝ) * π / a) ^ 2)) := by
  have h := mulCot_mul_eq_inv_mul_one_add_two_tsum ha hax
  rw [mulCot_eq_mul_cot (mul_ne_zero ha hx)] at h
  have hleft : (1 / a) * (a * x * cot (a * x)) = x * cot (a * x) := by
    field_simp [ha]
  rwa [hleft] at h

/-- **Partial-sum convergence for scaled `Real.mulCot`**: for $a \neq 0$ and
$a x \notin \pi(\mathbb{Z} \setminus \{0\})$, the $N$-term truncated Mittag-Leffler partial sums
converge to `(1 / a) * Real.mulCot (a * x)`. -/
theorem tendsto_sum_mulCot_mul {a x : ℝ} (ha : a ≠ 0) (hax : ∀ k : ℤ, k ≠ 0 → a * x ≠ k * π) :
    Tendsto
      (fun N : ℕ ↦
        (1 / a) * (1 + 2 * ∑ n ∈ Finset.range N, x ^ 2 / (x ^ 2 - ((n + 1 : ℝ) * π / a) ^ 2)))
      atTop (𝓝 ((1 / a) * mulCot (a * x))) := by
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have haxC := real_mul_ne_int_pi hax
  have htC := Complex.tendsto_sum_mulCot haxC
  have hsc : Tendsto
      (fun N : ℕ ↦
        (1 / (a : ℂ)) * (1 + 2 * ∑ n ∈ Finset.range N,
          ((a : ℂ) * (x : ℂ)) ^ 2 / (((a : ℂ) * (x : ℂ)) ^ 2 - ((n + 1 : ℂ) * π) ^ 2)))
      atTop (𝓝 ((1 / (a : ℂ)) * Complex.mulCot ((a : ℂ) * (x : ℂ)))) :=
    tendsto_const_nhds.mul htC
  have hre := Complex.continuous_re.continuousAt.tendsto.comp hsc
  have hlim : (((1 / (a : ℂ)) * Complex.mulCot ((a : ℂ) * (x : ℂ))).re) =
      (1 / a) * mulCot (a * x) := by
    have hcast : ((1 / a * mulCot (a * x) : ℝ) : ℂ) =
        (1 / (a : ℂ)) * Complex.mulCot ((a : ℂ) * (x : ℂ)) := by
      push_cast
      rw [← Complex.mulCot_ofReal]
      simp
    rw [← hcast, Complex.ofReal_re]
  rw [hlim] at hre
  refine hre.congr fun N ↦ ?_
  dsimp only [Function.comp_apply]
  have hterm : ∀ n : ℕ,
      ((a : ℂ) * (x : ℂ)) ^ 2 / (((a : ℂ) * (x : ℂ)) ^ 2 - ((n + 1 : ℂ) * π) ^ 2) =
        ((x ^ 2 / (x ^ 2 - ((n + 1 : ℝ) * π / a) ^ 2) : ℝ) : ℂ) := by
    intro n
    have hden : x ^ 2 - ((n + 1 : ℝ) * π / a) ^ 2 ≠ 0 := by
      intro h0
      have h0C : (x : ℂ) ^ 2 - ((n + 1 : ℂ) * π / (a : ℂ)) ^ 2 = 0 := by exact_mod_cast h0
      exact Complex.mul_sq_sub_scaled_pi_sq_ne_zero haC haxC n h0C
    push_cast
    field_simp [haC]
  have hcast_sum : ((1 / a * (1 + 2 * ∑ n ∈ Finset.range N,
        x ^ 2 / (x ^ 2 - ((n + 1 : ℝ) * π / a) ^ 2)) : ℝ) : ℂ) =
      (1 / (a : ℂ)) * (1 + 2 * ∑ n ∈ Finset.range N,
        ((a : ℂ) * (x : ℂ)) ^ 2 / (((a : ℂ) * (x : ℂ)) ^ 2 - ((n + 1 : ℂ) * π) ^ 2)) := by
    simp only [hterm]
    push_cast
    rfl
  rw [← hcast_sum, Complex.ofReal_re]

/-- **Scaled real Mittag-Leffler series for `Real.mulCoth`** (valid on all of `ℝ` for every
$a \neq 0$):
`(1 / a) * Real.mulCoth (a * x) =`
`(1 / a) * (1 + 2 * ∑' n : ℕ, x ^ 2 / (x ^ 2 + ((n + 1) * π / a) ^ 2))`. -/
theorem mulCoth_mul_eq_inv_mul_one_add_two_tsum {a : ℝ} (ha : a ≠ 0) (x : ℝ) :
    (1 / a) * mulCoth (a * x) =
      (1 / a) * (1 + 2 * ∑' n : ℕ, x ^ 2 / (x ^ 2 + ((n + 1 : ℝ) * π / a) ^ 2)) := by
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have hC := Complex.inv_mul_mulCoth_mul_eq_inv_mul_one_add_two_tsum (z := (x : ℂ)) haC
    real_mul_ne_int_pi_mul_I
  apply Complex.ofReal_injective
  push_cast
  rw [← Complex.mulCoth_ofReal]
  convert hC using 2
  norm_cast

/-- **Scaled real Mittag-Leffler series for `x * Real.coth (a * x)`**: for $a \neq 0$ and
$x \neq 0$,
`x * Real.coth (a * x) =`
`(1 / a) * (1 + 2 * ∑' n : ℕ, x ^ 2 / (x ^ 2 + ((n + 1) * π / a) ^ 2))`. -/
theorem mul_coth_mul_eq_inv_mul_one_add_two_tsum {a x : ℝ} (ha : a ≠ 0) (hx : x ≠ 0) :
    x * coth (a * x) =
      (1 / a) * (1 + 2 * ∑' n : ℕ, x ^ 2 / (x ^ 2 + ((n + 1 : ℝ) * π / a) ^ 2)) := by
  have h := mulCoth_mul_eq_inv_mul_one_add_two_tsum ha x
  rw [mulCoth_of_ne_zero (mul_ne_zero ha hx)] at h
  have hleft : (1 / a) * (a * x * coth (a * x)) = x * coth (a * x) := by
    field_simp [ha]
  rwa [hleft] at h

/-- **Partial-sum convergence for scaled `Real.mulCoth`** on all of `ℝ` when $a \neq 0$. -/
theorem tendsto_sum_mulCoth_mul {a : ℝ} (ha : a ≠ 0) (x : ℝ) :
    Tendsto
      (fun N : ℕ ↦
        (1 / a) * (1 + 2 * ∑ n ∈ Finset.range N, x ^ 2 / (x ^ 2 + ((n + 1 : ℝ) * π / a) ^ 2)))
      atTop (𝓝 ((1 / a) * mulCoth (a * x))) := by
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have hIaz : ∀ k : ℤ, k ≠ 0 → Complex.I * ((a : ℂ) * (x : ℂ)) ≠ k * π := by
    intro k hk h
    have hmul := congrArg (fun w : ℂ ↦ (-Complex.I) * w) h
    simp only [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul] at hmul
    apply real_mul_ne_int_pi_mul_I (-k) (neg_ne_zero.mpr hk)
    rw [hmul]
    push_cast
    ring
  have htC := Complex.tendsto_sum_mulCot hIaz
  have hsc : Tendsto
      (fun N : ℕ ↦
        (1 / (a : ℂ)) * (1 + 2 * ∑ n ∈ Finset.range N,
          (Complex.I * ((a : ℂ) * (x : ℂ))) ^ 2 /
            ((Complex.I * ((a : ℂ) * (x : ℂ))) ^ 2 - ((n + 1 : ℂ) * π) ^ 2)))
      atTop (𝓝 ((1 / (a : ℂ)) * Complex.mulCot (Complex.I * ((a : ℂ) * (x : ℂ))))) :=
    tendsto_const_nhds.mul htC
  have hre := Complex.continuous_re.continuousAt.tendsto.comp hsc
  have hlim : (((1 / (a : ℂ)) * Complex.mulCot (Complex.I * ((a : ℂ) * (x : ℂ)))).re) =
      (1 / a) * mulCoth (a * x) := by
    have hcast : ((1 / a * mulCoth (a * x) : ℝ) : ℂ) =
        (1 / (a : ℂ)) * Complex.mulCot (Complex.I * ((a : ℂ) * (x : ℂ))) := by
      push_cast
      rw [Complex.mulCot_mul_I, ← Complex.mulCoth_ofReal]
      simp
    rw [← hcast, Complex.ofReal_re]
  rw [hlim] at hre
  refine hre.congr fun N ↦ ?_
  dsimp only [Function.comp_apply]
  have hterm : ∀ n : ℕ,
      (Complex.I * ((a : ℂ) * (x : ℂ))) ^ 2 /
          ((Complex.I * ((a : ℂ) * (x : ℂ))) ^ 2 - ((n + 1 : ℂ) * π) ^ 2) =
        ((x ^ 2 / (x ^ 2 + ((n + 1 : ℝ) * π / a) ^ 2) : ℝ) : ℂ) := by
    intro n
    have hIz : (Complex.I * ((a : ℂ) * (x : ℂ))) ^ 2 = -((a : ℂ) ^ 2 * (x : ℂ) ^ 2) := by
      rw [mul_pow, Complex.I_sq, mul_pow]
      ring
    have hden : (Complex.I * ((a : ℂ) * (x : ℂ))) ^ 2 - ((n + 1 : ℂ) * π) ^ 2 =
        -((a : ℂ) ^ 2 * ((x : ℂ) ^ 2 + ((n + 1 : ℂ) * π / (a : ℂ)) ^ 2)) := by
      rw [hIz]
      field_simp [haC]
      ring
    rw [hden, hIz, neg_div_neg_eq]
    have hmul := mul_div_mul_left ((x : ℂ) ^ 2) ((x : ℂ) ^ 2 + ((n + 1 : ℂ) * π / (a : ℂ)) ^ 2)
      (pow_ne_zero 2 haC)
    convert hmul using 1
    push_cast
    rfl
  have hcast_sum : ((1 / a * (1 + 2 * ∑ n ∈ Finset.range N,
        x ^ 2 / (x ^ 2 + ((n + 1 : ℝ) * π / a) ^ 2)) : ℝ) : ℂ) =
      (1 / (a : ℂ)) * (1 + 2 * ∑ n ∈ Finset.range N,
        (Complex.I * ((a : ℂ) * (x : ℂ))) ^ 2 /
          ((Complex.I * ((a : ℂ) * (x : ℂ))) ^ 2 - ((n + 1 : ℂ) * π) ^ 2)) := by
    simp only [hterm]
    push_cast
    rfl
  rw [← hcast_sum, Complex.ofReal_re]

end Real

/-! ### Tangent and hyperbolic tangent Mittag-Leffler expansions -/

namespace Complex

/-- Quarter-period shift identity `Complex.cot (w - π / 2) = -Complex.tan w` for all `w : ℂ`
(both sides equal `0` where `cos w = 0`). -/
theorem cot_sub_pi_div_two (w : ℂ) : cot (w - π / 2) = -tan w := by
  rw [cot_eq_cos_div_sin, tan_eq_sin_div_cos, cos_sub_pi_div_two, sin_sub_pi_div_two, div_neg]

private lemma div_pi_sub_half_mem_integerComplement {w : ℂ}
    (hw : ∀ k : ℤ, w ≠ (k + 1 / 2) * π) : w / π - 1 / 2 ∈ integerComplement := by
  rintro ⟨k, hk⟩
  apply hw k
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have h1 : w / π = (k : ℂ) + 1 / 2 := sub_eq_iff_eq_add.mp hk.symm
  calc
    w = (w / π) * π := (div_mul_cancel₀ w hpi).symm
    _ = (k + 1 / 2) * π := by rw [h1]

private lemma half_int_denom_ne_zero {w : ℂ} (hw : ∀ k : ℤ, w ≠ (k + 1 / 2) * π) (n : ℕ) :
    w ^ 2 - (((n : ℂ) + 1 / 2) * π) ^ 2 ≠ 0 := by
  intro hsq
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp hsq) with hpos | hneg
  · exact hw (n : ℤ) (by push_cast; exact hpos)
  · exact hw (-(n : ℤ) - 1) (by push_cast; linear_combination hneg)

private lemma scaled_half_int_denom_ne_zero {a z : ℂ} (ha : a ≠ 0)
    (haz : ∀ k : ℤ, a * z ≠ (k + 1 / 2) * π) (n : ℕ) :
    z ^ 2 - (((n : ℂ) + 1 / 2) * π / a) ^ 2 ≠ 0 := by
  intro hsq
  apply half_int_denom_ne_zero haz n
  calc
    (a * z) ^ 2 - (((n : ℂ) + 1 / 2) * π) ^ 2
        = a ^ 2 * (z ^ 2 - (((n : ℂ) + 1 / 2) * π / a) ^ 2) := by field_simp [ha]
    _ = 0 := by rw [hsq, mul_zero]

private lemma sum_Ico_inv_intCast (N : ℕ) (hN : 1 ≤ N) :
    ∑ m ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), (1 / (m : ℂ)) = -(1 / (N : ℂ)) := by
  have hsplit : Finset.Ico (-(N : ℤ)) (N : ℤ) =
      insert (-(N : ℤ)) (Finset.Icc (-(N - 1 : ℕ) : ℤ) (N - 1 : ℕ)) := by
    ext m
    simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Icc]
    omega
  have hnot : -(N : ℤ) ∉ Finset.Icc (-(N - 1 : ℕ) : ℤ) (N - 1 : ℕ) := by
    simp only [Finset.mem_Icc]
    omega
  have hsym : ∑ m ∈ Finset.Icc (-(N - 1 : ℕ) : ℤ) (N - 1 : ℕ), (1 / (m : ℂ)) = 0 := by
    have hbij :
        ∑ m ∈ Finset.Icc (-(N - 1 : ℕ) : ℤ) (N - 1 : ℕ), (1 / ((-m : ℤ) : ℂ)) =
          ∑ m ∈ Finset.Icc (-(N - 1 : ℕ) : ℤ) (N - 1 : ℕ), (1 / (m : ℂ)) := by
      refine Finset.sum_bij (fun m _ ↦ -m) ?_ ?_ ?_ ?_
      · intro m hm
        simp only [Finset.mem_Icc] at hm ⊢
        omega
      · intro m₁ _ m₂ _ h
        omega
      · intro m hm
        refine ⟨-m, ?_, neg_neg m⟩
        simp only [Finset.mem_Icc] at hm ⊢
        omega
      · intro m _
        simp
    have hadd :
        (∑ m ∈ Finset.Icc (-(N - 1 : ℕ) : ℤ) (N - 1 : ℕ), (1 / (m : ℂ))) +
          ∑ m ∈ Finset.Icc (-(N - 1 : ℕ) : ℤ) (N - 1 : ℕ), (1 / (m : ℂ)) = 0 := by
      calc
        _ = ∑ m ∈ Finset.Icc (-(N - 1 : ℕ) : ℤ) (N - 1 : ℕ), (1 / (m : ℂ)) +
              ∑ m ∈ Finset.Icc (-(N - 1 : ℕ) : ℤ) (N - 1 : ℕ), (1 / ((-m : ℤ) : ℂ)) := by
            rw [hbij]
        _ = ∑ m ∈ Finset.Icc (-(N - 1 : ℕ) : ℤ) (N - 1 : ℕ),
              (1 / (m : ℂ) + 1 / ((-m : ℤ) : ℂ)) := (Finset.sum_add_distrib).symm
        _ = ∑ _m ∈ Finset.Icc (-(N - 1 : ℕ) : ℤ) (N - 1 : ℕ), (0 : ℂ) := by
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            by_cases hm : m = 0
            · subst hm; simp
            · have hmC : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm
              push_cast
              field_simp [hmC]
              ring
        _ = 0 := Finset.sum_const_zero
    linear_combination hadd / 2
  rw [hsplit, Finset.sum_insert hnot, hsym, add_zero]
  push_cast
  ring

private lemma sum_Ico_one_div_sub (u : ℂ) : ∀ N : ℕ, 1 ≤ N →
    ∑ m ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), (1 / (u - m)) =
      ∑ n ∈ Finset.range N, (1 / (u - n) + 1 / (u + n + 1)) := by
  intro N hN
  induction N with
  | zero => omega
  | succ M ih =>
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · have h2 : Finset.Ico (-(0 + 1 : ℕ) : ℤ) (0 + 1 : ℕ) = {-1, 0} := by
        ext m
        simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]
        omega
      change ∑ m ∈ Finset.Ico (-(0 + 1 : ℕ) : ℤ) (0 + 1 : ℕ), (1 / (u - m)) =
        ∑ n ∈ Finset.range 1, (1 / (u - n) + 1 / (u + n + 1))
      rw [h2, Finset.sum_pair (by omega), Finset.sum_range_one]
      simp only [Int.cast_neg, Int.cast_one, sub_neg_eq_add, Int.cast_zero, sub_zero,
        Nat.cast_zero, add_zero]
      ring
    · have hsplit : Finset.Ico (-(M + 1 : ℕ) : ℤ) (M + 1 : ℕ) =
          insert (-(M + 1 : ℕ) : ℤ) (insert (M : ℤ) (Finset.Ico (-(M : ℤ)) (M : ℤ))) := by
        ext m
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      have hm1 : (-(M + 1 : ℕ) : ℤ) ∉ insert (M : ℤ) (Finset.Ico (-(M : ℤ)) (M : ℤ)) := by
        simp only [Finset.mem_insert, Finset.mem_Ico]
        omega
      have hm2 : (M : ℤ) ∉ Finset.Ico (-(M : ℤ)) (M : ℤ) := by
        simp only [Finset.mem_Ico]
        omega
      change ∑ m ∈ Finset.Ico (-(M + 1 : ℕ) : ℤ) (M + 1 : ℕ), (1 / (u - m)) =
        ∑ n ∈ Finset.range (M + 1), (1 / (u - n) + 1 / (u + n + 1))
      rw [hsplit, Finset.sum_insert hm1, Finset.sum_insert hm2, ih hM, Finset.sum_range_succ]
      push_cast
      ring

private lemma sum_Ico_one_div_sub_add_one_div (u w : ℂ) (hw : ∀ k : ℤ, w ≠ (k + 1 / 2) * π)
    (hu : u = w / π - 1 / 2) (N : ℕ) (hN : 1 ≤ N) :
    (∑ m ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), (1 / (u - m) + 1 / m)) =
      ∑ n ∈ Finset.range N, 2 * π * w / (w ^ 2 - (((n : ℂ) + 1 / 2) * π) ^ 2) - 1 / N := by
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [Finset.sum_add_distrib, sum_Ico_inv_intCast N hN, sum_Ico_one_div_sub u N hN,
    ← sub_eq_add_neg]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hsub : w - ((n : ℂ) + 1 / 2) * π ≠ 0 := by
    intro h0
    exact hw (n : ℤ) (sub_eq_zero.mp (by simpa using h0))
  have hadd : w + ((n : ℂ) + 1 / 2) * π ≠ 0 := by
    intro h0
    apply hw (-(n : ℤ) - 1)
    push_cast
    linear_combination h0
  have hden : w ^ 2 - (((n : ℂ) + 1 / 2) * π) ^ 2 ≠ 0 := half_int_denom_ne_zero hw n
  have h1 : u - n = (w - ((n : ℂ) + 1 / 2) * π) / π := by
    rw [hu]
    field_simp [hpi]
    ring
  have h2 : u + n + 1 = (w + ((n : ℂ) + 1 / 2) * π) / π := by
    rw [hu]
    field_simp [hpi]
    ring
  rw [h1, h2, one_div_div, one_div_div, div_add_div _ _ hsub hadd,
    div_eq_div_iff (mul_ne_zero hsub hadd) hden]
  ring

private lemma summable_half_int_series (w : ℂ) :
    Summable (fun n : ℕ ↦ 2 * π * w / (w ^ 2 - (((n : ℂ) + 1 / 2) * π) ^ 2)) := by
  let N₀ : ℕ := Nat.ceil (2 * ‖w‖ / Real.pi) + 1
  rw [← summable_nat_add_iff N₀]
  have h2 : Summable (fun n : ℕ ↦ (8 * ‖w‖ / (3 * Real.pi)) * (((n + N₀ : ℕ) : ℝ) ^ 2)⁻¹) := by
    have hbase : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) :=
      Real.summable_nat_pow_inv.mpr one_lt_two
    exact ((summable_nat_add_iff N₀).mpr hbase).mul_left (8 * ‖w‖ / (3 * Real.pi))
  refine Summable.of_norm_bounded h2 fun n ↦ ?_
  have hn_pos : (0 : ℝ) < (n + N₀ : ℕ) := by
    exact_mod_cast (by omega : 0 < n + N₀)
  have hceil : 2 * ‖w‖ / Real.pi ≤ (n + N₀ : ℕ) := by
    have hle : 2 * ‖w‖ / Real.pi ≤ N₀ := le_trans (Nat.le_ceil _) (by exact_mod_cast Nat.le_succ _)
    exact hle.trans (by exact_mod_cast Nat.le_add_left N₀ n)
  have hw_le : 2 * ‖w‖ ≤ ((n + N₀ : ℕ) : ℝ) * Real.pi := by
    rwa [div_le_iff₀ Real.pi_pos] at hceil
  set M : ℝ := (((n + N₀ : ℕ) : ℝ) + 1 / 2) * Real.pi
  have hM_ge : ((n + N₀ : ℕ) : ℝ) * Real.pi ≤ M := by
    dsimp only [M]
    nlinarith [Real.pi_pos]
  have hM_pos : 0 < M := lt_of_lt_of_le (mul_pos hn_pos Real.pi_pos) hM_ge
  have hw_M : 2 * ‖w‖ ≤ M := hw_le.trans hM_ge
  have hsq_M : ‖w‖ ^ 2 ≤ M ^ 2 / 4 := by nlinarith [norm_nonneg w]
  have hrev : (3 / 4 : ℝ) * M ^ 2 ≤ ‖w ^ 2 - (((((n + N₀ : ℕ) : ℂ) + 1 / 2) * π) ^ 2)‖ := by
    have hnorm_M : ‖(((((n + N₀ : ℕ) : ℂ) + 1 / 2) * π) ^ 2)‖ = M ^ 2 := by
      have hcast : (((((n + N₀ : ℕ) : ℂ) + 1 / 2) * π) ^ 2) = ((M ^ 2 : ℝ) : ℂ) := by
        dsimp only [M]
        push_cast
        rfl
      rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg M)]
    calc
      (3 / 4 : ℝ) * M ^ 2 ≤ M ^ 2 - ‖w‖ ^ 2 := by linarith
      _ = ‖(((((n + N₀ : ℕ) : ℂ) + 1 / 2) * π) ^ 2)‖ - ‖w ^ 2‖ := by rw [hnorm_M, norm_pow]
      _ ≤ ‖(((((n + N₀ : ℕ) : ℂ) + 1 / 2) * π) ^ 2) - w ^ 2‖ := norm_sub_norm_le _ _
      _ = ‖w ^ 2 - (((((n + N₀ : ℕ) : ℂ) + 1 / 2) * π) ^ 2)‖ := norm_sub_rev _ _
  have hden_pos : (0 : ℝ) < (3 / 4 : ℝ) * Real.pi ^ 2 * ((n + N₀ : ℕ) : ℝ) ^ 2 := by positivity
  have hden_le : (3 / 4 : ℝ) * Real.pi ^ 2 * ((n + N₀ : ℕ) : ℝ) ^ 2 ≤
      ‖w ^ 2 - (((((n + N₀ : ℕ) : ℂ) + 1 / 2) * π) ^ 2)‖ := by
    have hpi_sq : Real.pi ^ 2 * ((n + N₀ : ℕ) : ℝ) ^ 2 ≤ M ^ 2 := by
      have h1 : Real.pi * ((n + N₀ : ℕ) : ℝ) ≤ M := by linarith [hM_ge]
      nlinarith [mul_nonneg Real.pi_pos.le hn_pos.le]
    nlinarith [hrev, hpi_sq]
  rw [norm_div, norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num,
    show ‖(π : ℂ)‖ = Real.pi by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]]
  calc
    2 * Real.pi * ‖w‖ / ‖w ^ 2 - (((((n + N₀ : ℕ) : ℂ) + 1 / 2) * π) ^ 2)‖
        ≤ 2 * Real.pi * ‖w‖ / ((3 / 4 : ℝ) * Real.pi ^ 2 * ((n + N₀ : ℕ) : ℝ) ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
    _ = 8 * ‖w‖ / (3 * Real.pi) * (((n + N₀ : ℕ) : ℝ) ^ 2)⁻¹ := by
          field_simp [Real.pi_ne_zero, hn_pos.ne']
          ring

/-- **Scaled Mittag-Leffler `HasSum` expansion for `z * Complex.tan (a * z)`**: for all
$a \neq 0$ and $z \in \mathbb{C}$ with $a z \notin (\mathbb{Z} + \frac{1}{2})\pi$
(including $z = 0$ and $a z \in \pi\mathbb{Z}$),
`HasSum (fun n : ℕ ↦ -2 * z ^ 2 / (a * (z ^ 2 - (((n : ℂ) + 1 / 2) * π / a) ^ 2)))`
`(z * Complex.tan (a * z))`. -/
theorem hasSum_mul_tan_mul {a z : ℂ} (ha : a ≠ 0) (haz : ∀ k : ℤ, a * z ≠ (k + 1 / 2) * π) :
    HasSum (fun n : ℕ ↦ -2 * z ^ 2 / (a * (z ^ 2 - (((n : ℂ) + 1 / 2) * π / a) ^ 2)))
      (z * tan (a * z)) := by
  set w : ℂ := a * z
  set u : ℂ := w / π - 1 / 2
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hu_mem : u ∈ integerComplement := div_pi_sub_half_mem_integerComplement haz
  have hlat := (TauCeti.hasSum_one_div_sub_intCast_add_one_div_intCast hu_mem).mono_left
    (SummationFilter.symmetricIco ℤ).le_atTop
  have hico := SummationFilter.hasSum_symmetricIco_int_iff.mp hlat
  have hinv_lim : Tendsto (fun N : ℕ ↦ 1 / (N : ℂ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.comp tendsto_natCast_atTop_atTop
  have hterm_eq : ∀ n : ℕ,
      -(z / π) * (2 * π * w / (w ^ 2 - (((n : ℂ) + 1 / 2) * π) ^ 2)) =
        -2 * z ^ 2 / (a * (z ^ 2 - (((n : ℂ) + 1 / 2) * π / a) ^ 2)) := by
    intro n
    have hden_eq : w ^ 2 - (((n : ℂ) + 1 / 2) * π) ^ 2 =
        a ^ 2 * (z ^ 2 - (((n : ℂ) + 1 / 2) * π / a) ^ 2) := by
      dsimp only [w]
      field_simp [ha]
    have hd2 : z ^ 2 - (((n : ℂ) + 1 / 2) * π / a) ^ 2 ≠ 0 :=
      scaled_half_int_denom_ne_zero ha haz n
    rw [hden_eq]
    dsimp only [w]
    field_simp [ha, hpi, hd2]
  have htend_base : Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.range N, 2 * π * w / (w ^ 2 - (((n : ℂ) + 1 / 2) * π) ^ 2))
      atTop (𝓝 (π * cot (π * u))) := by
    have hadd := hico.add hinv_lim
    rw [add_zero] at hadd
    refine hadd.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [sum_Ico_one_div_sub_add_one_div u w haz rfl N hN, sub_add_cancel]
  have hcot_tan : -(z / π) * (π * cot (π * u)) = z * tan w := by
    have hpiu : π * u = w - π / 2 := by
      dsimp only [u]
      field_simp [hpi]
    rw [hpiu, cot_sub_pi_div_two]
    field_simp [hpi]
  have htend : Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
        -2 * z ^ 2 / (a * (z ^ 2 - (((n : ℂ) + 1 / 2) * π / a) ^ 2)))
      atTop (𝓝 (z * tan w)) := by
    have hscaled := htend_base.const_mul (-(z / π))
    rw [hcot_tan] at hscaled
    refine hscaled.congr fun N ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ hterm_eq n
  have hsumm : Summable (fun n : ℕ ↦
      -2 * z ^ 2 / (a * (z ^ 2 - (((n : ℂ) + 1 / 2) * π / a) ^ 2))) :=
    ((summable_half_int_series w).mul_left (-(z / π))).congr fun n ↦ hterm_eq n
  exact (hsumm.hasSum_iff_tendsto_nat).mpr htend

/-- **Scaled Mittag-Leffler identity for `z * Complex.tan (a * z)`**: for $a \neq 0$ and
$a z \notin (\mathbb{Z} + \frac{1}{2})\pi$,
`z * Complex.tan (a * z) =`
`-(2 / a) * ∑' n : ℕ, z ^ 2 / (z ^ 2 - (((n : ℂ) + 1 / 2) * π / a) ^ 2)`. -/
theorem mul_tan_mul_eq_neg_two_div_mul_tsum {a z : ℂ} (ha : a ≠ 0)
    (haz : ∀ k : ℤ, a * z ≠ (k + 1 / 2) * π) :
    z * tan (a * z) =
      -(2 / a) * ∑' n : ℕ, z ^ 2 / (z ^ 2 - (((n : ℂ) + 1 / 2) * π / a) ^ 2) := by
  have hs := hasSum_mul_tan_mul ha haz
  rw [← hs.tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have hd : z ^ 2 - (((n : ℂ) + 1 / 2) * π / a) ^ 2 ≠ 0 :=
    scaled_half_int_denom_ne_zero ha haz n
  field_simp [ha, hd]

/-- **Scaled complex Mittag-Leffler expansion for `z * Complex.tanh (a * z)`**: for $a \neq 0$ and
$a z \notin i(\mathbb{Z} + \frac{1}{2})\pi$,
`z * Complex.tanh (a * z) =`
`(2 / a) * ∑' n : ℕ, z ^ 2 / (z ^ 2 + (((n : ℂ) + 1 / 2) * π / a) ^ 2)`. -/
theorem mul_tanh_mul_eq_two_div_mul_tsum {a z : ℂ} (ha : a ≠ 0)
    (haz : ∀ k : ℤ, a * z ≠ ((k : ℂ) + 1 / 2) * π * I) :
    z * tanh (a * z) =
      (2 / a) * ∑' n : ℕ, z ^ 2 / (z ^ 2 + (((n : ℂ) + 1 / 2) * π / a) ^ 2) := by
  have hIaz : ∀ k : ℤ, (I * a) * z ≠ (k + 1 / 2) * π := by
    intro k h
    apply haz (-k - 1)
    have hmul := congrArg (fun w : ℂ ↦ (-I) * w) h
    simp only [← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul] at hmul
    rw [hmul]
    push_cast
    ring
  have h := mul_tan_mul_eq_neg_two_div_mul_tsum (mul_ne_zero I_ne_zero ha) hIaz
  have htan : tan ((I * a) * z) = tanh (a * z) * I := by
    rw [mul_assoc, mul_comm I (a * z), tan_mul_I]
  rw [htan] at h
  have hI : z * (tanh (a * z) * I) = I * (z * tanh (a * z)) := by ring
  rw [hI] at h
  have hcoeff : -(2 / (I * a)) = I * (2 / a) := by
    field_simp [ha]
    rw [I_sq]
  have hsum : ∑' n : ℕ, z ^ 2 / (z ^ 2 - (((n : ℂ) + 1 / 2) * π / (I * a)) ^ 2) =
      ∑' n : ℕ, z ^ 2 / (z ^ 2 + (((n : ℂ) + 1 / 2) * π / a) ^ 2) := by
    refine tsum_congr fun n ↦ ?_
    have hsq : (((n : ℂ) + 1 / 2) * π / (I * a)) ^ 2 =
        -((((n : ℂ) + 1 / 2) * π / a) ^ 2) := by
      have hdiv : ((n : ℂ) + 1 / 2) * π / (I * a) = -I * (((n : ℂ) + 1 / 2) * π / a) := by
        field_simp [ha]
        rw [I_sq]
        ring
      rw [hdiv, mul_pow, neg_sq, I_sq, neg_one_mul]
    rw [hsq, sub_neg_eq_add]
  rw [hcoeff, hsum, mul_assoc] at h
  exact mul_left_cancel₀ I_ne_zero h

end Complex

namespace Real

private lemma real_mul_ne_half_int_pi {a x : ℝ} (hax : ∀ k : ℤ, a * x ≠ (k + 1 / 2) * π) :
    ∀ k : ℤ, (a : ℂ) * (x : ℂ) ≠ (k + 1 / 2) * π := by
  intro k h
  apply hax k
  have h' : ((a * x : ℝ) : ℂ) = (((k + 1 / 2 : ℝ) * π : ℝ) : ℂ) := by
    push_cast
    exact h
  exact Complex.ofReal_injective h'

private lemma real_mul_ne_half_int_pi_mul_I {a x : ℝ} :
    ∀ k : ℤ, (a : ℂ) * (x : ℂ) ≠ ((k : ℂ) + 1 / 2) * π * Complex.I := by
  intro k h
  have him := congrArg Complex.im h
  rw [← Complex.ofReal_mul, Complex.ofReal_im] at him
  have him_rhs : ((((k : ℂ) + 1 / 2) * π * Complex.I).im) = ((k : ℝ) + 1 / 2) * π := by
    have hcast : (((k : ℂ) + 1 / 2) * π) = ((((k : ℝ) + 1 / 2) * π : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hcast, Complex.mul_I_im, Complex.ofReal_re]
  rw [him_rhs] at him
  have hk0 : (k : ℝ) + 1 / 2 ≠ 0 := by
    intro hk
    have h2 : (2 * k + 1 : ℝ) = 0 := by linarith
    have h2Z : 2 * k + 1 = 0 := by exact_mod_cast h2
    omega
  exact mul_ne_zero hk0 Real.pi_ne_zero him.symm

/-- **Scaled real Mittag-Leffler series for `x * Real.tan (a * x)`**: for $a \neq 0$ and
$a x \notin (\mathbb{Z} + \frac{1}{2})\pi$,
`x * Real.tan (a * x) =`
`-(2 / a) * ∑' n : ℕ, x ^ 2 / (x ^ 2 - (((n : ℝ) + 1 / 2) * π / a) ^ 2)`. -/
theorem mul_tan_mul_eq_neg_two_div_mul_tsum {a x : ℝ} (ha : a ≠ 0)
    (hax : ∀ k : ℤ, a * x ≠ (k + 1 / 2) * π) :
    x * tan (a * x) =
      -(2 / a) * ∑' n : ℕ, x ^ 2 / (x ^ 2 - (((n : ℝ) + 1 / 2) * π / a) ^ 2) := by
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have hC := Complex.mul_tan_mul_eq_neg_two_div_mul_tsum haC (real_mul_ne_half_int_pi hax)
  apply Complex.ofReal_injective
  push_cast
  convert hC using 2

/-- **Partial-sum convergence for scaled `x * Real.tan (a * x)`**: for $a \neq 0$ and
$a x \notin (\mathbb{Z} + \frac{1}{2})\pi$, the $N$-term Mittag-Leffler sums converge to
`x * Real.tan (a * x)`. -/
theorem tendsto_sum_mul_tan_mul {a x : ℝ} (ha : a ≠ 0)
    (hax : ∀ k : ℤ, a * x ≠ (k + 1 / 2) * π) :
    Tendsto
      (fun N : ℕ ↦
        -(2 / a) * ∑ n ∈ Finset.range N, x ^ 2 / (x ^ 2 - (((n : ℝ) + 1 / 2) * π / a) ^ 2))
      atTop (𝓝 (x * tan (a * x))) := by
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have hC := (Complex.hasSum_mul_tan_mul haC (real_mul_ne_half_int_pi hax)).tendsto_sum_nat
  have hre := Complex.continuous_re.continuousAt.tendsto.comp hC
  have hlim : (((x : ℂ) * Complex.tan ((a : ℂ) * (x : ℂ))).re) = x * tan (a * x) := by
    have hcast : ((x * tan (a * x) : ℝ) : ℂ) = (x : ℂ) * Complex.tan ((a : ℂ) * (x : ℂ)) := by
      push_cast
      rfl
    rw [← hcast, Complex.ofReal_re]
  rw [hlim] at hre
  refine hre.congr fun N ↦ ?_
  dsimp only [Function.comp_apply]
  have hcast :
      ((-(2 / a) * ∑ n ∈ Finset.range N,
          x ^ 2 / (x ^ 2 - (((n : ℝ) + 1 / 2) * π / a) ^ 2) : ℝ) : ℂ) =
        ∑ n ∈ Finset.range N,
          -2 * (x : ℂ) ^ 2 /
            ((a : ℂ) * ((x : ℂ) ^ 2 - (((n : ℂ) + 1 / 2) * π / (a : ℂ)) ^ 2)) := by
    rw [Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hd : (x : ℂ) ^ 2 + (-(((n : ℂ) + 1 / 2) * π / (a : ℂ)) ^ 2) ≠ 0 := by
      have h' : (x : ℂ) ^ 2 - (((n : ℂ) + 1 / 2) * π / (a : ℂ)) ^ 2 ≠ 0 :=
        Complex.scaled_half_int_denom_ne_zero haC (real_mul_ne_half_int_pi hax) n
      rwa [← sub_eq_add_neg]
    have hd' : (x : ℂ) ^ 2 - (((n : ℂ) + 1 / 2) * π / (a : ℂ)) ^ 2 ≠ 0 :=
      Complex.scaled_half_int_denom_ne_zero haC (real_mul_ne_half_int_pi hax) n
    field_simp [haC, hd']
  rw [← hcast, Complex.ofReal_re]

/-- **Scaled real Mittag-Leffler series for `x * Real.tanh (a * x)`** (valid on all of `ℝ` for
every $a \neq 0$):
`x * Real.tanh (a * x) =`
`(2 / a) * ∑' n : ℕ, x ^ 2 / (x ^ 2 + (((n : ℝ) + 1 / 2) * π / a) ^ 2)`. -/
theorem mul_tanh_mul_eq_two_div_mul_tsum {a : ℝ} (ha : a ≠ 0) (x : ℝ) :
    x * tanh (a * x) =
      (2 / a) * ∑' n : ℕ, x ^ 2 / (x ^ 2 + (((n : ℝ) + 1 / 2) * π / a) ^ 2) := by
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have hC := Complex.mul_tanh_mul_eq_two_div_mul_tsum (z := (x : ℂ)) haC
    real_mul_ne_half_int_pi_mul_I
  apply Complex.ofReal_injective
  push_cast
  convert hC using 2

/-- **Partial-sum convergence for scaled `x * Real.tanh (a * x)`** on all of `ℝ` when $a \neq 0$. -/
theorem tendsto_sum_mul_tanh_mul {a : ℝ} (ha : a ≠ 0) (x : ℝ) :
    Tendsto
      (fun N : ℕ ↦
        (2 / a) * ∑ n ∈ Finset.range N, x ^ 2 / (x ^ 2 + (((n : ℝ) + 1 / 2) * π / a) ^ 2))
      atTop (𝓝 (x * tanh (a * x))) := by
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have hIax : ∀ k : ℤ, (Complex.I * (a : ℂ)) * (x : ℂ) ≠ (k + 1 / 2) * π := by
    intro k h
    have hmul := congrArg (fun w : ℂ ↦ (-Complex.I) * w) h
    simp only [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul] at hmul
    apply real_mul_ne_half_int_pi_mul_I (-k - 1)
    rw [hmul]
    push_cast
    ring
  have hsC :=
    (Complex.hasSum_mul_tan_mul (mul_ne_zero Complex.I_ne_zero haC) hIax).mul_left (-Complex.I)
  have hlimC : (-Complex.I) * ((x : ℂ) * Complex.tan ((Complex.I * (a : ℂ)) * (x : ℂ))) =
      (x : ℂ) * Complex.tanh ((a : ℂ) * (x : ℂ)) := by
    have htan : Complex.tan ((Complex.I * (a : ℂ)) * (x : ℂ)) =
        Complex.tanh ((a : ℂ) * (x : ℂ)) * Complex.I := by
      rw [mul_assoc, mul_comm Complex.I ((a : ℂ) * (x : ℂ)), Complex.tan_mul_I]
    rw [htan]
    calc
      (-Complex.I) * ((x : ℂ) * (Complex.tanh ((a : ℂ) * (x : ℂ)) * Complex.I))
          = -(Complex.I * Complex.I) * ((x : ℂ) * Complex.tanh ((a : ℂ) * (x : ℂ))) := by ring
      _ = (x : ℂ) * Complex.tanh ((a : ℂ) * (x : ℂ)) := by
          rw [Complex.I_mul_I, neg_neg, one_mul]
  rw [hlimC] at hsC
  have hre := Complex.continuous_re.continuousAt.tendsto.comp hsC.tendsto_sum_nat
  have hlim : (((x : ℂ) * Complex.tanh ((a : ℂ) * (x : ℂ))).re) = x * tanh (a * x) := by
    have hcast : ((x * tanh (a * x) : ℝ) : ℂ) = (x : ℂ) * Complex.tanh ((a : ℂ) * (x : ℂ)) := by
      push_cast
      rfl
    rw [← hcast, Complex.ofReal_re]
  rw [hlim] at hre
  refine hre.congr fun N ↦ ?_
  dsimp only [Function.comp_apply]
  have hcast :
      ((2 / a * ∑ n ∈ Finset.range N,
          x ^ 2 / (x ^ 2 + (((n : ℝ) + 1 / 2) * π / a) ^ 2) : ℝ) : ℂ) =
        ∑ n ∈ Finset.range N,
          -Complex.I * (-2 * (x : ℂ) ^ 2 /
            (Complex.I * (a : ℂ) *
              ((x : ℂ) ^ 2 - (((n : ℂ) + 1 / 2) * π / (Complex.I * (a : ℂ))) ^ 2))) := by
    rw [Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hd : (x : ℂ) ^ 2 + (((n : ℂ) + 1 / 2) * π / (a : ℂ)) ^ 2 ≠ 0 := by
      have hpos : 0 < x ^ 2 + (((n : ℝ) + 1 / 2) * π / a) ^ 2 := by positivity
      have hneR : (x ^ 2 + (((n : ℝ) + 1 / 2) * π / a) ^ 2 : ℝ) ≠ 0 := hpos.ne'
      have hneC : ((x ^ 2 + (((n : ℝ) + 1 / 2) * π / a) ^ 2 : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr hneR
      simpa using hneC
    have hsq : (((n : ℂ) + 1 / 2) * π / (Complex.I * (a : ℂ))) ^ 2 =
        -((((n : ℂ) + 1 / 2) * π / (a : ℂ)) ^ 2) := by
      have hdiv : ((n : ℂ) + 1 / 2) * π / (Complex.I * (a : ℂ)) =
          -Complex.I * (((n : ℂ) + 1 / 2) * π / (a : ℂ)) := by
        field_simp [haC]
        rw [Complex.I_sq]
        ring
      rw [hdiv, mul_pow, neg_sq, Complex.I_sq, neg_one_mul]
    rw [hsq, sub_neg_eq_add]
    field_simp [haC, hd]
  rw [← hcast, Complex.ofReal_re]

end Real

/-! ### Special-value evaluations and pole sharpness witnesses -/

namespace Complex

private lemma pi_div_two_ne_int_pi : ∀ k : ℤ, k ≠ 0 → (π / 2 : ℂ) ≠ k * π := by
  intro k _ h
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hhalf : (1 / 2 : ℂ) = k := by
    apply mul_right_cancel₀ hpi
    linear_combination h
  have h2 : (2 * k : ℤ) = 1 := by
    have h2C : ((2 * k : ℤ) : ℂ) = (1 : ℂ) := by
      push_cast
      linear_combination -2 * hhalf
    exact_mod_cast h2C
  omega

/-- Quarter-period evaluation `Complex.mulCot (π / 2) = 0`. -/
theorem mulCot_pi_div_two : mulCot (π / 2) = 0 := by
  have hne : (π / 2 : ℂ) ≠ 0 := div_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) two_ne_zero
  rw [mulCot_of_ne_zero hne, cot_eq_cos_div_sin, cos_pi_div_two, zero_div, mul_zero]

/-- Special-value evaluation of the unit cotangent Mittag-Leffler series at $z = \pi / 2$,
yielding $\sum_{n=1}^\infty \frac{1}{4 n^2 - 1} = \frac{1}{2}$. -/
theorem tsum_one_div_four_sq_sub_one :
    ∑' n : ℕ, (1 : ℝ) / (4 * ((n : ℝ) + 1) ^ 2 - 1) = 1 / 2 := by
  have h := mulCot_eq_one_add_two_tsum pi_div_two_ne_int_pi
  rw [mulCot_pi_div_two] at h
  have hts : ∑' n : ℕ, (π / 2 : ℂ) ^ 2 / ((π / 2 : ℂ) ^ 2 - ((n + 1 : ℂ) * π) ^ 2) =
      -(1 / 2 : ℂ) := by
    linear_combination -h / 2
  have hneg :
      ∑' n : ℕ, ((π / 2 : ℂ) ^ 2 / ((π / 2 : ℂ) ^ 2 - ((n + 1 : ℂ) * π) ^ 2)) =
        -∑' n : ℕ, ((1 : ℂ) / (4 * ((n : ℂ) + 1) ^ 2 - 1)) := by
    rw [← tsum_neg]
    refine tsum_congr fun n ↦ ?_
    have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    have hn : (4 * ((n : ℂ) + 1) ^ 2 - 1) ≠ 0 := by
      have hnR : 4 * ((n : ℝ) + 1) ^ 2 - 1 ≠ 0 := by
        have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
        nlinarith
      exact_mod_cast hnR
    have hden : (π / 2 : ℂ) ^ 2 - ((n + 1 : ℂ) * π) ^ 2 =
        -((π : ℂ) ^ 2 / 4 * (4 * ((n : ℂ) + 1) ^ 2 - 1)) := by
      ring
    rw [hden, div_neg]
    congr 1
    field_simp [hpi, hn]
    norm_num
  have hC : ∑' n : ℕ, ((1 : ℂ) / (4 * ((n : ℂ) + 1) ^ 2 - 1)) = 1 / 2 := by
    linear_combination -hneg.symm.trans hts
  have hcast : ((∑' n : ℕ, (1 : ℝ) / (4 * ((n : ℝ) + 1) ^ 2 - 1) : ℝ) : ℂ) =
      ((1 / 2 : ℝ) : ℂ) := by
    rw [ofReal_tsum]
    convert hC using 1
    · refine tsum_congr fun n ↦ ?_
      push_cast
      rfl
    · push_cast
      rfl
  exact ofReal_injective hcast

/-- Pole sharpness for the cotangent Mittag-Leffler series: at $z = \pi$, the $n = 0$
denominator $z^2 - ((0 + 1)\pi)^2$ vanishes identically. -/
theorem mulCot_pole_denom_pi : (π : ℂ) ^ 2 - (((0 : ℕ) + 1 : ℂ) * π) ^ 2 = 0 := by
  norm_num

/-- Norm blow-up of `Complex.mulCot` at its first positive pole $z = \pi$:
`‖Complex.mulCot z‖ → +∞` along the punctured neighborhood `𝓝[≠] π`. -/
theorem tendsto_norm_mulCot_pi : Tendsto (fun z : ℂ ↦ ‖mulCot z‖) (𝓝[≠] (π : ℂ)) atTop := by
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hd : HasDerivAt sin (-1) (π : ℂ) := by
    simpa [cos_pi] using hasDerivAt_sin (π : ℂ)
  have hslope : Tendsto (fun z : ℂ ↦ (z - π)⁻¹ * (sin z - sin π)) (𝓝[≠] (π : ℂ)) (𝓝 (-1)) :=
    hasDerivAt_iff_tendsto_slope.mp hd
  have hne : ∀ᶠ z : ℂ in 𝓝[≠] (π : ℂ), sin z ≠ 0 := by
    refine (hslope.eventually_ne (b₂ := 0) (by norm_num)).mono fun z hz hsz ↦ hz ?_
    rw [hsz, sin_pi, sub_self, mul_zero]
  have hnorm_gt : Tendsto (fun z : ℂ ↦ ‖sin z‖) (𝓝[≠] (π : ℂ)) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, hne.mono fun z hz ↦ norm_pos_iff.mpr hz⟩
    have hc : ContinuousAt (fun z : ℂ ↦ ‖sin z‖) (π : ℂ) := continuous_sin.continuousAt.norm
    simpa [sin_pi] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hinv_top : Tendsto (fun z : ℂ ↦ ‖sin z‖⁻¹) (𝓝[≠] (π : ℂ)) atTop :=
    tendsto_inv_nhdsGT_zero.comp hnorm_gt
  have hnum_pos : 0 < ‖(π : ℂ) * cos π‖ := by
    rw [cos_pi, mul_neg_one, norm_neg, norm_pos_iff]
    exact hpi
  have hnum_lim : Tendsto (fun z : ℂ ↦ ‖z * cos z‖) (𝓝[≠] (π : ℂ)) (𝓝 ‖(π : ℂ) * cos π‖) :=
    (continuousAt_id.mul continuous_cos.continuousAt).norm.tendsto.mono_left nhdsWithin_le_nhds
  refine (Tendsto.pos_mul_atTop hnum_pos hnum_lim hinv_top).congr' ?_
  filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds hpi)] with z hz
  rw [mulCot_of_ne_zero hz, cot_eq_cos_div_sin, mul_div_assoc', norm_div, div_eq_mul_inv]

/-- Special-value evaluation of the unit tangent Mittag-Leffler series at $z = \pi / 4$:
`-2 * ∑' n : ℕ, (π / 4) ^ 2 / ((π / 4) ^ 2 - ((n + 1 / 2) * π) ^ 2) = π / 4`. -/
theorem tsum_tan_pi_div_four :
    -2 * ∑' n : ℕ, (π / 4 : ℂ) ^ 2 / ((π / 4 : ℂ) ^ 2 - (((n : ℂ) + 1 / 2) * π) ^ 2) =
      (π / 4 : ℂ) := by
  have haz : ∀ k : ℤ, (1 : ℂ) * (π / 4) ≠ (k + 1 / 2) * π := by
    intro k h
    have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    have h1 : (1 / 4 : ℂ) = k + 1 / 2 := by
      apply mul_right_cancel₀ hpi
      linear_combination h
    have h4 : (4 * k + 1 : ℤ) = 0 := by
      have h4C : ((4 * k + 1 : ℤ) : ℂ) = 0 := by
        push_cast
        linear_combination -4 * h1
      exact_mod_cast h4C
    omega
  have h := mul_tan_mul_eq_neg_two_div_mul_tsum one_ne_zero haz
  have htan : tan (1 * (π / 4 : ℂ)) = 1 := by
    rw [one_mul]
    have hreal : ((Real.tan (Real.pi / 4) : ℝ) : ℂ) = (1 : ℂ) := by
      rw [Real.tan_pi_div_four]
      norm_cast
    rwa [ofReal_tan, ofReal_div, ofReal_ofNat] at hreal
  rw [htan, mul_one, div_one] at h
  simp only [div_one] at h
  exact h.symm

end Complex

namespace Real

/-- Eighth-period real evaluation `(π / 4) * Real.tan (π / 4) = π / 4`. -/
theorem mul_tan_pi_div_four : (π / 4) * tan (π / 4) = π / 4 := by
  rw [tan_pi_div_four, mul_one]

end Real
