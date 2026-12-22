module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Machin-Like Arctangent Formulas and Gauss's Nine-Term Identity

This module develops elementary lower bounds for `Real.arctan`, the general predicate
`Real.IsMachinRelation` for finite integer linear combinations of `Real.arctan (1 / b)` equalling
`π / 4`, a unit-modulus complex phase criterion that avoids principal-argument branch cuts,
classical positive and negative Machin witnesses (Euler, Machin, Gauss's 3-term formula, and
non-vacuity witnesses), and Gauss's 9-term Machin-like identity. Note that the companion upper
bound `Real.arctan x < x` for `0 < x` is already provided by Mathlib as `Real.arctan_lt_self`.

## Main declarations

* `Real.div_one_add_sq_lt_arctan`, `Real.div_one_add_sq_le_arctan`: lower bounds
  `x / (1 + x ^ 2) < Real.arctan x` for `0 < x` (and `≤` for `0 ≤ x`).
* `Real.IsMachinRelation`, `Real.isMachinRelation_def`, `Real.isMachinRelation_iff`,
  `Real.IsMachinRelation.pos`, `Real.IsMachinRelation.sum_eq_pi_div_four`,
  `Real.IsMachinRelation.pi_eq_four_mul_sum`, `Real.isMachinRelation_comp_equiv_iff`:
  predicate for Machin-like arctangent formulas and its core API.
* `Real.complex_unitPhase_add_I_eq_exp_arctan`, `Real.eq_of_exp_I_mul_eq`,
  `Real.exp_I_mul_sum_arctan_one_div`, `Real.isMachinRelation_of_exp_eq`,
  `Real.isMachinRelation_of_unitPhase_prod_eq`: unit-modulus complex phase bridge turning
  Gaussian-integer factorizations into Machin-like identities without `Complex.arg` branch cuts.
* `Real.isMachinRelation_euler`, `Real.isMachinRelation_machin`,
  `Real.isMachinRelation_gauss_three`, `Real.not_isMachinRelation_single_half`,
  `Real.not_isMachinRelation_two_halves`: classical positive Machin identities and negative
  non-vacuity witnesses.
* `Real.gaussNineWeight`, `Real.gaussNineNode`, `Real.gaussNineNode_pos`,
  `Real.isMachinRelation_gaussNine`, `Real.pi_eq_four_mul_sum_gaussNineWeight_mul_arctan_one_div`,
  `Real.gauss_nine_term_arctan_eq_pi_div_four_iff`: Gauss's 9-term Machin-like formula and its
  leading-coefficient uniqueness equivalence.
-/

@[expose] public section

namespace Real

/-! ### Elementary arctangent lower bounds -/

/-- For `0 < x`, we have the strict lower bound `x / (1 + x ^ 2) < Real.arctan x`. -/
theorem div_one_add_sq_lt_arctan {x : ℝ} (hx : 0 < x) : x / (1 + x ^ 2) < arctan x := by
  let f : ℝ → ℝ := fun t ↦ arctan t - t / (1 + t ^ 2)
  have hcont : ContinuousOn f (Set.Ici 0) :=
    continuous_arctan.continuousOn.sub
      (continuousOn_id.div (continuousOn_const.add (continuousOn_id.pow 2)) fun _ _ ↦ by
        positivity)
  have hderiv : ∀ t ∈ interior (Set.Ici (0 : ℝ)), 0 < deriv f t := by
    intro t ht
    rw [interior_Ici] at ht
    have hden : 1 + t ^ 2 ≠ 0 := by positivity
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
      convert (hasDerivAt_id' t).mul (hasDerivAt_id' t) using 1
      · ext s; exact sq s
      · ring
    have hd1 : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * t) t := by
      simpa using hsq.const_add (1 : ℝ)
    have hd_div :
        HasDerivAt (fun s : ℝ ↦ s / (1 + s ^ 2)) ((1 - t ^ 2) / (1 + t ^ 2) ^ 2) t := by
      convert (hasDerivAt_id' t).div hd1 hden using 1
      ring
    have hdf : HasDerivAt f (2 * t ^ 2 / (1 + t ^ 2) ^ 2) t := by
      convert (hasDerivAt_arctan t).sub hd_div using 1
      field_simp; ring
    rw [hdf.deriv]
    have ht_pos : 0 < t := ht
    positivity
  have h0 : f 0 < f x :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) hcont hderiv Set.self_mem_Ici hx.le hx
  simp only [f, arctan_zero, zero_div, sub_zero, sub_pos] at h0
  exact h0

/-- For `0 ≤ x`, we have the lower bound `x / (1 + x ^ 2) ≤ Real.arctan x`. -/
theorem div_one_add_sq_le_arctan {x : ℝ} (hx : 0 ≤ x) : x / (1 + x ^ 2) ≤ arctan x := by
  rcases hx.eq_or_lt with rfl | hx
  · simp
  · exact (div_one_add_sq_lt_arctan hx).le

/-! ### Machin-like arctangent relations -/

section MachinRelation

variable {ι : Type*} [Fintype ι]

/-- A finite family of integer weights `a : ι → ℤ` and positive natural denominators
`b : ι → ℕ` forms a Machin-like relation if
`∑ i, (a i : ℝ) * arctan (1 / (b i : ℝ)) = π / 4`. -/
def IsMachinRelation (a : ι → ℤ) (b : ι → ℕ) : Prop :=
  (∀ i, 0 < b i) ∧ ∑ i, (a i : ℝ) * arctan (1 / (b i : ℝ)) = π / 4

/-- Definitional unfolding of `Real.IsMachinRelation`. -/
theorem isMachinRelation_def (a : ι → ℤ) (b : ι → ℕ) :
    IsMachinRelation a b ↔
      (∀ i, 0 < b i) ∧ ∑ i, (a i : ℝ) * arctan (1 / (b i : ℝ)) = π / 4 :=
  Iff.rfl

/-- `IsMachinRelation a b` holds iff all denominators `b i` are positive and the weighted
arctangent sum equals `π / 4`. -/
@[simp, grind =]
theorem isMachinRelation_iff {a : ι → ℤ} {b : ι → ℕ} :
    IsMachinRelation a b ↔
      (∀ i, 0 < b i) ∧ ∑ i, (a i : ℝ) * arctan (1 / (b i : ℝ)) = π / 4 :=
  Iff.rfl

/-- Every denominator in a Machin-like relation is strictly positive. -/
theorem IsMachinRelation.pos {a : ι → ℤ} {b : ι → ℕ} (h : IsMachinRelation a b) (i : ι) :
    0 < b i :=
  h.1 i

/-- The weighted arctangent sum of a Machin-like relation equals `π / 4`. -/
theorem IsMachinRelation.sum_eq_pi_div_four {a : ι → ℤ} {b : ι → ℕ}
    (h : IsMachinRelation a b) :
    ∑ i, (a i : ℝ) * arctan (1 / (b i : ℝ)) = π / 4 :=
  h.2

/-- A Machin-like relation expresses `π` as four times its weighted arctangent sum. -/
theorem IsMachinRelation.pi_eq_four_mul_sum {a : ι → ℤ} {b : ι → ℕ}
    (h : IsMachinRelation a b) :
    π = 4 * ∑ i, (a i : ℝ) * arctan (1 / (b i : ℝ)) := by
  linarith [h.2]

/-- `Real.IsMachinRelation` is invariant under reindexing by an equivalence. -/
theorem isMachinRelation_comp_equiv_iff {κ : Type*} [Fintype κ]
    (e : κ ≃ ι) (a : ι → ℤ) (b : ι → ℕ) :
    IsMachinRelation (a ∘ e) (b ∘ e) ↔ IsMachinRelation a b := by
  simp only [isMachinRelation_iff, Function.comp_apply]
  refine and_congr ⟨fun h i ↦ by simpa using h (e.symm i), fun h i ↦ h (e i)⟩ ?_
  have hsum : ∑ i : κ, (a (e i) : ℝ) * arctan (1 / (b (e i) : ℝ)) =
      ∑ i : ι, (a i : ℝ) * arctan (1 / (b i : ℝ)) :=
    Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
  rw [hsum]

end MachinRelation

/-! ### Unit-modulus complex phase criterion -/

private noncomputable def unitPhase (z : ℂ) : ℂ := z / (‖z‖ : ℂ)

private lemma unitPhase_ne_zero {z : ℂ} (hz : z ≠ 0) : unitPhase z ≠ 0 :=
  div_ne_zero hz (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))

private lemma unitPhase_mul (z w : ℂ) : unitPhase (z * w) = unitPhase z * unitPhase w := by
  simp only [unitPhase, norm_mul, Complex.ofReal_mul, mul_div_mul_comm]

private lemma unitPhase_one : unitPhase 1 = 1 := by simp [unitPhase]

private lemma unitPhase_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    unitPhase (∏ i ∈ s, f i) = ∏ i ∈ s, unitPhase (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [unitPhase_one]
  | @insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, unitPhase_mul, ih]

private lemma unitPhase_ofReal_pos {r : ℝ} (hr : 0 < r) : unitPhase (r : ℂ) = 1 := by
  simp [unitPhase, Complex.norm_real, abs_of_pos hr, hr.ne']

private lemma unitPhase_pow_nat (z : ℂ) (k : ℕ) :
    unitPhase (z ^ k) = (unitPhase z) ^ (k : ℤ) := by
  simp [unitPhase, norm_pow, div_pow, zpow_natCast]

private lemma unitPhase_conj {z : ℂ} (hz : z ≠ 0) :
    unitPhase (starRingEnd ℂ z) = (unitPhase z)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  rw [← unitPhase_mul, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  exact unitPhase_ofReal_pos (sq_pos_of_pos (norm_pos_iff.mpr hz))

private lemma unitPhase_conj_pow_nat {z : ℂ} (hz : z ≠ 0) (k : ℕ) :
    unitPhase (starRingEnd ℂ z ^ k) = (unitPhase z) ^ (-(k : ℤ)) := by
  rw [unitPhase_pow_nat, unitPhase_conj hz, inv_zpow']

/-- For any positive real `x`, the unit-modulus projection of `x + I` equals
`Complex.exp (Complex.I * Real.arctan (1 / x))`. -/
theorem complex_unitPhase_add_I_eq_exp_arctan {x : ℝ} (hx : 0 < x) :
    ((x : ℂ) + Complex.I) / (‖(x : ℂ) + Complex.I‖ : ℂ) =
      Complex.exp (Complex.I * arctan (1 / x)) := by
  have hnorm : ‖(x : ℂ) + Complex.I‖ = √(x ^ 2 + 1) := by
    rw [Complex.norm_def, Complex.normSq_apply]; simp [sq]
  have hsqrt : x * √(1 + (1 / x) ^ 2) = √(x ^ 2 + 1) := by
    have hmul : x ^ 2 * (1 + (1 / x) ^ 2) = x ^ 2 + 1 := by
      have hxne : x ≠ 0 := hx.ne'
      field_simp
    rw [← hmul, Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq hx.le]
  have hsqrt_ne : √(1 + (1 / x) ^ 2) ≠ 0 := by positivity
  have hx_ne : x ≠ 0 := hx.ne'
  rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    cos_arctan, sin_arctan, hnorm]
  apply Complex.ext
  · simp only [Complex.div_ofReal_re, Complex.add_re, Complex.ofReal_re, Complex.I_re, add_zero,
      Complex.mul_re, Complex.ofReal_im, Complex.I_im, mul_zero]
    rw [← hsqrt]; field_simp; ring
  · simp only [Complex.div_ofReal_im, Complex.add_im, Complex.ofReal_im, Complex.I_im, zero_add,
      Complex.mul_im, Complex.ofReal_re, Complex.I_re, mul_one, mul_zero, add_zero]
    rw [← hsqrt]; field_simp

/-- If `Complex.exp (Complex.I * x) = Complex.exp (Complex.I * y)` for real numbers `x, y`
satisfying `|x - y| < 2 * π`, then `x = y`. -/
theorem eq_of_exp_I_mul_eq {x y : ℝ}
    (h : Complex.exp (Complex.I * x) = Complex.exp (Complex.I * y)) (hxy : |x - y| < 2 * π) :
    x = y := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have him : x = y + k * (2 * π) := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using congrArg Complex.im hk
  have hdiff : x - y = k * (2 * π) := by linarith
  have hk_abs : |(k : ℝ)| < 1 := by
    rw [hdiff, abs_mul, abs_of_pos (by positivity : 0 < 2 * π)] at hxy
    have h2pi : 0 < 2 * π := by positivity
    nlinarith
  have hk_zero : k = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast hk_abs)
  subst hk_zero
  simpa using him

section PhaseCriteria

variable {ι : Type*} [Fintype ι] {a : ι → ℤ} {b : ι → ℕ}

/-- The complex exponential `exp (I * ∑ i, a i * arctan (1 / b i))` factors as the product of
unit-modulus projections `(((b i : ℂ) + I) / ‖(b i : ℂ) + I‖) ^ (a i)`. -/
theorem exp_I_mul_sum_arctan_one_div (hb : ∀ i, 0 < b i) :
    Complex.exp (Complex.I * ∑ i, (a i : ℝ) * arctan (1 / (b i : ℝ))) =
      ∏ i, (((b i : ℂ) + Complex.I) / (‖(b i : ℂ) + Complex.I‖ : ℂ)) ^ (a i) := by
  have hsum :
      Complex.I * ((∑ i, (a i : ℝ) * arctan (1 / (b i : ℝ)) : ℝ) : ℂ) =
        ∑ i, (a i : ℂ) * (Complex.I * (arctan (1 / (b i : ℝ)) : ℂ)) := by
    rw [Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Complex.ofReal_mul, Complex.ofReal_intCast]; ring
  rw [hsum, Complex.exp_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Complex.exp_intCast_mul, ← complex_unitPhase_add_I_eq_exp_arctan (Nat.cast_pos.mpr (hb i))]
  simp

/-- Complex-exponential criterion for `Real.IsMachinRelation`: if all denominators are positive,
the complex exponential of `I` times the weighted arctangent sum matches `exp (I * (π / 4))`,
and the sum lies within distance `2 * π` of `π / 4`, then `IsMachinRelation a b` holds. -/
theorem isMachinRelation_of_exp_eq (hb : ∀ i, 0 < b i)
    (hexp : Complex.exp (Complex.I * ∑ i, (a i : ℝ) * arctan (1 / (b i : ℝ))) =
      Complex.exp (Complex.I * (π / 4)))
    (hbound : |∑ i, (a i : ℝ) * arctan (1 / (b i : ℝ)) - π / 4| < 2 * π) :
    IsMachinRelation a b :=
  ⟨hb, eq_of_exp_I_mul_eq (by simpa using hexp) hbound⟩

/-- Unit-modulus product criterion for `Real.IsMachinRelation`: if all denominators are positive,
the product of normalized Gaussian integers
`(((b i : ℂ) + I) / ‖(b i : ℂ) + I‖) ^ (a i)` equals `exp (I * (π / 4))`, and
`∑ i, |a i| / b i < 7 * π / 4`, then `IsMachinRelation a b` holds. -/
theorem isMachinRelation_of_unitPhase_prod_eq (hb : ∀ i, 0 < b i)
    (hprod : ∏ i, (((b i : ℂ) + Complex.I) / (‖(b i : ℂ) + Complex.I‖ : ℂ)) ^ (a i) =
      Complex.exp (Complex.I * (π / 4)))
    (hsum : ∑ i, |(a i : ℝ)| / (b i : ℝ) < 7 * π / 4) :
    IsMachinRelation a b := by
  refine isMachinRelation_of_exp_eq hb (by rw [exp_I_mul_sum_arctan_one_div hb, hprod]) ?_
  have hle :
      |∑ i, (a i : ℝ) * arctan (1 / (b i : ℝ))| ≤ ∑ i, |(a i : ℝ)| / (b i : ℝ) := by
    calc
      |∑ i, (a i : ℝ) * arctan (1 / (b i : ℝ))|
          ≤ ∑ i, |(a i : ℝ) * arctan (1 / (b i : ℝ))| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i, |(a i : ℝ)| * |arctan (1 / (b i : ℝ))| :=
          Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
      _ ≤ ∑ i, |(a i : ℝ)| * (1 / (b i : ℝ)) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hbi : (0 : ℝ) < b i := Nat.cast_pos.mpr (hb i)
          have h1 : |arctan (1 / (b i : ℝ))| ≤ 1 / (b i : ℝ) := by
            simpa [abs_of_pos (one_div_pos.mpr hbi)] using
              abs_arctan_le_abs (x := 1 / (b i : ℝ))
          exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ = ∑ i, |(a i : ℝ)| / (b i : ℝ) := Finset.sum_congr rfl fun i _ ↦ by ring
  have htri := abs_sub (∑ i, (a i : ℝ) * arctan (1 / (b i : ℝ))) (π / 4)
  have hpi4 : |π / 4| = π / 4 := abs_of_pos (by positivity)
  linarith

end PhaseCriteria

/-! ### Phase algebra for Gaussian-integer factorizations -/

private noncomputable abbrev zeta8 : ℂ := Complex.exp (Complex.I * (π / 4))

private lemma zeta8_ne_zero : zeta8 ≠ 0 := Complex.exp_ne_zero _

private lemma zeta8_pow_eight : zeta8 ^ (8 : ℤ) = 1 := by
  change Complex.exp (Complex.I * ((π : ℂ) / 4)) ^ (8 : ℤ) = 1
  rw [← Complex.exp_intCast_mul]
  have harg : ((8 : ℤ) : ℂ) * (Complex.I * ((π : ℂ) / 4)) = 2 * π * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_two_pi_mul_I]

private lemma zeta8_zpow_one_add_eight_mul (t : ℤ) : zeta8 ^ (1 + 8 * t) = zeta8 := by
  rw [zpow_add₀ zeta8_ne_zero, zpow_one, zpow_mul, zeta8_pow_eight, one_zpow, mul_one]

private lemma unitPhase_one_add_I : unitPhase (1 + Complex.I) = zeta8 := by
  simpa [unitPhase, zeta8, arctan_one] using
    complex_unitPhase_add_I_eq_exp_arctan (x := 1) zero_lt_one

private lemma unitPhase_I : unitPhase Complex.I = zeta8 ^ (2 : ℤ) := by
  have harg : ((2 : ℤ) : ℂ) * (Complex.I * ((π : ℂ) / 4)) = π / 2 * Complex.I := by
    push_cast; ring
  simp only [unitPhase, Complex.norm_I, Complex.ofReal_one, div_one, zeta8]
  rw [← Complex.exp_intCast_mul, harg, Complex.exp_pi_div_two_mul_I]

private lemma unitPhase_neg_one : unitPhase (-1) = zeta8 ^ (4 : ℤ) := by
  have h4 : (4 : ℤ) = 2 + 2 := rfl
  rw [h4, zpow_add₀ zeta8_ne_zero, ← unitPhase_I, ← unitPhase_mul, Complex.I_mul_I]

private lemma unitPhase_neg_I : unitPhase (-Complex.I) = zeta8 ^ (6 : ℤ) := by
  have h6 : (6 : ℤ) = 4 + 2 := rfl
  rw [h6, zpow_add₀ zeta8_ne_zero, ← unitPhase_neg_one, ← unitPhase_I, ← unitPhase_mul]
  simp

private lemma unitPhase_mul_one_add_I {z : ℂ} {k : ℤ} (h : unitPhase z = zeta8 ^ k) :
    unitPhase (z * (1 + Complex.I)) = zeta8 ^ (k + 1) := by
  rw [unitPhase_mul, h, unitPhase_one_add_I, zpow_add_one₀ zeta8_ne_zero]

private def phaseUnit : Fin 8 → ℂ :=
  ![1, 1 + Complex.I, Complex.I, Complex.I * (1 + Complex.I),
    -1, (-1) * (1 + Complex.I), -Complex.I, (-Complex.I) * (1 + Complex.I)]

private lemma unitPhase_phaseUnit (q : Fin 8) :
    unitPhase (phaseUnit q) = zeta8 ^ (q.val : ℤ) := by
  fin_cases q
  · simp [phaseUnit, unitPhase_one]
  · simp [phaseUnit, unitPhase_one_add_I]
  · simp [phaseUnit, unitPhase_I]
  · exact unitPhase_mul_one_add_I unitPhase_I
  · simp [phaseUnit, unitPhase_neg_one]
  · exact unitPhase_mul_one_add_I unitPhase_neg_one
  · simp [phaseUnit, unitPhase_neg_I]
  · exact unitPhase_mul_one_add_I unitPhase_neg_I

private def signedPow (z : ℂ) (e : ℤ) : ℂ :=
  if 0 ≤ e then z ^ e.toNat else starRingEnd ℂ z ^ (-e).toNat

private lemma unitPhase_signedPow {z : ℂ} (hz : z ≠ 0) (e : ℤ) :
    unitPhase (signedPow z e) = (unitPhase z) ^ e := by
  unfold signedPow
  split_ifs with h
  · rw [unitPhase_pow_nat, Int.toNat_of_nonneg h]
  · have hneg : 0 ≤ -e := by omega
    rw [unitPhase_conj_pow_nat hz, Int.toNat_of_nonneg hneg, neg_neg]

private lemma unitPhase_of_signedPow_factor {m b : ℕ} {p : Fin m → ℂ}
    {q : Fin 8} {E : Fin m → ℤ} (hp : ∀ k, p k ≠ 0)
    (h : (b : ℂ) + Complex.I = phaseUnit q * ∏ k, signedPow (p k) (E k)) :
    unitPhase ((b : ℂ) + Complex.I) =
      zeta8 ^ (q.val : ℤ) * ∏ k, (unitPhase (p k)) ^ (E k) := by
  rw [h, unitPhase_mul, unitPhase_phaseUnit, unitPhase_prod]
  exact congrArg _ (Finset.prod_congr rfl fun k _ ↦ unitPhase_signedPow (hp k) (E k))

private lemma prod_zpow_eq_zpow_sum {ι : Type*} (s : Finset ι) {z : ℂ} (hz : z ≠ 0)
    (f : ι → ℤ) : ∏ i ∈ s, z ^ (f i) = z ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hz]

private lemma unitPhase_prod_eq_zeta8_of_factorization {ι : Type*} [Fintype ι] {m : ℕ}
    {a : ι → ℤ} {b : ι → ℕ} {p : Fin m → ℂ} {q : ι → Fin 8}
    {E : ι → Fin m → ℤ} {t : ℤ} (hp : ∀ k, p k ≠ 0)
    (hfac : ∀ i, (b i : ℂ) + Complex.I = phaseUnit (q i) * ∏ k, signedPow (p k) (E i k))
    (hq : ∑ i, a i * (q i).val = 1 + 8 * t)
    (hE : ∀ k, ∑ i, a i * E i k = 0) :
    ∏ i, (unitPhase ((b i : ℂ) + Complex.I)) ^ (a i) = zeta8 := by
  have hstep :
      ∏ i, (unitPhase ((b i : ℂ) + Complex.I)) ^ (a i) =
        (∏ i, zeta8 ^ (a i * (q i).val)) *
          ∏ k, ∏ i, (unitPhase (p k)) ^ (a i * E i k) := by
    calc
      ∏ i, (unitPhase ((b i : ℂ) + Complex.I)) ^ (a i)
          = ∏ i, (zeta8 ^ ((q i).val : ℤ) * ∏ k, (unitPhase (p k)) ^ (E i k)) ^ (a i) :=
              Finset.prod_congr rfl fun i _ ↦ by rw [unitPhase_of_signedPow_factor hp (hfac i)]
      _ = ∏ i, (zeta8 ^ (a i * (q i).val) * ∏ k, (unitPhase (p k)) ^ (a i * E i k)) := by
              refine Finset.prod_congr rfl fun i _ ↦ ?_
              rw [mul_zpow, ← zpow_mul, ← Finset.prod_zpow, mul_comm ((q i).val : ℤ)]
              exact congrArg _ (Finset.prod_congr rfl fun k _ ↦ by rw [← zpow_mul, mul_comm])
      _ = (∏ i, zeta8 ^ (a i * (q i).val)) *
            ∏ k, ∏ i, (unitPhase (p k)) ^ (a i * E i k) := by
              rw [Finset.prod_mul_distrib, Finset.prod_comm]
  rw [hstep, prod_zpow_eq_zpow_sum Finset.univ zeta8_ne_zero, hq,
    zeta8_zpow_one_add_eight_mul]
  have hprod_one : ∏ k, ∏ i, (unitPhase (p k)) ^ (a i * E i k) = 1 := by
    refine Finset.prod_eq_one fun k _ ↦ ?_
    rw [prod_zpow_eq_zpow_sum Finset.univ (unitPhase_ne_zero (hp k)), hE k, zpow_zero]
  rw [hprod_one, mul_one]

/-! ### Classical positive and negative Machin witnesses -/

/-- Euler's Machin-like formula: `arctan (1 / 2) + arctan (1 / 3) = π / 4`. -/
theorem isMachinRelation_euler : IsMachinRelation ![1, 1] ![2, 3] := by
  refine isMachinRelation_of_unitPhase_prod_eq (by decide) ?_ ?_
  · have halg : ((2 : ℂ) + Complex.I) * ((3 : ℂ) + Complex.I) =
        ((5 : ℝ) : ℂ) * (1 + Complex.I) := by
      apply Complex.ext <;> norm_num
    have hu := congrArg unitPhase halg
    rw [unitPhase_mul, unitPhase_mul, unitPhase_ofReal_pos (by norm_num), one_mul,
      unitPhase_one_add_I] at hu
    simpa [unitPhase, Fin.prod_univ_two] using hu
  · have hpi := pi_gt_three
    norm_num [Fin.sum_univ_two]
    linarith

/-- Machin's formula: `4 * arctan (1 / 5) - arctan (1 / 239) = π / 4`. -/
theorem isMachinRelation_machin : IsMachinRelation ![4, -1] ![5, 239] := by
  refine isMachinRelation_of_unitPhase_prod_eq (by decide) ?_ ?_
  · have halg : ((5 : ℂ) + Complex.I) ^ 4 =
        ((2 : ℝ) : ℂ) * (1 + Complex.I) * ((239 : ℂ) + Complex.I) := by
      apply Complex.ext <;> norm_num [pow_succ]
    have hu := congrArg unitPhase halg
    rw [unitPhase_pow_nat, unitPhase_mul, unitPhase_mul, unitPhase_ofReal_pos (by norm_num),
      one_mul, unitPhase_one_add_I] at hu
    have h239 : unitPhase ((239 : ℂ) + Complex.I) ≠ 0 :=
      unitPhase_ne_zero fun h ↦ absurd (congrArg Complex.im h) (by norm_num)
    have hres : (unitPhase ((5 : ℂ) + Complex.I)) ^ (4 : ℤ) *
        (unitPhase ((239 : ℂ) + Complex.I)) ^ (-1 : ℤ) = zeta8 := by
      have hu' : (unitPhase ((5 : ℂ) + Complex.I)) ^ (4 : ℤ) =
          zeta8 * unitPhase ((239 : ℂ) + Complex.I) := by simpa using hu
      rw [hu', zpow_neg_one, mul_inv_cancel_right₀ h239]
    simpa [unitPhase, Fin.prod_univ_two] using hres
  · have hpi := pi_gt_three
    norm_num [Fin.sum_univ_two]
    linarith

/-- Gauss's 3-term Machin-like formula:
`12 * arctan (1 / 18) + 8 * arctan (1 / 57) - 5 * arctan (1 / 239) = π / 4`. -/
theorem isMachinRelation_gauss_three : IsMachinRelation ![12, 8, -5] ![18, 57, 239] := by
  refine isMachinRelation_of_unitPhase_prod_eq (by decide) ?_ ?_
  · let p : Fin 2 → ℂ := ![2 + Complex.I, 3 + 2 * Complex.I]
    let q : Fin 3 → Fin 8 := ![2, 7, 3]
    let E : Fin 3 → Fin 2 → ℤ := ![ ![-2, -1], ![3, -1], ![0, -4] ]
    have hp : ∀ k : Fin 2, p k ≠ 0 := by
      intro k h
      fin_cases k <;> exact absurd (congrArg Complex.im h) (by norm_num [p])
    have hfac : ∀ i : Fin 3,
        ((![18, 57, 239] : Fin 3 → ℕ) i : ℂ) + Complex.I =
          phaseUnit (q i) * ∏ k, signedPow (p k) (E i k) := by
      intro i
      fin_cases i <;>
        exact Complex.ext
          (by norm_num [p, q, E, phaseUnit, signedPow, Fin.prod_univ_two, pow_succ])
          (by norm_num [p, q, E, phaseUnit, signedPow, Fin.prod_univ_two, pow_succ])
    exact unitPhase_prod_eq_zeta8_of_factorization (t := 8) hp hfac (by decide) (by decide)
  · have hpi := pi_gt_three
    norm_num [Fin.sum_univ_three]
    linarith

/-- Non-vacuity witness: the single term `arctan (1 / 2)` is strictly smaller than `π / 4`. -/
theorem not_isMachinRelation_single_half : ¬ IsMachinRelation ![1] ![2] := by
  rintro ⟨_, hsum⟩
  simp only [Fin.sum_univ_one, Matrix.cons_val_zero, Int.cast_one, one_mul, Nat.cast_ofNat] at hsum
  have hlt : arctan (1 / 2) < 1 / 2 := arctan_lt_self (by norm_num)
  have hpi := pi_gt_three
  linarith

/-- Non-vacuity witness on the nontrivial index type `Fin 2`:
`arctan (1 / 2) + arctan (1 / 2)` is strictly greater than `π / 4`. -/
theorem not_isMachinRelation_two_halves : ¬ IsMachinRelation ![1, 1] ![2, 2] := by
  rintro ⟨_, hsum⟩
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_one, one_mul,
    Nat.cast_ofNat] at hsum
  have hgt : (1 / 2 : ℝ) / (1 + (1 / 2 : ℝ) ^ 2) < arctan (1 / 2) :=
    div_one_add_sq_lt_arctan (by norm_num)
  have hpi := pi_lt_d2
  linarith

/-! ### Gauss's nine-term Machin-like formula -/

/-- The integer weights in Gauss's 9-term Machin-like formula for `π / 4`. -/
def gaussNineWeight : Fin 9 → ℤ :=
  ![2805, -398, 1950, 1850, 2021, 2097, 1484, 1389, 808]

/-- The positive integer denominators in Gauss's 9-term Machin-like formula for `π / 4`. -/
def gaussNineNode : Fin 9 → ℕ :=
  ![5257, 9466, 12943, 34208, 44179, 85353, 114669, 330182, 485298]

/-- Definitional unfolding of `Real.gaussNineWeight`. -/
theorem gaussNineWeight_def :
    gaussNineWeight = ![2805, -398, 1950, 1850, 2021, 2097, 1484, 1389, 808] :=
  rfl

/-- Definitional unfolding of `Real.gaussNineNode`. -/
theorem gaussNineNode_def :
    gaussNineNode = ![5257, 9466, 12943, 34208, 44179, 85353, 114669, 330182, 485298] :=
  rfl

/-- Leading weight of Gauss's 9-term Machin-like formula. -/
@[simp, grind =]
theorem gaussNineWeight_zero : gaussNineWeight 0 = 2805 := rfl

/-- Leading denominator of Gauss's 9-term Machin-like formula. -/
@[simp, grind =]
theorem gaussNineNode_zero : gaussNineNode 0 = 5257 := rfl

/-- Every denominator in Gauss's 9-term Machin-like formula is strictly positive. -/
theorem gaussNineNode_pos (n : Fin 9) : 0 < gaussNineNode n := by
  fin_cases n <;> decide

private def gaussNinePrimes : Fin 8 → ℂ :=
  ![2 + Complex.I, 3 + 2 * Complex.I, 4 + Complex.I, 5 + 2 * Complex.I,
    6 + Complex.I, 5 + 4 * Complex.I, 7 + 2 * Complex.I, 6 + 5 * Complex.I]

private lemma gaussNinePrimes_ne_zero (k : Fin 8) : gaussNinePrimes k ≠ 0 := by
  intro h
  fin_cases k <;> exact absurd (congrArg Complex.im h) (by norm_num [gaussNinePrimes])

private def gaussNinePhase : Fin 9 → Fin 8 := ![1, 2, 1, 2, 3, 7, 5, 4, 6]

private def gaussNineExp : Fin 9 → Fin 8 → ℤ :=
  ![ ![ 2, -1,  1,  0,  0, -1,  0, -1],
     ![ 0,  0,  0, -1, -3,  0,  0, -1],
     ![-4,  3,  0,  0,  0,  0,  0, -1],
     ![-1, -2,  1,  1,  0,  0, -2,  0],
     ![ 0, -3, -2, -1,  0,  0,  1,  0],
     ![-1,  1, -1,  0, -1,  2, -1,  0],
     ![ 0,  0,  1,  0,  1,  0,  2,  2],
     ![ 5,  1,  0,  1, -1, -1,  0,  1],
     ![-1,  4,  0, -2,  1,  0,  1,  0] ]

private lemma gaussNine_factor_eq (n : Fin 9) :
    (gaussNineNode n : ℂ) + Complex.I =
      phaseUnit (gaussNinePhase n) * ∏ k, signedPow (gaussNinePrimes k) (gaussNineExp n k) := by
  fin_cases n <;>
    exact Complex.ext
      (by norm_num [gaussNineNode, gaussNinePhase, gaussNineExp, gaussNinePrimes,
        phaseUnit, signedPow, Fin.prod_univ_eight, pow_succ])
      (by norm_num [gaussNineNode, gaussNinePhase, gaussNineExp, gaussNinePrimes,
        phaseUnit, signedPow, Fin.prod_univ_eight, pow_succ])

/-- Gauss's 9-term Machin-like formula:
`∑ n : Fin 9, gaussNineWeight n * arctan (1 / gaussNineNode n) = π / 4`. -/
theorem isMachinRelation_gaussNine : IsMachinRelation gaussNineWeight gaussNineNode := by
  refine isMachinRelation_of_unitPhase_prod_eq gaussNineNode_pos ?_ ?_
  · exact unitPhase_prod_eq_zeta8_of_factorization (t := 5778)
      gaussNinePrimes_ne_zero gaussNine_factor_eq (by decide) (by decide)
  · have hpi := pi_gt_three
    have hsum_lt_one :
        ∑ n : Fin 9, |(gaussNineWeight n : ℝ)| / (gaussNineNode n : ℝ) < 1 := by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, gaussNineWeight, gaussNineNode,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ, add_zero]
      norm_num
    linarith

/-- Explicit formula for `π` from Gauss's 9-term Machin-like identity. -/
theorem pi_eq_four_mul_sum_gaussNineWeight_mul_arctan_one_div :
    π = 4 * ∑ n : Fin 9, (gaussNineWeight n : ℝ) * arctan (1 / (gaussNineNode n : ℝ)) :=
  isMachinRelation_gaussNine.pi_eq_four_mul_sum

/-- In Gauss's 9-term Machin-like identity, the leading weight `α₀` multiplying
`arctan (1 / 5257)` equals `2805` iff the weighted sum equals `π / 4`. -/
theorem gauss_nine_term_arctan_eq_pi_div_four_iff (α₀ : ℝ) :
    (α₀ * arctan (1 / 5257) +
        ∑ n ∈ Finset.univ.erase (0 : Fin 9),
          (gaussNineWeight n : ℝ) * arctan (1 / (gaussNineNode n : ℝ)) = π / 4) ↔
      α₀ = 2805 := by
  have hbase := isMachinRelation_gaussNine.sum_eq_pi_div_four
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin 9))] at hbase
  simp only [gaussNineWeight_zero, gaussNineNode_zero, Int.cast_ofNat, Nat.cast_ofNat] at hbase
  have hpos : arctan (1 / 5257 : ℝ) ≠ 0 := (arctan_pos.mpr (by norm_num)).ne'
  constructor
  · intro h
    have hmul : α₀ * arctan (1 / 5257) = 2805 * arctan (1 / 5257) := by linarith
    exact mul_right_cancel₀ hpos hmul
  · rintro rfl
    exact hbase

end Real
