module

public import PaperLib.Analysis.Polynomial.RudinShapiro.DyadicSpectrum
public import PaperLib.Analysis.Polynomial.RudinShapiro.TransferOperator

/-!
# Dyadic Fourier Moment Recursion and Rodgers's Mixed-Moment Theorem

This module connects the Bombieri transfer operator on `Polynomial.TransferHilb a b` to the dyadic
Fourier mixed moments of the normalized Rudin–Shapiro unit-circle functions and proves Rodgers's
Mixed-Moment Theorem under standard Lean axioms:

1. **Dyadic Fourier mixed moments and Bombieri moment vectors**: defines `Polynomial.rsDyadicMoment`
   and assembles the frequency-indexed state vectors `Polynomial.rsMomentVec a b k` in
   `Polynomial.TransferHilb a b`, proving vanishing outside `Polynomial.rsFreqRange a b`, exact
   base-step values at `k = 0`, and the polynomial integral formula
   `Polynomial.evalBihomog_toBihomogCoeff_sliceOf_rsMomentVec`.
2. **Moment recursion and Rodgers's Mixed-Moment Theorem**: proves the linear iteration
   `Polynomial.rsMomentVec_succ` (`Φ_{k+1} = T_{a, b} Φ_k`) and `Polynomial.rsMomentVec_eq_pow`
   (`Φ_k = T_{a, b}^k Φ_0`), establishes off-diagonal and diagonal Hilbert-space convergence
   (`Polynomial.tendsto_rsMomentVec_of_ne`, `Polynomial.tendsto_rsMomentVec_diag`) via
   `LinearMap.tendsto_iterate_contraction_zero`, and deduces Rodgers's Mixed-Moment Theorem for
   both `Polynomial.rudinShapiroNormP` and `Polynomial.rudinShapiroNormQ` together with their
   `Real.circleAverage` forms.

## Main declarations

- `Polynomial.rsDyadicMoment`, `Polynomial.rsDyadicMoment_def`,
  `Polynomial.rsDyadicMoment_eq_zero_of_not_mem_rsFreqRange`, `Polynomial.rsDyadicMoment_zero_zero`,
  `Polynomial.rsMomentVec`, `Polynomial.rsMomentVec_def`, `Polynomial.sliceOf_rsMomentVec`,
  `Polynomial.evalBihomog_toBihomogCoeff_sliceOf_rsMomentVec`.
- `Polynomial.rsMomentVec_succ`, `Polynomial.rsMomentVec_eq_pow`,
  `Polynomial.inner_rsInvTransferVec_rsMomentVec_zero`.
- `Polynomial.tendsto_rsMomentVec_of_ne`, `Polynomial.tendsto_rsMomentVec_diag`,
  `Polynomial.tendsto_circleAverage_rudinShapiroNormP_pow_mul_conj`,
  `Polynomial.tendsto_circleAverage_rudinShapiroNormQ_pow_mul_conj`,
  `Polynomial.tendsto_realCircleAverage_rudinShapiroP_pow_mul_conj`,
  `Polynomial.tendsto_realCircleAverage_rudinShapiroQ_pow_mul_conj`.

## References

* Tamás Erdélyi, *Improved results on the oscillation of the modulus of the Rudin-Shapiro
  polynomials on the unit circle*, arXiv:1802.02906 (2018) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open scoped Polynomial Real InnerProductSpace

namespace Polynomial

/-! ### Dyadic Fourier moment vectors and Rodgers's Mixed-Moment Theorem -/

section RodgersMoments

/-- Dyadic Fourier mixed-moment integral
`(2π)⁻¹ ∫₀^{2π} e^{-i ℓ 2^k t} u_k(t)^i v_k(t)^{a-i} \overline{u_k(t)}^j \overline{v_k(t)}^{b-j}`
for bidegree `(a, b)`. -/
def rsDyadicMoment (a b k : ℕ) (ℓ : ℤ) (i j : ℕ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ *
    ∫ t in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (-Complex.I * ((ℓ : ℂ) * (2 ^ k : ℂ)) * (t : ℂ)) *
        (rudinShapiroNormP k t) ^ i * (rudinShapiroNormQ k t) ^ (a - i) *
        (starRingEnd ℂ (rudinShapiroNormP k t)) ^ j *
        (starRingEnd ℂ (rudinShapiroNormQ k t)) ^ (b - j)

/-- Unfolding equation for `Polynomial.rsDyadicMoment`. -/
theorem rsDyadicMoment_def (a b k : ℕ) (ℓ : ℤ) (i j : ℕ) :
    rsDyadicMoment a b k ℓ i j =
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ t in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (-Complex.I * ((ℓ : ℂ) * (2 ^ k : ℂ)) * (t : ℂ)) *
            (rudinShapiroNormP k t) ^ i * (rudinShapiroNormQ k t) ^ (a - i) *
            (starRingEnd ℂ (rudinShapiroNormP k t)) ^ j *
            (starRingEnd ℂ (rudinShapiroNormQ k t)) ^ (b - j) := by rfl

/-- Dyadic Fourier vanishing outside `Polynomial.rsFreqRange a b`. -/
theorem rsDyadicMoment_eq_zero_of_not_mem_rsFreqRange {a b k i j : ℕ} (hi : i ≤ a) (hj : j ≤ b)
    {ℓ : ℤ} (hℓ : ℓ ∉ rsFreqRange a b) : rsDyadicMoment a b k ℓ i j = 0 := by
  rw [rsDyadicMoment_def,
    integral_exp_neg_mul_rudinShapiroNorm_eq_zero_of_not_mem_Icc hi hj
      (by rw [mem_rsFreqRange] at hℓ; omega),
    mul_zero]

/-- At `k = 0` and `ℓ = 0`, every dyadic moment with `i ≤ a` and `j ≤ b` equals `2^{-(a+b)/2}`. -/
theorem rsDyadicMoment_zero_zero {a b i j : ℕ} (hi : i ≤ a) (hj : j ≤ b) :
    rsDyadicMoment a b 0 0 i j = ((√2 : ℂ) ^ (a + b))⁻¹ := by
  have h2pi_ne : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  rw [rsDyadicMoment_def]
  have hconst : (fun t : ℝ ↦
      Complex.exp (-Complex.I * (((0 : ℤ) : ℂ) * (2 ^ 0 : ℂ)) * (t : ℂ)) *
        (rudinShapiroNormP 0 t) ^ i * (rudinShapiroNormQ 0 t) ^ (a - i) *
        (starRingEnd ℂ (rudinShapiroNormP 0 t)) ^ j *
        (starRingEnd ℂ (rudinShapiroNormQ 0 t)) ^ (b - j)) =
      fun _ ↦ ((√2 : ℂ) ^ (a + b))⁻¹ := by
    ext t
    simp only [Int.cast_zero, zero_mul, mul_zero, Complex.exp_zero, one_mul,
      rudinShapiroNormP_zero, rudinShapiroNormQ_zero, one_div, map_inv₀, Complex.conj_ofReal,
      inv_pow, ← mul_inv, ← pow_add]
    congr 2; omega
  rw [hconst, intervalIntegral.integral_const, sub_zero, Complex.real_smul]
  push_cast; rw [← mul_assoc, inv_mul_cancel₀ h2pi_ne, one_mul]

/-- The `k`-th dyadic Fourier moment vector `Φ_k ∈ TransferHilb a b` in Bombieri-orthonormalized
coordinates. -/
def rsMomentVec (a b k : ℕ) : TransferHilb a b :=
  ofSlices a b fun ℓ ↦
    WithLp.toLp 2 fun p ↦ (bombieriWeight a b p : ℂ) * rsDyadicMoment a b k ℓ p.1.val p.2.val

/-- Unfolding equation for `Polynomial.rsMomentVec`. -/
theorem rsMomentVec_def (a b k : ℕ) :
    rsMomentVec a b k =
      ofSlices a b fun ℓ ↦
        WithLp.toLp 2 fun p ↦
          (bombieriWeight a b p : ℂ) * rsDyadicMoment a b k ℓ p.1.val p.2.val := by rfl

/-- Frequency slices of `Polynomial.rsMomentVec`. -/
theorem sliceOf_rsMomentVec (a b k : ℕ) (ℓ : ℤ) :
    sliceOf a b (rsMomentVec a b k) ℓ =
      WithLp.toLp 2 fun p ↦
          (bombieriWeight a b p : ℂ) * rsDyadicMoment a b k ℓ p.1.val p.2.val := by
  rw [rsMomentVec_def, sliceOf_ofSlices]
  split_ifs with hℓ
  · rfl
  · ext p
    simp [rsDyadicMoment_eq_zero_of_not_mem_rsFreqRange (Nat.lt_succ_iff.mp p.1.isLt)
      (Nat.lt_succ_iff.mp p.2.isLt) hℓ]

private lemma integral_mul_add_pow_mul_add_pow {a b : ℕ} (e f₁ g₁ f₂ g₂ : ℝ → ℂ)
    (he : Continuous e) (hf₁ : Continuous f₁) (hg₁ : Continuous g₁)
    (hf₂ : Continuous f₂) (hg₂ : Continuous g₂) :
    (2 * Real.pi : ℂ)⁻¹ *
        ∫ t in (0 : ℝ)..(2 * Real.pi), e t * (f₁ t + g₁ t) ^ a * (f₂ t + g₂ t) ^ b =
      ∑ i : Fin (a + 1), ∑ j : Fin (b + 1), (a.choose i.val : ℂ) * (b.choose j.val : ℂ) *
        ((2 * Real.pi : ℂ)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
          e t * f₁ t ^ i.val * g₁ t ^ (a - i.val) * f₂ t ^ j.val * g₂ t ^ (b - j.val)) := by
  let F : Fin (a + 1) → Fin (b + 1) → ℝ → ℂ := fun i j t ↦
    (a.choose i.val : ℂ) * (b.choose j.val : ℂ) *
      (e t * f₁ t ^ i.val * g₁ t ^ (a - i.val) * f₂ t ^ j.val * g₂ t ^ (b - j.val))
  have hFcont : ∀ i j, Continuous (F i j) := fun i j ↦ by dsimp only [F]; fun_prop
  have hexp : ∀ t : ℝ, e t * (f₁ t + g₁ t) ^ a * (f₂ t + g₂ t) ^ b = ∑ i, ∑ j, F i j t := fun t ↦ by
    rw [mul_assoc, add_pow, add_pow, ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range,
      Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by simp only [F]; ring
  simp_rw [hexp]
  rw [intervalIntegral.integral_finsetSum (s := Finset.univ)
      (f := fun i t ↦ ∑ j : Fin (b + 1), F i j t)
      (fun i _ ↦
        (continuous_finsetSum _ fun j _ ↦ hFcont i j).intervalIntegrable 0 (2 * Real.pi)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [intervalIntegral.integral_finsetSum (s := Finset.univ) (f := fun j t ↦ F i j t)
      (fun j _ ↦ (hFcont i j).intervalIntegrable 0 (2 * Real.pi)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [F, intervalIntegral.integral_const_mul]; ring

/-- Polynomial evaluation of `Polynomial.rsMomentVec a b k` at frequency `ℓ`. -/
theorem evalBihomog_toBihomogCoeff_sliceOf_rsMomentVec (a b k : ℕ) (ℓ : ℤ) (u v u' v' : ℂ) :
    evalBihomog a b (toBihomogCoeff a b (sliceOf a b (rsMomentVec a b k) ℓ)) u v u' v' =
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ t in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (-Complex.I * ((ℓ : ℂ) * (2 ^ k : ℂ)) * (t : ℂ)) *
            (u * rudinShapiroNormP k t + v * rudinShapiroNormQ k t) ^ a *
            (u' * starRingEnd ℂ (rudinShapiroNormP k t) +
              v' * starRingEnd ℂ (rudinShapiroNormQ k t)) ^ b := by
  have hP := continuous_rudinShapiroNormP k; have hQ := continuous_rudinShapiroNormQ k
  rw [integral_mul_add_pow_mul_add_pow _ _ _ _ _ (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop) (by fun_prop), evalBihomog_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hint : ∫ t in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (-Complex.I * ((ℓ : ℂ) * (2 ^ k : ℂ)) * (t : ℂ)) *
        (u * rudinShapiroNormP k t) ^ i.val * (v * rudinShapiroNormQ k t) ^ (a - i.val) *
        (u' * starRingEnd ℂ (rudinShapiroNormP k t)) ^ j.val *
        (v' * starRingEnd ℂ (rudinShapiroNormQ k t)) ^ (b - j.val) =
      u ^ i.val * v ^ (a - i.val) * u' ^ j.val * v' ^ (b - j.val) *
        ∫ t in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (-Complex.I * ((ℓ : ℂ) * (2 ^ k : ℂ)) * (t : ℂ)) *
            (rudinShapiroNormP k t) ^ i.val * (rudinShapiroNormQ k t) ^ (a - i.val) *
            (starRingEnd ℂ (rudinShapiroNormP k t)) ^ j.val *
            (starRingEnd ℂ (rudinShapiroNormQ k t)) ^ (b - j.val) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ ↦ by simp only [mul_pow]; ring
  have hsq : (bombieriWeight a b (i, j) : ℂ) * (bombieriWeight a b (i, j) : ℂ) =
      (a.choose i.val : ℂ) * (b.choose j.val : ℂ) := by
    rw [← sq]; exact_mod_cast (bombieriWeight_sq a b (i, j)).trans (Nat.cast_mul _ _)
  rw [hint, toBihomogCoeff_apply, sliceOf_rsMomentVec, WithLp.ofLp_toLp, rsDyadicMoment_def]
  linear_combination (2 * Real.pi : ℂ)⁻¹ * u ^ i.val * v ^ (a - i.val) * u' ^ j.val * v' ^ (b -
      j.val) *
    (∫ t in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (-Complex.I * ((ℓ : ℂ) * (2 ^ k : ℂ)) * (t : ℂ)) *
        (rudinShapiroNormP k t) ^ i.val * (rudinShapiroNormQ k t) ^ (a - i.val) *
        (starRingEnd ℂ (rudinShapiroNormP k t)) ^ j.val *
        (starRingEnd ℂ (rudinShapiroNormQ k t)) ^ (b - j.val)) * hsq

/-- Moment recursion: `Φ_{k + 1} = T_{a, b} Φ_k` for all `a, b, k : ℕ`. -/
theorem rsMomentVec_succ (a b k : ℕ) :
    rsMomentVec a b (k + 1) = rsTransferOp a b (rsMomentVec a b k) := by
  refine transferHilb_ext_sliceOf fun ℓ _ ↦ toBihomogCoeff_injective a b <|
    sub_eq_zero.mp <| evalBihomog_eq_zero_iff.mp fun u v u' v' ↦ ?_
  have hP := continuous_rudinShapiroNormP k; have hQ := continuous_rudinShapiroNormQ k
  rw [evalBihomog_sub, sub_eq_zero, evalBihomog_toBihomogCoeff_sliceOf_rsMomentVec,
    sliceOf_rsTransferOp, evalBihomog_toBihomogCoeff_walshBihomogOp]
  let u₁ := (u + v) / (√2 : ℂ); let v₁ := (u - v) / (√2 : ℂ)
  let u₂ := (u' + v') / (√2 : ℂ); let v₂ := (u' - v') / (√2 : ℂ)
  have hstep : (fun t : ℝ ↦
      Complex.exp (-Complex.I * ((ℓ : ℂ) * (2 ^ (k + 1) : ℂ)) * (t : ℂ)) *
        (u * rudinShapiroNormP (k + 1) t + v * rudinShapiroNormQ (k + 1) t) ^ a *
        (u' * starRingEnd ℂ (rudinShapiroNormP (k + 1) t) +
          v' * starRingEnd ℂ (rudinShapiroNormQ (k + 1) t)) ^ b) =
      fun t : ℝ ↦
        Complex.exp (-Complex.I * ((ℓ : ℂ) * (2 ^ (k + 1) : ℂ)) * (t : ℂ)) *
          (u₁ * rudinShapiroNormP k t +
            v₁ * Complex.exp (Complex.I * (2 ^ k : ℂ) * (t : ℂ)) * rudinShapiroNormQ k t) ^ a *
          (u₂ * starRingEnd ℂ (rudinShapiroNormP k t) +
            v₂ * Complex.exp (-Complex.I * (2 ^ k : ℂ) * (t : ℂ)) *
              starRingEnd ℂ (rudinShapiroNormQ k t)) ^ b := by
    ext t
    have h1 : u * rudinShapiroNormP (k + 1) t + v * rudinShapiroNormQ (k + 1) t =
        u₁ * rudinShapiroNormP k t +
          v₁ * Complex.exp (Complex.I * (2 ^ k : ℂ) * (t : ℂ)) * rudinShapiroNormQ k t := by
      simp only [u₁, v₁, rudinShapiroNormP_succ, rudinShapiroNormQ_succ]; ring
    have h2 : u' * starRingEnd ℂ (rudinShapiroNormP (k + 1) t) +
          v' * starRingEnd ℂ (rudinShapiroNormQ (k + 1) t) =
        u₂ * starRingEnd ℂ (rudinShapiroNormP k t) +
          v₂ * Complex.exp (-Complex.I * (2 ^ k : ℂ) * (t : ℂ)) *
            starRingEnd ℂ (rudinShapiroNormQ k t) := by
      simp only [u₂, v₂, rudinShapiroNormP_succ, rudinShapiroNormQ_succ, map_div₀, map_add,
        map_sub, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I, map_pow,
        map_ofNat]; ring
    rw [h1, h2]
  rw [hstep, integral_mul_add_pow_mul_add_pow _ _ _ _ _ (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop) (by fun_prop), evalBihomog_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hint : (2 * Real.pi : ℂ)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (-Complex.I * ((ℓ : ℂ) * (2 ^ (k + 1) : ℂ)) * (t : ℂ)) *
        (u₁ * rudinShapiroNormP k t) ^ i.val *
        (v₁ * Complex.exp (Complex.I * (2 ^ k : ℂ) * (t : ℂ)) *
          rudinShapiroNormQ k t) ^ (a - i.val) *
        (u₂ * starRingEnd ℂ (rudinShapiroNormP k t)) ^ j.val *
        (v₂ * Complex.exp (-Complex.I * (2 ^ k : ℂ) * (t : ℂ)) *
          starRingEnd ℂ (rudinShapiroNormQ k t)) ^ (b - j.val) =
      u₁ ^ i.val * v₁ ^ (a - i.val) * u₂ ^ j.val * v₂ ^ (b - j.val) *
        rsDyadicMoment a b k (2 * ℓ - rsWeight a b (i, j)) i.val j.val := by
    rw [rsDyadicMoment_def, mul_left_comm (u₁ ^ i.val * v₁ ^ (a -
        i.val) * u₂ ^ j.val * v₂ ^ (b - j.val))]
    congr 1; rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hexp : Complex.exp (-Complex.I * ((ℓ : ℂ) * (2 ^ (k + 1) : ℂ)) * (t : ℂ)) *
          (Complex.exp (Complex.I * (2 ^ k : ℂ) * (t : ℂ)) ^ (a - i.val) *
            Complex.exp (-Complex.I * (2 ^ k : ℂ) * (t : ℂ)) ^ (b - j.val)) =
        Complex.exp (-Complex.I * (((2 * ℓ - rsWeight a b (i, j) : ℤ) : ℂ) * (2 ^ k : ℂ)) *
          (t : ℂ)) := by
      rw [← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, ← Complex.exp_add, ←
          Complex.exp_add]
      congr 1; rw [rsWeight_def, pow_succ]; push_cast; ring
    simp only [mul_pow]
    linear_combination u₁ ^ i.val * v₁ ^ (a - i.val) * u₂ ^ j.val * v₂ ^ (b - j.val) *
      (rudinShapiroNormP k t) ^ i.val * (rudinShapiroNormQ k t) ^ (a - i.val) *
      (starRingEnd ℂ (rudinShapiroNormP k t)) ^ j.val *
      (starRingEnd ℂ (rudinShapiroNormQ k t)) ^ (b - j.val) * hexp
  have hpick : (∑ r ∈ rsFreqRange a b,
      (projWeight a b r (sliceOf a b (rsMomentVec a b k) (2 * ℓ - r))).ofLp (i, j)) =
      (bombieriWeight a b (i, j) : ℂ) *
        rsDyadicMoment a b k (2 * ℓ - rsWeight a b (i, j)) i.val j.val := by
    rw [Finset.sum_eq_single (rsWeight a b (i, j))
      (fun r _ hr ↦ by simp [projWeight_ofLp, hr.symm])
      (fun h ↦ (h (rsWeight_mem_rsFreqRange a b (i, j))).elim)]
    simp only [projWeight_ofLp, ↓reduceIte, sliceOf_rsMomentVec]
  have hsq : (bombieriWeight a b (i, j) : ℂ) * (bombieriWeight a b (i, j) : ℂ) =
      (a.choose i.val : ℂ) * (b.choose j.val : ℂ) := by
    rw [← sq]; exact_mod_cast (bombieriWeight_sq a b (i, j)).trans (Nat.cast_mul _ _)
  rw [hint, toBihomogCoeff_apply, WithLp.ofLp_sum, Finset.sum_apply, hpick]
  change (a.choose i.val : ℂ) * (b.choose j.val : ℂ) * _ =
    (bombieriWeight a b (i, j) : ℂ) * ((bombieriWeight a b (i, j) : ℂ) * _) *
      u₁ ^ i.val * v₁ ^ (a - i.val) * u₂ ^ j.val * v₂ ^ (b - j.val)
  linear_combination -u₁ ^ i.val * v₁ ^ (a - i.val) * u₂ ^ j.val * v₂ ^ (b - j.val) *
    rsDyadicMoment a b k (2 * ℓ - rsWeight a b (i, j)) i.val j.val * hsq

/-- Closed-form iterate identity `Φ_k = T_{a, b}^k Φ_0`. -/
theorem rsMomentVec_eq_pow (a b k : ℕ) :
    rsMomentVec a b k = (rsTransferOp a b ^ k) (rsMomentVec a b 0) := by
  induction k with
  | zero => simp
  | succ k ih => rw [rsMomentVec_succ, ih, pow_succ', mul_apply_eq_comp]

/-- The Bombieri inner product `⟪E_a, Φ_0⟫` equals `1`. -/
theorem inner_rsInvTransferVec_rsMomentVec_zero (a : ℕ) :
    ⟪rsInvTransferVec a, rsMomentVec a a 0⟫_ℂ = 1 := by
  rw [inner_transferHilb_eq_sum_sliceOf,
    Finset.sum_eq_single (0 : ℤ)
      (fun ℓ _ hℓ ↦ by simp [sliceOf_rsInvTransferVec, hℓ])
      (fun h0 ↦ (h0 (zero_mem_rsFreqRange a a)).elim),
    PiLp.inner_apply, Fintype.sum_prod_type]
  have hsq : ((√2 : ℂ) ^ (a + a)) = (2 : ℂ) ^ a := by
    rw [← two_mul, pow_mul]
    have h2 : (√2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    rw [h2]
  have h2a_ne : (2 : ℂ) ^ a ≠ 0 := pow_ne_zero a two_ne_zero
  calc ∑ i : Fin (a + 1), ∑ j : Fin (a + 1),
        ⟪(sliceOf a a (rsInvTransferVec a) 0).ofLp (i, j),
          (sliceOf a a (rsMomentVec a a 0) 0).ofLp (i, j)⟫_ℂ
      = ∑ i : Fin (a + 1), (a.choose i.val : ℂ) * ((2 : ℂ) ^ a)⁻¹ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_eq_single i
          (fun j _ hji ↦ by
            simp only [sliceOf_rsInvTransferVec, ↓reduceIte, WithLp.ofLp_toLp,
              hji.symm, inner_zero_left])
          (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
        simp only [sliceOf_rsInvTransferVec, sliceOf_rsMomentVec, ↓reduceIte, WithLp.ofLp_toLp,
          bombieriWeight_diag, rsDyadicMoment_zero_zero (Nat.lt_succ_iff.mp i.isLt)
            (Nat.lt_succ_iff.mp i.isLt), hsq, RCLike.inner_apply', map_one, one_mul,
          Complex.ofReal_natCast]
    _ = (∑ i ∈ Finset.range (a + 1), (a.choose i : ℂ)) * ((2 : ℂ) ^ a)⁻¹ := by
        rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun i ↦ (a.choose i : ℂ))]
    _ = 1 := by
        have hsum : ∑ i ∈ Finset.range (a + 1), (a.choose i : ℂ) = (2 : ℂ) ^ a := by
          exact_mod_cast Nat.sum_range_choose a
        rw [hsum, mul_inv_cancel₀ h2a_ne]

private lemma inner_fixed_contraction_eq_zero {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] (T : W →ₗ[ℂ] W) (hT : ∀ x, ‖T x‖ ≤ ‖x‖) {e w : W}
    (he : T e = e) (hw : ⟪e, w⟫_ℂ = 0) : ⟪e, T w⟫_ℂ = 0 := by
  have hle : ∀ c : ℂ, 2 * (starRingEnd ℂ c * ⟪e, T w⟫_ℂ).re ≤ ‖w‖ ^ 2 - ‖T w‖ ^ 2 := fun c ↦ by
    have hnorm : ‖T (c • e + w)‖ ^ 2 ≤ ‖c • e + w‖ ^ 2 := by
      have h := hT (c • e + w); nlinarith [norm_nonneg (T (c • e + w)), norm_nonneg (c • e + w)]
    rw [map_add, map_smul, he, norm_add_sq (𝕜 := ℂ) (c • e) (T w),
      norm_add_sq (𝕜 := ℂ) (c • e) w, inner_smul_left, inner_smul_left, hw, mul_zero] at hnorm
    simp only [RCLike.re_to_complex, Complex.zero_re, mul_zero, add_zero] at hnorm
    linarith
  by_contra hne
  set z : ℂ := ⟪e, T w⟫_ℂ
  have hzpos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  let t : ℝ := (‖w‖ ^ 2 - ‖T w‖ ^ 2 + 1) / (2 * ‖z‖ ^ 2)
  have ht := hle ((t : ℂ) * z)
  have hre : (starRingEnd ℂ ((t : ℂ) * z) * z).re = t * ‖z‖ ^ 2 := by
    rw [map_mul, Complex.conj_ofReal, mul_assoc, mul_comm (starRingEnd ℂ z) z,
      Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hre] at ht
  have hmul : 2 * (t * ‖z‖ ^ 2) = ‖w‖ ^ 2 - ‖T w‖ ^ 2 + 1 := by
    dsimp only [t]; field_simp [hzpos.ne']
  linarith

/-- Off-diagonal convergence of the dyadic Fourier moment vectors: when `a ≠ b`,
`Polynomial.rsMomentVec a b k → 0` as `k → ∞`. -/
theorem tendsto_rsMomentVec_of_ne {a b : ℕ} (hab : a ≠ b) :
    Filter.Tendsto (rsMomentVec a b) Filter.atTop (nhds 0) := by
  have hpow : rsMomentVec a b = fun k ↦ (rsTransferOp a b ^ k) (rsMomentVec a b 0) := by
    ext k; rw [rsMomentVec_eq_pow]
  rw [hpow]
  exact LinearMap.tendsto_iterate_contraction_zero (rsTransferOp a b) (norm_rsTransferOp_le a b)
    (fun lam hlam x hx heig ↦ hx (rsTransferOp_eq_zero_of_eigen_ne hab hlam heig))
    (rsMomentVec a b 0)

/-- Diagonal convergence of the dyadic Fourier moment vectors:
`Polynomial.rsMomentVec a a k → (a + 1)⁻¹ • rsInvTransferVec a` as `k → ∞`. -/
theorem tendsto_rsMomentVec_diag (a : ℕ) :
    Filter.Tendsto (rsMomentVec a a) Filter.atTop
      (nhds (((a + 1 : ℂ)⁻¹) • rsInvTransferVec a)) := by
  let e : TransferHilb a a := rsInvTransferVec a; let c₀ : ℂ := (a + 1 : ℂ)⁻¹
  have ha1 : (a + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero a
  have he_fix := rsTransferOp_rsInvTransferVec a; have he_inner := inner_self_rsInvTransferVec a
  have hproj_id : ∀ x : TransferHilb a a, ⟪e, x - (c₀ * ⟪e, x⟫_ℂ) • e⟫_ℂ = 0 := fun x ↦ by
    rw [inner_sub_right, inner_smul_right, he_inner]
    simp only [c₀, mul_comm _ ⟪e, x⟫_ℂ, mul_assoc, inv_mul_cancel₀ ha1, mul_one, sub_self]
  let P : TransferHilb a a →ₗ[ℂ] TransferHilb a a :=
    { toFun := fun x ↦ (c₀ * ⟪e, x⟫_ℂ) • e
      map_add' := fun x y ↦ by rw [inner_add_right, mul_add, add_smul]
      map_smul' := fun c x ↦ by
        simp only [inner_smul_right, RingHom.id_apply, mul_left_comm c₀ c, mul_smul] }
  let S : TransferHilb a a →ₗ[ℂ] TransferHilb a a := (rsTransferOp a a).comp (LinearMap.id - P)
  have hS_contr : ∀ x : TransferHilb a a, ‖S x‖ ≤ ‖x‖ := fun x ↦ by
    refine (norm_rsTransferOp_le a a (x - P x)).trans ?_
    have horth : ⟪P x, x - P x⟫_ℂ = 0 := by
      simp only [P, LinearMap.coe_mk, AddHom.coe_mk, inner_smul_left, hproj_id x, mul_zero]
    have hpyth := norm_add_sq (𝕜 := ℂ) (P x) (x - P x)
    rw [add_sub_cancel, horth, map_zero, mul_zero, add_zero] at hpyth
    nlinarith [sq_nonneg ‖P x‖, norm_nonneg (x - P x), norm_nonneg x]
  have hS_orth : ∀ x : TransferHilb a a, ⟪e, S x⟫_ℂ = 0 := fun x ↦
    inner_fixed_contraction_eq_zero (rsTransferOp a a) (norm_rsTransferOp_le a a) he_fix
      (hproj_id x)
  have hS_eig : ∀ (lam : ℂ), ‖lam‖ = 1 → ∀ x : TransferHilb a a, x ≠ 0 → S x ≠ lam • x := by
    intro lam hlam x hx heig
    have hlam_ne : lam ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hlam; norm_num at hlam
    have hinner0 : ⟪e, x⟫_ℂ = 0 :=
      (mul_eq_zero.mp (by simpa only [heig, inner_smul_right] using hS_orth x)).resolve_left hlam_ne
    have hPx : P x = 0 := by simp [P, hinner0]
    obtain ⟨c, hxc, _⟩ := rsTransferOp_eigen_diag hlam (by
      simpa only [S, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, hPx,
        sub_zero] using heig)
    rw [hxc, inner_smul_right, he_inner] at hinner0
    exact hx (by rw [hxc, (mul_eq_zero.mp hinner0).resolve_right ha1, zero_smul])
  let w₀ : TransferHilb a a := rsMomentVec a a 0 - c₀ • e
  have hw₀_orth : ⟪e, w₀⟫_ℂ = 0 := by
    rw [show w₀ = rsMomentVec a a 0 - (c₀ * ⟪e, rsMomentVec a a 0⟫_ℂ) • e by
      simp only [w₀, e, inner_rsInvTransferVec_rsMomentVec_zero, mul_one]]
    exact hproj_id (rsMomentVec a a 0)
  have hS_eq : ∀ k : ℕ, (S ^ k) w₀ = (rsTransferOp a a ^ k) w₀ ∧ ⟪e, (S ^ k) w₀⟫_ℂ = 0 := by
    intro k; induction k with
    | zero => exact ⟨rfl, hw₀_orth⟩
    | succ k ih =>
      have hPk : P ((S ^ k) w₀) = 0 := by simp [P, ih.2]
      have hstep : (S ^ (k + 1)) w₀ = rsTransferOp a a ((S ^ k) w₀) := by
        rw [pow_succ', mul_apply_eq_comp]
        simp only [S, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, hPk, sub_zero]
      exact ⟨by rw [hstep, ih.1, pow_succ', mul_apply_eq_comp],
        hstep ▸ inner_fixed_contraction_eq_zero (rsTransferOp a a) (norm_rsTransferOp_le a a)
          he_fix ih.2⟩
  have hfix_pow : ∀ k : ℕ, (rsTransferOp a a ^ k) e = e := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_apply_eq_comp, ih, he_fix]
  have hw₀_tendsto : Filter.Tendsto (fun k : ℕ ↦ (rsTransferOp a a ^ k) w₀)
      Filter.atTop (nhds 0) :=
    (LinearMap.tendsto_iterate_contraction_zero S hS_contr hS_eig w₀).congr fun k ↦ (hS_eq k).1
  have hdecomp : ∀ k : ℕ, rsMomentVec a a k = c₀ • e + (rsTransferOp a a ^ k) w₀ := fun k ↦ by
    rw [rsMomentVec_eq_pow,
      show rsMomentVec a a 0 = c₀ • e + w₀ by simp only [w₀]; abel, map_add, map_smul, hfix_pow]
  simpa only [add_zero] using (tendsto_const_nhds.add hw₀_tendsto).congr fun k ↦ (hdecomp k).symm

private lemma tendsto_ofLp_rsMomentVec_of_diag_one {a b : ℕ}
    (q : {ℓ : ℤ // ℓ ∈ rsFreqRange a b} × (Fin (a + 1) × Fin (b + 1)))
    (hq : ∀ h : a = b, (rsInvTransferVec a).ofLp (h ▸ q) = 1) :
    Filter.Tendsto (fun k : ℕ ↦ (rsMomentVec a b k).ofLp q)
      Filter.atTop (nhds (if a = b then ((a + 1 : ℂ)⁻¹) else 0)) := by
  have hcont : Continuous (fun x : TransferHilb a b ↦ x.ofLp q) :=
    PiLp.continuous_apply 2 (fun _ ↦ ℂ) q
  by_cases hab : a = b
  · subst hab; simp only [↓reduceIte]
    have h := hcont.continuousAt.tendsto.comp (tendsto_rsMomentVec_diag a)
    have hlim : (((a + 1 : ℂ)⁻¹) • rsInvTransferVec a).ofLp q = (a + 1 : ℂ)⁻¹ := by
      simp only [PiLp.smul_apply, smul_eq_mul, hq rfl, mul_one]
    rwa [hlim] at h
  · simp only [hab, ↓reduceIte]
    have h := hcont.continuousAt.tendsto.comp (tendsto_rsMomentVec_of_ne hab)
    simpa only [Function.comp_def, PiLp.zero_apply] using h

/-- Rodgers's Mixed-Moment Theorem for the normalized Rudin–Shapiro polynomials $u_k$:
`(2π)⁻¹ ∫₀^{2π} u_k(t)^a \overline{u_k(t)}^b dt → δ_{a, b} / (a + 1)` as `k → ∞`. -/
theorem tendsto_circleAverage_rudinShapiroNormP_pow_mul_conj (a b : ℕ) :
    Filter.Tendsto
      (fun k : ℕ ↦ (2 * Real.pi : ℂ)⁻¹ *
        ∫ t in (0 : ℝ)..(2 * Real.pi),
          (rudinShapiroNormP k t) ^ a * (starRingEnd ℂ (rudinShapiroNormP k t)) ^ b)
      Filter.atTop (nhds (if a = b then ((a + 1 : ℂ)⁻¹) else 0)) := by
  let q : {ℓ : ℤ // ℓ ∈ rsFreqRange a b} × (Fin (a + 1) × Fin (b + 1)) :=
    (⟨0, zero_mem_rsFreqRange a b⟩, (Fin.last a, Fin.last b))
  refine (tendsto_ofLp_rsMomentVec_of_diag_one q fun h ↦ by
    subst h; simp [q, rsInvTransferVec_def]).congr fun k ↦ ?_
  simp only [q, rsMomentVec_def, ofSlices_ofLp, bombieriWeight_last, Complex.ofReal_one, one_mul,
    Fin.val_last, rsDyadicMoment_def, Int.cast_zero, zero_mul, mul_zero, Complex.exp_zero,
    Nat.sub_self, pow_zero, mul_one]

/-- Rodgers's Mixed-Moment Theorem for the companion normalized Rudin–Shapiro polynomials $v_k$:
`(2π)⁻¹ ∫₀^{2π} v_k(t)^a \overline{v_k(t)}^b dt → δ_{a, b} / (a + 1)` as `k → ∞`. -/
theorem tendsto_circleAverage_rudinShapiroNormQ_pow_mul_conj (a b : ℕ) :
    Filter.Tendsto
      (fun k : ℕ ↦ (2 * Real.pi : ℂ)⁻¹ *
        ∫ t in (0 : ℝ)..(2 * Real.pi),
          (rudinShapiroNormQ k t) ^ a * (starRingEnd ℂ (rudinShapiroNormQ k t)) ^ b)
      Filter.atTop (nhds (if a = b then ((a + 1 : ℂ)⁻¹) else 0)) := by
  let q : {ℓ : ℤ // ℓ ∈ rsFreqRange a b} × (Fin (a + 1) × Fin (b + 1)) :=
    (⟨0, zero_mem_rsFreqRange a b⟩, (0, 0))
  refine (tendsto_ofLp_rsMomentVec_of_diag_one q fun h ↦ by
    subst h; simp [q, rsInvTransferVec_def]).congr fun k ↦ ?_
  simp only [q, rsMomentVec_def, ofSlices_ofLp, bombieriWeight_zero, Complex.ofReal_one, one_mul,
    Fin.val_zero, rsDyadicMoment_def, Int.cast_zero, zero_mul, mul_zero, Complex.exp_zero,
    Nat.sub_zero, pow_zero, mul_one]

private lemma circleMap_zero_one_eq_exp (t : ℝ) :
    circleMap 0 1 t = Complex.exp (Complex.I * (t : ℂ)) := by
  rw [circleMap_zero]; simp [mul_comm Complex.I]

/-- `Real.circleAverage` form of Rodgers's Mixed-Moment Theorem for $P_k$. -/
theorem tendsto_realCircleAverage_rudinShapiroP_pow_mul_conj (a b : ℕ) :
    Filter.Tendsto
      (fun k : ℕ ↦ Real.circleAverage
        (fun z : ℂ ↦
          ((rudinShapiroP k).eval z / (√((2 : ℝ) ^ (k + 1)) : ℂ)) ^ a *
            (starRingEnd ℂ
              ((rudinShapiroP k).eval z / (√((2 : ℝ) ^ (k + 1)) : ℂ))) ^ b) 0 1)
      Filter.atTop (nhds (if a = b then ((a + 1 : ℂ)⁻¹) else 0)) := by
  refine (tendsto_circleAverage_rudinShapiroNormP_pow_mul_conj a b).congr fun k ↦ ?_
  rw [Real.circleAverage_def, Complex.real_smul]
  simp only [Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat,
    circleMap_zero_one_eq_exp, ← rudinShapiroNormP_def]

/-- `Real.circleAverage` form of Rodgers's Mixed-Moment Theorem for $Q_k$. -/
theorem tendsto_realCircleAverage_rudinShapiroQ_pow_mul_conj (a b : ℕ) :
    Filter.Tendsto
      (fun k : ℕ ↦ Real.circleAverage
        (fun z : ℂ ↦
          ((rudinShapiroQ k).eval z / (√((2 : ℝ) ^ (k + 1)) : ℂ)) ^ a *
            (starRingEnd ℂ
              ((rudinShapiroQ k).eval z / (√((2 : ℝ) ^ (k + 1)) : ℂ))) ^ b) 0 1)
      Filter.atTop (nhds (if a = b then ((a + 1 : ℂ)⁻¹) else 0)) := by
  refine (tendsto_circleAverage_rudinShapiroNormQ_pow_mul_conj a b).congr fun k ↦ ?_
  rw [Real.circleAverage_def, Complex.real_smul]
  simp only [Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat,
    circleMap_zero_one_eq_exp, ← rudinShapiroNormQ_def]

end RodgersMoments

end Polynomial
