module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
public import Mathlib.NumberTheory.Divisors
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cotangent.Addition
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cotangent.Basic
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cotangent.Sign

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.IteratedDeriv.WithinZpow
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Int.Interval
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Summable
import Mathlib.Topology.Algebra.InfiniteSum.ConditionalInt
import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn

/-!
# Higher Derivatives and Partial Fractions of the Cotangent Function

This module develops explicit polynomial recurrences and partial-fraction representations for
higher derivatives of the real and complex cotangent functions on `ℝ \ π ℤ` and `ℂ \ ℤ`.

## Main declarations

* `Polynomial.cotDerivPoly`, `Polynomial.iCotDerivPoly`: integer-coefficient derivative
  polynomials satisfying `\cot^{(m)}(x) = P_m(\cot x)` and
  `\mathrm{i}^{m+1} \cot^{(m)}(x) = Q_m(\mathrm{i} \cot x)`.
* `Complex.hasDerivAt_cot_eq_neg_one_add_sq`, `Real.hasDerivAt_cot_eq_neg_one_add_sq`,
  `Complex.contDiffAt_cot`: differentiation of `Complex.cot` and `Real.cot` and smoothness of
  `Complex.cot` away from integer multiples of `\pi`.
* `Complex.iteratedDeriv_cot_eq_aeval`, `Complex.I_pow_mul_iteratedDeriv_cot_eq_aeval`,
  `Real.iteratedDeriv_cot_eq_aeval`, `Real.ofReal_iteratedDeriv_cot`: iterated-derivative
  evaluations and real-complex compatibility.
* `Complex.I_mul_cot_eq_div_exp`, `Complex.div_natCast_mem_integerComplement`,
  `Complex.sin_pi_mul_div_ne_zero`, `Complex.I_mul_cot_pi_mul_div`: exponential-ratio
  representation at rational multiples of `\pi`.
* `Complex.summable_inv_add_intCast_pow`,
  `Complex.iteratedDeriv_cot_pi_mul_eq_mul_tsum_div_pow`,
  `Complex.iteratedDeriv_cot_pi_mul_eq`, `Real.iteratedDeriv_cot_pi_mul_eq`,
  `Complex.iteratedDeriv_cot_pi_mul_div_eq_tsum`,
  `Real.iteratedDeriv_cot_pi_mul_div_eq_tsum`: partial-fraction series on the full integer
  complement `ℂ \ ℤ` and at rational points `j / n` for all derivative orders `k ≥ 1`.
* `Complex.tendsto_symmetric_Icc_cot_pi_mul`, `Complex.tendsto_symmetric_Icc_cot_pi_div`,
  `Real.tendsto_symmetric_Icc_cot_pi_div`: symmetric partial-sum partial-fraction limits for the
  un-differentiated cotangent (`k = 0`).

## References

* Kurt Girstmair, *Hecke's inverse cotangent numbers*, arXiv:2503.01349 (2026) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Complex Filter Topology
open scoped Nat Real

/-! ### Cotangent derivative polynomials -/

namespace Polynomial

/-- The integer polynomial `P_m(X)` expressing `\cot^{(m)}(x)` as `P_m(\cot x)`:
`P_0(X) = X` and `P_{m+1}(X) = -(1 + X^2) P_m'(X)`. -/
noncomputable def cotDerivPoly : ℕ → Polynomial ℤ
  | 0 => X
  | m + 1 => -(1 + X ^ 2) * (cotDerivPoly m).derivative

@[simp]
theorem cotDerivPoly_zero : cotDerivPoly 0 = X := rfl

theorem cotDerivPoly_succ (m : ℕ) :
    cotDerivPoly (m + 1) = -(1 + X ^ 2) * (cotDerivPoly m).derivative := rfl

@[simp]
theorem cotDerivPoly_one : cotDerivPoly 1 = -(1 + X ^ 2) := by
  simp [cotDerivPoly_succ]

@[simp]
theorem cotDerivPoly_two : cotDerivPoly 2 = 2 * X * (1 + X ^ 2) := by
  simp [cotDerivPoly_succ]
  ring

/-- The integer polynomial `Q_m(X)` expressing `i^{m+1} \cot^{(m)}(x)` as `Q_m(i \cot x)`:
`Q_0(X) = X` and `Q_{m+1}(X) = (1 - X^2) Q_m'(X)`. -/
noncomputable def iCotDerivPoly : ℕ → Polynomial ℤ
  | 0 => X
  | m + 1 => (1 - X ^ 2) * (iCotDerivPoly m).derivative

@[simp]
theorem iCotDerivPoly_zero : iCotDerivPoly 0 = X := rfl

theorem iCotDerivPoly_succ (m : ℕ) :
    iCotDerivPoly (m + 1) = (1 - X ^ 2) * (iCotDerivPoly m).derivative := rfl

@[simp]
theorem iCotDerivPoly_one : iCotDerivPoly 1 = 1 - X ^ 2 := by
  simp [iCotDerivPoly_succ]

@[simp]
theorem iCotDerivPoly_two : iCotDerivPoly 2 = -2 * X * (1 - X ^ 2) := by
  simp [iCotDerivPoly_succ]
  ring

/-- Polynomial relation relating `cotDerivPoly m` and `iCotDerivPoly m` under `x ↦ i * x`:
`i^{m+1} P_m(x) = Q_m(i x)` for all `x : ℂ`. -/
theorem I_pow_mul_aeval_cotDerivPoly (m : ℕ) (x : ℂ) :
    I ^ (m + 1) * aeval x (cotDerivPoly m) = aeval (I * x) (iCotDerivPoly m) := by
  have hmap : ∀ k : ℕ, map (Int.castRingHom ℂ) (iCotDerivPoly k) =
      I ^ (k + 1) • (map (Int.castRingHom ℂ) (cotDerivPoly k)).comp (C (-I) * X) := by
    intro k
    induction k with
    | zero =>
      simp only [cotDerivPoly_zero, iCotDerivPoly_zero, zero_add, pow_one, map_X, X_comp,
        smul_eq_C_mul, ← mul_assoc, ← C_mul]
      simp
    | succ k ih =>
      have hderiv := congr_arg derivative ih
      rw [derivative_smul, derivative_comp, derivative_mul, derivative_C, zero_mul, zero_add,
        derivative_X, mul_one] at hderiv
      rw [iCotDerivPoly_succ, cotDerivPoly_succ]
      simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_neg, Polynomial.map_add,
        Polynomial.map_one, Polynomial.map_pow, map_X, smul_eq_C_mul]
      have hcomp :
          (-(1 + (C (-I) * X) ^ 2)) *
            (derivative (map (Int.castRingHom ℂ) (cotDerivPoly k))).comp (C (-I) * X) =
          -(1 - X ^ 2) *
            ((derivative (map (Int.castRingHom ℂ) (cotDerivPoly k))).comp (C (-I) * X)) := by
        congr 1
        rw [mul_pow, ← C_pow]
        have hI2 : ((-I : ℂ) ^ 2) = -1 := by
          rw [neg_sq, Complex.I_sq]
        simp [hI2]
        ring
      rw [mul_comp, neg_comp, add_comp, one_comp, pow_comp, X_comp]
      simp_rw [← Polynomial.derivative_map]
      rw [hcomp]
      calc (1 - X ^ 2) * derivative (map (Int.castRingHom ℂ) (iCotDerivPoly k))
          = (1 - X ^ 2) * (C (I ^ (k + 1)) *
              (C (-I) *
                (derivative (map (Int.castRingHom ℂ) (cotDerivPoly k))).comp (C (-I) * X))) := by
            rw [← smul_eq_C_mul]
            exact congr_arg ((1 - X ^ 2) * ·) hderiv
        _ = C (-(I ^ (k + 1 + 1))) *
              ((1 - X ^ 2) *
                (derivative (map (Int.castRingHom ℂ) (cotDerivPoly k))).comp (C (-I) * X)) := by
            have hIpow : C (I ^ (k + 1)) * C (-I) = C (-(I ^ (k + 1 + 1))) := by
              rw [← C_mul, pow_succ]
              congr 1
              ring
            rw [← mul_assoc (C (I ^ (k + 1))) (C (-I)), hIpow]
            ring
        _ = C (I ^ (k + 1 + 1)) *
              (-(1 - X ^ 2) *
                (derivative (map (Int.castRingHom ℂ) (cotDerivPoly k))).comp (C (-I) * X)) := by
            rw [map_neg]
            ring
  have hev := congr_arg (eval (I * x)) (hmap m)
  simp only [smul_eq_C_mul, eval_mul, eval_C, eval_comp, eval_X] at hev
  have hIx : -I * (I * x) = x := by
    rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  rw [hIx] at hev
  simpa [aeval_def, eval₂_eq_eval_map] using hev.symm

end Polynomial

/-! ### Derivatives and smoothness of `Complex.cot` and `Real.cot` -/

namespace Complex

/-- Complex `cot` is differentiable away from zeros of `sin`, with derivative
`-(1 + cot z ^ 2)`. -/
theorem hasDerivAt_cot_eq_neg_one_add_sq {z : ℂ} (hz : sin z ≠ 0) :
    HasDerivAt cot (-(1 + cot z ^ 2)) z := by
  have hfn : cot = cos / sin := funext cot_eq_cos_div_sin
  rw [hfn]
  have hd := (hasDerivAt_cos z).div (hasDerivAt_sin z) hz
  convert hd using 1
  simp only [Pi.div_apply]
  field_simp [hz]
  ring

/-- Complex `cot` is analytic (smooth of every order) away from zeros of `sin`. -/
theorem contDiffAt_cot {z : ℂ} (hz : sin z ≠ 0) {n : WithTop ℕ∞} :
    ContDiffAt ℂ n cot z := by
  rw [show cot = fun w ↦ cos w / sin w from funext cot_eq_cos_div_sin]
  exact contDiff_cos.contDiffAt.div contDiff_sin.contDiffAt hz

/-- `iteratedDeriv m Complex.cot z` equals `(cotDerivPoly m).aeval (cot z)` whenever `sin z ≠ 0`. -/
theorem iteratedDeriv_cot_eq_aeval {z : ℂ} (hz : sin z ≠ 0) (m : ℕ) :
    iteratedDeriv m cot z = Polynomial.aeval (cot z) (Polynomial.cotDerivPoly m) := by
  induction m generalizing z with
  | zero => simp
  | succ m ih =>
    have hcont : ContinuousAt sin z := continuous_sin.continuousAt
    have hev : iteratedDeriv m cot =ᶠ[𝓝 z]
        fun w ↦ Polynomial.aeval (cot w) (Polynomial.cotDerivPoly m) := by
      filter_upwards [hcont.eventually_ne hz] with w hw using ih hw
    rw [iteratedDeriv_succ, hev.deriv_eq]
    have hpoly := ((Polynomial.cotDerivPoly m).hasDerivAt_aeval (cot z)).comp z
      (hasDerivAt_cot_eq_neg_one_add_sq hz)
    have hd : deriv (fun w ↦ Polynomial.aeval (cot w) (Polynomial.cotDerivPoly m)) z =
        Polynomial.aeval (cot z) (Polynomial.cotDerivPoly m).derivative * -(1 + cot z ^ 2) :=
      hpoly.deriv
    rw [hd, Polynomial.cotDerivPoly_succ, map_mul, map_neg, map_add, map_one, map_pow,
      Polynomial.aeval_X]
    ring

/-- `I ^ (m + 1) * iteratedDeriv m Complex.cot z` equals `(iCotDerivPoly m).aeval (I * cot z)`
whenever `sin z ≠ 0`. -/
theorem I_pow_mul_iteratedDeriv_cot_eq_aeval {z : ℂ} (hz : sin z ≠ 0) (m : ℕ) :
    I ^ (m + 1) * iteratedDeriv m cot z =
      Polynomial.aeval (I * cot z) (Polynomial.iCotDerivPoly m) := by
  rw [iteratedDeriv_cot_eq_aeval hz m, Polynomial.I_pow_mul_aeval_cotDerivPoly]

/-- Exponential-ratio formula `I * cot z = (1 + exp (2 * I * z)) / (1 - exp (2 * I * z))`
away from zeros of `sin`. -/
theorem I_mul_cot_eq_div_exp {z : ℂ} (hz : sin z ≠ 0) :
    I * cot z = (1 + exp (2 * I * z)) / (1 - exp (2 * I * z)) := by
  have hexp : 1 - exp (2 * I * z) ≠ 0 := by
    intro h
    have heq : exp (2 * I * z) = 1 := (sub_eq_zero.mp h).symm
    have hsin : sin z = 0 := by
      rw [sin, div_eq_zero_iff]
      left
      have h1 : exp (z * I) = exp (2 * I * z) * exp (-(z * I)) := by
        rw [← exp_add]; congr 1; ring
      rw [h1, heq, one_mul, show (-z * I) = -(z * I) by ring, sub_self, zero_mul]
    exact hz hsin
  rw [cot_eq_exp_ratio]
  field_simp [I_ne_zero, hexp]
  ring

/-- `j / n` lies in `integerComplement` when `0 < n` and `¬ (n : ℤ) ∣ j`. -/
theorem div_natCast_mem_integerComplement {j : ℤ} {n : ℕ} (hn : 0 < n) (hjn : ¬ (n : ℤ) ∣ j) :
    ((j : ℂ) / n) ∈ integerComplement := by
  rintro ⟨l, hl⟩
  apply hjn
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hln : (l : ℂ) * n = j := by rw [hl, div_mul_cancel₀ _ hn0]
  have hnl : j = l * n := by exact_mod_cast hln.symm
  exact ⟨l, hnl.trans (mul_comm l n)⟩

/-- `π * j / n` has nonzero sine when `0 < n` and `¬ (n : ℤ) ∣ j`. -/
theorem sin_pi_mul_div_ne_zero {j : ℤ} {n : ℕ} (hn : 0 < n) (hjn : ¬ (n : ℤ) ∣ j) :
    sin (π * (j : ℂ) / n) ≠ 0 := by
  rw [mul_div_assoc]
  exact sin_pi_mul_ne_zero (div_natCast_mem_integerComplement hn hjn)

/-- `I * cot (π * j / n) = (1 + ζ ^ j) / (1 - ζ ^ j)` where `ζ = exp (2 * π * I / n)`. -/
theorem I_mul_cot_pi_mul_div {j : ℤ} {n : ℕ} (hn : 0 < n) (hjn : ¬ (n : ℤ) ∣ j) :
    I * cot (π * (j : ℂ) / n) =
      (1 + exp (2 * π * I / n) ^ j) / (1 - exp (2 * π * I / n) ^ j) := by
  rw [I_mul_cot_eq_div_exp (sin_pi_mul_div_ne_zero hn hjn), ← exp_intCast_mul]
  congr 2 <;> congr 1 <;> ring

end Complex

namespace Real

/-- Real `cot` is differentiable away from zeros of `Real.sin`, with derivative
`-(1 + cot x ^ 2)`. -/
theorem hasDerivAt_cot_eq_neg_one_add_sq {x : ℝ} (hx : sin x ≠ 0) :
    HasDerivAt cot (-(1 + cot x ^ 2)) x := by
  have hfn : cot = cos / sin := funext cot_eq_cos_div_sin
  rw [hfn]
  have hd := (hasDerivAt_cos x).div (hasDerivAt_sin x) hx
  convert hd using 1
  simp only [Pi.div_apply]
  field_simp [hx]
  ring

/-- `iteratedDeriv m Real.cot x` equals `(cotDerivPoly m).aeval (cot x)` when `sin x ≠ 0`. -/
theorem iteratedDeriv_cot_eq_aeval {x : ℝ} (hx : sin x ≠ 0) (m : ℕ) :
    iteratedDeriv m cot x = Polynomial.aeval (cot x) (Polynomial.cotDerivPoly m) := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    have hcont : ContinuousAt sin x := continuous_sin.continuousAt
    have hev : iteratedDeriv m cot =ᶠ[𝓝 x]
        fun y ↦ Polynomial.aeval (cot y) (Polynomial.cotDerivPoly m) := by
      filter_upwards [hcont.eventually_ne hx] with y hy using ih hy
    rw [iteratedDeriv_succ, hev.deriv_eq]
    have hpoly := ((Polynomial.cotDerivPoly m).hasDerivAt_aeval (cot x)).comp x
      (hasDerivAt_cot_eq_neg_one_add_sq hx)
    have hd : deriv (fun y ↦ Polynomial.aeval (cot y) (Polynomial.cotDerivPoly m)) x =
        Polynomial.aeval (cot x) (Polynomial.cotDerivPoly m).derivative * -(1 + cot x ^ 2) :=
      hpoly.deriv
    rw [hd, Polynomial.cotDerivPoly_succ, map_mul, map_neg, map_add, map_one, map_pow,
      Polynomial.aeval_X]
    ring

/-- Real-complex compatibility for iterated derivatives of `cot`. -/
theorem ofReal_iteratedDeriv_cot {x : ℝ} (hx : sin x ≠ 0) (m : ℕ) :
    ((iteratedDeriv m Real.cot x : ℝ) : ℂ) = iteratedDeriv m Complex.cot (x : ℂ) := by
  have hxC : Complex.sin (x : ℂ) ≠ 0 := by
    simpa [← Complex.ofReal_sin] using Complex.ofReal_ne_zero.mpr hx
  rw [iteratedDeriv_cot_eq_aeval hx m, Complex.iteratedDeriv_cot_eq_aeval hxC m,
    ← Complex.ofReal_cot]
  simp only [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  induction (Polynomial.cotDerivPoly m) using Polynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [Polynomial.map_add, Polynomial.eval_add, Complex.ofReal_add]
    exact congrArg₂ (· + ·) hp hq
  | monomial n a _ => simp

end Real

/-! ### Partial fractions on the full integer complement `ℂ \ ℤ` -/

namespace Complex

/-- Summability of `n ↦ 1 / (w + n) ^ (k + 1)` over `n : ℤ` for `k ≥ 1`. -/
theorem summable_inv_add_intCast_pow {k : ℕ} (hk : 1 ≤ k) (w : ℂ) :
    Summable fun n : ℤ ↦ 1 / (w + (n : ℂ)) ^ (k + 1) := by
  have hsum := EisensteinSeries.linear_right_summable w 1 (k := (k : ℤ) + 1) (by omega)
  refine hsum.congr fun n ↦ ?_
  rw [show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) from by push_cast; rfl, zpow_natCast, one_div]
  simp

private lemma summableLocallyUniformlyOn_iteratedDerivWithin_cotTerm_compl
    {k : ℕ} (hk : 1 ≤ k) :
    SummableLocallyUniformlyOn
      (fun n : ℕ ↦ iteratedDerivWithin k (fun z : ℂ ↦ cotTerm z n) integerComplement)
      integerComplement := by
  refine SummableLocallyUniformlyOn_of_locally_bounded isOpen_compl_range_intCast fun K hK hKc ↦ ?_
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · refine ⟨fun _ ↦ 0, summable_zero, fun _ _ hz ↦ hz.elim⟩
  have hKb : Bornology.IsBounded K := hKc.isBounded
  obtain ⟨R, hKR⟩ := hKb.subset_closedBall (0 : ℂ)
  set N : ℕ := Nat.ceil (max R 0) + 1
  have hN_ge : ∀ z ∈ K, ‖z‖ ≤ (N : ℝ) := fun z hz ↦ by
    have hzR : ‖z‖ ≤ R := by simpa using hKR hz
    have hRle : R ≤ (N : ℝ) :=
      (le_max_left R 0).trans ((Nat.le_ceil _).trans (by norm_cast; omega))
    exact hzR.trans hRle
  have hexpr (n : ℕ) : Set.EqOn
      (iteratedDerivWithin k (fun z : ℂ ↦ cotTerm z n) integerComplement)
      (fun z ↦ (-1 : ℂ) ^ k * k ! *
        ((z + (n + 1 : ℂ)) ^ (-1 - (k : ℤ)) + (z - (n + 1 : ℂ)) ^ (-1 - (k : ℤ))))
      integerComplement :=
    eqOn_iteratedDerivWithin_cotTerm_integerComplement k n
  have hcont (n : ℕ) : ContinuousOn
      (fun z ↦ ‖iteratedDerivWithin k (fun w : ℂ ↦ cotTerm w n) integerComplement z‖) K := by
    have hcont' : ContinuousOn
        (fun z : ℂ ↦ ‖(-1 : ℂ) ^ k * k ! *
          ((z + (n + 1 : ℂ)) ^ (-1 - (k : ℤ)) + (z - (n + 1 : ℂ)) ^ (-1 - (k : ℤ)))‖) K := by
      refine ContinuousOn.norm ?_
      refine ContinuousOn.mul continuousOn_const (ContinuousOn.add ?_ ?_)
      · refine ContinuousOn.zpow₀ (continuousOn_id.add continuousOn_const) _ ?_
        intro z hz
        left
        simpa using integerComplement_add_ne_zero (hK hz) ((n : ℤ) + 1)
      · refine ContinuousOn.zpow₀ (continuousOn_id.sub continuousOn_const) _ ?_
        intro z hz
        left
        simpa [sub_eq_add_neg] using integerComplement_add_ne_zero (hK hz) (-((n : ℤ) + 1))
    exact hcont'.congr fun z hz ↦ by rw [hexpr n (hK hz)]
  have hbdd (n : ℕ) : BddAbove
      ((fun z ↦ ‖iteratedDerivWithin k (fun w : ℂ ↦ cotTerm w n) integerComplement z‖) '' K) :=
    (hKc.image_of_continuousOn (hcont n)).bddAbove
  let tail : ℕ → ℝ := fun n ↦
    (k ! : ℝ) * (2 ^ (k + 2) : ℝ) * (((n + 1 : ℝ) ^ (k + 1))⁻¹)
  let u : ℕ → ℝ := fun n ↦
    if n < 2 * N then
      sSup
        ((fun z ↦ ‖iteratedDerivWithin k (fun w : ℂ ↦ cotTerm w n) integerComplement z‖) '' K)
    else tail n
  refine ⟨u, ?_, ?_⟩
  · rw [← summable_nat_add_iff (2 * N)]
    have hpow0 : Summable fun n : ℕ ↦ ((n : ℝ) ^ (k + 1))⁻¹ :=
      Real.summable_nat_pow_inv.mpr (by omega)
    have hpow : Summable fun n : ℕ ↦ ((n + 1 : ℝ) ^ (k + 1))⁻¹ := by
      simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hpow0
    have htail : Summable tail := hpow.mul_left ((k ! : ℝ) * (2 ^ (k + 2) : ℝ))
    exact (htail.comp_injective (add_left_injective (2 * N))).congr fun n ↦ by
      have hnot : ¬ (n + 2 * N < 2 * N) := by omega
      simp only [Function.comp_apply, u, hnot, ↓reduceIte]
  · intro n z hz
    by_cases hn : n < 2 * N
    · simp only [u, hn, ↓reduceIte]
      exact le_csSup (hbdd n) ⟨z, hz, rfl⟩
    · simp only [u, hn, ↓reduceIte]
      have hn2 : 2 * N ≤ n := by omega
      have hzk : ‖z‖ ≤ (N : ℝ) := hN_ge z hz
      have hhalf : ((n + 1 : ℝ) / 2) ≤ (n + 1 : ℝ) - ‖z‖ := by
        have hNle : (N : ℝ) ≤ (n : ℝ) / 2 := by
          have : (2 * N : ℝ) ≤ n := by exact_mod_cast hn2
          linarith
        linarith
      have hpos : 0 < (n + 1 : ℝ) / 2 := by positivity
      have hnn : ‖((n + 1 : ℕ) : ℂ)‖ = (n + 1 : ℝ) := by
        rw [Complex.norm_natCast]; push_cast; rfl
      have hadd_lb : (n + 1 : ℝ) / 2 ≤ ‖z + (n + 1 : ℂ)‖ := by
        calc (n + 1 : ℝ) / 2 ≤ (n + 1 : ℝ) - ‖z‖ := hhalf
          _ = ‖((n + 1 : ℕ) : ℂ)‖ - ‖-z‖ := by rw [hnn, norm_neg]
          _ ≤ ‖((n + 1 : ℕ) : ℂ) - (-z)‖ := norm_sub_norm_le _ _
          _ = ‖z + (n + 1 : ℂ)‖ := by push_cast; rw [sub_neg_eq_add, add_comm]
      have hsub_lb : (n + 1 : ℝ) / 2 ≤ ‖z - (n + 1 : ℂ)‖ := by
        calc (n + 1 : ℝ) / 2 ≤ (n + 1 : ℝ) - ‖z‖ := hhalf
          _ = ‖((n + 1 : ℕ) : ℂ)‖ - ‖z‖ := by rw [hnn]
          _ ≤ ‖((n + 1 : ℕ) : ℂ) - z‖ := norm_sub_norm_le _ _
          _ = ‖z - (n + 1 : ℂ)‖ := by push_cast; exact norm_sub_rev _ _
      have hexp_eq : (-1 - (k : ℤ)) = -((k + 1 : ℕ) : ℤ) := by push_cast; ring
      have hpow_add : ‖(z + (n + 1 : ℂ)) ^ (-1 - (k : ℤ))‖ ≤
          ((n + 1 : ℝ) / 2) ^ (-((k + 1 : ℕ) : ℤ)) := by
        rw [norm_zpow, hexp_eq, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
        exact inv_anti₀ (pow_pos hpos _) (pow_le_pow_left₀ hpos.le hadd_lb _)
      have hpow_sub : ‖(z - (n + 1 : ℂ)) ^ (-1 - (k : ℤ))‖ ≤
          ((n + 1 : ℝ) / 2) ^ (-((k + 1 : ℕ) : ℤ)) := by
        rw [norm_zpow, hexp_eq, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
        exact inv_anti₀ (pow_pos hpos _) (pow_le_pow_left₀ hpos.le hsub_lb _)
      rw [hexpr n (hK hz), norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        Complex.norm_natCast]
      calc (k ! : ℝ) * ‖(z + (n + 1 : ℂ)) ^ (-1 - (k : ℤ)) + (z - (n + 1 : ℂ)) ^ (-1 - (k : ℤ))‖
          ≤ (k ! : ℝ) * (2 * ((n + 1 : ℝ) / 2) ^ (-((k + 1 : ℕ) : ℤ))) := by
            gcongr
            exact (norm_add_le _ _).trans (by linarith)
        _ = tail n := by
            rw [zpow_neg, zpow_natCast, div_pow, inv_div]
            simp only [tail]
            ring

private lemma differentiableOn_iteratedDerivWithin_cotTerm_compl (n l : ℕ) :
    DifferentiableOn ℂ (iteratedDerivWithin l (fun z : ℂ ↦ cotTerm z n) integerComplement)
      integerComplement := by
  have heq := eqOn_iteratedDerivWithin_cotTerm_integerComplement l n
  have hd : DifferentiableOn ℂ
      (fun z : ℂ ↦ (-1 : ℂ) ^ l * l ! *
        ((z + (n + 1 : ℂ)) ^ (-1 - (l : ℤ)) + (z - (n + 1 : ℂ)) ^ (-1 - (l : ℤ))))
      integerComplement := by
    refine DifferentiableOn.const_mul (DifferentiableOn.add ?_ ?_) _
    · refine DifferentiableOn.zpow (by fun_prop) (.inl fun x hx ↦ ?_)
      simpa using integerComplement_add_ne_zero hx ((n : ℤ) + 1)
    · refine DifferentiableOn.zpow (by fun_prop) (.inl fun x hx ↦ ?_)
      simpa [sub_eq_add_neg] using integerComplement_add_ne_zero hx (-((n : ℤ) + 1))
  exact hd.congr fun z hz ↦ heq hz

private lemma iteratedDerivWithin_cot_pi_mul_sub_inv_compl (k : ℕ) {w : ℂ}
    (hw : w ∈ integerComplement) :
    iteratedDerivWithin k (fun x : ℂ ↦ π * cot (π * x) - 1 / x) integerComplement w =
      iteratedDerivWithin k (fun x : ℂ ↦ π * cot (π * x)) integerComplement w -
        (-1 : ℂ) ^ k * k ! * w ^ (-1 - (k : ℤ)) := by
  rw [show (fun x : ℂ ↦ π * cot (π * x) - 1 / x) =
      fun x : ℂ ↦ π * cot (π * x) + -(1 / x) by ext x; ring]
  rw [iteratedDerivWithin_fun_add hw isOpen_compl_range_intCast.uniqueDiffOn]
  · have hdiv : iteratedDerivWithin k (fun y : ℂ ↦ 1 / y) integerComplement w =
        (-1 : ℂ) ^ k * k ! * w ^ (-1 - (k : ℤ)) :=
      iteratedDerivWithin_one_div k isOpen_compl_range_intCast hw
    rw [iteratedDerivWithin_fun_neg (f := fun y : ℂ ↦ 1 / y), hdiv]
    ring
  · have hcd : ContDiffAt ℂ k cot (π * w) := contDiffAt_cot (sin_pi_mul_ne_zero hw)
    exact (contDiffWithinAt_const.mul
      (hcd.comp w (contDiffAt_const.mul contDiffAt_id)).contDiffWithinAt)
  · simp only [one_div]
    exact (contDiffAt_id.inv (integerComplement.ne_zero hw)).neg.contDiffWithinAt

private lemma iteratedDeriv_cot_comp_pi_mul {w : ℂ} (hw : w ∈ integerComplement) (m : ℕ) :
    iteratedDeriv m (fun z : ℂ ↦ cot (π * z)) w =
      (π : ℂ) ^ m * iteratedDeriv m cot (π * w) := by
  induction m generalizing w with
  | zero => simp
  | succ m ih =>
    have hev : iteratedDeriv m (fun z : ℂ ↦ cot (π * z)) =ᶠ[𝓝 w]
        fun y : ℂ ↦ (π : ℂ) ^ m * iteratedDeriv m cot (π * y) := by
      filter_upwards [isOpen_compl_range_intCast.mem_nhds hw] with y hy using ih hy
    rw [iteratedDeriv_succ, hev.deriv_eq]
    have hdiff_cot : DifferentiableAt ℂ (iteratedDeriv m cot) (π * w) := by
      have heq : iteratedDeriv m cot =ᶠ[𝓝 (π * w)]
          fun y ↦ Polynomial.aeval (cot y) (Polynomial.cotDerivPoly m) := by
        filter_upwards [continuous_sin.continuousAt.eventually_ne (sin_pi_mul_ne_zero hw)]
          with y hy using iteratedDeriv_cot_eq_aeval hy m
      have hp := ((Polynomial.cotDerivPoly m).hasDerivAt_aeval (cot (π * w))).comp (π * w)
        (hasDerivAt_cot_eq_neg_one_add_sq (sin_pi_mul_ne_zero hw))
      exact hp.differentiableAt.congr_of_eventuallyEq heq
    have hda : HasDerivAt (iteratedDeriv m cot) (iteratedDeriv (m + 1) cot (π * w)) (π * w) := by
      rw [iteratedDeriv_succ]
      exact hdiff_cot.hasDerivAt
    have hd := (hda.comp w ((hasDerivAt_id w).const_mul (π : ℂ))).const_mul ((π : ℂ) ^ m)
    have hfun : (fun y : ℂ ↦ (π : ℂ) ^ m * (iteratedDeriv m cot ∘ fun z ↦ (π : ℂ) * z) y) =
        fun y : ℂ ↦ (π : ℂ) ^ m * iteratedDeriv m cot (π * y) := by
      ext y; simp
    rw [hfun] at hd
    rw [hd.deriv, pow_succ']
    ring

/-- Partial-fraction series for the `k`-th derivative of `z ↦ π * cot (π * z)` on the full
integer complement `ℂ \ ℤ` for every `k ≥ 1`. -/
theorem iteratedDeriv_cot_pi_mul_eq_mul_tsum_div_pow {k : ℕ} (hk : 1 ≤ k) {w : ℂ}
    (hw : w ∈ integerComplement) :
    iteratedDeriv k (fun z : ℂ ↦ π * cot (π * z)) w =
      (-1 : ℂ) ^ k * k ! * ∑' n : ℤ, 1 / (w + (n : ℂ)) ^ (k + 1) := by
  have h1 : iteratedDeriv k (fun z : ℂ ↦ π * cot (π * z)) w =
      iteratedDerivWithin k (fun z : ℂ ↦ π * cot (π * z)) integerComplement w :=
    (iteratedDerivWithin_of_isOpen isOpen_compl_range_intCast hw).symm
  rw [h1]
  have hexp_eq : (-1 - (k : ℤ)) = -((k + 1 : ℕ) : ℤ) := by push_cast; ring
  have hsum_add : Summable fun n : ℕ ↦ (w + (n + 1 : ℂ)) ^ (-1 - (k : ℤ)) := by
    have hs : Summable fun n : ℕ ↦ (1 : ℂ) / (w + ((n + 1 : ℕ) : ℂ)) ^ (k + 1) :=
      (summable_nat_add_iff 1).mpr
        ((summable_inv_add_intCast_pow hk w).comp_injective Nat.cast_injective)
    refine hs.congr fun n ↦ ?_
    rw [one_div, ← zpow_natCast, ← zpow_neg]
    push_cast; simp [hexp_eq]
  have hsum_sub : Summable fun n : ℕ ↦ (w - (n + 1 : ℂ)) ^ (-1 - (k : ℤ)) := by
    have hinj : Function.Injective (fun n : ℕ ↦ -(n : ℤ)) :=
      neg_injective.comp Nat.cast_injective
    have hs : Summable fun n : ℕ ↦ (1 : ℂ) / (w + (-(n + 1 : ℕ) : ℤ)) ^ (k + 1) :=
      (summable_nat_add_iff 1).mpr ((summable_inv_add_intCast_pow hk w).comp_injective hinj)
    refine hs.congr fun n ↦ ?_
    rw [one_div, ← zpow_natCast, ← zpow_neg]
    push_cast; simp [hexp_eq, sub_eq_add_neg]
  have htsum :
      (-1 : ℂ) ^ k * k ! * w ^ (-1 - (k : ℤ)) +
        iteratedDerivWithin k (fun z : ℂ ↦ ∑' n : ℕ, cotTerm z n) integerComplement w =
      (-1 : ℂ) ^ k * k ! * ∑' n : ℤ, (w + (n : ℂ)) ^ (-1 - (k : ℤ)) := by
    have hts : iteratedDerivWithin k (fun z : ℂ ↦ ∑' n : ℕ, cotTerm z n) integerComplement w =
        ∑' n : ℕ, iteratedDerivWithin k (fun z : ℂ ↦ cotTerm z n) integerComplement w :=
      iteratedDerivWithin_tsum k isOpen_compl_range_intCast hw
        (fun t ht ↦ summable_cotTerm ht)
        (fun l hl _ ↦ summableLocallyUniformlyOn_iteratedDerivWithin_cotTerm_compl hl)
        (fun n l z _ hz ↦ (differentiableOn_iteratedDerivWithin_cotTerm_compl n l).differentiableAt
          (isOpen_compl_range_intCast.mem_nhds hz))
    rw [hts]
    conv =>
      enter [1, 2, 1, n]
      rw [eqOn_iteratedDerivWithin_cotTerm_integerComplement k n hw]
    rw [tsum_mul_left, hsum_add.tsum_add hsum_sub]
    have hsplit : ∑' n : ℤ, (w + (n : ℂ)) ^ (-1 - (k : ℤ)) =
        w ^ (-1 - (k : ℤ)) +
          ((∑' n : ℕ, (w + (n + 1 : ℂ)) ^ (-1 - (k : ℤ))) +
            ∑' n : ℕ, (w - (n + 1 : ℂ)) ^ (-1 - (k : ℤ))) := by
      let fℤ : ℤ → ℂ := fun n ↦ (w + (n : ℂ)) ^ (-1 - (k : ℤ))
      have hadd' : Summable fun n : ℕ ↦ fℤ (n + 1) :=
        hsum_add.congr fun n ↦ by dsimp only [fℤ]; push_cast; rfl
      have hsub' : Summable fun n : ℕ ↦ fℤ (-(n + 1)) :=
        hsum_sub.congr fun n ↦ by dsimp only [fℤ]; push_cast; simp [sub_eq_add_neg]
      have hsp := _root_.tsum_of_add_one_of_neg_add_one hadd' hsub'
      dsimp only [fℤ] at hsp
      push_cast at hsp
      simp only [← sub_eq_add_neg, add_zero] at hsp
      rw [hsp]
      ring
    rw [hsplit]
    ring
  have hcongr :
      iteratedDerivWithin k (fun x : ℂ ↦ π * cot (π * x) - 1 / x) integerComplement w =
        iteratedDerivWithin k (fun z : ℂ ↦ ∑' n : ℕ, cotTerm z n) integerComplement w := by
    refine iteratedDerivWithin_congr (fun z hz ↦ ?_) hw
    simpa [cotTerm] using cot_series_rep' hz
  have hsub := iteratedDerivWithin_cot_pi_mul_sub_inv_compl k hw
  rw [hcongr] at hsub
  rw [hsub] at htsum
  have heq : iteratedDerivWithin k (fun z : ℂ ↦ π * cot (π * z)) integerComplement w =
      (-1 : ℂ) ^ k * k ! * ∑' n : ℤ, (w + (n : ℂ)) ^ (-1 - (k : ℤ)) := by
    linear_combination htsum
  rw [heq]
  congr 1
  refine tsum_congr fun n ↦ ?_
  rw [hexp_eq, zpow_neg, zpow_natCast, one_div]

/-- Partial-fraction expansion for the `k`-th derivative of `Complex.cot` at `π * w` (`k ≥ 1`,
`w ∉ ℤ`). -/
theorem iteratedDeriv_cot_pi_mul_eq {k : ℕ} (hk : 1 ≤ k) {w : ℂ} (hw : w ∈ integerComplement) :
    iteratedDeriv k cot (π * w) =
      (-1 : ℂ) ^ k * k ! / (π : ℂ) ^ (k + 1) * ∑' n : ℤ, 1 / (w + (n : ℂ)) ^ (k + 1) := by
  have h1 := iteratedDeriv_cot_pi_mul_eq_mul_tsum_div_pow hk hw
  have hchain : iteratedDeriv k (fun z : ℂ ↦ π * cot (π * z)) w =
      (π : ℂ) ^ (k + 1) * iteratedDeriv k cot (π * w) := by
    rw [show (fun z : ℂ ↦ (π : ℂ) * cot (π * z)) = fun z ↦ π * (fun y ↦ cot (π * y)) z from rfl,
      iteratedDeriv_const_mul_field, iteratedDeriv_cot_comp_pi_mul hw k, pow_succ']
    ring
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [hchain] at h1
  rw [div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ hpi)]
  linear_combination h1

end Complex

namespace Real

/-- Partial-fraction expansion for the `k`-th derivative of `Real.cot` at `π * x` (`k ≥ 1`,
`x ∉ ℤ`). -/
theorem iteratedDeriv_cot_pi_mul_eq {k : ℕ} (hk : 1 ≤ k) {x : ℝ}
    (hx : (x : ℂ) ∈ Complex.integerComplement) :
    iteratedDeriv k cot (π * x) =
      (-1 : ℝ) ^ k * k ! / π ^ (k + 1) * ∑' n : ℤ, 1 / (x + (n : ℝ)) ^ (k + 1) := by
  have hsinC : Complex.sin ((π * x : ℝ) : ℂ) ≠ 0 := by
    intro h
    refine _root_.sin_pi_mul_ne_zero hx ?_
    simpa [Complex.ofReal_mul] using h
  have hsin : sin (π * x) ≠ 0 := by
    intro h
    apply hsinC
    rw [← Complex.ofReal_sin, h, Complex.ofReal_zero]
  have hC := Complex.iteratedDeriv_cot_pi_mul_eq hk hx
  have hreal : ((iteratedDeriv k Real.cot (π * x) : ℝ) : ℂ) =
      iteratedDeriv k Complex.cot ((π : ℂ) * x) := by
    rw [Real.ofReal_iteratedDeriv_cot hsin k, Complex.ofReal_mul]
  rw [← hreal] at hC
  have hsum : ∑' n : ℤ, 1 / ((x : ℂ) + (n : ℂ)) ^ (k + 1) =
      ((∑' n : ℤ, 1 / (x + (n : ℝ)) ^ (k + 1) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum (f := fun n : ℤ ↦ 1 / (x + (n : ℝ)) ^ (k + 1))]
    refine tsum_congr fun n ↦ ?_
    push_cast; rfl
  rw [hsum] at hC
  exact_mod_cast hC

end Real

/-! ### Rational division points `j / n` and symmetric `k = 0` partial-fraction limit -/

namespace Complex

private lemma tsum_congruence_div_pow_eq {k : ℕ} {j : ℤ} {n : ℕ} (hn : 0 < n) :
    (∑' m : ℤ, if m ≡ j [ZMOD n] then (1 : ℂ) / (m : ℂ) ^ (k + 1) else 0) =
      (n : ℂ) ^ (-((k + 1 : ℕ) : ℤ)) * ∑' l : ℤ, 1 / ((j : ℂ) / n + (l : ℂ)) ^ (k + 1) := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hinj : Function.Injective (fun l : ℤ ↦ j + l * (n : ℤ)) := fun a b h ↦ by
    have : (a - b) * (n : ℤ) = 0 := by linear_combination h
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right (by exact_mod_cast hn.ne'))
  have hsupp : Function.support
      (fun m : ℤ ↦ if m ≡ j [ZMOD n] then (1 : ℂ) / (m : ℂ) ^ (k + 1) else 0) ⊆
      Set.range (fun l : ℤ ↦ j + l * (n : ℤ)) := by
    rw [Function.support_subset_iff']
    intro m hm
    rw [ite_eq_right_iff]
    intro hmod
    exfalso
    apply hm
    obtain ⟨l, hl⟩ := Int.modEq_iff_dvd.mp hmod.symm
    exact ⟨l, by linear_combination -hl⟩
  have heq : (fun l : ℤ ↦
        (n : ℂ) ^ (-((k + 1 : ℕ) : ℤ)) * (1 / ((j : ℂ) / n + (l : ℂ)) ^ (k + 1))) =
      fun l : ℤ ↦ if j + l * (n : ℤ) ≡ j [ZMOD n] then
        (1 : ℂ) / ((j + l * (n : ℤ) : ℤ) : ℂ) ^ (k + 1) else 0 := by
    ext l
    have hmod : j + l * (n : ℤ) ≡ j [ZMOD n] := by
      rw [Int.modEq_iff_dvd]
      exact ⟨-l, by ring⟩
    simp only [hmod, ↓reduceIte, zpow_neg, zpow_natCast]
    have hmul : (n : ℂ) ^ (k + 1) * ((j : ℂ) / n + l) ^ (k + 1) =
        ((j + l * (n : ℤ) : ℤ) : ℂ) ^ (k + 1) := by
      rw [← mul_pow, mul_add, mul_div_cancel₀ _ hn0]
      push_cast; ring
    rw [one_div, one_div, ← mul_inv, hmul]
  rw [← hinj.tsum_eq hsupp, ← tsum_mul_left]
  refine tsum_congr fun l ↦ ?_
  exact (congrFun heq l).symm

/-- Partial-fraction expansion for `Complex.iteratedDeriv k cot (π * j / n)` (`k ≥ 1`,
`0 < n`, `¬ n ∣ j`) as `(−1)^k k! (n/π)^(k+1) ∑'_{m ≡ j [n]} 1/m^(k+1)`. -/
theorem iteratedDeriv_cot_pi_mul_div_eq_tsum {k : ℕ} (hk : 1 ≤ k) {j : ℤ} {n : ℕ} (hn : 0 < n)
    (hjn : ¬ (n : ℤ) ∣ j) :
    iteratedDeriv k cot (π * (j : ℂ) / n) =
      (-1 : ℂ) ^ k * k ! * ((n : ℂ) / π) ^ (k + 1) *
        ∑' m : ℤ, if m ≡ j [ZMOD n] then (1 : ℂ) / (m : ℂ) ^ (k + 1) else 0 := by
  have hw : ((j : ℂ) / n) ∈ integerComplement := div_natCast_mem_integerComplement hn hjn
  rw [mul_div_assoc, iteratedDeriv_cot_pi_mul_eq hk hw, tsum_congruence_div_pow_eq hn]
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [zpow_neg, zpow_natCast, div_pow]
  field_simp [hn0, ofReal_ne_zero.mpr Real.pi_ne_zero]

/-- Symmetric partial-sum partial-fraction limit for `π * cot (π * w)` on `ℂ \ ℤ`:
`lim_{K → ∞} ∑_{|m| ≤ K} 1 / (w + m) = π * cot (π * w)`. -/
theorem tendsto_symmetric_Icc_cot_pi_mul {w : ℂ} (hw : w ∈ integerComplement) :
    Tendsto (fun K : ℕ ↦ ∑ m ∈ Finset.Icc (-(K : ℤ)) K, (1 : ℂ) / (w + (m : ℂ)))
      atTop (𝓝 (π * cot (π * w))) := by
  have hs := (TauCeti.hasSum_one_div_sub_intCast_add_one_div_intCast hw).mono_left
    (SummationFilter.symmetricIcc ℤ).le_atTop
  have ht := SummationFilter.hasSum_symmetricIcc_iff.mp hs
  refine ht.congr fun K ↦ ?_
  have hneg : ∑ m ∈ Finset.Icc (-(K : ℤ)) K, (1 : ℂ) / (m : ℂ) = 0 :=
    Finset.sum_involution (s := Finset.Icc (-(K : ℤ)) K)
      (f := fun m : ℤ ↦ (1 : ℂ) / (m : ℂ)) (g := fun m _ ↦ -m)
      (fun m _ ↦ by simp only [one_div, Int.cast_neg, inv_neg, add_neg_cancel])
      (fun m _ hne _ ↦ hne (by rw [show m = 0 by omega, Int.cast_zero, div_zero]))
      (fun m hm ↦ by simp only [Finset.mem_Icc] at hm ⊢; omega)
      (fun m _ ↦ neg_neg m)
  have hreindex : ∑ m ∈ Finset.Icc (-(K : ℤ)) K, (1 : ℂ) / (w - (m : ℂ)) =
      ∑ m ∈ Finset.Icc (-(K : ℤ)) K, (1 : ℂ) / (w + (m : ℂ)) := by
    refine Finset.sum_bij (fun m _ ↦ -m) (fun m hm ↦ by
        simp only [Finset.mem_Icc] at hm ⊢; omega)
      (fun a _ b _ hab ↦ by omega)
      (fun m hm ↦ ⟨-m, by simp only [Finset.mem_Icc] at hm ⊢; omega, neg_neg m⟩)
      (fun m _ ↦ by simp [sub_eq_add_neg])
  rw [Finset.sum_add_distrib, hneg, add_zero, hreindex]

/-- Symmetric partial-sum partial-fraction limit at rational points `j / n` (`0 < n`, `¬ n ∣ j`):
`lim_{K → ∞} ∑_{|m| ≤ K, m ≡ j [n]} 1 / m = (π / n) * cot (π * j / n)`. -/
theorem tendsto_symmetric_Icc_cot_pi_div {j : ℤ} {n : ℕ} (hn : 0 < n) (hjn : ¬ (n : ℤ) ∣ j) :
    Tendsto (fun K : ℕ ↦ ∑ m ∈ (Finset.Icc (-(K : ℤ)) K).filter (· ≡ j [ZMOD n]), (1 : ℂ) / m)
      atTop (𝓝 ((π : ℂ) / n * cot (π * (j : ℂ) / n))) := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hw : ((j : ℂ) / n) ∈ integerComplement := div_natCast_mem_integerComplement hn hjn
  have hbase : Tendsto
      (fun L : ℕ ↦ ∑ l ∈ Finset.Icc (-(L : ℤ)) L, (1 : ℂ) / ((j : ℂ) + (l : ℂ) * n))
      atTop (𝓝 ((π : ℂ) / n * cot (π * (j : ℂ) / n))) := by
    have hmul := (tendsto_symmetric_Icc_cot_pi_mul hw).div_const (n : ℂ)
    rw [show (π : ℂ) * cot ((π : ℂ) * ((j : ℂ) / n)) / n =
        (π : ℂ) / n * cot ((π : ℂ) * (j : ℂ) / n) by rw [← mul_div_assoc (π : ℂ)]; ring] at hmul
    refine hmul.congr fun L ↦ ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [div_div, add_mul, div_mul_cancel₀ _ hn0]
  have hcomp : Tendsto
      (fun K : ℕ ↦ ∑ l ∈ Finset.Icc (-((K / n : ℕ) : ℤ)) ((K / n : ℕ) : ℤ),
        (1 : ℂ) / ((j : ℂ) + (l : ℂ) * n))
      atTop (𝓝 ((π : ℂ) / n * cot (π * (j : ℂ) / n))) :=
    hbase.comp (Nat.tendsto_div_const_atTop hn.ne')
  have hdiff : Tendsto (fun K : ℕ ↦
      (∑ m ∈ (Finset.Icc (-(K : ℤ)) K).filter (· ≡ j [ZMOD n]), (1 : ℂ) / m) -
        ∑ l ∈ Finset.Icc (-((K / n : ℕ) : ℤ)) ((K / n : ℕ) : ℤ),
          (1 : ℂ) / ((j : ℂ) + (l : ℂ) * n))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    let D : ℤ := j.natAbs + 1
    have hbound : ∀ᶠ K : ℕ in atTop,
        ‖(∑ m ∈ (Finset.Icc (-(K : ℤ)) K).filter (· ≡ j [ZMOD n]), (1 : ℂ) / m) -
          ∑ l ∈ Finset.Icc (-((K / n : ℕ) : ℤ)) ((K / n : ℕ) : ℤ),
            (1 : ℂ) / ((j : ℂ) + (l : ℂ) * n)‖ ≤
          (8 * (D : ℝ) + 4) / ((K : ℝ) - (n : ℝ) * (2 * D + 2)) := by
      filter_upwards [eventually_ge_atTop (n * (2 * j.natAbs + 6) + 1)] with K hK
      let A : Finset ℤ := (Finset.Icc (-(K : ℤ)) K).filter (· ≡ j [ZMOD n])
      let g : ℤ → ℤ := fun l ↦ j + l * (n : ℤ)
      have hginj : Function.Injective g := fun a b h ↦ by
        have : (a - b) * (n : ℤ) = 0 := by linear_combination h
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right (by exact_mod_cast hn.ne'))
      let L : Finset ℤ := Finset.Icc (-((K / n : ℕ) : ℤ)) ((K / n : ℕ) : ℤ)
      let B : Finset ℤ := L.image g
      have hB : ∑ l ∈ L, (1 : ℂ) / ((j : ℂ) + (l : ℂ) * n) = ∑ m ∈ B, (1 : ℂ) / (m : ℂ) := by
        rw [Finset.sum_image (fun a _ b _ hab ↦ hginj hab)]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        simp [g]
      rw [hB]
      have hAB : (∑ m ∈ A, (1 : ℂ) / m) - (∑ m ∈ B, (1 : ℂ) / m) =
          (∑ m ∈ A \ B, (1 : ℂ) / m) - (∑ m ∈ B \ A, (1 : ℂ) / m) := by
        rw [← Finset.sum_sdiff (Finset.inter_subset_left (s₁ := A) (s₂ := B)),
          ← Finset.sum_sdiff (Finset.inter_subset_right (s₁ := A) (s₂ := B)),
          Finset.sdiff_inter_self_right, Finset.sdiff_inter_self_left]
        ring
      rw [hAB]
      let q : ℤ := ((K / n : ℕ) : ℤ)
      let Cpos : Finset ℤ := Finset.Icc (q - D) (q + D)
      let Cneg : Finset ℤ := Finset.Icc (-(q + D)) (-(q - D))
      let W : Finset ℤ := (Cpos ∪ Cneg).image g
      have hsub_AB : A \ B ⊆ W := by
        intro m hm
        rw [Finset.mem_sdiff] at hm
        have hmA : m ∈ Finset.Icc (-(K : ℤ)) K ∧ m ≡ j [ZMOD n] := by
          simpa [A] using hm.1
        obtain ⟨l, hl⟩ := Int.modEq_iff_dvd.mp hmA.2.symm
        have hm_eq : m = g l := by dsimp [g]; rw [show m = j + (m - j) by ring, hl]; ring
        have hl_notL : l ∉ L := fun hlL ↦ hm.2 (Finset.mem_image.mpr ⟨l, hlL, hm_eq.symm⟩)
        have hm_le : (m.natAbs : ℤ) ≤ K := by
          have := hmA.1; simp only [Finset.mem_Icc] at this; omega
        have hl_abs : q < l.natAbs := by
          simp only [L, Finset.mem_Icc, not_and_or, not_le] at hl_notL
          omega
        have hl_ub : (l.natAbs : ℤ) ≤ q + D := by
          by_contra hgt
          have hle : q + D + 1 ≤ (l.natAbs : ℤ) := by omega
          have h1 : (l.natAbs : ℤ) * n ≤ (m.natAbs : ℤ) + j.natAbs := by
            have : l * (n : ℤ) = m - j := by rw [hl, mul_comm]
            have hnat : (l * (n : ℤ)).natAbs ≤ m.natAbs + j.natAbs := by
              rw [this]; exact Int.natAbs_sub_le m j
            rw [Int.natAbs_mul, Int.natAbs_natCast] at hnat
            exact_mod_cast hnat
          have hqn : (K : ℤ) < (q + 1) * (n : ℤ) := by
            have hlt' : (K : ℤ) < (n : ℤ) * ((K / n : ℕ) + 1) := by
              exact_mod_cast Nat.lt_mul_div_succ K hn
            dsimp only [q]
            linarith
          have hmul_le : (q + D + 1) * (n : ℤ) ≤ (l.natAbs : ℤ) * n :=
            mul_le_mul_of_nonneg_right hle (by omega)
          have hD' : (D : ℤ) = j.natAbs + 1 := rfl
          nlinarith [show (n : ℤ) ≥ 1 by omega]
        refine Finset.mem_image.mpr ⟨l, Finset.mem_union.mpr ?_, hm_eq.symm⟩
        rcases le_or_gt 0 l with hnonneg | hneg
        · left; simp only [Cpos, Finset.mem_Icc]; omega
        · right; simp only [Cneg, Finset.mem_Icc]; omega
      have hsub_BA : B \ A ⊆ W := by
        intro m hm
        rw [Finset.mem_sdiff] at hm
        obtain ⟨l, hlL, rfl⟩ := Finset.mem_image.mp hm.1
        have hl_bound : -(q : ℤ) ≤ l ∧ l ≤ q := by
          dsimp only [L] at hlL
          exact Finset.mem_Icc.mp hlL
        have hg_notA : ¬ (-(K : ℤ) ≤ g l ∧ g l ≤ K) := by
          intro hK_le
          apply hm.2
          refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hK_le, ?_⟩
          rw [Int.modEq_iff_dvd]; exact ⟨-l, by dsimp [g]; ring⟩
        have hl_lb : q - D ≤ (l.natAbs : ℤ) := by
          by_contra hlt
          have hlt' : (l.natAbs : ℤ) ≤ q - D - 1 := by omega
          have h1 : (l.natAbs : ℤ) * n ≤ (q - D - 1) * n :=
            mul_le_mul_of_nonneg_right hlt' (by omega)
          have hqn : q * (n : ℤ) ≤ K := by
            dsimp only [q]
            exact_mod_cast Nat.div_mul_le_self K n
          have hgj : (g l).natAbs ≤ j.natAbs + l.natAbs * n := by
            dsimp [g]
            have := Int.natAbs_add_le j (l * n)
            rwa [Int.natAbs_mul, Int.natAbs_natCast] at this
          have hgj_z : ((g l).natAbs : ℤ) ≤ j.natAbs + (l.natAbs : ℤ) * n := by exact_mod_cast hgj
          have hD' : (D : ℤ) = j.natAbs + 1 := rfl
          have hgj' : ((g l).natAbs : ℤ) ≤ K := by
            nlinarith [show (n : ℤ) ≥ 1 by omega]
          exact hg_notA (by omega)
        refine Finset.mem_image.mpr ⟨l, Finset.mem_union.mpr ?_, rfl⟩
        rcases le_or_gt 0 l with hnonneg | hneg
        · left; simp only [Cpos, Finset.mem_Icc]; omega
        · right; simp only [Cneg, Finset.mem_Icc]; omega
      have hcard_W : (W.card : ℝ) ≤ 4 * (D : ℝ) + 2 := by
        have hc1 : Cpos.card ≤ 2 * D.natAbs + 1 := by
          rw [Int.card_Icc]; omega
        have hc2 : Cneg.card ≤ 2 * D.natAbs + 1 := by
          rw [Int.card_Icc]; omega
        have hW : W.card ≤ 4 * D.natAbs + 2 :=
          Finset.card_image_le.trans ((Finset.card_union_le Cpos Cneg).trans (by omega))
        have hDnonneg : 0 ≤ D := by positivity
        exact_mod_cast show (W.card : ℤ) ≤ 4 * D + 2 by omega
      have hdenom_pos : 0 < (K : ℝ) - (n : ℝ) * (2 * D + 2) := by
        have hK' : ((n * (2 * j.natAbs + 6) + 1 : ℕ) : ℝ) ≤ K := by exact_mod_cast hK
        push_cast at hK'
        have hD' : (D : ℝ) = j.natAbs + 1 := by simp [D]
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
        nlinarith
      have hterm_W : ∀ m ∈ W, ‖(1 : ℂ) / m‖ ≤ 1 / ((K : ℝ) - (n : ℝ) * (2 * D + 2)) := by
        intro m hm
        obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hm
        have hl_lb : q - D ≤ (l.natAbs : ℤ) := by
          rcases Finset.mem_union.mp hl with h1 | h2
          · simp only [Cpos, Finset.mem_Icc] at h1; omega
          · simp only [Cneg, Finset.mem_Icc] at h2; omega
        have hqn : (K : ℤ) < (q + 1) * (n : ℤ) := by
          have hlt' : (K : ℤ) < (n : ℤ) * ((K / n : ℕ) + 1) := by
            exact_mod_cast Nat.lt_mul_div_succ K hn
          dsimp only [q]
          linarith
        have hm_lb : (K : ℝ) - (n : ℝ) * (2 * D + 2) ≤ (g l).natAbs := by
          have htri_nat : l.natAbs * n ≤ (g l).natAbs + j.natAbs := by
            have := Int.natAbs_sub_le (g l) j
            have hsub : g l - j = l * n := by dsimp [g]; ring
            rw [hsub, Int.natAbs_mul, Int.natAbs_natCast] at this
            exact this
          have htri_z : (l.natAbs : ℤ) * n ≤ ((g l).natAbs : ℤ) + j.natAbs := by
            exact_mod_cast htri_nat
          have hln_lb : (q - D) * (n : ℤ) ≤ (l.natAbs : ℤ) * n :=
            mul_le_mul_of_nonneg_right hl_lb (by omega)
          have hj_le : (j.natAbs : ℤ) ≤ (n : ℤ) * D := by
            have hD' : (D : ℤ) = j.natAbs + 1 := rfl
            nlinarith [show (n : ℤ) ≥ 1 by omega]
          have hres : (K : ℤ) - (n : ℤ) * (2 * D + 2) ≤ ((g l).natAbs : ℤ) := by
            linarith
          have hresR := Int.cast_le (R := ℝ).mpr hres
          simpa only [Int.cast_sub, Int.cast_natCast, Int.cast_mul, Int.cast_add,
            Int.cast_ofNat] using hresR
        have hm_norm : (K : ℝ) - (n : ℝ) * (2 * D + 2) ≤ ‖(g l : ℂ)‖ := by
          calc (K : ℝ) - (n : ℝ) * (2 * D + 2) ≤ (g l).natAbs := hm_lb
            _ = ‖(g l : ℂ)‖ := by simp [Complex.norm_intCast]
        rw [one_div, one_div, norm_inv]
        exact inv_anti₀ hdenom_pos hm_norm
      calc ‖(∑ m ∈ A \ B, (1 : ℂ) / m) - ∑ m ∈ B \ A, (1 : ℂ) / m‖
          ≤ ‖∑ m ∈ A \ B, (1 : ℂ) / m‖ + ‖∑ m ∈ B \ A, (1 : ℂ) / m‖ := norm_sub_le _ _
        _ ≤ (∑ m ∈ A \ B, ‖(1 : ℂ) / m‖) + ∑ m ∈ B \ A, ‖(1 : ℂ) / m‖ :=
            add_le_add (norm_sum_le _ _) (norm_sum_le _ _)
        _ ≤ (∑ m ∈ W, ‖(1 : ℂ) / m‖) + ∑ m ∈ W, ‖(1 : ℂ) / m‖ :=
            add_le_add (Finset.sum_le_sum_of_subset_of_nonneg hsub_AB fun _ _ _ ↦ norm_nonneg _)
              (Finset.sum_le_sum_of_subset_of_nonneg hsub_BA fun _ _ _ ↦ norm_nonneg _)
        _ = 2 * ∑ m ∈ W, ‖(1 : ℂ) / m‖ := by ring
        _ ≤ 2 * ∑ _m ∈ W, (1 / ((K : ℝ) - (n : ℝ) * (2 * D + 2))) := by
            gcongr with m hm
            exact hterm_W m hm
        _ = 2 * ((W.card : ℝ) / ((K : ℝ) - (n : ℝ) * (2 * D + 2))) := by
            simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
        _ ≤ (8 * (D : ℝ) + 4) / ((K : ℝ) - (n : ℝ) * (2 * D + 2)) := by
            rw [mul_div_assoc']
            exact div_le_div_of_nonneg_right (by linarith) hdenom_pos.le
    have hlim_ub : Tendsto (fun K : ℕ ↦ (8 * (D : ℝ) + 4) / ((K : ℝ) - (n : ℝ) * (2 * D + 2)))
        atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_ub
      (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound
  simpa using hcomp.add hdiff

end Complex

namespace Real

/-- Partial-fraction expansion for `Real.iteratedDeriv k cot (π * j / n)` (`k ≥ 1`,
`0 < n`, `¬ n ∣ j`). -/
theorem iteratedDeriv_cot_pi_mul_div_eq_tsum {k : ℕ} (hk : 1 ≤ k) {j : ℤ} {n : ℕ} (hn : 0 < n)
    (hjn : ¬ (n : ℤ) ∣ j) :
    iteratedDeriv k cot (π * (j : ℝ) / n) =
      (-1 : ℝ) ^ k * k ! * ((n : ℝ) / π) ^ (k + 1) *
        ∑' m : ℤ, if m ≡ j [ZMOD n] then (1 : ℝ) / (m : ℝ) ^ (k + 1) else 0 := by
  have hC := Complex.iteratedDeriv_cot_pi_mul_div_eq_tsum hk hn hjn
  have hsinC : Complex.sin ((π * (j : ℝ) / n : ℝ) : ℂ) ≠ 0 := by
    intro h
    refine Complex.sin_pi_mul_div_ne_zero hn hjn ?_
    simpa [Complex.ofReal_div, Complex.ofReal_mul] using h
  have hsin : sin (π * (j : ℝ) / n) ≠ 0 := by
    intro h
    apply hsinC
    rw [← Complex.ofReal_sin, h, Complex.ofReal_zero]
  have hreal : ((iteratedDeriv k Real.cot (π * (j : ℝ) / n) : ℝ) : ℂ) =
      iteratedDeriv k Complex.cot (π * (j : ℂ) / n) := by
    rw [Real.ofReal_iteratedDeriv_cot hsin k, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_intCast, Complex.ofReal_natCast]
  rw [← hreal] at hC
  have hsum : (∑' m : ℤ, if m ≡ j [ZMOD n] then (1 : ℂ) / (m : ℂ) ^ (k + 1) else 0) =
      ((∑' m : ℤ, if m ≡ j [ZMOD n] then (1 : ℝ) / (m : ℝ) ^ (k + 1) else 0 : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum
      (f := fun m : ℤ ↦ if m ≡ j [ZMOD n] then (1 : ℝ) / (m : ℝ) ^ (k + 1) else 0)]
    refine tsum_congr fun m ↦ ?_
    split_ifs <;> simp
  rw [hsum] at hC
  exact_mod_cast hC

/-- Symmetric partial-sum partial-fraction limit for `Real.cot` at `π * j / n` (`0 < n`,
`¬ n ∣ j`). -/
theorem tendsto_symmetric_Icc_cot_pi_div {j : ℤ} {n : ℕ} (hn : 0 < n) (hjn : ¬ (n : ℤ) ∣ j) :
    Tendsto (fun K : ℕ ↦ ∑ m ∈ (Finset.Icc (-(K : ℤ)) K).filter (· ≡ j [ZMOD n]), (1 : ℝ) / m)
      atTop (𝓝 (π / n * cot (π * (j : ℝ) / n))) := by
  have hC := Complex.tendsto_symmetric_Icc_cot_pi_div hn hjn
  have hre := Complex.continuous_re.continuousAt.tendsto.comp hC
  have hlim : (((π : ℂ) / n * Complex.cot (π * (j : ℂ) / n)).re) =
      π / n * cot (π * (j : ℝ) / n) := by
    have hcoe : ((π / n * cot (π * (j : ℝ) / n) : ℝ) : ℂ) =
        (π : ℂ) / n * Complex.cot (π * (j : ℂ) / n) := by
      rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_cot]
      push_cast; rfl
    rw [← hcoe, Complex.ofReal_re]
  rw [hlim] at hre
  exact hre.congr fun K ↦ by
    have : ∑ m ∈ (Finset.Icc (-(K : ℤ)) K).filter (· ≡ j [ZMOD n]), (1 : ℂ) / m =
        ((∑ m ∈ (Finset.Icc (-(K : ℤ)) K).filter (· ≡ j [ZMOD n]), (1 : ℝ) / m : ℝ) : ℂ) := by
      push_cast; rfl
    rw [Function.comp_apply, this, Complex.ofReal_re]

end Real
