module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PaperLib.Probability.BrownianMotion.BesselProcess
public import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
public import PaperLib.Probability.StochasticCalculus.ItoIntegral.BurkholderDavisGundy
public import TauCeti.Probability.Finance.SimpleStrategy.Basic
public import TauCeti.Probability.Process.TimeMeasure

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticIntegration.Elementary

/-!
# Multidimensional Euler–Maruyama Discretizations and Vector $L^p$ BDG Bounds

Foundational tools for multidimensional Euler–Maruyama discretizations of Itô stochastic
differential equations driven by $m$ independent filtered pre-Brownian motions:

1. A monotone bounded integral Grönwall inequality proved by Picard iteration of the integral
   bound without continuity hypotheses.
2. Dimension-explicit $L^p$ inequalities ($2 \le p$) comparing Euclidean vector norms,
   Frobenius matrix norms, and coordinatewise $p$-th powers.
3. Vector $L^p$ Burkholder–Davis–Gundy inequalities ($2 \le p$) for multi-Brownian Itô integrals
   and vector-valued simple stochastic gains.
4. Uniform meshes and discrete/continuous-time multidimensional Euler–Maruyama schemes, together
   with mesh-agreement and zero-diffusion reduction identities.

Filtration adaptedness, $L^p$ integrability, and mesh-independent uniform $L^p$ moment bounds
for these schemes are established in
`PaperLib.Probability.StochasticDifferentialEquation.MultidimEuler.MomentBounds`.

All results are proved under standard Lean axioms.

## Main declarations

- `ProbabilityTheory.le_mul_exp_of_monotoneOn_le_add_mul_integral`: monotone bounded integral
  Grönwall inequality on `[0, T]`.
- `ProbabilityTheory.norm_rpow_le_sum_abs_rpow`, `ProbabilityTheory.sum_abs_rpow_le_norm_rpow`,
  `ProbabilityTheory.sum_matrix_abs_rpow_le_frobenius_rpow`: Euclidean and Frobenius $L^p$ norm
  inequalities.
- `ProbabilityTheory.multidimBdgConst`, `ProbabilityTheory.vecItoIntegral`,
  `ProbabilityTheory.memLp_vecItoIntegral`,
  `ProbabilityTheory.integral_rpow_norm_vecItoIntegral_le`,
  `ProbabilityTheory.vecSimpleGains`, `ProbabilityTheory.memLp_vecSimpleGains`,
  `ProbabilityTheory.integral_rpow_norm_vecSimpleGains_le`: vector $L^p$ BDG bounds.
- `ProbabilityTheory.multidimUniformMesh`, `ProbabilityTheory.matrixEulerStep`,
  `ProbabilityTheory.matrixEulerGrid`, `ProbabilityTheory.matrixEulerCont`,
  `ProbabilityTheory.matrixEulerCont_mesh`, `ProbabilityTheory.matrixEulerCont_zero_diff`:
  multidimensional Euler–Maruyama scheme definitions and basic identities.

## References

* Paweł Przybyłowicz, Michał Sobieraj, *On the randomized Euler scheme for SDEs with
  integral-form drift*, arXiv:2405.20481 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace ProbabilityTheory

open MeasureTheory Filter Finset Set Matrix TauCeti TauCeti.Probability TauCeti.Finance
open scoped NNReal ENNReal Topology Matrix.Norms.Frobenius

/-! ### 1. Monotone Bounded Integral Grönwall Inequality -/

section MonotoneGronwall

private lemma mul_integral_pow_div_factorial (B t : ℝ) (k : ℕ) :
    B * ∫ s in (0 : ℝ)..t, (B * s) ^ k / (k.factorial : ℝ) =
      (B * t) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
  have h1 : (fun s : ℝ ↦ (B * s) ^ k / (k.factorial : ℝ)) =
      fun s ↦ (B ^ k / (k.factorial : ℝ)) * s ^ k := by
    ext s; rw [mul_pow]; ring
  rw [h1, intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero k),
    sub_zero, Nat.factorial_succ, Nat.cast_mul, mul_pow, pow_succ]
  have hk1 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hk2 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  push_cast
  field_simp [hk1, hk2]
  ring

/-- **Monotone bounded integral Grönwall inequality**: if `φ : ℝ → ℝ` is monotone and bounded
above on `[0, T]` and satisfies `φ t ≤ A + B * ∫ s in 0..t, φ s` on `[0, T]` with `0 ≤ B`,
then `φ t ≤ A * Real.exp (B * t)` for all `t ∈ [0, T]`. -/
theorem le_mul_exp_of_monotoneOn_le_add_mul_integral
    {φ : ℝ → ℝ} {T A B M : ℝ} (hB : 0 ≤ B)
    (hmono : MonotoneOn φ (Set.Icc 0 T))
    (hbdd : ∀ t ∈ Set.Icc 0 T, φ t ≤ M)
    (hle : ∀ t ∈ Set.Icc 0 T, φ t ≤ A + B * ∫ s in (0 : ℝ)..t, φ s) :
    ∀ t ∈ Set.Icc 0 T, φ t ≤ A * Real.exp (B * t) := by
  have hiter : ∀ N : ℕ, ∀ t ∈ Set.Icc 0 T,
      φ t ≤ A * (∑ k ∈ range N, (B * t) ^ k / (k.factorial : ℝ)) +
        M * ((B * t) ^ N / (N.factorial : ℝ)) := by
    intro N
    induction N with
    | zero =>
      intro t ht
      simpa using hbdd t ht
    | succ N ih =>
      intro t ht
      have hsub : Set.Icc 0 t ⊆ Set.Icc 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans ht.2⟩
      have hφ_int : IntervalIntegrable φ volume 0 t :=
        (Set.uIcc_of_le ht.1 ▸ hmono.mono hsub).intervalIntegrable
      let g : ℝ → ℝ := fun s ↦
        A * (∑ k ∈ range N, (B * s) ^ k / (k.factorial : ℝ)) +
          M * ((B * s) ^ N / (N.factorial : ℝ))
      have hg_cont : Continuous g := by
        dsimp only [g]
        fun_prop
      have hg_int : IntervalIntegrable g volume 0 t := hg_cont.intervalIntegrable 0 t
      have hint_le : ∫ s in (0 : ℝ)..t, φ s ≤ ∫ s in (0 : ℝ)..t, g s :=
        intervalIntegral.integral_mono_on ht.1 hφ_int hg_int fun s hs ↦ ih s (hsub hs)
      have hterm_int (k : ℕ) :
          IntervalIntegrable (fun s : ℝ ↦ (B * s) ^ k / (k.factorial : ℝ)) volume 0 t := by
        have hc : Continuous (fun s : ℝ ↦ (B * s) ^ k / (k.factorial : ℝ)) := by fun_prop
        exact hc.intervalIntegrable 0 t
      have hsum_int :
          IntervalIntegrable
            (fun s : ℝ ↦ A * ∑ k ∈ range N, (B * s) ^ k / (k.factorial : ℝ)) volume 0 t := by
        have hc : Continuous (fun s : ℝ ↦ A * ∑ k ∈ range N, (B * s) ^ k / (k.factorial : ℝ)) :=
          by fun_prop
        exact hc.intervalIntegrable 0 t
      have htail_int :
          IntervalIntegrable (fun s : ℝ ↦ M * ((B * s) ^ N / (N.factorial : ℝ))) volume 0 t :=
        (hterm_int N).const_mul M
      have hg_eval : B * ∫ s in (0 : ℝ)..t, g s =
          A * (∑ k ∈ range N, (B * t) ^ (k + 1) / ((k + 1).factorial : ℝ)) +
            M * ((B * t) ^ (N + 1) / ((N + 1).factorial : ℝ)) := by
        dsimp only [g]
        rw [intervalIntegral.integral_add hsum_int htail_int,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_finsetSum (fun k _ ↦ hterm_int k),
          mul_add, ← mul_assoc, mul_comm B A, mul_assoc A B, mul_sum,
          ← mul_assoc, mul_comm B M, mul_assoc M B]
        simp_rw [mul_integral_pow_div_factorial]
      calc φ t ≤ A + B * ∫ s in (0 : ℝ)..t, φ s := hle t ht
        _ ≤ A + B * ∫ s in (0 : ℝ)..t, g s :=
            add_le_add_right (mul_le_mul_of_nonneg_left hint_le hB) A
        _ = A * (∑ k ∈ range (N + 1), (B * t) ^ k / (k.factorial : ℝ)) +
              M * ((B * t) ^ (N + 1) / ((N + 1).factorial : ℝ)) := by
            rw [hg_eval, sum_range_succ', pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
            ring
  intro t ht
  have hexp_hasSum : HasSum (fun k : ℕ ↦ (B * t) ^ k / (k.factorial : ℝ)) (Real.exp (B * t)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (B * t)
  have hsum_tendsto :
      Tendsto (fun N : ℕ ↦ ∑ k ∈ range N, (B * t) ^ k / (k.factorial : ℝ))
        atTop (𝓝 (Real.exp (B * t))) :=
    hexp_hasSum.tendsto_sum_nat
  have hterm_tendsto :
      Tendsto (fun N : ℕ ↦ (B * t) ^ N / (N.factorial : ℝ)) atTop (𝓝 0) :=
    hexp_hasSum.summable.tendsto_atTop_zero
  have hrhs_tendsto :
      Tendsto (fun N : ℕ ↦ A * (∑ k ∈ range N, (B * t) ^ k / (k.factorial : ℝ)) +
          M * ((B * t) ^ N / (N.factorial : ℝ)))
        atTop (𝓝 (A * Real.exp (B * t))) := by
    simpa [mul_zero, add_zero] using (hsum_tendsto.const_mul A).add (hterm_tendsto.const_mul M)
  exact ge_of_tendsto hrhs_tendsto (Eventually.of_forall fun N ↦ hiter N t ht)

end MonotoneGronwall

/-! ### 2. Vector and Frobenius $L^p$ Norm Inequalities -/

section NormInequalities

private lemma rpow_sum_le_card_rpow_mul_sum_rpow {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) {q : ℝ} (hq : 1 ≤ q) :
    (∑ i ∈ s, f i) ^ q ≤ (max (s.card : ℝ) 1) ^ (q - 1) * ∑ i ∈ s, (f i) ^ q := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [Real.zero_rpow hq0.ne']
  · have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
    have hcard_ge1 : (1 : ℝ) ≤ (s.card : ℝ) := by exact_mod_cast hs.card_pos
    rw [max_eq_left hcard_ge1]
    have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ x ^ q) := convexOn_rpow hq
    have hw_nn : ∀ i ∈ s, (0 : ℝ) ≤ (s.card : ℝ)⁻¹ := fun _ _ ↦ inv_nonneg.mpr hcard_pos.le
    have hw_sum : ∑ _i ∈ s, (s.card : ℝ)⁻¹ = 1 := by
      rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne']
    have hjensen := hconv.map_sum_le hw_nn hw_sum (fun i hi ↦ hf i hi)
    simp only [smul_eq_mul, ← mul_sum] at hjensen
    have hsum_nn : 0 ≤ ∑ i ∈ s, f i := sum_nonneg hf
    have hmul : (s.card : ℝ) ^ q * (((s.card : ℝ)⁻¹ * ∑ i ∈ s, f i) ^ q) ≤
        (s.card : ℝ) ^ q * ((s.card : ℝ)⁻¹ * ∑ i ∈ s, (f i) ^ q) :=
      mul_le_mul_of_nonneg_left hjensen (Real.rpow_nonneg hcard_pos.le q)
    rw [Real.mul_rpow (inv_nonneg.mpr hcard_pos.le) hsum_nn, ← mul_assoc,
      ← Real.mul_rpow hcard_pos.le (inv_nonneg.mpr hcard_pos.le),
      mul_inv_cancel₀ hcard_pos.ne', Real.one_rpow, one_mul] at hmul
    refine hmul.trans_eq ?_
    rw [← mul_assoc, ← Real.rpow_neg_one (s.card : ℝ), ← Real.rpow_add hcard_pos, sub_eq_add_neg]

private lemma norm_euclidean_sq_eq {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    ‖v‖ ^ 2 = ∑ i : Fin d, |v.ofLp i| ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs]

private lemma frobenius_norm_sq_eq {d m : ℕ} (A : Matrix (Fin d) (Fin m) ℝ) :
    ‖A‖ ^ 2 = ∑ i : Fin d, ∑ j : Fin m, |A i j| ^ 2 := by
  have hnn : 0 ≤ ∑ i : Fin d, ∑ j : Fin m, ‖A i j‖ ^ (2 : ℝ) :=
    sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [← Real.rpow_natCast ‖A‖ 2, Matrix.frobenius_norm_def, Nat.cast_ofNat, ← Real.rpow_mul hnn]
  norm_num

/-- For `v : EuclideanSpace ℝ (Fin d)` and `2 ≤ p`, the `p`-th power of the Euclidean norm is
bounded by `(max d 1) ^ (p / 2 - 1) * ∑ i, |v i| ^ p`. -/
theorem norm_rpow_le_sum_abs_rpow {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) {p : ℝ} (hp : 2 ≤ p) :
    ‖v‖ ^ p ≤ (max (d : ℝ) 1) ^ (p / 2 - 1) * ∑ i : Fin d, |v.ofLp i| ^ p := by
  have hp2 : 1 ≤ p / 2 := by linarith
  have h1 : ‖v‖ ^ p = (‖v‖ ^ 2) ^ (p / 2) := by
    rw [← Real.rpow_natCast ‖v‖ 2, ← Real.rpow_mul (norm_nonneg v)]
    congr 1; ring
  rw [h1, norm_euclidean_sq_eq]
  have h2 := rpow_sum_le_card_rpow_mul_sum_rpow (Finset.univ : Finset (Fin d))
    (f := fun i ↦ |v.ofLp i| ^ 2) (fun _ _ ↦ sq_nonneg _) hp2
  simp only [card_univ, Fintype.card_fin] at h2
  refine h2.trans_eq ?_
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← Real.rpow_natCast |v.ofLp i| 2, ← Real.rpow_mul (abs_nonneg _)]
  congr 1; ring

/-- For `v : EuclideanSpace ℝ (Fin d)` and `2 ≤ p`, the sum of coordinatewise `p`-th powers is
bounded by `‖v‖ ^ p`. -/
theorem sum_abs_rpow_le_norm_rpow {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) {p : ℝ} (hp : 2 ≤ p) :
    ∑ i : Fin d, |v.ofLp i| ^ p ≤ ‖v‖ ^ p := by
  have hp2 : 0 ≤ p - 2 := by linarith
  have hcoord (i : Fin d) : |v.ofLp i| ≤ ‖v‖ := by
    have hsq : |v.ofLp i| ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [norm_euclidean_sq_eq]
      exact single_le_sum (fun j _ ↦ sq_nonneg |v.ofLp j|) (mem_univ i)
    nlinarith [abs_nonneg (v.ofLp i), norm_nonneg v]
  have hterm (i : Fin d) : |v.ofLp i| ^ p ≤ |v.ofLp i| ^ 2 * ‖v‖ ^ (p - 2) := by
    have hsplit : |v.ofLp i| ^ p = |v.ofLp i| ^ 2 * |v.ofLp i| ^ (p - 2) := by
      by_cases hi : |v.ofLp i| = 0
      · have hp0 : p ≠ 0 := by linarith
        simp [hi, Real.zero_rpow hp0]
      · rw [← Real.rpow_natCast |v.ofLp i| 2,
          ← Real.rpow_add (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hi))]
        congr 1; ring
    rw [hsplit]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) (hcoord i) hp2) (sq_nonneg _)
  calc ∑ i : Fin d, |v.ofLp i| ^ p
      ≤ ∑ i : Fin d, |v.ofLp i| ^ 2 * ‖v‖ ^ (p - 2) := sum_le_sum fun i _ ↦ hterm i
    _ = (∑ i : Fin d, |v.ofLp i| ^ 2) * ‖v‖ ^ (p - 2) := (sum_mul _ _ _).symm
    _ = ‖v‖ ^ 2 * ‖v‖ ^ (p - 2) := by rw [norm_euclidean_sq_eq]
    _ = ‖v‖ ^ p := by
        by_cases hv : ‖v‖ = 0
        · have hp0 : p ≠ 0 := by linarith
          simp [hv, Real.zero_rpow hp0]
        · rw [← Real.rpow_natCast ‖v‖ 2,
            ← Real.rpow_add (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv))]
          congr 1; ring

/-- For a real `d × m` matrix `A` equipped with the Frobenius norm and `2 ≤ p`, the sum of entrywise
`p`-th powers is bounded by `‖A‖ ^ p`. -/
theorem sum_matrix_abs_rpow_le_frobenius_rpow {d m : ℕ} (A : Matrix (Fin d) (Fin m) ℝ)
    {p : ℝ} (hp : 2 ≤ p) :
    ∑ i : Fin d, ∑ j : Fin m, |A i j| ^ p ≤ ‖A‖ ^ p := by
  have hp2 : 0 ≤ p - 2 := by linarith
  have hentry (i : Fin d) (j : Fin m) : |A i j| ≤ ‖A‖ := by
    have hsq : |A i j| ^ 2 ≤ ‖A‖ ^ 2 := by
      rw [frobenius_norm_sq_eq]
      refine le_trans (single_le_sum (fun k _ ↦ sq_nonneg |A i k|) (mem_univ j)) ?_
      exact single_le_sum (fun r _ ↦ sum_nonneg fun k _ ↦ sq_nonneg |A r k|) (mem_univ i)
    nlinarith [abs_nonneg (A i j), norm_nonneg A]
  have hterm (i : Fin d) (j : Fin m) : |A i j| ^ p ≤ |A i j| ^ 2 * ‖A‖ ^ (p - 2) := by
    have hsplit : |A i j| ^ p = |A i j| ^ 2 * |A i j| ^ (p - 2) := by
      by_cases hij : |A i j| = 0
      · have hp0 : p ≠ 0 := by linarith
        simp [hij, Real.zero_rpow hp0]
      · rw [← Real.rpow_natCast |A i j| 2,
          ← Real.rpow_add (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hij))]
        congr 1; ring
    rw [hsplit]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) (hentry i j) hp2)
      (sq_nonneg _)
  calc ∑ i : Fin d, ∑ j : Fin m, |A i j| ^ p
      ≤ ∑ i : Fin d, ∑ j : Fin m, |A i j| ^ 2 * ‖A‖ ^ (p - 2) :=
        sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ hterm i j
    _ = (∑ i : Fin d, ∑ j : Fin m, |A i j| ^ 2) * ‖A‖ ^ (p - 2) := by
        simp_rw [← sum_mul]
    _ = ‖A‖ ^ 2 * ‖A‖ ^ (p - 2) := by rw [frobenius_norm_sq_eq]
    _ = ‖A‖ ^ p := by
        by_cases hA : ‖A‖ = 0
        · have hp0 : p ≠ 0 := by linarith
          simp [hA, Real.zero_rpow hp0]
        · rw [← Real.rpow_natCast ‖A‖ 2,
            ← Real.rpow_add (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hA))]
          congr 1; ring

end NormInequalities

/-! ### 3. Vector $L^p$ Burkholder–Davis–Gundy Inequalities -/

section VectorBdg

/-- Dimension-dependent Burkholder–Davis–Gundy `L^p` constant for `ℝ^d`-valued Itô integrals
driven by `m`-dimensional independent Brownian motion. -/
def multidimBdgConst (d m : ℕ) (p : ℝ) : ℝ :=
  (max (d : ℝ) 1) ^ (p / 2 - 1) * (max (m : ℝ) 1) ^ (p - 1) * brownianBdgConst p

/-- Definitional formula for `multidimBdgConst`. -/
theorem multidimBdgConst_def (d m : ℕ) (p : ℝ) :
    multidimBdgConst d m p =
      (max (d : ℝ) 1) ^ (p / 2 - 1) * (max (m : ℝ) 1) ^ (p - 1) * brownianBdgConst p := by rfl

/-- Positivity of `multidimBdgConst d m p` for `1 < p`. -/
theorem multidimBdgConst_pos (d m : ℕ) {p : ℝ} (hp : 1 < p) : 0 < multidimBdgConst d m p := by
  rw [multidimBdgConst_def]
  have hd : (0 : ℝ) < max (d : ℝ) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hm : (0 : ℝ) < max (m : ℝ) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos hd _) (Real.rpow_pos_of_pos hm _))
    (brownianBdgConst_pos hp)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

/-- Vector-valued Itô stochastic integral `∫₀ᵗ Φ(s) dW(s)` in `EuclideanSpace ℝ (Fin d)` for a
`d × m` matrix integrand `Φ` and `m`-dimensional independent filtered pre-Brownian motion `W`. -/
def vecItoIntegral {d m : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (Φ : ℝ≥0 → Ω → Matrix (Fin d) (Fin m) ℝ) (t : ℝ≥0) (ω : Ω) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦
    ∑ j : Fin m, (hW.coord_isFilteredPreBrownianReal j).itoIntegral (fun s ω' ↦ Φ s ω' i j) t ω

/-- Function-level definition of `vecItoIntegral`. -/
theorem vecItoIntegral_def {d m : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (Φ : ℝ≥0 → Ω → Matrix (Fin d) (Fin m) ℝ) :
    vecItoIntegral hW Φ = fun t ω ↦ WithLp.toLp 2 fun i ↦
      ∑ j : Fin m,
        (hW.coord_isFilteredPreBrownianReal j).itoIntegral (fun s ω' ↦ Φ s ω' i j) t ω := by rfl

/-- Coordinatewise evaluation of `vecItoIntegral`. -/
@[simp, grind =] theorem vecItoIntegral_apply {d m : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (Φ : ℝ≥0 → Ω → Matrix (Fin d) (Fin m) ℝ) (t : ℝ≥0) (ω : Ω) (i : Fin d) :
    (vecItoIntegral hW Φ t ω).ofLp i =
      ∑ j : Fin m,
        (hW.coord_isFilteredPreBrownianReal j).itoIntegral (fun s ω' ↦ Φ s ω' i j) t ω := by rfl

/-- Vector-valued elementary stochastic gains process for a `d × m` matrix-valued step sequence
`G` and `m`-dimensional driving process `W`. -/
def vecSimpleGains {d m : ℕ} (τ : ℕ → ℝ≥0) (n : ℕ)
    (G : ℕ → Ω → Matrix (Fin d) (Fin m) ℝ) (W : Fin m → ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦
    ∑ j : Fin m, simpleGains τ n (fun k ω' ↦ G k ω' i j) (W j) t ω

/-- Function-level definition of `vecSimpleGains`. -/
theorem vecSimpleGains_def {d m : ℕ} (τ : ℕ → ℝ≥0) (n : ℕ)
    (G : ℕ → Ω → Matrix (Fin d) (Fin m) ℝ) (W : Fin m → ℝ≥0 → Ω → ℝ) :
    vecSimpleGains τ n G W = fun t ω ↦ WithLp.toLp 2 fun i ↦
      ∑ j : Fin m, simpleGains τ n (fun k ω' ↦ G k ω' i j) (W j) t ω := by rfl

/-- Coordinatewise evaluation of `vecSimpleGains`. -/
@[simp, grind =] theorem vecSimpleGains_apply {d m : ℕ} (τ : ℕ → ℝ≥0) (n : ℕ)
    (G : ℕ → Ω → Matrix (Fin d) (Fin m) ℝ) (W : Fin m → ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) (i : Fin d) :
    (vecSimpleGains τ n G W t ω).ofLp i =
      ∑ j : Fin m, simpleGains τ n (fun k ω' ↦ G k ω' i j) (W j) t ω := by rfl

private lemma memLp_toLp_of_coord {α : Type*} [MeasurableSpace α] {μ : Measure α} {d : ℕ}
    {q : ℝ≥0∞} {f : Fin d → α → ℝ} (hf : ∀ i : Fin d, MemLp (f i) q μ) :
    MemLp (fun a ↦ WithLp.toLp 2 fun i : Fin d ↦ f i a) q μ := by
  have haesm : AEStronglyMeasurable (fun a ↦ WithLp.toLp 2 fun i : Fin d ↦ f i a) μ :=
    ((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp_aestronglyMeasurable
      (AEMeasurable.of_eval fun i ↦ (hf i).aestronglyMeasurable.aemeasurable).aestronglyMeasurable)
  have hsum : MemLp (fun a ↦ ∑ i : Fin d, ‖f i a‖) q μ :=
    memLp_finsetSum Finset.univ fun i _ ↦ (hf i).norm
  refine hsum.mono' haesm (.of_forall fun a ↦ ?_)
  have hle : ‖WithLp.toLp 2 fun i : Fin d ↦ f i a‖ ^ 2 ≤ (∑ i : Fin d, ‖f i a‖) ^ 2 := by
    rw [norm_euclidean_sq_eq]
    have hnn (i : Fin d) : 0 ≤ ‖f i a‖ := norm_nonneg _
    calc ∑ i : Fin d, |f i a| ^ 2
        = ∑ i : Fin d, ‖f i a‖ ^ 2 := by simp [Real.norm_eq_abs]
      _ ≤ (∑ i : Fin d, ‖f i a‖) ^ 2 := by
          rw [sq, sum_mul]
          refine sum_le_sum fun i _ ↦ ?_
          rw [sq]
          exact mul_le_mul_of_nonneg_left
            (single_le_sum (fun j _ ↦ hnn j) (mem_univ i)) (hnn i)
  nlinarith [norm_nonneg (WithLp.toLp 2 fun i : Fin d ↦ f i a),
    sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ norm_nonneg (f i a)]

private lemma memLp_entry_of_memLp_matrix {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {d m : ℕ} {q : ℝ≥0∞} {Φ : α → Matrix (Fin d) (Fin m) ℝ}
    (hΦ : MemLp Φ q μ) (i : Fin d) (j : Fin m) :
    MemLp (fun a ↦ Φ a i j) q μ := by
  have hcont : Continuous (fun A : Matrix (Fin d) (Fin m) ℝ ↦ A i j) :=
    (continuous_apply j).comp (continuous_apply i)
  refine hΦ.norm.mono' (hcont.comp_aestronglyMeasurable hΦ.aestronglyMeasurable)
    (.of_forall fun a ↦ Matrix.norm_apply_le_frobenius_norm (Φ a) i j)

private lemma memLp_itoIntegral_and_integral_rpow_le
    {W : ℝ≥0 → Ω → ℝ} {H : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH : BrownianIntegrable ℱ P H) (t : ℝ≥0) {p : ℝ} (hp : 2 ≤ p)
    (hH_lp : MemLp (Function.uncurry H) (ENNReal.ofReal p) ((timeMeasure t).prod P)) :
    MemLp (hW.itoIntegral H t) (ENNReal.ofReal p) P ∧
      ∫ ω, |hW.itoIntegral H t ω| ^ p ∂P ≤
        brownianBdgConst p * (t : ℝ) ^ (p / 2 - 1) *
          ∫ z, |H z.1 z.2| ^ p ∂((timeMeasure t).prod P) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hp0 : 0 < p := by linarith
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hH_pow_int : Integrable (fun z : ℝ≥0 × Ω ↦ |H z.1 z.2| ^ p) ((timeMeasure t).prod P) :=
    (hH_lp.integrable_norm_rpow hp_ne ENNReal.ofReal_ne_top).congr (.of_forall fun z ↦ by
      dsimp only; rw [ENNReal.toReal_ofReal hp0.le, Real.norm_eq_abs, Function.uncurry_apply_pair])
  have hsec_int : Integrable (fun ω ↦ ∫ s in Set.Ioc 0 t, |H s ω| ^ p ∂nnvolume) P :=
    hH_pow_int.integral_prod_right.congr (.of_forall fun _ ↦ by
      dsimp only; rw [timeMeasure_def, nnvolume_def])
  have hQ_nn (ω : Ω) : 0 ≤ ∫ s in Set.Ioc 0 t, (H s ω) ^ 2 ∂nnvolume :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hQ_aem : AEStronglyMeasurable (fun ω ↦ ∫ s in Set.Ioc 0 t, (H s ω) ^ 2 ∂nnvolume) P := by
    have hsq := (hH.memLp_timeMeasure t).integrable_sq.integral_prod_right
    exact hsq.aestronglyMeasurable.congr (.of_forall fun _ ↦ by
      simp only [timeMeasure_def, nnvolume_def, Function.uncurry_apply_pair])
  have hae_holder : ∀ᵐ ω ∂P,
      (∫ s in Set.Ioc 0 t, (H s ω) ^ 2 ∂nnvolume) ^ (p / 2) ≤
        (t : ℝ) ^ (p / 2 - 1) * ∫ s in Set.Ioc 0 t, |H s ω| ^ p ∂nnvolume := by
    rcases eq_or_lt_of_le hp with rfl | hp_gt
    · exact .of_forall fun ω ↦ by
        rw [show (2 : ℝ) / 2 = 1 by norm_num]; simp [sq_abs]
    · have hp2_pos : 0 < p / 2 := half_pos hp0
      have hconj : Real.HolderConjugate (p / 2) ((p / 2) / (p / 2 - 1)) :=
        Real.holderConjugate_iff.mpr ⟨by linarith, by
          field_simp [(by linarith : p / 2 ≠ 0), (by linarith : p / 2 - 1 ≠ 0)]; ring⟩
      let μt : Measure ℝ≥0 := nnvolume.restrict (Set.Ioc 0 t)
      have hμt_eq : μt = timeMeasure t := by
        dsimp only [μt]; rw [timeMeasure_def, nnvolume_def]
      have hμt_fin : IsFiniteMeasure μt := hμt_eq ▸ inferInstance
      have hμt_univ : μt.real Set.univ = (t : ℝ) := by
        dsimp only [μt]
        rw [Measure.real, Measure.restrict_apply_univ, nnvolume_Ioc, ENNReal.coe_toReal, tsub_zero]
      filter_upwards [(hH.memLp_timeMeasure t).integrable_sq.prod_left_ae,
        hH_pow_int.prod_left_ae] with ω hHsq_ω hint_p_ω
      have hHsq_ω' : Integrable (fun s ↦ (H s ω) ^ 2) μt := by simpa [hμt_eq] using hHsq_ω
      have hint_p_ω' : Integrable (fun s ↦ |H s ω| ^ p) μt := by simpa [hμt_eq] using hint_p_ω
      have hmem_sq : MemLp (fun s ↦ (H s ω) ^ 2) (ENNReal.ofReal (p / 2)) μt := by
        rw [memLp_iff_lintegral_rpow_eNorm_lt_top
          (ENNReal.ofReal_pos.mpr hp2_pos).ne' ENNReal.ofReal_ne_top hHsq_ω'.aestronglyMeasurable,
          ENNReal.toReal_ofReal hp2_pos.le]
        have hcongr : (fun s ↦ ‖(H s ω) ^ 2‖ₑ ^ (p / 2)) =
            fun s ↦ ENNReal.ofReal (|H s ω| ^ p) := by
          ext s; rw [Real.eNorm_eq_ofReal (sq_nonneg _),
            ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) hp2_pos.le,
            ← sq_abs, ← Real.rpow_natCast |H s ω| 2, Nat.cast_ofNat,
            ← Real.rpow_mul (abs_nonneg _), show (2 : ℝ) * (p / 2) = p by ring]
        rw [hcongr]
        exact (hasFiniteIntegral_iff_ofReal
          (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)).mp hint_p_ω'.2
      have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg hconj
        (.of_forall fun s ↦ sq_nonneg (H s ω)) (.of_forall fun _ ↦ zero_le_one)
        hmem_sq (memLp_const (1 : ℝ))
      simp only [mul_one, Real.one_rpow, integral_const, smul_eq_mul, hμt_univ] at hholder
      have hrpow := Real.rpow_le_rpow (integral_nonneg fun _ ↦ sq_nonneg _) hholder hp2_pos.le
      rw [Real.mul_rpow
          (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (sq_nonneg _) _) _)
          (Real.rpow_nonneg NNReal.zero_le_coe _),
        ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (sq_nonneg _) _),
        one_div_mul_cancel hp2_pos.ne', Real.rpow_one, ← Real.rpow_mul NNReal.zero_le_coe,
        show 1 / ((p / 2) / (p / 2 - 1)) * (p / 2) = p / 2 - 1 by
          field_simp [hp2_pos.ne', (by linarith : p / 2 - 1 ≠ 0)], mul_comm] at hrpow
      refine hrpow.trans_eq ?_; congr 2; ext s
      rw [← sq_abs, ← Real.rpow_natCast |H s ω| 2, Nat.cast_ofNat,
        ← Real.rpow_mul (abs_nonneg _), show (2 : ℝ) * (p / 2) = p by ring]
  have hQ_int : Integrable (fun ω ↦ (∫ s in Set.Ioc 0 t, (H s ω) ^ 2 ∂nnvolume) ^ (p / 2)) P :=
    (hsec_int.const_mul ((t : ℝ) ^ (p / 2 - 1))).mono'
      (hQ_aem.aemeasurable.pow_const (p / 2)).aestronglyMeasurable
      (hae_holder.mono fun ω hω ↦ by
        rwa [Real.norm_of_nonneg (Real.rpow_nonneg (hQ_nn ω) _)])
  have hsSup_lp : MemLp (fun ω ↦ sSup ((fun s ↦ |hW.itoIntegral H s ω|) '' Set.Icc 0 t))
      (ENNReal.ofReal p) P :=
    hW.memLp_sSup_abs_itoIntegral_ofReal hc hH t hp hQ_int
  have hae_le : ∀ᵐ ω ∂P,
      |hW.itoIntegral H t ω| ≤ sSup ((fun s ↦ |hW.itoIntegral H s ω|) '' Set.Icc 0 t) := by
    filter_upwards [hW.ae_continuous_itoIntegral hc hH] with ω hω
    have hbdd : BddAbove ((fun s ↦ |hW.itoIntegral H s ω|) '' Set.Icc 0 t) :=
      (isCompact_Icc.image (continuous_abs.comp hω)).bddAbove
    exact le_csSup hbdd ⟨t, ⟨zero_le, le_rfl⟩, rfl⟩
  have hI_lp : MemLp (hW.itoIntegral H t) (ENNReal.ofReal p) P :=
    hsSup_lp.mono' (hW.memLp_itoIntegral hc hH t).aestronglyMeasurable
      (hae_le.mono fun ω hω ↦ by rw [Real.norm_eq_abs]; exact hω)
  refine ⟨hI_lp, ?_⟩
  have hI_pow_int : Integrable (fun ω ↦ |hW.itoIntegral H t ω| ^ p) P :=
    (hI_lp.integrable_norm_rpow hp_ne ENNReal.ofReal_ne_top).congr (.of_forall fun ω ↦ by
      dsimp only; rw [ENNReal.toReal_ofReal hp0.le, Real.norm_eq_abs])
  have hsSup_pow_int :
      Integrable (fun ω ↦ (sSup ((fun s ↦ |hW.itoIntegral H s ω|) '' Set.Icc 0 t)) ^ p) P :=
    (hsSup_lp.integrable_norm_rpow hp_ne ENNReal.ofReal_ne_top).congr
      (hae_le.mono fun ω hω ↦ by
        dsimp only
        rw [ENNReal.toReal_ofReal hp0.le, Real.norm_of_nonneg ((abs_nonneg _).trans hω)])
  calc ∫ ω, |hW.itoIntegral H t ω| ^ p ∂P
      ≤ ∫ ω, (sSup ((fun s ↦ |hW.itoIntegral H s ω|) '' Set.Icc 0 t)) ^ p ∂P :=
        integral_mono_ae hI_pow_int hsSup_pow_int
          (hae_le.mono fun ω hω ↦ Real.rpow_le_rpow (abs_nonneg _) hω hp0.le)
    _ ≤ brownianBdgConst p * (t : ℝ) ^ (p / 2 - 1) *
          ∫ z, |H z.1 z.2| ^ p ∂((timeMeasure t).prod P) :=
        hW.integral_rpow_sSup_abs_itoIntegral_le_integral_time hc hH t hp hH_lp

/-- `L^p` membership (`2 ≤ p`) of the vector-valued Itô integral `vecItoIntegral hW Φ t`. -/
theorem memLp_vecItoIntegral {d m : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ j : Fin m, ∀ᵐ ω ∂P, Continuous (fun s ↦ W j s ω))
    {Φ : ℝ≥0 → Ω → Matrix (Fin d) (Fin m) ℝ}
    (hΦ_bi : ∀ (i : Fin d) (j : Fin m), BrownianIntegrable ℱ P (fun s ω ↦ Φ s ω i j))
    (t : ℝ≥0) {p : ℝ} (hp : 2 ≤ p)
    (hΦ_lp : MemLp (Function.uncurry Φ) (ENNReal.ofReal p) ((timeMeasure t).prod P)) :
    MemLp (vecItoIntegral hW Φ t) (ENNReal.ofReal p) P := by
  have hcoord : ∀ (i : Fin d) (j : Fin m),
      MemLp ((hW.coord_isFilteredPreBrownianReal j).itoIntegral (fun s ω ↦ Φ s ω i j) t)
        (ENNReal.ofReal p) P := fun i j ↦
    (memLp_itoIntegral_and_integral_rpow_le (hW.coord_isFilteredPreBrownianReal j)
      (hW_cont j) (hΦ_bi i j) t hp (memLp_entry_of_memLp_matrix hΦ_lp i j)).1
  have hsum (i : Fin d) :
      MemLp (fun ω ↦ ∑ j : Fin m,
          (hW.coord_isFilteredPreBrownianReal j).itoIntegral (fun s ω' ↦ Φ s ω' i j) t ω)
        (ENNReal.ofReal p) P :=
    memLp_finsetSum Finset.univ fun j _ ↦ hcoord i j
  simpa [vecItoIntegral_def] using memLp_toLp_of_coord hsum

/-- **Vector `L^p` Burkholder–Davis–Gundy inequality (`2 ≤ p`)** for multi-Brownian Itô
integrals with Frobenius-normed matrix integrand `Φ`. -/
theorem integral_rpow_norm_vecItoIntegral_le {d m : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ j : Fin m, ∀ᵐ ω ∂P, Continuous (fun s ↦ W j s ω))
    {Φ : ℝ≥0 → Ω → Matrix (Fin d) (Fin m) ℝ}
    (hΦ_bi : ∀ (i : Fin d) (j : Fin m), BrownianIntegrable ℱ P (fun s ω ↦ Φ s ω i j))
    (t : ℝ≥0) {p : ℝ} (hp : 2 ≤ p)
    (hΦ_lp : MemLp (Function.uncurry Φ) (ENNReal.ofReal p) ((timeMeasure t).prod P)) :
    ∫ ω, ‖vecItoIntegral hW Φ t ω‖ ^ p ∂P ≤
      multidimBdgConst d m p * (t : ℝ) ^ (p / 2 - 1) *
        ∫ z, ‖Φ z.1 z.2‖ ^ p ∂((timeMeasure t).prod P) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hI_lp := memLp_vecItoIntegral hW hW_cont hΦ_bi t hp hΦ_lp
  have hI_pow_int : Integrable (fun ω ↦ ‖vecItoIntegral hW Φ t ω‖ ^ p) P :=
    (hI_lp.integrable_norm_rpow hp_ne ENNReal.ofReal_ne_top).congr (.of_forall fun ω ↦ by
      dsimp only; rw [ENNReal.toReal_ofReal hp0.le])
  have hcoord (i : Fin d) (j : Fin m) :=
    memLp_itoIntegral_and_integral_rpow_le (hW.coord_isFilteredPreBrownianReal j)
      (hW_cont j) (hΦ_bi i j) t hp (memLp_entry_of_memLp_matrix hΦ_lp i j)
  have hcoord_int (i : Fin d) (j : Fin m) :
      Integrable (fun ω ↦
        |(hW.coord_isFilteredPreBrownianReal j).itoIntegral (fun s ω' ↦ Φ s ω' i j) t ω| ^ p) P :=
    ((hcoord i j).1.integrable_norm_rpow hp_ne ENNReal.ofReal_ne_top).congr (.of_forall fun ω ↦ by
      dsimp only; rw [ENNReal.toReal_ofReal hp0.le, Real.norm_eq_abs])
  have hΦ_entry_int (i : Fin d) (j : Fin m) :
      Integrable (fun z : ℝ≥0 × Ω ↦ |Φ z.1 z.2 i j| ^ p) ((timeMeasure t).prod P) :=
    ((memLp_entry_of_memLp_matrix hΦ_lp i j).integrable_norm_rpow hp_ne
      ENNReal.ofReal_ne_top).congr (.of_forall fun z ↦ by
        dsimp only
        rw [ENNReal.toReal_ofReal hp0.le, Real.norm_eq_abs, Function.uncurry_apply_pair])
  have hΦ_pow_int : Integrable (fun z : ℝ≥0 × Ω ↦ ‖Φ z.1 z.2‖ ^ p) ((timeMeasure t).prod P) :=
    (hΦ_lp.integrable_norm_rpow hp_ne ENNReal.ofReal_ne_top).congr (.of_forall fun z ↦ by
      dsimp only; rw [ENNReal.toReal_ofReal hp0.le, Function.uncurry_apply_pair])
  have hd_nn : 0 ≤ (max (d : ℝ) 1) ^ (p / 2 - 1) :=
    Real.rpow_nonneg (le_trans zero_le_one (le_max_right _ _)) _
  have hm_nn : 0 ≤ (max (m : ℝ) 1) ^ (p - 1) :=
    Real.rpow_nonneg (le_trans zero_le_one (le_max_right _ _)) _
  have hpt (ω : Ω) : ‖vecItoIntegral hW Φ t ω‖ ^ p ≤
      (max (d : ℝ) 1) ^ (p / 2 - 1) * (max (m : ℝ) 1) ^ (p - 1) *
        ∑ i : Fin d, ∑ j : Fin m,
          |(hW.coord_isFilteredPreBrownianReal j).itoIntegral (fun s ω' ↦ Φ s ω' i j) t ω| ^ p := by
    have h1 := norm_rpow_le_sum_abs_rpow (vecItoIntegral hW Φ t ω) hp
    have h2 (i : Fin d) : |(vecItoIntegral hW Φ t ω).ofLp i| ^ p ≤
        (max (m : ℝ) 1) ^ (p - 1) * ∑ j : Fin m,
          |(hW.coord_isFilteredPreBrownianReal j).itoIntegral (fun s ω' ↦ Φ s ω' i j) t ω| ^ p := by
      rw [vecItoIntegral_apply]
      have htri : |∑ j : Fin m,
          (hW.coord_isFilteredPreBrownianReal j).itoIntegral (fun s ω' ↦ Φ s ω' i j) t ω| ≤
          ∑ j : Fin m,
            |(hW.coord_isFilteredPreBrownianReal j).itoIntegral (fun s ω' ↦ Φ s ω' i j) t ω| :=
        abs_sum_le_sum_abs _ _
      calc |∑ j : Fin m,
              (hW.coord_isFilteredPreBrownianReal j).itoIntegral (fun s ω' ↦ Φ s ω' i j) t ω| ^ p
          ≤ (∑ j : Fin m,
              |(hW.coord_isFilteredPreBrownianReal j).itoIntegral
                (fun s ω' ↦ Φ s ω' i j) t ω|) ^ p :=
            Real.rpow_le_rpow (abs_nonneg _) htri hp0.le
        _ ≤ (max (m : ℝ) 1) ^ (p - 1) * ∑ j : Fin m,
              |(hW.coord_isFilteredPreBrownianReal j).itoIntegral
                (fun s ω' ↦ Φ s ω' i j) t ω| ^ p := by
            simpa [card_univ, Fintype.card_fin] using
              rpow_sum_le_card_rpow_mul_sum_rpow (Finset.univ : Finset (Fin m))
                (fun _ _ ↦ abs_nonneg _) hp1
    calc ‖vecItoIntegral hW Φ t ω‖ ^ p
        ≤ (max (d : ℝ) 1) ^ (p / 2 - 1) * ∑ i : Fin d, |(vecItoIntegral hW Φ t ω).ofLp i| ^ p := h1
      _ ≤ (max (d : ℝ) 1) ^ (p / 2 - 1) * ∑ i : Fin d, ((max (m : ℝ) 1) ^ (p - 1) *
            ∑ j : Fin m,
              |(hW.coord_isFilteredPreBrownianReal j).itoIntegral
                (fun s ω' ↦ Φ s ω' i j) t ω| ^ p) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ h2 i) hd_nn
      _ = (max (d : ℝ) 1) ^ (p / 2 - 1) * (max (m : ℝ) 1) ^ (p - 1) *
            ∑ i : Fin d, ∑ j : Fin m,
              |(hW.coord_isFilteredPreBrownianReal j).itoIntegral
                (fun s ω' ↦ Φ s ω' i j) t ω| ^ p := by
          rw [← mul_sum, mul_assoc]
  have hrhs_int : Integrable (fun ω ↦
      (max (d : ℝ) 1) ^ (p / 2 - 1) * (max (m : ℝ) 1) ^ (p - 1) *
        ∑ i : Fin d, ∑ j : Fin m,
          |(hW.coord_isFilteredPreBrownianReal j).itoIntegral
            (fun s ω' ↦ Φ s ω' i j) t ω| ^ p) P :=
    (integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
      hcoord_int i j).const_mul _
  have hconst_nn : 0 ≤ multidimBdgConst d m p * (t : ℝ) ^ (p / 2 - 1) :=
    mul_nonneg (multidimBdgConst_pos d m (by linarith)).le
      (Real.rpow_nonneg NNReal.zero_le_coe _)
  calc ∫ ω, ‖vecItoIntegral hW Φ t ω‖ ^ p ∂P
      ≤ ∫ ω, (max (d : ℝ) 1) ^ (p / 2 - 1) * (max (m : ℝ) 1) ^ (p - 1) *
          ∑ i : Fin d, ∑ j : Fin m,
            |(hW.coord_isFilteredPreBrownianReal j).itoIntegral
              (fun s ω' ↦ Φ s ω' i j) t ω| ^ p ∂P :=
        integral_mono hI_pow_int hrhs_int hpt
    _ = (max (d : ℝ) 1) ^ (p / 2 - 1) * (max (m : ℝ) 1) ^ (p - 1) *
          ∑ i : Fin d, ∑ j : Fin m,
            ∫ ω, |(hW.coord_isFilteredPreBrownianReal j).itoIntegral
              (fun s ω' ↦ Φ s ω' i j) t ω| ^ p ∂P := by
        rw [integral_const_mul, integral_finsetSum _ fun i _ ↦
          integrable_finsetSum _ fun j _ ↦ hcoord_int i j]
        congr 1; refine sum_congr rfl fun i _ ↦ ?_
        exact integral_finsetSum _ fun j _ ↦ hcoord_int i j
    _ ≤ (max (d : ℝ) 1) ^ (p / 2 - 1) * (max (m : ℝ) 1) ^ (p - 1) *
          ∑ i : Fin d, ∑ j : Fin m,
            (brownianBdgConst p * (t : ℝ) ^ (p / 2 - 1) *
              ∫ z, |Φ z.1 z.2 i j| ^ p ∂((timeMeasure t).prod P)) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ ?_)
          (mul_nonneg hd_nn hm_nn)
        exact (hcoord i j).2
    _ = multidimBdgConst d m p * (t : ℝ) ^ (p / 2 - 1) *
          ∫ z, (∑ i : Fin d, ∑ j : Fin m, |Φ z.1 z.2 i j| ^ p) ∂((timeMeasure t).prod P) := by
        simp_rw [← mul_sum, multidimBdgConst_def]
        rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hΦ_entry_int i j]
        have hinner : ∀ i : Fin d,
            ∫ z, (∑ j : Fin m, |Φ z.1 z.2 i j| ^ p) ∂((timeMeasure t).prod P) =
              ∑ j : Fin m, ∫ z, |Φ z.1 z.2 i j| ^ p ∂((timeMeasure t).prod P) :=
          fun i ↦ integral_finsetSum _ fun j _ ↦ hΦ_entry_int i j
        simp_rw [hinner]
        ring
    _ ≤ multidimBdgConst d m p * (t : ℝ) ^ (p / 2 - 1) *
          ∫ z, ‖Φ z.1 z.2‖ ^ p ∂((timeMeasure t).prod P) := by
        refine mul_le_mul_of_nonneg_left ?_ hconst_nn
        exact integral_mono
          (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hΦ_entry_int i j)
          hΦ_pow_int fun z ↦ sum_matrix_abs_rpow_le_frobenius_rpow (Φ z.1 z.2) hp

private lemma timeMeasure_Ioc_real (t u v : ℝ≥0) :
    (timeMeasure t).real (Set.Ioc u v) = max 0 (min (t : ℝ) (v : ℝ) - (u : ℝ)) := by
  rw [Measure.real, timeMeasure_Ioc, ENNReal.toReal_ofReal', max_comm, NNReal.coe_min, min_comm]

private lemma simpleHolding_matrix_bridge {d m : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ j : Fin m, ∀ᵐ ω ∂P, Continuous (fun s ↦ W j s ω))
    {τ : ℕ → ℝ≥0} {n : ℕ} {G : ℕ → Ω → Matrix (Fin d) (Fin m) ℝ}
    (hτ : MonotoneOn τ (Set.Iic n))
    (hG_meas : ∀ k < n, StronglyMeasurable[ℱ (τ k)] (G k))
    {p : ℝ} (hp : 2 ≤ p)
    (hG_lp : ∀ k < n, MemLp (G k) (ENNReal.ofReal p) P) (t : ℝ≥0) :
    let Φ : ℝ≥0 → Ω → Matrix (Fin d) (Fin m) ℝ := fun s ω ↦
      Matrix.of fun i j ↦ simpleHolding τ n (fun k ω' ↦ G k ω' i j) s ω
    (∀ i j, BrownianIntegrable ℱ P (fun s ω ↦ Φ s ω i j)) ∧
      MemLp (Function.uncurry Φ) (ENNReal.ofReal p) ((timeMeasure t).prod P) ∧
      vecItoIntegral hW Φ t =ᵐ[P] vecSimpleGains τ n G W t ∧
      ∫ z, ‖Φ z.1 z.2‖ ^ p ∂((timeMeasure t).prod P) =
        ∑ k ∈ range n,
          max 0 (min (t : ℝ) (τ (k + 1) : ℝ) - (τ k : ℝ)) * ∫ ω, ‖G k ω‖ ^ p ∂P := by
  have hP : IsProbabilityMeasure P := (isFilteredIndepPreBrownian_iff.mp hW).1
  intro Φ
  have hp0 : 0 < p := by linarith
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hp2_le : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_le_ofReal hp
  have hG_entry_meas (k : ℕ) (hk : k < n) (i : Fin d) (j : Fin m) :
      StronglyMeasurable[ℱ (τ k)] (fun ω ↦ G k ω i j) := by
    have hcont : Continuous (fun A : Matrix (Fin d) (Fin m) ℝ ↦ A i j) :=
      (continuous_apply j).comp (continuous_apply i)
    exact hcont.comp_stronglyMeasurable (hG_meas k hk)
  have hG_entry_lp2 (k : ℕ) (hk : k < n) (i : Fin d) (j : Fin m) :
      MemLp (fun ω ↦ G k ω i j) 2 P :=
    (memLp_entry_of_memLp_matrix (hG_lp k hk) i j).mono_exponent hp2_le
  have hΦ_bi : ∀ i j, BrownianIntegrable ℱ P (fun s ω ↦ Φ s ω i j) := fun i j ↦
    brownianIntegrable_simpleHolding (fun k hk ↦ hG_entry_meas k hk i j)
      (fun k hk ↦ hG_entry_lp2 k hk i j)
  have hΦ_eq_sum (s : ℝ≥0) (ω : Ω) :
      Φ s ω = ∑ k ∈ range n, (Set.Ioc (τ k) (τ (k + 1))).indicator (fun _ ↦ G k ω) s := by
    ext i j
    simp only [Φ, Matrix.of_apply, simpleHolding_def, Matrix.sum_apply]
    refine sum_congr rfl fun k _ ↦ ?_
    by_cases hs : s ∈ Set.Ioc (τ k) (τ (k + 1)) <;> simp [hs]
  have hdisj : Pairwise fun k₁ k₂ : ℕ ↦
      k₁ < n → k₂ < n → Disjoint (Set.Ioc (τ k₁) (τ (k₁ + 1))) (Set.Ioc (τ k₂) (τ (k₂ + 1))) := by
    intro k₁ k₂ hne hk₁ hk₂
    rw [Set.disjoint_left]
    intro s hs₁ hs₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : τ (k₁ + 1) ≤ τ k₂ := hτ (Nat.succ_le_of_lt hk₁) hk₂.le (Nat.succ_le_of_lt hlt)
      exact not_lt_of_ge (hs₁.2.trans hle) hs₂.1
    · have hle : τ (k₂ + 1) ≤ τ k₁ := hτ (Nat.succ_le_of_lt hk₂) hk₁.le (Nat.succ_le_of_lt hgt)
      exact not_lt_of_ge (hs₂.2.trans hle) hs₁.1
  have hnorm_eq (z : ℝ≥0 × Ω) :
      ‖Φ z.1 z.2‖ ^ p =
        ∑ k ∈ range n,
          (Set.Ioc (τ k) (τ (k + 1))).indicator (fun _ ↦ ‖G k z.2‖ ^ p) z.1 := by
    by_cases hmem : ∃ k ∈ range n, z.1 ∈ Set.Ioc (τ k) (τ (k + 1))
    · obtain ⟨k, hk, hzk⟩ := hmem
      have hk' := Finset.mem_range.mp hk
      have hΦk : Φ z.1 z.2 = G k z.2 := by
        rw [hΦ_eq_sum, Finset.sum_eq_single k]
        · simp [hzk]
        · intro l hl hlk
          have hnot : z.1 ∉ Set.Ioc (τ l) (τ (l + 1)) :=
            Set.disjoint_right.mp (hdisj hlk (Finset.mem_range.mp hl) hk') hzk
          simp [hnot]
        · intro h; exact absurd hk h
      rw [hΦk, Finset.sum_eq_single k]
      · simp [hzk]
      · intro l hl hlk
        have hnot : z.1 ∉ Set.Ioc (τ l) (τ (l + 1)) :=
          Set.disjoint_right.mp (hdisj hlk (Finset.mem_range.mp hl) hk') hzk
        simp [hnot]
      · intro h; exact absurd hk h
    · push Not at hmem
      have hΦ0 : Φ z.1 z.2 = 0 := by
        rw [hΦ_eq_sum]
        exact Finset.sum_eq_zero fun k hk ↦ by simp [hmem k hk]
      rw [hΦ0, norm_zero, Real.zero_rpow hp0.ne']
      exact (Finset.sum_eq_zero fun k hk ↦ by simp [hmem k hk]).symm
  have hterm_int (k : ℕ) (hk : k < n) :
      Integrable (fun z : ℝ≥0 × Ω ↦
        (Set.Ioc (τ k) (τ (k + 1))).indicator (fun _ ↦ ‖G k z.2‖ ^ p) z.1)
        ((timeMeasure t).prod P) := by
    have hprod_eq : (fun z : ℝ≥0 × Ω ↦
        (Set.Ioc (τ k) (τ (k + 1))).indicator (fun _ ↦ ‖G k z.2‖ ^ p) z.1) =
        fun z ↦ (Set.Ioc (τ k) (τ (k + 1))).indicator (fun _ ↦ (1 : ℝ)) z.1 * ‖G k z.2‖ ^ p := by
      ext ⟨s, ω⟩; by_cases hs : s ∈ Set.Ioc (τ k) (τ (k + 1)) <;> simp [hs]
    rw [hprod_eq]
    have h1 : Integrable ((Set.Ioc (τ k) (τ (k + 1))).indicator (fun _ : ℝ≥0 ↦ (1 : ℝ)))
        (timeMeasure t) := (integrable_const (1 : ℝ)).indicator measurableSet_Ioc
    have h2 : Integrable (fun ω ↦ ‖G k ω‖ ^ p) P :=
      ((hG_lp k hk).integrable_norm_rpow hp_ne ENNReal.ofReal_ne_top).congr (.of_forall fun ω ↦ by
        dsimp only; rw [ENNReal.toReal_ofReal hp0.le])
    exact h1.mul_prod h2
  have hΦ_aem : AEStronglyMeasurable (Function.uncurry Φ) ((timeMeasure t).prod P) := by
    have heq : Function.uncurry Φ = fun z : ℝ≥0 × Ω ↦
        ∑ k ∈ range n,
          (Set.Ioc (τ k) (τ (k + 1)) ×ˢ (Set.univ : Set Ω)).indicator (fun z' ↦ G k z'.2) z := by
      funext ⟨s, ω⟩
      rw [Function.uncurry_apply_pair, hΦ_eq_sum]
      refine sum_congr rfl fun k _ ↦ ?_
      by_cases hs : s ∈ Set.Ioc (τ k) (τ (k + 1)) <;> simp [hs]
    rw [heq]
    refine Finset.aestronglyMeasurable_fun_sum (range n) fun k hk ↦ ?_
    exact (hG_lp k (Finset.mem_range.mp hk)).aestronglyMeasurable.comp_snd.indicator
      (measurableSet_Ioc.prod MeasurableSet.univ)
  have hΦ_lp : MemLp (Function.uncurry Φ) (ENNReal.ofReal p) ((timeMeasure t).prod P) := by
    rw [memLp_iff_lintegral_rpow_eNorm_lt_top hp_ne ENNReal.ofReal_ne_top hΦ_aem,
      ENNReal.toReal_ofReal hp0.le]
    have hpow_int : Integrable (fun z : ℝ≥0 × Ω ↦ ‖Φ z.1 z.2‖ ^ p) ((timeMeasure t).prod P) := by
      simp_rw [hnorm_eq]
      exact integrable_finsetSum (range n) fun k hk ↦ hterm_int k (Finset.mem_range.mp hk)
    have hcongr : (fun z : ℝ≥0 × Ω ↦ ‖Function.uncurry Φ z‖ₑ ^ p) =
        fun z ↦ ENNReal.ofReal (‖Φ z.1 z.2‖ ^ p) := by
      ext ⟨s, ω⟩
      rw [Function.uncurry_apply_pair, ← ofReal_norm,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
    rw [hcongr]
    exact (hasFiniteIntegral_iff_ofReal
      (.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)).mp hpow_int.2
  have hae_eq : vecItoIntegral hW Φ t =ᵐ[P] vecSimpleGains τ n G W t := by
    have hcoord (i : Fin d) (j : Fin m) :
        ∀ᵐ ω ∂P,
          (hW.coord_isFilteredPreBrownianReal j).itoIntegral (fun s ω' ↦ Φ s ω' i j) t ω =
            simpleGains τ n (fun k ω' ↦ G k ω' i j) (W j) t ω := by
      have hind := (hW.coord_isFilteredPreBrownianReal j).itoIntegral_simpleHolding_indist
        (hW_cont j) hτ (fun k hk ↦ hG_entry_meas k hk i j) (fun k hk ↦ hG_entry_lp2 k hk i j)
      exact hind.mono fun ω hω ↦ hω t
    have hall : ∀ᵐ ω ∂P, ∀ (i : Fin d) (j : Fin m),
        (hW.coord_isFilteredPreBrownianReal j).itoIntegral (fun s ω' ↦ Φ s ω' i j) t ω =
          simpleGains τ n (fun k ω' ↦ G k ω' i j) (W j) t ω :=
      ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hcoord i j
    filter_upwards [hall] with ω hω
    ext i
    simp only [vecItoIntegral_apply, vecSimpleGains_apply]
    exact sum_congr rfl fun j _ ↦ hω i j
  have hint_eq : ∫ z, ‖Φ z.1 z.2‖ ^ p ∂((timeMeasure t).prod P) =
      ∑ k ∈ range n, max 0 (min (t : ℝ) (τ (k + 1) : ℝ) - (τ k : ℝ)) * ∫ ω, ‖G k ω‖ ^ p ∂P := by
    simp_rw [hnorm_eq]
    rw [integral_finsetSum _ fun k hk ↦ hterm_int k (Finset.mem_range.mp hk)]
    refine sum_congr rfl fun k hk ↦ ?_
    have hprod_eq : (fun z : ℝ≥0 × Ω ↦
        (Set.Ioc (τ k) (τ (k + 1))).indicator (fun _ ↦ ‖G k z.2‖ ^ p) z.1) =
        fun z ↦ (Set.Ioc (τ k) (τ (k + 1))).indicator (1 : ℝ≥0 → ℝ) z.1 * ‖G k z.2‖ ^ p := by
      ext ⟨s, ω⟩; by_cases hs : s ∈ Set.Ioc (τ k) (τ (k + 1)) <;> simp [hs]
    rw [hprod_eq,
      integral_prod_mul ((Set.Ioc (τ k) (τ (k + 1))).indicator (1 : ℝ≥0 → ℝ))
        (fun ω ↦ ‖G k ω‖ ^ p),
      integral_indicator_one measurableSet_Ioc, timeMeasure_Ioc_real t (τ k) (τ (k + 1))]
  exact ⟨hΦ_bi, hΦ_lp, hae_eq, hint_eq⟩

/-- `L^p` membership (`2 ≤ p`) of `vecSimpleGains τ n G W t`. -/
theorem memLp_vecSimpleGains {d m : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ j : Fin m, ∀ᵐ ω ∂P, Continuous (fun s ↦ W j s ω))
    {τ : ℕ → ℝ≥0} {n : ℕ} {G : ℕ → Ω → Matrix (Fin d) (Fin m) ℝ}
    (hτ : MonotoneOn τ (Set.Iic n))
    (hG_meas : ∀ k < n, StronglyMeasurable[ℱ (τ k)] (G k))
    {p : ℝ} (hp : 2 ≤ p)
    (hG_lp : ∀ k < n, MemLp (G k) (ENNReal.ofReal p) P) (t : ℝ≥0) :
    MemLp (vecSimpleGains τ n G W t) (ENNReal.ofReal p) P := by
  obtain ⟨hΦ_bi, hΦ_lp, hae_eq, _⟩ :=
    simpleHolding_matrix_bridge hW hW_cont hτ hG_meas hp hG_lp t
  exact (memLp_vecItoIntegral hW hW_cont hΦ_bi t hp hΦ_lp).ae_eq hae_eq

/-- **Vector `L^p` Burkholder–Davis–Gundy inequality (`2 ≤ p`) for elementary gains
`vecSimpleGains`**, obtained by bridging through `itoIntegral_simpleHolding_indist`. -/
theorem integral_rpow_norm_vecSimpleGains_le {d m : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ j : Fin m, ∀ᵐ ω ∂P, Continuous (fun s ↦ W j s ω))
    {τ : ℕ → ℝ≥0} {n : ℕ} {G : ℕ → Ω → Matrix (Fin d) (Fin m) ℝ}
    (hτ : MonotoneOn τ (Set.Iic n))
    (hG_meas : ∀ k < n, StronglyMeasurable[ℱ (τ k)] (G k))
    {p : ℝ} (hp : 2 ≤ p)
    (hG_lp : ∀ k < n, MemLp (G k) (ENNReal.ofReal p) P) (t : ℝ≥0) :
    ∫ ω, ‖vecSimpleGains τ n G W t ω‖ ^ p ∂P ≤
      multidimBdgConst d m p * (t : ℝ) ^ (p / 2 - 1) *
        ∑ k ∈ range n,
          max 0 (min (t : ℝ) (τ (k + 1) : ℝ) - (τ k : ℝ)) * ∫ ω, ‖G k ω‖ ^ p ∂P := by
  obtain ⟨hΦ_bi, hΦ_lp, hae_eq, hint_eq⟩ :=
    simpleHolding_matrix_bridge hW hW_cont hτ hG_meas hp hG_lp t
  have hcongr : ∫ ω, ‖vecSimpleGains τ n G W t ω‖ ^ p ∂P =
      ∫ ω, ‖vecItoIntegral hW
        (fun s ω ↦ Matrix.of fun i j ↦ simpleHolding τ n (fun k ω' ↦ G k ω' i j) s ω) t ω‖ ^ p ∂P :=
    integral_congr_ae (hae_eq.symm.mono fun ω hω ↦ by dsimp only; rw [hω])
  rw [hcongr, ← hint_eq]
  exact integral_rpow_norm_vecItoIntegral_le hW hW_cont hΦ_bi t hp hΦ_lp

end VectorBdg

/-! ### 4. Multidimensional Uniform Mesh and Euler–Maruyama Scheme -/

section MultidimEuler

variable {Ω : Type*}

/-- Uniform time mesh `k ↦ k * (T / n)` on `[0, T]`. -/
def multidimUniformMesh (T : ℝ≥0) (n : ℕ) (k : ℕ) : ℝ≥0 :=
  (k : ℝ≥0) * (T / (n : ℝ≥0))

/-- Function-level definition of `multidimUniformMesh`. -/
theorem multidimUniformMesh_def (T : ℝ≥0) (n : ℕ) :
    multidimUniformMesh T n = fun k : ℕ ↦ (k : ℝ≥0) * (T / (n : ℝ≥0)) := by rfl

/-- Evaluation formula for `multidimUniformMesh`. -/
@[simp, grind =] theorem multidimUniformMesh_apply (T : ℝ≥0) (n k : ℕ) :
    multidimUniformMesh T n k = (k : ℝ≥0) * (T / (n : ℝ≥0)) := by rfl

/-- Initial mesh point of `multidimUniformMesh` is `0`. -/
theorem multidimUniformMesh_zero (T : ℝ≥0) (n : ℕ) : multidimUniformMesh T n 0 = 0 := by
  simp

/-- Terminal mesh point of `multidimUniformMesh` equals `T` for `n ≠ 0`. -/
theorem multidimUniformMesh_last (T : ℝ≥0) {n : ℕ} (hn : n ≠ 0) :
    multidimUniformMesh T n n = T := by
  rw [multidimUniformMesh_apply, mul_div_cancel₀ T (Nat.cast_ne_zero.mpr hn)]

/-- Monotonicity of `multidimUniformMesh T n`. -/
theorem monotone_multidimUniformMesh (T : ℝ≥0) (n : ℕ) : Monotone (multidimUniformMesh T n) := by
  intro j k hjk
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hjk) zero_le

/-- One-step multidimensional Euler–Maruyama update `x + dt • a(x) + b(x) dw`. -/
def matrixEulerStep {d m : ℕ}
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (dt : ℝ) (dw : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin d) :=
  x + dt • a x + WithLp.toLp 2 (b x *ᵥ dw.ofLp)

/-- Function-level definition of `matrixEulerStep`. -/
theorem matrixEulerStep_def {d m : ℕ}
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ) :
    matrixEulerStep a b = fun x dt dw ↦ x + dt • a x + WithLp.toLp 2 (b x *ᵥ dw.ofLp) := by rfl

/-- Pointwise evaluation formula for `matrixEulerStep`. -/
@[simp, grind =] theorem matrixEulerStep_apply {d m : ℕ}
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (dt : ℝ) (dw : EuclideanSpace ℝ (Fin m)) :
    matrixEulerStep a b x dt dw = x + dt • a x + WithLp.toLp 2 (b x *ᵥ dw.ofLp) := by rfl

/-- Discrete multidimensional Euler–Maruyama grid iterates along partition `τ` and driver `W`. -/
def matrixEulerGrid {d m : ℕ}
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ)
    (τ : ℕ → ℝ≥0) (W : Fin m → ℝ≥0 → Ω → ℝ)
    (X₀ : Ω → EuclideanSpace ℝ (Fin d)) : ℕ → Ω → EuclideanSpace ℝ (Fin d) :=
  Nat.rec X₀ fun k X ω ↦
    matrixEulerStep a b (X ω) ((τ (k + 1) : ℝ) - (τ k : ℝ))
      (WithLp.toLp 2 fun j ↦ W j (τ (k + 1)) ω - W j (τ k) ω)

/-- Function-level definition of `matrixEulerGrid`. -/
theorem matrixEulerGrid_def {d m : ℕ}
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ)
    (τ : ℕ → ℝ≥0) (W : Fin m → ℝ≥0 → Ω → ℝ)
    (X₀ : Ω → EuclideanSpace ℝ (Fin d)) :
    matrixEulerGrid a b τ W X₀ = Nat.rec X₀ fun k X ω ↦
      matrixEulerStep a b (X ω) ((τ (k + 1) : ℝ) - (τ k : ℝ))
        (WithLp.toLp 2 fun j ↦ W j (τ (k + 1)) ω - W j (τ k) ω) := by rfl

/-- Initial value of `matrixEulerGrid`. -/
@[simp, grind =] theorem matrixEulerGrid_zero {d m : ℕ}
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ)
    (τ : ℕ → ℝ≥0) (W : Fin m → ℝ≥0 → Ω → ℝ)
    (X₀ : Ω → EuclideanSpace ℝ (Fin d)) :
    matrixEulerGrid a b τ W X₀ 0 = X₀ := by rfl

/-- One-step recursion for `matrixEulerGrid`. -/
@[simp, grind =] theorem matrixEulerGrid_succ {d m : ℕ}
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ)
    (τ : ℕ → ℝ≥0) (W : Fin m → ℝ≥0 → Ω → ℝ)
    (X₀ : Ω → EuclideanSpace ℝ (Fin d)) (k : ℕ) (ω : Ω) :
    matrixEulerGrid a b τ W X₀ (k + 1) ω =
      matrixEulerStep a b (matrixEulerGrid a b τ W X₀ k ω)
        ((τ (k + 1) : ℝ) - (τ k : ℝ))
        (WithLp.toLp 2 fun j ↦ W j (τ (k + 1)) ω - W j (τ k) ω) := by rfl

/-- Continuous-time multidimensional Euler–Maruyama interpolation on `n` partition steps. -/
def matrixEulerCont {d m : ℕ}
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ)
    (τ : ℕ → ℝ≥0) (n : ℕ) (W : Fin m → ℝ≥0 → Ω → ℝ)
    (X₀ : Ω → EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) (ω : Ω) :
    EuclideanSpace ℝ (Fin d) :=
  X₀ ω +
    (∑ k ∈ range n,
      ((min (τ (k + 1)) t : ℝ) - (min (τ k) t : ℝ)) •
        a (matrixEulerGrid a b τ W X₀ k ω)) +
    vecSimpleGains τ n (fun k ω' ↦ b (matrixEulerGrid a b τ W X₀ k ω')) W t ω

/-- Function-level definition of `matrixEulerCont`. -/
theorem matrixEulerCont_def {d m : ℕ}
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ)
    (τ : ℕ → ℝ≥0) (n : ℕ) (W : Fin m → ℝ≥0 → Ω → ℝ)
    (X₀ : Ω → EuclideanSpace ℝ (Fin d)) :
    matrixEulerCont a b τ n W X₀ = fun (t : ℝ≥0) ω ↦
      X₀ ω +
        (∑ k ∈ range n,
          ((min (τ (k + 1)) t : ℝ) - (min (τ k) t : ℝ)) •
            a (matrixEulerGrid a b τ W X₀ k ω)) +
        vecSimpleGains τ n (fun k ω' ↦ b (matrixEulerGrid a b τ W X₀ k ω')) W t ω := by rfl

/-- Pointwise evaluation formula for `matrixEulerCont`. -/
@[simp, grind =] theorem matrixEulerCont_apply {d m : ℕ}
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ)
    (τ : ℕ → ℝ≥0) (n : ℕ) (W : Fin m → ℝ≥0 → Ω → ℝ)
    (X₀ : Ω → EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) (ω : Ω) :
    matrixEulerCont a b τ n W X₀ t ω =
      X₀ ω +
        (∑ k ∈ range n,
          ((min (τ (k + 1)) t : ℝ) - (min (τ k) t : ℝ)) •
            a (matrixEulerGrid a b τ W X₀ k ω)) +
        vecSimpleGains τ n (fun k ω' ↦ b (matrixEulerGrid a b τ W X₀ k ω')) W t ω := by rfl

private lemma matrixEulerGrid_eq_add_sum {d m : ℕ}
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ)
    (τ : ℕ → ℝ≥0) (W : Fin m → ℝ≥0 → Ω → ℝ)
    (X₀ : Ω → EuclideanSpace ℝ (Fin d)) (k : ℕ) (ω : Ω) :
    matrixEulerGrid a b τ W X₀ k ω =
      X₀ ω +
        (∑ r ∈ range k, ((τ (r + 1) : ℝ) - (τ r : ℝ)) • a (matrixEulerGrid a b τ W X₀ r ω)) +
        WithLp.toLp 2 (fun i : Fin d ↦
          ∑ j : Fin m, ∑ r ∈ range k,
            b (matrixEulerGrid a b τ W X₀ r ω) i j * (W j (τ (r + 1)) ω - W j (τ r) ω)) := by
  induction k with
  | zero =>
    ext i
    simp
  | succ k ih =>
    rw [matrixEulerGrid_succ, matrixEulerStep_apply]
    nth_rw 1 [ih]
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, sum_range_succ, sum_add_distrib]
    ring

/-- At every mesh point `τ k` (`k ≤ n`) of a monotone partition `τ`, the continuous interpolation
`matrixEulerCont` coincides pointwise with `matrixEulerGrid`. -/
theorem matrixEulerCont_mesh {d m : ℕ}
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ)
    {τ : ℕ → ℝ≥0} {n k : ℕ} (hτ : MonotoneOn τ (Set.Iic n)) (hk : k ≤ n)
    (W : Fin m → ℝ≥0 → Ω → ℝ) (X₀ : Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    matrixEulerCont a b τ n W X₀ (τ k) ω = matrixEulerGrid a b τ W X₀ k ω := by
  rw [matrixEulerCont_apply, matrixEulerGrid_eq_add_sum]
  have hdrift :
      ∑ r ∈ range n,
        ((min (τ (r + 1)) (τ k) : ℝ) - (min (τ r) (τ k) : ℝ)) •
          a (matrixEulerGrid a b τ W X₀ r ω) =
      ∑ r ∈ range k,
        ((τ (r + 1) : ℝ) - (τ r : ℝ)) • a (matrixEulerGrid a b τ W X₀ r ω) := by
    rw [← Finset.sum_subset (range_mono hk)]
    · refine sum_congr rfl fun r hr ↦ ?_
      have hr' := Finset.mem_range.mp hr
      have h1 : τ (r + 1) ≤ τ k :=
        hτ (Nat.succ_le_of_lt (hr'.trans_le hk)) hk (Nat.succ_le_of_lt hr')
      have h2 : τ r ≤ τ k := hτ (hr'.le.trans hk) hk hr'.le
      rw [min_eq_left (NNReal.coe_le_coe.mpr h1), min_eq_left (NNReal.coe_le_coe.mpr h2)]
    · intro r hr hnot
      have hr' := Finset.mem_range.mp hr
      have hkr : k ≤ r := not_lt.mp (by simpa [Finset.mem_range] using hnot)
      have h1 : τ k ≤ τ (r + 1) := hτ hk (Nat.succ_le_of_lt hr') (hkr.trans (Nat.le_succ r))
      have h2 : τ k ≤ τ r := hτ hk hr'.le hkr
      rw [min_eq_right (NNReal.coe_le_coe.mpr h1), min_eq_right (NNReal.coe_le_coe.mpr h2),
        sub_self, zero_smul]
  rw [hdrift]
  congr 1
  ext i
  simp only [vecSimpleGains_apply]
  refine sum_congr rfl fun j _ ↦ ?_
  exact simpleGains_apply_eq_sum hτ hk (W j) ω

/-- When the diffusion coefficient `b` vanishes identically, `matrixEulerCont` reduces to the
initial value plus the drift sum. -/
theorem matrixEulerCont_zero_diff {d m : ℕ}
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (τ : ℕ → ℝ≥0) (n : ℕ) (W : Fin m → ℝ≥0 → Ω → ℝ)
    (X₀ : Ω → EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) (ω : Ω) :
    matrixEulerCont a (0 : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ) τ n W X₀ t ω =
      X₀ ω + ∑ k ∈ range n,
        ((min (τ (k + 1)) t : ℝ) - (min (τ k) t : ℝ)) •
          a (matrixEulerGrid a 0 τ W X₀ k ω) := by
  rw [matrixEulerCont_apply]
  have h0 : vecSimpleGains τ n (fun k ω' ↦ (0 : Matrix (Fin d) (Fin m) ℝ)) W t ω = 0 := by
    ext i
    simp [vecSimpleGains_apply, simpleGains_def]
  rw [show (fun k ω' ↦ (0 : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ)
      (matrixEulerGrid a 0 τ W X₀ k ω')) = fun _ _ ↦ 0 from rfl, h0, add_zero]

end MultidimEuler

end ProbabilityTheory

