module

public import PaperLib.Analysis.DiscreteFractional.RiemannLiouville

import Mathlib.Analysis.Analytic.Binomial

/-!
# Discrete Ray Convolutions and Unit-Step Discrete Laplace Transforms

This module develops finite ray convolutions, the unit-step discrete time-scale Laplace transform
on real rays, and its operational laws for falling factorial powers and delta Riemann--Liouville
fractional differences under standard Lean axioms:

1. **Discrete ray convolution (`DiscreteFractional.rayConv`)**: finite ray convolution
   `(f *_{t₀} g)(t) = ∑_{s = t₀}^t f(t - s + t₀) g(s)` with vanishing below `t₀`, natural-step
   summation, and ray congruence.
2. **Discrete Laplace transform (`DiscreteFractional.discreteLaplace`)**: unit-step Laplace
   transform `R_{t₀}(f)(s) = ∑' k : ℕ, (1 / (s + 1)) ^ (t₀ + k + 1) * f(t₀ + k)` with ray
   congruence, linearity, finite-prefix peeling, and shift scaling.
3. **Falling-power, convolution, and Riemann--Liouville transform laws**: binomial-series evaluation
   `DiscreteFractional.discreteLaplace_fallingPow`, Mertens Cauchy-product convolution theorem
   `DiscreteFractional.discreteLaplace_rayConv`, multichoose expansions
   `DiscreteFractional.deltaFracSum_eq_sum_multichoose` and
   `DiscreteFractional.deltaRLDiff_eq_sum_multichoose`, and the Riemann--Liouville fractional
   difference Laplace law `DiscreteFractional.discreteLaplace_deltaRLDiff`.

## Main declarations

* `DiscreteFractional.rayConv`, `DiscreteFractional.rayConv_def`,
  `DiscreteFractional.rayConv_of_lt`, `DiscreteFractional.rayConv_add_natCast`,
  `DiscreteFractional.rayConv_congr`, `DiscreteFractional.rayConv_congr_of_mem_discreteRay`:
  finite discrete ray convolution and congruence properties.
* `DiscreteFractional.discreteLaplace`, `DiscreteFractional.discreteLaplace_def`,
  `DiscreteFractional.discreteLaplace_congr`, `DiscreteFractional.discreteLaplace_zero`,
  `DiscreteFractional.discreteLaplace_add`, `DiscreteFractional.discreteLaplace_sub`,
  `DiscreteFractional.discreteLaplace_smul`, `DiscreteFractional.discreteLaplace_shift_nat`,
  `DiscreteFractional.discreteLaplace_add_one`, `DiscreteFractional.discreteLaplace_comp_add`:
  discrete Laplace transform and operational identities.
* `DiscreteFractional.summable_discreteLaplace_fallingPow`,
  `DiscreteFractional.discreteLaplace_fallingPow`: Laplace transform of falling factorial powers.
* `DiscreteFractional.summable_discreteLaplace_rayConv`,
  `DiscreteFractional.discreteLaplace_rayConv`: discrete convolution theorem.
* `DiscreteFractional.deltaFracSum_eq_sum_multichoose`,
  `DiscreteFractional.deltaRLDiff_eq_sum_multichoose`,
  `DiscreteFractional.summable_norm_discreteLaplace_deltaRLDiff`,
  `DiscreteFractional.summable_discreteLaplace_deltaRLDiff`,
  `DiscreteFractional.discreteLaplace_deltaRLDiff`: multichoose expansions and Riemann--Liouville
  fractional-difference Laplace transform.
* `DiscreteFractional.discreteLaplace_fallingPow_one_witness`: positive evaluation check.

## References

* Alberto Cabada, Nikolay D. Dimitrov, Jagan Mohan Jonnalagadda, *Green's Functions and
  Existence of Solutions of Nonlinear Fractional Implicit Difference Equations with Dirichlet
  Boundary Conditions*, arXiv:2212.08851 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace DiscreteFractional

section RayConv

/-- Finite unit-stepped ray convolution `(f *_{t₀} g)(t) = ∑_{s = t₀}^t f(t - s + t₀) g(s)`. -/
noncomputable def rayConv (t₀ : ℝ) (f g : ℝ → ℝ) (t : ℝ) : ℝ :=
  raySum t₀ t (fun s ↦ f (t - s + t₀) * g s)

/-- Unfolding identity for `DiscreteFractional.rayConv`. -/
theorem rayConv_def (t₀ : ℝ) (f g : ℝ → ℝ) (t : ℝ) :
    rayConv t₀ f g t = raySum t₀ t (fun s ↦ f (t - s + t₀) * g s) := by
  rfl

/-- Empty ray convolution vanishes when `t < t₀`. -/
@[simp]
theorem rayConv_of_lt {t₀ t : ℝ} (ht : t < t₀) (f g : ℝ → ℝ) :
    rayConv t₀ f g t = 0 := by
  rw [rayConv_def, raySum_of_lt ht]

/-- Evaluation of `rayConv t₀ f g` at `t₀ + n` as a `Finset.range (n + 1)` sum. -/
theorem rayConv_add_natCast (t₀ : ℝ) (f g : ℝ → ℝ) (n : ℕ) :
    rayConv t₀ f g (t₀ + (n : ℝ)) =
      ∑ k ∈ Finset.range (n + 1), f (t₀ + ((n - k : ℕ) : ℝ)) * g (t₀ + (k : ℝ)) := by
  rw [rayConv_def, raySum_add_natCast]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Nat.cast_sub hkn]
  ring_nf

/-- Congruence for `rayConv`: if `f₁, f₂` agree on `[t₀, t]` and `g₁, g₂` agree on
`discreteRay t₀ ∩ (-∞, t]`, then `rayConv t₀ f₁ g₁ t = rayConv t₀ f₂ g₂ t`. -/
theorem rayConv_congr {t₀ t : ℝ} {f₁ f₂ g₁ g₂ : ℝ → ℝ}
    (hf : ∀ x, t₀ ≤ x → x ≤ t → f₁ x = f₂ x)
    (hg : ∀ x ∈ discreteRay t₀, x ≤ t → g₁ x = g₂ x) :
    rayConv t₀ f₁ g₁ t = rayConv t₀ f₂ g₂ t := by
  rw [rayConv_def, rayConv_def]
  refine raySum_congr fun s hs hst ↦ ?_
  have hs0 : t₀ ≤ s := le_of_mem_discreteRay hs
  rw [hf (t - s + t₀) (by linarith) (by linarith), hg s hs hst]

/-- Congruence for `rayConv` when `t ∈ discreteRay t₀`: agreeing on `discreteRay t₀ ∩ (-∞, t]`
suffices for both factors. -/
theorem rayConv_congr_of_mem_discreteRay {t₀ t : ℝ} (ht : t ∈ discreteRay t₀)
    {f₁ f₂ g₁ g₂ : ℝ → ℝ}
    (hf : ∀ x ∈ discreteRay t₀, x ≤ t → f₁ x = f₂ x)
    (hg : ∀ x ∈ discreteRay t₀, x ≤ t → g₁ x = g₂ x) :
    rayConv t₀ f₁ g₁ t = rayConv t₀ f₂ g₂ t := by
  obtain ⟨n, rfl⟩ := eq_add_natCast_of_mem_discreteRay ht
  rw [rayConv_add_natCast, rayConv_add_natCast]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h1 : t₀ + ((n - k : ℕ) : ℝ) ≤ t₀ + (n : ℝ) := by
    gcongr
    exact Nat.sub_le n k
  have h2 : t₀ + (k : ℝ) ≤ t₀ + (n : ℝ) := by
    gcongr
  rw [hf _ (add_natCast_mem_discreteRay t₀ (n - k)) h1,
    hg _ (add_natCast_mem_discreteRay t₀ k) h2]

end RayConv

section DiscreteLaplace

/-- Discrete Laplace transform on the unit-stepped ray starting at `t₀`:
`R_{t₀}(f)(s) = ∑' k : ℕ, (1 / (s + 1)) ^ (t₀ + k + 1) * f (t₀ + k)`. -/
noncomputable def discreteLaplace (t₀ : ℝ) (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∑' k : ℕ, (1 / (s + 1)) ^ (t₀ + (k : ℝ) + 1) * f (t₀ + (k : ℝ))

/-- Unfolding identity for `DiscreteFractional.discreteLaplace`. -/
theorem discreteLaplace_def (t₀ : ℝ) (f : ℝ → ℝ) (s : ℝ) :
    discreteLaplace t₀ f s =
      ∑' k : ℕ, (1 / (s + 1)) ^ (t₀ + (k : ℝ) + 1) * f (t₀ + (k : ℝ)) := by
  rfl

/-- Congruence for `discreteLaplace`: functions agreeing on `discreteRay t₀` have equal discrete
Laplace transforms starting at `t₀`. -/
theorem discreteLaplace_congr {t₀ s : ℝ} {f₁ f₂ : ℝ → ℝ}
    (h : ∀ t ∈ discreteRay t₀, f₁ t = f₂ t) :
    discreteLaplace t₀ f₁ s = discreteLaplace t₀ f₂ s := by
  rw [discreteLaplace_def, discreteLaplace_def]
  refine tsum_congr fun k ↦ ?_
  rw [h (t₀ + (k : ℝ)) (add_natCast_mem_discreteRay t₀ k)]

/-- Discrete Laplace transform of the zero function vanishes. -/
@[simp]
theorem discreteLaplace_zero (t₀ s : ℝ) : discreteLaplace t₀ (fun _ ↦ 0) s = 0 := by
  simp [discreteLaplace_def]

/-- Additivity of `discreteLaplace` under termwise summability. -/
theorem discreteLaplace_add {t₀ s : ℝ} {f g : ℝ → ℝ}
    (hf : Summable (fun k : ℕ ↦ (1 / (s + 1)) ^ (t₀ + (k : ℝ) + 1) * f (t₀ + (k : ℝ))))
    (hg : Summable (fun k : ℕ ↦ (1 / (s + 1)) ^ (t₀ + (k : ℝ) + 1) * g (t₀ + (k : ℝ)))) :
    discreteLaplace t₀ (fun t ↦ f t + g t) s = discreteLaplace t₀ f s + discreteLaplace t₀ g s := by
  simp only [discreteLaplace_def, mul_add]
  exact hf.tsum_add hg

/-- Subtractivity of `discreteLaplace` under termwise summability. -/
theorem discreteLaplace_sub {t₀ s : ℝ} {f g : ℝ → ℝ}
    (hf : Summable (fun k : ℕ ↦ (1 / (s + 1)) ^ (t₀ + (k : ℝ) + 1) * f (t₀ + (k : ℝ))))
    (hg : Summable (fun k : ℕ ↦ (1 / (s + 1)) ^ (t₀ + (k : ℝ) + 1) * g (t₀ + (k : ℝ)))) :
    discreteLaplace t₀ (fun t ↦ f t - g t) s = discreteLaplace t₀ f s - discreteLaplace t₀ g s := by
  simp only [discreteLaplace_def, mul_sub]
  exact hf.tsum_sub hg

/-- Scalar homogeneity of `discreteLaplace`. -/
theorem discreteLaplace_smul (t₀ c : ℝ) (f : ℝ → ℝ) (s : ℝ) :
    discreteLaplace t₀ (fun t ↦ c * f t) s = c * discreteLaplace t₀ f s := by
  rw [discreteLaplace_def, discreteLaplace_def, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  ring

/-- Peeling `n : ℕ` initial terms off `discreteLaplace t₀ f s`. -/
theorem discreteLaplace_shift_nat {t₀ s : ℝ} {f : ℝ → ℝ}
    (hf : Summable (fun k : ℕ ↦ (1 / (s + 1)) ^ (t₀ + (k : ℝ) + 1) * f (t₀ + (k : ℝ))))
    (n : ℕ) :
    discreteLaplace t₀ f s =
      (∑ k ∈ Finset.range n, (1 / (s + 1)) ^ (t₀ + (k : ℝ) + 1) * f (t₀ + (k : ℝ))) +
        discreteLaplace (t₀ + (n : ℝ)) f s := by
  rw [discreteLaplace_def, discreteLaplace_def, ← hf.sum_add_tsum_nat_add n]
  congr 1
  refine tsum_congr fun k ↦ ?_
  push_cast
  ring_nf

/-- Peeling the `k = 0` term off `discreteLaplace t₀ f s`. -/
theorem discreteLaplace_add_one {t₀ s : ℝ} {f : ℝ → ℝ}
    (hf : Summable (fun k : ℕ ↦ (1 / (s + 1)) ^ (t₀ + (k : ℝ) + 1) * f (t₀ + (k : ℝ)))) :
    discreteLaplace t₀ f s =
      (1 / (s + 1)) ^ (t₀ + 1) * f t₀ + discreteLaplace (t₀ + 1) f s := by
  simpa using discreteLaplace_shift_nat hf 1

private lemma one_div_rpow_eq_mul_one_div_rpow {s a b : ℝ} (hs : 0 < s + 1) :
    (1 / (s + 1)) ^ a = (s + 1) ^ b * (1 / (s + 1)) ^ (a + b) := by
  rw [one_div, Real.inv_rpow hs.le, Real.inv_rpow hs.le, ← Real.rpow_neg hs.le,
    ← Real.rpow_neg hs.le, ← Real.rpow_add hs]
  congr 1
  ring

/-- Shifting the argument of `f` by `c` in `discreteLaplace` pulls out `(s + 1) ^ c` whenever
`0 < s + 1`. -/
theorem discreteLaplace_comp_add {t₀ c s : ℝ} (hs : 0 < s + 1) (f : ℝ → ℝ) :
    discreteLaplace t₀ (fun t ↦ f (t + c)) s = (s + 1) ^ c * discreteLaplace (t₀ + c) f s := by
  rw [discreteLaplace_def, discreteLaplace_def, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  have hpow : (1 / (s + 1)) ^ (t₀ + (k : ℝ) + 1) =
      (s + 1) ^ c * (1 / (s + 1)) ^ ((t₀ + c) + (k : ℝ) + 1) := by
    rw [one_div_rpow_eq_mul_one_div_rpow (b := c) hs]
    congr 2
    ring
  rw [hpow, add_right_comm t₀ (k : ℝ) c, mul_assoc]

private lemma summable_norm_discreteLaplace_comp_add_iff {t₀ c s : ℝ} (hs : 0 < s + 1)
    (f : ℝ → ℝ) :
    Summable (fun k : ℕ ↦ ‖(1 / (s + 1)) ^ (t₀ + (k : ℝ) + 1) * f ((t₀ + (k : ℝ)) + c)‖) ↔
      Summable (fun k : ℕ ↦
        ‖(1 / (s + 1)) ^ ((t₀ + c) + (k : ℝ) + 1) * f ((t₀ + c) + (k : ℝ))‖) := by
  have hne : ‖(s + 1) ^ c‖ ≠ 0 := norm_ne_zero_iff.mpr (Real.rpow_pos_of_pos hs c).ne'
  have hcongr :
      (fun k : ℕ ↦ ‖(1 / (s + 1)) ^ (t₀ + (k : ℝ) + 1) * f ((t₀ + (k : ℝ)) + c)‖) =
        fun k : ℕ ↦
          ‖(s + 1) ^ c‖ *
            ‖(1 / (s + 1)) ^ ((t₀ + c) + (k : ℝ) + 1) * f ((t₀ + c) + (k : ℝ))‖ := by
    ext k
    have hpow : (1 / (s + 1)) ^ (t₀ + (k : ℝ) + 1) =
        (s + 1) ^ c * (1 / (s + 1)) ^ ((t₀ + c) + (k : ℝ) + 1) := by
      rw [one_div_rpow_eq_mul_one_div_rpow (b := c) hs]
      congr 2
      ring
    rw [hpow, add_right_comm t₀ (k : ℝ) c, mul_assoc, norm_mul]
  rw [hcongr, summable_mul_left_iff hne]

end DiscreteLaplace

section FallingPowerTransform

private lemma hasSum_multichoose_mul_inv_pow {υ s : ℝ} (hs : 0 < s) :
    HasSum (fun k : ℕ ↦ Ring.multichoose υ k * ((s + 1)⁻¹) ^ k)
      ((s + 1) ^ υ / s ^ υ) := by
  have hs1 : 0 < s + 1 := by linarith
  let z : ℝ := (s + 1)⁻¹
  have hz_pos : 0 < z := inv_pos.mpr hs1
  have hz_lt : z < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hz_abs : |z| < 1 := abs_lt.mpr ⟨by linarith, hz_lt⟩
  have hz_mem : z ∈ Metric.eball (0 : ℝ) 1 := by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal, Metric.mem_ball,
      dist_zero_right, Real.norm_eq_abs]
    exact hz_abs
  have hsum := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero υ).hasSum hz_mem
  have hval : 1 / (1 - z) ^ υ = (s + 1) ^ υ / s ^ υ := by
    have hz1 : 1 - z = s / (s + 1) := by
      dsimp only [z]
      field_simp [hs1.ne']
      ring
    rw [hz1, Real.div_rpow hs.le hs1.le, one_div_div]
  rw [zero_add, hval] at hsum
  refine hsum.congr_fun fun k ↦ ?_
  dsimp only [z]
  rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, Ring.multichoose_eq υ k]

private lemma summable_norm_multichoose_mul_inv_pow (υ : ℝ) {s : ℝ} (hs : 0 < s) :
    Summable (fun k : ℕ ↦ ‖Ring.multichoose υ k * ((s + 1)⁻¹) ^ k‖) := by
  obtain ⟨K, hK⟩ := exists_nat_gt (-υ)
  have htail_sign : ∃ sg : ℝ, ∀ m : ℕ,
      0 ≤ sg * Ring.multichoose υ (K + m) ∧ |Ring.multichoose υ (K + m)| =
        sg * Ring.multichoose υ (K + m) := by
    have hK_ne : ∀ m : ℕ, 0 < υ + ((K + m : ℕ) : ℝ) := fun m ↦ by
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) m]
    let base := (ascPochhammer ℝ K).eval υ
    rcases le_total 0 base with hpos | hneg
    · refine ⟨1, fun m ↦ ?_⟩
      have hprod : 0 ≤ Ring.multichoose υ (K + m) := by
        have heval : 0 ≤ (ascPochhammer ℝ (K + m)).eval υ := by
          induction m with
          | zero => simpa using hpos
          | succ m ih =>
            rw [← Nat.add_assoc, ascPochhammer_succ_eval]
            exact mul_nonneg ih (by push_cast; linarith [hK_ne m])
        have hm := Ring.factorial_nsmul_multichoose_eq_ascPochhammer υ (K + m)
        rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at hm
        have hfac : (0 : ℝ) < ((K + m).factorial : ℝ) :=
          Nat.cast_pos.mpr (Nat.factorial_pos (K + m))
        rw [← hm] at heval
        exact nonneg_of_mul_nonneg_right heval hfac
      simp [abs_of_nonneg hprod, hprod]
    · refine ⟨-1, fun m ↦ ?_⟩
      have hprod : Ring.multichoose υ (K + m) ≤ 0 := by
        have heval : (ascPochhammer ℝ (K + m)).eval υ ≤ 0 := by
          induction m with
          | zero => simpa using hneg
          | succ m ih =>
            rw [← Nat.add_assoc, ascPochhammer_succ_eval]
            exact mul_nonpos_of_nonpos_of_nonneg ih (by push_cast; linarith [hK_ne m])
        have hm := Ring.factorial_nsmul_multichoose_eq_ascPochhammer υ (K + m)
        rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at hm
        have hfac : (0 : ℝ) < ((K + m).factorial : ℝ) :=
          Nat.cast_pos.mpr (Nat.factorial_pos (K + m))
        rw [← hm] at heval
        have hle0 : ((K + m).factorial : ℝ) * Ring.multichoose υ (K + m) ≤
            ((K + m).factorial : ℝ) * 0 := by
          simpa only [mul_zero] using heval
        exact le_of_mul_le_mul_left hle0 hfac
      rw [neg_one_mul, abs_of_nonpos hprod]
      exact ⟨by linarith, rfl⟩
  obtain ⟨sg, hsg⟩ := htail_sign
  have hsum := (hasSum_multichoose_mul_inv_pow (υ := υ) hs).summable
  have htail : Summable (fun m : ℕ ↦ sg * (Ring.multichoose υ (m + K) * ((s + 1)⁻¹) ^ (m + K))) :=
    ((summable_nat_add_iff K).mpr hsum).mul_left sg
  have htail_norm :
      Summable (fun m : ℕ ↦ ‖Ring.multichoose υ (m + K) * ((s + 1)⁻¹) ^ (m + K)‖) := by
    refine htail.congr fun m ↦ ?_
    have hz_pos : 0 < (s + 1)⁻¹ := inv_pos.mpr (by linarith)
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hz_pos, Nat.add_comm m K, (hsg m).2]
    ring
  exact (summable_nat_add_iff K).mp htail_norm

private lemma discreteLaplace_fallingPow_term_eq {υ s : ℝ} (hs : 0 < s) (hυ : Real.Gamma υ ≠ 0) :
    (fun k : ℕ ↦ (1 / (s + 1)) ^ ((υ - 1) + (k : ℝ) + 1) *
        Real.fallingPow ((υ - 1) + (k : ℝ)) (υ - 1)) =
      fun k : ℕ ↦ (Real.Gamma υ * (s + 1) ^ (-υ)) * (Ring.multichoose υ k * ((s + 1)⁻¹) ^ k) := by
  ext k
  have hs1 : 0 < s + 1 := by linarith
  have hpow : (1 / (s + 1)) ^ ((υ - 1) + (k : ℝ) + 1) =
      (s + 1) ^ (-υ) * ((s + 1)⁻¹) ^ k := by
    rw [one_div, Real.inv_rpow hs1.le, ← Real.rpow_neg hs1.le,
      show -((υ - 1) + (k : ℝ) + 1) = (-υ) + -(k : ℝ) by ring, Real.rpow_add hs1,
      Real.rpow_neg hs1.le (k : ℝ), Real.rpow_natCast, inv_pow]
  have hfp : Real.fallingPow ((υ - 1) + (k : ℝ)) (υ - 1) =
      Real.Gamma υ * Ring.multichoose υ k := by
    have h := Real.fallingPow_add_natCast_div_Gamma (μ := υ - 1) (by simpa using hυ) k
    rw [sub_add_cancel] at h
    rw [← h, mul_div_cancel₀ _ hυ]
  rw [hpow, hfp]
  ring

private lemma summable_norm_discreteLaplace_fallingPow {υ s : ℝ} (hs : 0 < s)
    (hυ : Real.Gamma υ ≠ 0) :
    Summable (fun k : ℕ ↦
      ‖(1 / (s + 1)) ^ ((υ - 1) + (k : ℝ) + 1) * Real.fallingPow ((υ - 1) + (k : ℝ)) (υ - 1)‖) := by
  refine ((summable_norm_multichoose_mul_inv_pow υ hs).mul_left
    ‖Real.Gamma υ * (s + 1) ^ (-υ)‖).congr fun k ↦ ?_
  have hterm := congrFun (discreteLaplace_fallingPow_term_eq hs hυ) k
  rw [← norm_mul, ← hterm]

/-- Summability of the discrete Laplace transform of `t ↦ Real.fallingPow t (υ - 1)` starting at
`υ - 1` whenever `0 < s` and `Real.Gamma υ ≠ 0`. -/
theorem summable_discreteLaplace_fallingPow {υ s : ℝ} (hs : 0 < s) (hυ : Real.Gamma υ ≠ 0) :
    Summable (fun k : ℕ ↦
      (1 / (s + 1)) ^ ((υ - 1) + (k : ℝ) + 1) * Real.fallingPow ((υ - 1) + (k : ℝ)) (υ - 1)) :=
  (summable_norm_discreteLaplace_fallingPow hs hυ).of_norm

/-- Discrete Laplace transform of the falling factorial power:
`discreteLaplace (υ - 1) (fun t ↦ Real.fallingPow t (υ - 1)) s = Real.Gamma υ / s ^ υ` whenever
`0 < s` and `Real.Gamma υ ≠ 0`. -/
theorem discreteLaplace_fallingPow {υ s : ℝ} (hs : 0 < s) (hυ : Real.Gamma υ ≠ 0) :
    discreteLaplace (υ - 1) (fun t ↦ Real.fallingPow t (υ - 1)) s = Real.Gamma υ / s ^ υ := by
  have hs1 : 0 < s + 1 := by linarith
  rw [discreteLaplace_def, discreteLaplace_fallingPow_term_eq hs hυ, tsum_mul_left,
    (hasSum_multichoose_mul_inv_pow (υ := υ) hs).tsum_eq]
  rw [mul_assoc, mul_div_assoc', ← Real.rpow_add hs1, neg_add_cancel, Real.rpow_zero, one_div,
    ← div_eq_mul_inv]

end FallingPowerTransform

section ConvolutionTheorem

private lemma discreteLaplace_rayConv_term_eq {t₀ s : ℝ} (hs : 0 < s + 1) (f g : ℝ → ℝ)
    (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        ((1 / (s + 1)) ^ (t₀ + (k : ℝ) + 1) * g (t₀ + (k : ℝ))) *
          ((1 / (s + 1)) ^ (t₀ + ((n - k : ℕ) : ℝ) + 1) * f (t₀ + ((n - k : ℕ) : ℝ))) =
      (s + 1) ^ (-(t₀ + 1)) *
        ((1 / (s + 1)) ^ (t₀ + (n : ℝ) + 1) * rayConv t₀ f g (t₀ + (n : ℝ))) := by
  rw [rayConv_add_natCast, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hpos : 0 < 1 / (s + 1) := one_div_pos.mpr hs
  have hpow1 : (1 / (s + 1)) ^ (t₀ + (k : ℝ) + 1) * (1 / (s + 1)) ^ (t₀ + ((n - k : ℕ) : ℝ) + 1) =
      (1 / (s + 1)) ^ (t₀ + 1) * (1 / (s + 1)) ^ (t₀ + (n : ℝ) + 1) := by
    rw [← Real.rpow_add hpos, ← Real.rpow_add hpos, Nat.cast_sub hkn]
    congr 1
    ring
  have hpow2 : (1 / (s + 1)) ^ (t₀ + 1) = (s + 1) ^ (-(t₀ + 1)) := by
    rw [one_div, Real.inv_rpow hs.le, Real.rpow_neg hs.le]
  calc ((1 / (s + 1)) ^ (t₀ + (k : ℝ) + 1) * g (t₀ + (k : ℝ))) *
          ((1 / (s + 1)) ^ (t₀ + ((n - k : ℕ) : ℝ) + 1) * f (t₀ + ((n - k : ℕ) : ℝ)))
      = ((1 / (s + 1)) ^ (t₀ + (k : ℝ) + 1) * (1 / (s + 1)) ^ (t₀ + ((n - k : ℕ) : ℝ) + 1)) *
          (f (t₀ + ((n - k : ℕ) : ℝ)) * g (t₀ + (k : ℝ))) := by ring
    _ = (s + 1) ^ (-(t₀ + 1)) *
          ((1 / (s + 1)) ^ (t₀ + (n : ℝ) + 1) *
            (f (t₀ + ((n - k : ℕ) : ℝ)) * g (t₀ + (k : ℝ)))) := by
        rw [hpow1, hpow2]
        ring

private lemma summable_norm_discreteLaplace_rayConv {t₀ s : ℝ} (hs : 0 < s + 1)
    {f g : ℝ → ℝ}
    (hf : Summable (fun k : ℕ ↦ ‖(1 / (s + 1)) ^ (t₀ + (k : ℝ) + 1) * f (t₀ + (k : ℝ))‖))
    (hg : Summable (fun k : ℕ ↦ ‖(1 / (s + 1)) ^ (t₀ + (k : ℝ) + 1) * g (t₀ + (k : ℝ))‖)) :
    Summable (fun n : ℕ ↦
      ‖(1 / (s + 1)) ^ (t₀ + (n : ℝ) + 1) * rayConv t₀ f g (t₀ + (n : ℝ))‖) := by
  have hc := summable_norm_sum_mul_range_of_summable_norm hg hf
  have hcongr :
      (fun n : ℕ ↦
          ‖(1 / (s + 1)) ^ (t₀ + (n : ℝ) + 1) * rayConv t₀ f g (t₀ + (n : ℝ))‖) =
        fun n : ℕ ↦
          (s + 1) ^ (t₀ + 1) *
            ‖∑ k ∈ Finset.range (n + 1),
                ((1 / (s + 1)) ^ (t₀ + (k : ℝ) + 1) * g (t₀ + (k : ℝ))) *
                  ((1 / (s + 1)) ^ (t₀ + ((n - k : ℕ) : ℝ) + 1) *
                    f (t₀ + ((n - k : ℕ) : ℝ)))‖ := by
    ext n
    rw [discreteLaplace_rayConv_term_eq hs f g n, norm_mul ((s + 1) ^ (-(t₀ + 1))),
      Real.norm_of_nonneg (Real.rpow_nonneg hs.le (-(t₀ + 1))), ← mul_assoc, ← Real.rpow_add hs,
      add_neg_cancel, Real.rpow_zero, one_mul]
  rw [hcongr]
  exact hc.mul_left _

/-- Summability of the discrete Laplace transform of `rayConv t₀ f g` under absolute summability of
the transforms of `f` and `g`. -/
theorem summable_discreteLaplace_rayConv {t₀ s : ℝ} (hs : 0 < s + 1) {f g : ℝ → ℝ}
    (hf : Summable (fun k : ℕ ↦ ‖(1 / (s + 1)) ^ (t₀ + (k : ℝ) + 1) * f (t₀ + (k : ℝ))‖))
    (hg : Summable (fun k : ℕ ↦ ‖(1 / (s + 1)) ^ (t₀ + (k : ℝ) + 1) * g (t₀ + (k : ℝ))‖)) :
    Summable (fun n : ℕ ↦
      (1 / (s + 1)) ^ (t₀ + (n : ℝ) + 1) * rayConv t₀ f g (t₀ + (n : ℝ))) :=
  (summable_norm_discreteLaplace_rayConv hs hf hg).of_norm

/-- Discrete convolution theorem for `discreteLaplace`: for `0 < s + 1`, under absolute summability
of the transforms of `f` and `g` starting at `t₀`,
`discreteLaplace t₀ (rayConv t₀ f g) s =
  (s + 1) ^ (t₀ + 1) * discreteLaplace t₀ f s * discreteLaplace t₀ g s`. -/
theorem discreteLaplace_rayConv {t₀ s : ℝ} (hs : 0 < s + 1) {f g : ℝ → ℝ}
    (hf : Summable (fun k : ℕ ↦ ‖(1 / (s + 1)) ^ (t₀ + (k : ℝ) + 1) * f (t₀ + (k : ℝ))‖))
    (hg : Summable (fun k : ℕ ↦ ‖(1 / (s + 1)) ^ (t₀ + (k : ℝ) + 1) * g (t₀ + (k : ℝ))‖)) :
    discreteLaplace t₀ (rayConv t₀ f g) s =
      (s + 1) ^ (t₀ + 1) * discreteLaplace t₀ f s * discreteLaplace t₀ g s := by
  have hprod := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hg hf
  have hcongr :
      (∑' n : ℕ, ∑ k ∈ Finset.range (n + 1),
          ((1 / (s + 1)) ^ (t₀ + (k : ℝ) + 1) * g (t₀ + (k : ℝ))) *
            ((1 / (s + 1)) ^ (t₀ + ((n - k : ℕ) : ℝ) + 1) * f (t₀ + ((n - k : ℕ) : ℝ)))) =
        (s + 1) ^ (-(t₀ + 1)) * discreteLaplace t₀ (rayConv t₀ f g) s := by
    rw [discreteLaplace_def, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    exact discreteLaplace_rayConv_term_eq hs f g n
  rw [← discreteLaplace_def, ← discreteLaplace_def, hcongr] at hprod
  have hmul := congrArg ((s + 1) ^ (t₀ + 1) * ·) hprod
  rw [← mul_assoc ((s + 1) ^ (t₀ + 1)) ((s + 1) ^ (-(t₀ + 1))), ← Real.rpow_add hs,
    add_neg_cancel, Real.rpow_zero, one_mul] at hmul
  rw [← hmul]
  ring

end ConvolutionTheorem

section DeltaRLDiffTransform

/-- Multichoose expansion of `deltaFracSum (α - n) (n - α) y m` for `α < n` and `m : ℕ`. -/
theorem deltaFracSum_eq_sum_multichoose {α : ℝ} {n : ℕ} (hα : α < (n : ℝ)) (y : ℝ → ℝ) (m : ℕ) :
    deltaFracSum (α - n) (n - α) y m =
      ∑ j ∈ Finset.range (m + 1), Ring.multichoose ((n : ℝ) - α) (m - j) * y (α - n + j) := by
  have hpos : 0 < (n : ℝ) - α := sub_pos.mpr hα
  have hΓ : Real.Gamma ((n : ℝ) - α) ≠ 0 := (Real.Gamma_pos_of_pos hpos).ne'
  rw [deltaFracSum_def, show (m : ℝ) - ((n : ℝ) - α) = (α - (n : ℝ)) + (m : ℝ) by ring,
    raySum_add_natCast, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have h1 : (m : ℝ) - (α - (n : ℝ) + (j : ℝ) + 1) = ((n : ℝ) - α - 1) + ((m - j : ℕ) : ℝ) := by
    rw [Nat.cast_sub hjm]
    ring
  have hmc := Real.fallingPow_add_natCast_div_Gamma (μ := (n : ℝ) - α - 1) (by simpa using hΓ)
    (m - j)
  rw [sub_add_cancel] at hmc
  have hdiv : (Real.Gamma ((n : ℝ) - α))⁻¹ *
      (Real.fallingPow ((m : ℝ) - (α - (n : ℝ) + (j : ℝ) + 1)) ((n : ℝ) - α - 1) *
        y (α - (n : ℝ) + (j : ℝ))) =
      (Real.fallingPow (((n : ℝ) - α - 1) + ((m - j : ℕ) : ℝ)) ((n : ℝ) - α - 1) /
        Real.Gamma ((n : ℝ) - α)) * y (α - (n : ℝ) + (j : ℝ)) := by
    rw [h1]
    ring
  rw [hdiv, hmc]

private lemma fwdDiff_iter_sum_multichoose (x₀ : ℝ) (y : ℝ → ℝ) :
    ∀ (k s : ℕ) (β : ℝ) (F : ℝ → ℝ),
      (∀ r : ℕ, F r = ∑ j ∈ Finset.range (r + s + 1),
        Ring.multichoose β (r + s - j) * y (x₀ + j)) →
      ∀ m : ℕ, (fwdDiff (1 : ℝ))^[k] F m =
        ∑ j ∈ Finset.range (m + s + k + 1),
          Ring.multichoose (β - k) (m + s + k - j) * y (x₀ + j)
  | 0, s, β, F, hF, m => by
    simpa using hF m
  | k + 1, s, β, F, hF, m => by
    rw [Function.iterate_succ_apply]
    have hdiff : ∀ r : ℕ, fwdDiff (1 : ℝ) F r =
        ∑ j ∈ Finset.range (r + (s + 1) + 1),
          Ring.multichoose (β - 1) (r + (s + 1) - j) * y (x₀ + j) := by
      intro r
      rw [fwdDiff, show (r : ℝ) + 1 = ((r + 1 : ℕ) : ℝ) by push_cast; ring, hF (r + 1), hF r,
        show r + 1 + s = r + s + 1 by omega, Finset.sum_range_succ, Nat.sub_self,
        Ring.multichoose_zero_right, one_mul, add_sub_right_comm, ← Finset.sum_sub_distrib]
      have hcongr :
          ∑ j ∈ Finset.range (r + s + 1),
              (Ring.multichoose β (r + s + 1 - j) * y (x₀ + j) -
                Ring.multichoose β (r + s - j) * y (x₀ + j)) =
            ∑ j ∈ Finset.range (r + s + 1),
              Ring.multichoose (β - 1) (r + s + 1 - j) * y (x₀ + j) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjle : j ≤ r + s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hsub : r + s + 1 - j = (r + s - j) + 1 := by omega
        have hrec := Ring.multichoose_succ_succ (β - 1) (r + s - j)
        rw [sub_add_cancel] at hrec
        rw [hsub, hrec]
        ring
      rw [hcongr]
      have hr : r + (s + 1) = r + s + 1 := by omega
      have hsum_tail := Finset.sum_range_succ
        (fun j ↦ Ring.multichoose (β - 1) (r + s + 1 - j) * y (x₀ + (j : ℝ))) (r + s + 1)
      rw [Nat.sub_self, Ring.multichoose_zero_right, one_mul] at hsum_tail
      rw [hr, ← hsum_tail]
    have ih := fwdDiff_iter_sum_multichoose x₀ y k (s + 1) (β - 1) (fwdDiff (1 : ℝ) F) hdiff m
    refine ih.trans ?_
    have hidx : m + (s + 1) + k = m + s + (k + 1) := by omega
    have hpar : β - 1 - (k : ℝ) = β - ((k + 1 : ℕ) : ℝ) := by
      push_cast
      ring
    rw [hidx, hpar]

private lemma nat_floor_add_one_eq {α : ℝ} {n : ℕ} (hn : 0 < n) (hlo : (n : ℝ) - 1 < α)
    (hhi : α < (n : ℝ)) :
    Nat.floor α + 1 = n := by
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub hn, Nat.cast_one]
  have h0 : 0 ≤ α := by
    have hnn : (0 : ℝ) ≤ (n - 1 : ℕ) := Nat.cast_nonneg _
    linarith
  have hfl : Nat.floor α = n - 1 := (Nat.floor_eq_iff h0).mpr ⟨by linarith, by linarith⟩
  omega

/-- Multichoose expansion of `deltaRLDiff (α - n) α y m` for `0 < n`, `n - 1 < α < n`, and
`m : ℕ`. -/
theorem deltaRLDiff_eq_sum_multichoose {α : ℝ} {n : ℕ} (hn : 0 < n) (hlo : (n : ℝ) - 1 < α)
    (hhi : α < (n : ℝ)) (y : ℝ → ℝ) (m : ℕ) :
    deltaRLDiff (α - n) α y m =
      ∑ j ∈ Finset.range (m + n + 1), Ring.multichoose (-α) (m + n - j) * y (α - n + j) := by
  have hfl1 := nat_floor_add_one_eq hn hlo hhi
  rw [deltaRLDiff_def]
  dsimp only
  rw [hfl1]
  have h := fwdDiff_iter_sum_multichoose (α - n) y n 0 ((n : ℝ) - α)
    (deltaFracSum (α - n) ((n : ℝ) - α) y)
    (fun r ↦ by simpa using deltaFracSum_eq_sum_multichoose hhi y r) m
  simpa [show (n : ℝ) - α - (n : ℝ) = -α by ring] using h

private lemma one_div_succ_rpow_natCast {s : ℝ} (hs1 : s + 1 ≠ 0) (k : ℕ) :
    (1 / (s + 1)) ^ ((k : ℝ) + 1) =
      (s + 1) * (1 / (s + 1)) ^ (((k + 1 : ℕ) : ℝ) + 1) := by
  rw [show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; ring,
    show ((k + 1 : ℕ) : ℝ) + 1 = ((k + 2 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_natCast, Real.rpow_natCast, pow_succ' (1 / (s + 1)) (k + 1),
    ← mul_assoc, mul_one_div_cancel hs1, one_mul]

private lemma summable_norm_discreteLaplace_fwdDiff {s : ℝ} (hs1 : s + 1 ≠ 0) {g : ℝ → ℝ}
    (hg : Summable (fun k : ℕ ↦ ‖(1 / (s + 1)) ^ ((k : ℝ) + 1) * g k‖)) :
    Summable (fun k : ℕ ↦ ‖(1 / (s + 1)) ^ ((k : ℝ) + 1) * fwdDiff (1 : ℝ) g k‖) := by
  have hshift :
      Summable (fun k : ℕ ↦
        ‖(s + 1) * ((1 / (s + 1)) ^ (((k + 1 : ℕ) : ℝ) + 1) * g ((k + 1 : ℕ) : ℝ))‖) := by
    have hs := ((summable_nat_add_iff 1).mpr hg).mul_left ‖s + 1‖
    refine hs.congr fun k ↦ ?_
    rw [← norm_mul, Nat.cast_add, Nat.cast_one, add_assoc]
  have hsub :
      Summable (fun k : ℕ ↦
        ‖(s + 1) * ((1 / (s + 1)) ^ (((k + 1 : ℕ) : ℝ) + 1) * g ((k + 1 : ℕ) : ℝ))‖ +
          ‖(1 / (s + 1)) ^ ((k : ℝ) + 1) * g k‖) :=
    hshift.add hg
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hsub
  rw [fwdDiff, mul_sub]
  calc ‖(1 / (s + 1)) ^ ((k : ℝ) + 1) * g ((k : ℝ) + 1) -
          (1 / (s + 1)) ^ ((k : ℝ) + 1) * g k‖
      ≤ ‖(1 / (s + 1)) ^ ((k : ℝ) + 1) * g ((k : ℝ) + 1)‖ +
          ‖(1 / (s + 1)) ^ ((k : ℝ) + 1) * g k‖ := norm_sub_le _ _
    _ = ‖(s + 1) * ((1 / (s + 1)) ^ (((k + 1 : ℕ) : ℝ) + 1) * g ((k + 1 : ℕ) : ℝ))‖ +
          ‖(1 / (s + 1)) ^ ((k : ℝ) + 1) * g k‖ := by
        congr 2
        rw [one_div_succ_rpow_natCast hs1 k, mul_assoc, Nat.cast_add, Nat.cast_one]

private lemma discreteLaplace_fwdDiff_zero {s : ℝ} (hs1 : s + 1 ≠ 0) {g : ℝ → ℝ}
    (hg : Summable (fun k : ℕ ↦ ‖(1 / (s + 1)) ^ ((k : ℝ) + 1) * g k‖)) :
    discreteLaplace 0 (fwdDiff (1 : ℝ) g) s = s * discreteLaplace 0 g s - g 0 := by
  have h1 : Summable (fun k : ℕ ↦ (1 / (s + 1)) ^ ((k : ℝ) + 1) * g k) := hg.of_norm
  have h2 : Summable (fun k : ℕ ↦ (1 / (s + 1)) ^ ((k : ℝ) + 1) * g ((k : ℝ) + 1)) := by
    have hs := ((summable_nat_add_iff 1).mpr h1).mul_left (s + 1)
    refine hs.congr fun k ↦ ?_
    rw [← mul_assoc, ← one_div_succ_rpow_natCast hs1 k, Nat.cast_add, Nat.cast_one]
  rw [discreteLaplace_def]
  have hsplit :
      (∑' k : ℕ, (1 / (s + 1)) ^ ((0 : ℝ) + (k : ℝ) + 1) * fwdDiff (1 : ℝ) g ((0 : ℝ) + (k : ℝ))) =
        (∑' k : ℕ, (1 / (s + 1)) ^ ((k : ℝ) + 1) * g ((k : ℝ) + 1)) -
          ∑' k : ℕ, (1 / (s + 1)) ^ ((k : ℝ) + 1) * g k := by
    have hcongr :
        (fun k : ℕ ↦ (1 / (s + 1)) ^ ((0 : ℝ) + (k : ℝ) + 1) *
            fwdDiff (1 : ℝ) g ((0 : ℝ) + (k : ℝ))) =
          fun k : ℕ ↦ (1 / (s + 1)) ^ ((k : ℝ) + 1) * g ((k : ℝ) + 1) -
            (1 / (s + 1)) ^ ((k : ℝ) + 1) * g k := by
      ext k
      rw [zero_add, fwdDiff, mul_sub]
    rw [hcongr, h2.tsum_sub h1]
  have hshift_eq :
      (∑' k : ℕ, (1 / (s + 1)) ^ ((k : ℝ) + 1) * g ((k : ℝ) + 1)) =
        (s + 1) * (discreteLaplace 0 g s - (1 / (s + 1)) * g 0) := by
    have hpeel := discreteLaplace_add_one (t₀ := 0) (s := s) (f := g) (by simpa using h1)
    rw [zero_add, Real.rpow_one] at hpeel
    have htail : discreteLaplace 1 g s =
        (s + 1)⁻¹ * ∑' k : ℕ, (1 / (s + 1)) ^ ((k : ℝ) + 1) * g ((k : ℝ) + 1) := by
      rw [discreteLaplace_def, ← tsum_mul_left]
      refine tsum_congr fun k ↦ ?_
      rw [← mul_assoc, ← one_div,
        show (1 : ℝ) + (k : ℝ) + 1 = ((k + 2 : ℕ) : ℝ) by push_cast; ring,
        show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast, Real.rpow_natCast, pow_succ',
        show (1 : ℝ) + (k : ℝ) = ((k + 1 : ℕ) : ℝ) by push_cast; ring]
    rw [htail] at hpeel
    have hsub : discreteLaplace 0 g s - (1 / (s + 1)) * g 0 =
        (s + 1)⁻¹ * ∑' k : ℕ, (1 / (s + 1)) ^ ((k : ℝ) + 1) * g ((k : ℝ) + 1) := by
      linarith
    rw [hsub, ← mul_assoc, mul_inv_cancel₀ hs1, one_mul]
  rw [hsplit, hshift_eq]
  have hbase : ∑' k : ℕ, (1 / (s + 1)) ^ ((k : ℝ) + 1) * g k = discreteLaplace 0 g s := by
    simp [discreteLaplace_def]
  rw [hbase, mul_sub, ← mul_assoc, mul_one_div_cancel hs1, one_mul]
  ring

private lemma summable_norm_discreteLaplace_fwdDiff_iter {s : ℝ} (hs1 : s + 1 ≠ 0) :
    ∀ (n : ℕ) {g : ℝ → ℝ},
      Summable (fun k : ℕ ↦ ‖(1 / (s + 1)) ^ ((k : ℝ) + 1) * g k‖) →
      Summable (fun k : ℕ ↦ ‖(1 / (s + 1)) ^ ((k : ℝ) + 1) * (fwdDiff (1 : ℝ))^[n] g k‖)
  | 0, _, hg => by simpa using hg
  | n + 1, g, hg => by
    have hstep := summable_norm_discreteLaplace_fwdDiff hs1 hg
    have ih := summable_norm_discreteLaplace_fwdDiff_iter hs1 n hstep
    simpa [Function.iterate_succ_apply] using ih

private lemma discreteLaplace_fwdDiff_iter {s : ℝ} (hs1 : s + 1 ≠ 0) :
    ∀ (n : ℕ) {g : ℝ → ℝ},
      Summable (fun k : ℕ ↦ ‖(1 / (s + 1)) ^ ((k : ℝ) + 1) * g k‖) →
      discreteLaplace 0 ((fwdDiff (1 : ℝ))^[n] g) s =
        s ^ n * discreteLaplace 0 g s -
          ∑ k ∈ Finset.range n, s ^ (n - 1 - k) * (fwdDiff (1 : ℝ))^[k] g 0
  | 0, _, _ => by simp
  | n + 1, g, hg => by
    have hstep := summable_norm_discreteLaplace_fwdDiff hs1 hg
    have ih := discreteLaplace_fwdDiff_iter hs1 n hstep
    rw [Function.iterate_succ_apply, ih, discreteLaplace_fwdDiff_zero hs1 hg, mul_sub,
      ← mul_assoc, ← pow_succ]
    have hsum :
        ∑ k ∈ Finset.range (n + 1),
            s ^ (n + 1 - 1 - k) * (fwdDiff (1 : ℝ))^[k] g 0 =
          s ^ n * g 0 +
            ∑ k ∈ Finset.range n,
              s ^ (n - 1 - k) * (fwdDiff (1 : ℝ))^[k] (fwdDiff (1 : ℝ) g) 0 := by
      rw [Finset.sum_range_succ', Nat.sub_zero, Function.iterate_zero_apply, Nat.add_sub_cancel]
      have hcongr :
          ∑ k ∈ Finset.range n, s ^ (n - (k + 1)) * (fwdDiff (1 : ℝ))^[k + 1] g 0 =
            ∑ k ∈ Finset.range n,
              s ^ (n - 1 - k) * (fwdDiff (1 : ℝ))^[k] (fwdDiff (1 : ℝ) g) 0 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hexp : n - (k + 1) = n - 1 - k := by omega
        rw [hexp, Function.iterate_succ_apply]
      rw [hcongr, add_comm]
    rw [hsum]
    ring

private lemma deltaFracSum_eq_rayConv_aux {μ : ℝ} {m : ℕ} (hhi : μ < (m : ℝ)) (f : ℝ → ℝ) :
    let u : ℝ → ℝ := fun t ↦
      Real.fallingPow (t + (2 * ((m : ℝ) - μ) - 1)) ((m : ℝ) - μ - 1) / Real.Gamma ((m : ℝ) - μ)
    ∀ k : ℕ, deltaFracSum (μ - m) (m - μ) f k = rayConv (μ - m) u f (μ - m + k) := by
  intro u k
  have hpos : 0 < (m : ℝ) - μ := sub_pos.mpr hhi
  have hΓ : Real.Gamma ((m : ℝ) - μ) ≠ 0 := (Real.Gamma_pos_of_pos hpos).ne'
  rw [deltaFracSum_eq_sum_multichoose hhi f k, rayConv_add_natCast]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hu : u (μ - m + ((k - j : ℕ) : ℝ)) = Ring.multichoose ((m : ℝ) - μ) (k - j) := by
    dsimp only [u]
    have harg : (μ - (m : ℝ) + ((k - j : ℕ) : ℝ)) + (2 * ((m : ℝ) - μ) - 1) =
        ((m : ℝ) - μ - 1) + ((k - j : ℕ) : ℝ) := by ring
    have hmc := Real.fallingPow_add_natCast_div_Gamma (μ := (m : ℝ) - μ - 1) (by simpa using hΓ)
      (k - j)
    rw [sub_add_cancel] at hmc
    rw [harg, hmc]
  rw [hu]

private lemma discreteLaplace_deltaFracSum_aux {μ s : ℝ} {m : ℕ} (hhi : μ < (m : ℝ))
    (hs : 0 < s) {f : ℝ → ℝ}
    (hf : Summable (fun k : ℕ ↦ ‖(1 / (s + 1)) ^ (μ - m + k + 1) * f (μ - m + k)‖)) :
    Summable (fun k : ℕ ↦
        ‖(1 / (s + 1)) ^ ((k : ℝ) + 1) * deltaFracSum (μ - m) (m - μ) f k‖) ∧
      discreteLaplace 0 (deltaFracSum (μ - m) (m - μ) f) s =
        discreteLaplace (μ - m) f s / s ^ ((m : ℝ) - μ) := by
  have hs1 : 0 < s + 1 := by linarith
  have hpos : 0 < (m : ℝ) - μ := sub_pos.mpr hhi
  have hΓ : Real.Gamma ((m : ℝ) - μ) ≠ 0 := (Real.Gamma_pos_of_pos hpos).ne'
  let v : ℝ → ℝ := fun t ↦ Real.fallingPow t ((m : ℝ) - μ - 1) / Real.Gamma ((m : ℝ) - μ)
  let c : ℝ := 2 * ((m : ℝ) - μ) - 1
  let u : ℝ → ℝ := fun t ↦ v (t + c)
  have hv_norm :
      Summable (fun k : ℕ ↦ ‖(1 / (s + 1)) ^ (((m : ℝ) - μ - 1) + (k : ℝ) + 1) *
          v (((m : ℝ) - μ - 1) + (k : ℝ))‖) := by
    have hfp := (summable_norm_discreteLaplace_fallingPow (υ := (m : ℝ) - μ) hs hΓ).mul_left
      ‖(Real.Gamma ((m : ℝ) - μ))⁻¹‖
    refine hfp.congr fun k ↦ ?_
    dsimp only [v]
    rw [← norm_mul]
    congr 1
    ring
  have hu_norm :
      Summable (fun k : ℕ ↦ ‖(1 / (s + 1)) ^ (μ - m + (k : ℝ) + 1) * u (μ - m + (k : ℝ))‖) :=
    (summable_norm_discreteLaplace_comp_add_iff (t₀ := μ - m) (c := c) (s := s) hs1 v).mpr
      (by
        refine hv_norm.congr fun k ↦ ?_
        have hc : μ - (m : ℝ) + c = (m : ℝ) - μ - 1 := by
          dsimp only [c]
          ring
        rw [hc])
  have hconv_norm := summable_norm_discreteLaplace_rayConv hs1 hu_norm hf
  have hconv_shift := (summable_norm_discreteLaplace_comp_add_iff
    (t₀ := 0) (c := μ - m) (s := s) hs1 (rayConv (μ - m) u f)).mpr
    (by
      refine hconv_norm.congr fun k ↦ ?_
      rw [zero_add])
  have hg_norm :
      Summable (fun k : ℕ ↦
        ‖(1 / (s + 1)) ^ ((k : ℝ) + 1) * deltaFracSum (μ - m) (m - μ) f k‖) := by
    refine hconv_shift.congr fun k ↦ ?_
    rw [zero_add, add_comm (k : ℝ) (μ - m), deltaFracSum_eq_rayConv_aux hhi f k]
  refine ⟨hg_norm, ?_⟩
  have hcongr_g :
      discreteLaplace 0 (deltaFracSum (μ - m) (m - μ) f) s =
        discreteLaplace 0 (fun t ↦ rayConv (μ - m) u f (t + (μ - m))) s := by
    refine discreteLaplace_congr fun t ht ↦ ?_
    obtain ⟨k, rfl⟩ := eq_add_natCast_of_mem_discreteRay ht
    rw [zero_add, add_comm (k : ℝ) (μ - m)]
    exact deltaFracSum_eq_rayConv_aux hhi f k
  have hu_lap : discreteLaplace (μ - m) u s = (s + 1) ^ c / s ^ ((m : ℝ) - μ) := by
    have hcomp := discreteLaplace_comp_add (t₀ := μ - m) (c := c) (s := s) hs1 v
    have hc : μ - (m : ℝ) + c = (m : ℝ) - μ - 1 := by
      dsimp only [c]
      ring
    have hv_lap : discreteLaplace ((m : ℝ) - μ - 1) v s = (s ^ ((m : ℝ) - μ))⁻¹ := by
      have hsm : v = fun t ↦
          (Real.Gamma ((m : ℝ) - μ))⁻¹ * Real.fallingPow t ((m : ℝ) - μ - 1) := by
        ext t
        dsimp only [v]
        rw [div_eq_inv_mul]
      rw [hsm, discreteLaplace_smul, discreteLaplace_fallingPow hs hΓ]
      field_simp [hΓ]
    rw [hc, hv_lap] at hcomp
    simpa [div_eq_mul_inv] using hcomp
  rw [hcongr_g, discreteLaplace_comp_add hs1, zero_add,
    discreteLaplace_rayConv hs1 hu_norm hf, hu_lap]
  have hpow : (s + 1) ^ (μ - (m : ℝ)) *
      ((s + 1) ^ (μ - (m : ℝ) + 1) * ((s + 1) ^ c / s ^ ((m : ℝ) - μ)) *
        discreteLaplace (μ - m) f s) =
      ((s + 1) ^ (μ - (m : ℝ)) * (s + 1) ^ (μ - (m : ℝ) + 1) * (s + 1) ^ c) *
        (discreteLaplace (μ - m) f s / s ^ ((m : ℝ) - μ)) := by ring
  rw [hpow, ← Real.rpow_add hs1, ← Real.rpow_add hs1]
  have hexp : μ - (m : ℝ) + (μ - (m : ℝ) + 1) + c = 0 := by
    dsimp only [c]
    ring
  rw [hexp, Real.rpow_zero, one_mul]

/-- Norm-summability of the discrete Laplace transform of `deltaRLDiff (μ - m) μ f` at `0` for
`0 < m`, `m - 1 < μ < m`, and `0 < s`. -/
theorem summable_norm_discreteLaplace_deltaRLDiff {μ s : ℝ} {m : ℕ} (hm : 0 < m)
    (hlo : (m : ℝ) - 1 < μ) (hhi : μ < (m : ℝ)) (hs : 0 < s) {f : ℝ → ℝ}
    (hf : Summable (fun k : ℕ ↦ ‖(1 / (s + 1)) ^ (μ - m + k + 1) * f (μ - m + k)‖)) :
    Summable (fun k : ℕ ↦ ‖(1 / (s + 1)) ^ ((k : ℝ) + 1) * deltaRLDiff (μ - m) μ f k‖) := by
  have hs1 : s + 1 ≠ 0 := by linarith
  have hfl1 := nat_floor_add_one_eq hm hlo hhi
  have hg := (discreteLaplace_deltaFracSum_aux hhi hs hf).1
  have hiter := summable_norm_discreteLaplace_fwdDiff_iter hs1 m hg
  refine hiter.congr fun k ↦ ?_
  rw [deltaRLDiff_def]
  dsimp only
  rw [hfl1]

/-- Summability of the discrete Laplace transform of `deltaRLDiff (μ - m) μ f` at `0` for `0 < m`,
`m - 1 < μ < m`, and `0 < s`. -/
theorem summable_discreteLaplace_deltaRLDiff {μ s : ℝ} {m : ℕ} (hm : 0 < m)
    (hlo : (m : ℝ) - 1 < μ) (hhi : μ < (m : ℝ)) (hs : 0 < s) {f : ℝ → ℝ}
    (hf : Summable (fun k : ℕ ↦ ‖(1 / (s + 1)) ^ (μ - m + k + 1) * f (μ - m + k)‖)) :
    Summable (fun k : ℕ ↦ (1 / (s + 1)) ^ ((k : ℝ) + 1) * deltaRLDiff (μ - m) μ f k) :=
  (summable_norm_discreteLaplace_deltaRLDiff hm hlo hhi hs hf).of_norm

/-- Discrete Laplace transform of the delta Riemann--Liouville fractional difference: for `m : ℕ`
with `0 < m` and `m - 1 < μ < m`, `0 < s`, and absolutely summable `discreteLaplace (μ - m) f s`,
`discreteLaplace 0 (deltaRLDiff (μ - m) μ f) s = s ^ μ * discreteLaplace (μ - m) f s -`
`∑ k ∈ Finset.range m, s ^ (m - 1 - k) * (fwdDiff (1 : ℝ))^[k] (deltaFracSum (μ - m) (m - μ) f) 0`.
-/
theorem discreteLaplace_deltaRLDiff {μ s : ℝ} {m : ℕ} (hm : 0 < m) (hlo : (m : ℝ) - 1 < μ)
    (hhi : μ < (m : ℝ)) (hs : 0 < s) {f : ℝ → ℝ}
    (hf : Summable (fun k : ℕ ↦ ‖(1 / (s + 1)) ^ (μ - m + k + 1) * f (μ - m + k)‖)) :
    discreteLaplace 0 (deltaRLDiff (μ - m) μ f) s =
      s ^ μ * discreteLaplace (μ - m) f s -
        ∑ k ∈ Finset.range m,
          s ^ (m - 1 - k) * (fwdDiff (1 : ℝ))^[k] (deltaFracSum (μ - m) (m - μ) f) 0 := by
  have hs1 : s + 1 ≠ 0 := by linarith
  have hfl1 := nat_floor_add_one_eq hm hlo hhi
  obtain ⟨hg_norm, hg_eq⟩ := discreteLaplace_deltaFracSum_aux hhi hs hf
  have hcongr :
      discreteLaplace 0 (deltaRLDiff (μ - m) μ f) s =
        discreteLaplace 0 ((fwdDiff (1 : ℝ))^[m] (deltaFracSum (μ - m) (m - μ) f)) s := by
    refine discreteLaplace_congr fun t _ ↦ ?_
    rw [deltaRLDiff_def]
    dsimp only
    rw [hfl1]
  rw [hcongr, discreteLaplace_fwdDiff_iter hs1 m hg_norm, hg_eq]
  have hs_pow : s ^ m * (discreteLaplace (μ - m) f s / s ^ ((m : ℝ) - μ)) =
      s ^ μ * discreteLaplace (μ - m) f s := by
    rw [← Real.rpow_natCast s m, mul_div_assoc', mul_div_right_comm, ← Real.rpow_sub hs,
      show (m : ℝ) - ((m : ℝ) - μ) = μ by ring]
  rw [hs_pow]

end DeltaRLDiffTransform

section Witnesses

/-- Positive evaluation witness for `discreteLaplace_fallingPow`: at `υ = 1`,
`discreteLaplace 0 (fun t ↦ Real.fallingPow t 0) 1 = 1` and at `s = 2` it equals `1 / 2`. -/
theorem discreteLaplace_fallingPow_one_witness :
    discreteLaplace (1 - 1) (fun t ↦ Real.fallingPow t (1 - 1)) 1 = 1 ∧
      discreteLaplace (1 - 1) (fun t ↦ Real.fallingPow t (1 - 1)) 2 = 1 / 2 := by
  have h1 : Real.Gamma (1 : ℝ) ≠ 0 := by simp
  rw [discreteLaplace_fallingPow (by norm_num) h1, discreteLaplace_fallingPow (by norm_num) h1]
  norm_num

end Witnesses

end DiscreteFractional
