module

public import PaperLib.NumericalAnalysis.Approximation.ChebyshevAliasing.IntervalQuadrature
public import PaperLib.NumericalAnalysis.Approximation.ChebyshevRates.BoundedVariationRates

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Fox–Parker Aliasing Series and Quadrature Error Reductions

This module establishes the Fox–Parker alternating aliasing expansion for first-kind Chebyshev
quadrature coefficients and reduces the resulting $L^\infty$, $L^1([a, b])$, and Padé-Chebyshev
coefficient-tail error sums to single tails of the exact Chebyshev cosine coefficients:

1. **Chebyshev cosine series convergence and Fox–Parker aliasing**: uniform and pointwise
   convergence `hasSum_chebyshevCosCoeff` / `hasSum_chebyshevCosCoeff_eval`, exact aliasing
   series `chebyshevQuadCoeff_sub_chebyshevCosCoeff_hasSum` for $d < 2n$, coefficient error bounds
   `abs_chebyshevQuadCoeff_sub_chebyshevCosCoeff_le`, and the pointwise decomposition
   `abs_sub_chebyshevQuadPartialSum_unit_le`.
2. **Tail-rearrangement reductions**:
   - `tsum_Icc_aliasing_le_of_lt` and `tsum_Icc_aliasing_le_of_le`, showing the aliasing block sum
     is bounded by $1\times$ or $2\times$ the exact coefficient tail for $d < n$ and
     $n \le d < 2n$, respectively;
   - $L^\infty$ and $L^1([a, b])$ error bounds `abs_sub_chebyshevQuadPartialSum_le_of_lt`,
     `abs_sub_chebyshevQuadPartialSum_le_of_le`,
     `integral_abs_sub_chebyshevQuadPartialSum_le_of_lt`, and
     `integral_abs_sub_chebyshevQuadPartialSum_le_of_le` with factors $2$ and $3$;
   - Padé-Chebyshev coefficient-sum bounds `sum_abs_chebyshevQuadCoeff_le_of_lt` and
     `sum_abs_chebyshevQuadCoeff_le_of_le` with factors $1$ and $2$.

## Main declarations

* `Polynomial.Chebyshev.hasSum_chebyshevCosCoeff`,
  `Polynomial.Chebyshev.chebyshevQuadCoeff_sub_chebyshevCosCoeff_hasSum`
* `Polynomial.Chebyshev.abs_chebyshevQuadCoeff_sub_chebyshevCosCoeff_le`,
  `Polynomial.Chebyshev.abs_sub_chebyshevQuadPartialSum_unit_le`
* `Polynomial.Chebyshev.integral_abs_sub_chebyshevQuadPartialSum_le_of_lt`,
  `Polynomial.Chebyshev.integral_abs_sub_chebyshevQuadPartialSum_le_of_le`
* `Polynomial.Chebyshev.sum_abs_chebyshevQuadCoeff_le_of_lt`,
  `Polynomial.Chebyshev.sum_abs_chebyshevQuadCoeff_le_of_le`

## References

* S. Akansha, S. Baskar, *Adaptive Pad\'e-Chebyshev Type Approximation of Piecewise Smooth
  Functions*, arXiv:2110.07173 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set Topology
open scoped Polynomial Real ENNReal

namespace Polynomial.Chebyshev

/-! ### 1. Fox–Parker aliasing series and error decomposition -/

/-- Uniform and pointwise convergence of the Chebyshev cosine series of `f` on `[-1, 1]` when
`f` is continuous on `[-1, 1]` and `∑ k, |chebyshevCosCoeff f k| < ∞`. -/
theorem hasSum_chebyshevCosCoeff {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (-1) 1))
    (hsum : Summable (fun k : ℕ ↦ |chebyshevCosCoeff f k|)) :
    HasSum (fun k : ℕ ↦
        (if k = 0 then chebyshevCosCoeff f 0 / 2 else chebyshevCosCoeff f k) •
          (T ℝ k).toContinuousMapOn (Set.Icc (-1) 1))
      ⟨fun x ↦ f x.val, hf.comp_continuous continuous_subtypeVal fun x ↦ x.property⟩ := by
  let hT : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  let G : ℝ → ℂ := fun θ ↦ (f (Real.cos θ) : ℂ)
  have hG_per : Function.Periodic G (2 * Real.pi) := fun θ ↦ by simp [G, Real.cos_periodic θ]
  have hG_cont : Continuous G := Complex.continuous_ofReal.comp
    (hf.comp_continuous Real.continuous_cos fun θ ↦ ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩)
  let g : C(AddCircle (2 * Real.pi), ℂ) := ⟨hG_per.lift, continuous_coinduced_dom.mpr hG_cont⟩
  have hg_coe : ∀ θ : ℝ, g (θ : AddCircle (2 * Real.pi)) = G θ := fun θ ↦
    hG_per.lift_coe θ
  have hfc : ∀ m : ℤ, AddCircle.fourierCoeff g m =
      ((chebyshevCosCoeff f m.natAbs / 2 : ℝ) : ℂ) := by
    intro m
    rw [AddCircle.fourierCoeff_eq_intervalIntegral g m (-Real.pi),
      show -Real.pi + 2 * Real.pi = Real.pi by ring]
    set h_int : ℝ → ℂ := fun x ↦ AddCircle.fourier (-m) (x : AddCircle (2 * Real.pi)) • G x
    have hint_cont : Continuous h_int :=
      ((AddCircle.fourier (-m)).continuous.comp (AddCircle.continuous_mk' _)).smul hG_cont
    have hg_int : (∫ x in (-Real.pi)..Real.pi,
        AddCircle.fourier (-m) (x : AddCircle (2 * Real.pi)) • g (x : AddCircle (2 * Real.pi))) =
        ∫ x in (-Real.pi)..Real.pi, h_int x :=
      intervalIntegral.integral_congr fun x _ ↦ by dsimp only [h_int]; rw [hg_coe]
    have hneg_int : ∫ x in (-Real.pi)..(0 : ℝ), h_int x = ∫ θ in (0 : ℝ)..Real.pi, h_int (-θ) := by
      have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := Real.pi) h_int
      rw [neg_zero] at h; exact h.symm
    have hsplit_int : ∫ x in (-Real.pi)..Real.pi, h_int x =
        ∫ θ in (0 : ℝ)..Real.pi, (h_int (-θ) + h_int θ) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
          (hint_cont.intervalIntegrable (-Real.pi) 0) (hint_cont.intervalIntegrable 0 Real.pi),
        hneg_int, ← intervalIntegral.integral_add (f := fun θ ↦ h_int (-θ)) (g := h_int)
          ((hint_cont.comp continuous_neg).intervalIntegrable 0 Real.pi)
          (hint_cont.intervalIntegrable 0 Real.pi)]
    rw [hg_int, hsplit_int]
    have hpair : ∀ θ : ℝ, h_int (-θ) + h_int θ =
        ((2 * (f (Real.cos θ) * Real.cos ((m.natAbs : ℝ) * θ)) : ℝ) : ℂ) := fun θ ↦ by
      simp only [h_int, G, Real.cos_neg, smul_eq_mul, ← add_mul, AddCircle.fourier_coe_apply]
      have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
      set ψ : ℂ := (((m : ℝ) * θ : ℝ) : ℂ)
      have he1 : 2 * ↑Real.pi * Complex.I * ↑(-m) * ↑(-θ) / ↑(2 * Real.pi) = ψ * Complex.I := by
        dsimp only [ψ]; push_cast; field_simp [hpi]
      have he2 : 2 * ↑Real.pi * Complex.I * ↑(-m) * ↑θ / ↑(2 * Real.pi) = -ψ * Complex.I := by
        dsimp only [ψ]; push_cast; field_simp [hpi]
      have hcos_abs : Real.cos ((m : ℝ) * θ) = Real.cos ((m.natAbs : ℝ) * θ) := by
        rcases le_or_gt 0 m with hm0 | hm0
        · rw [show (m.natAbs : ℝ) = ((m.natAbs : ℤ) : ℝ) from (Int.cast_natCast _).symm,
            Int.natAbs_of_nonneg hm0]
        · rw [show (m.natAbs : ℝ) = ((m.natAbs : ℤ) : ℝ) from (Int.cast_natCast _).symm,
            Int.ofNat_natAbs_of_nonpos hm0.le, Int.cast_neg, neg_mul, Real.cos_neg]
      rw [he1, he2, show Complex.exp (ψ * Complex.I) + Complex.exp (-ψ * Complex.I) =
        2 * Complex.cos ψ by rw [Complex.cos]; ring,
        show ψ = (((m : ℝ) * θ : ℝ) : ℂ) from rfl, ← Complex.ofReal_cos, hcos_abs]
      push_cast; ring
    simp_rw [hpair, intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul,
      chebyshevCosCoeff_def, Complex.real_smul]
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  have hsum_fc : Summable (AddCircle.fourierCoeff g) := by
    refine Summable.of_norm (Summable.of_nat_of_neg_add_one ?_ ?_)
    · refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (hsum.div_const 2)
      rw [hfc (k : ℤ), Int.natAbs_natCast, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_two]
    · refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        (((summable_nat_add_iff 1).mpr hsum).div_const 2)
      rw [hfc (-((k : ℤ) + 1)), show (-((k : ℤ) + 1)).natAbs = k + 1 by omega,
        Complex.norm_real, Real.norm_eq_abs, abs_div, abs_two]
  let f_cont : C(Set.Icc (-1 : ℝ) 1, ℝ) :=
    ⟨fun x ↦ f x.val, hf.comp_continuous continuous_subtypeVal fun x ↦ x.property⟩
  let a : ℕ → ℝ := fun k ↦ if k = 0 then chebyshevCosCoeff f 0 / 2 else chebyshevCosCoeff f k
  have ha_sum : Summable (fun k : ℕ ↦ a k • (T ℝ k).toContinuousMapOn (Set.Icc (-1) 1)) := by
    refine Summable.of_norm_bounded hsum fun k ↦ ?_
    rw [norm_smul, Real.norm_eq_abs]
    have hT1 : ‖(T ℝ k).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)‖ ≤ 1 :=
      (ContinuousMap.norm_le _ zero_le_one).mpr fun x ↦ by
        rw [Real.norm_eq_abs, Polynomial.toContinuousMapOn_apply, Polynomial.toContinuousMap_apply,
          ← Real.cos_arccos x.property.1 x.property.2, T_real_cos]; exact Real.abs_cos_le_one _
    refine (mul_le_of_le_one_right (abs_nonneg _) hT1).trans ?_
    dsimp only [a]; split_ifs with hk
    · subst hk; rw [abs_div, abs_two]; linarith [abs_nonneg (chebyshevCosCoeff f 0)]
    · exact le_rfl
  have htsum_eq : (∑' k : ℕ, a k • (T ℝ k).toContinuousMapOn (Set.Icc (-1) 1)) = f_cont := by
    ext x
    have heval := (ha_sum.hasSum.map (ContinuousMap.evalCLM ℝ x)
      (ContinuousMap.evalCLM ℝ x).continuous).tsum_eq
    rw [ContinuousMap.evalCLM_apply] at heval; rw [← heval]
    set θ : ℝ := Real.arccos x.val
    have hcosθ : Real.cos θ = x.val := Real.cos_arccos x.property.1 x.property.2
    have hpt := AddCircle.hasSum_fourier_series_apply_of_summable hsum_fc (θ : AddCircle
        (2 * Real.pi))
    have hpos : Summable (fun k : ℕ ↦
        AddCircle.fourierCoeff g k • AddCircle.fourier (k : ℤ) (θ : AddCircle (2 * Real.pi))) :=
      Summable.of_norm_bounded (hsum_fc.norm.comp_injective Nat.cast_injective) fun k ↦ by
        rw [norm_smul, Function.comp_apply]
        exact mul_le_of_le_one_right (norm_nonneg _)
          ((ContinuousMap.norm_coe_le_norm (AddCircle.fourier (k : ℤ)) _).trans_eq
              (AddCircle.fourier_norm (k : ℤ)))
    let negSucc : ℕ → ℤ := fun k ↦ -((k : ℤ) + 1)
    have hneg0 : Summable (fun k : ℕ ↦ AddCircle.fourierCoeff g (negSucc k) •
        AddCircle.fourier (negSucc k) (θ : AddCircle (2 * Real.pi))) :=
      Summable.of_norm_bounded (hsum_fc.norm.comp_injective fun i j h ↦ by
        have : -((i : ℤ) + 1) = -((j : ℤ) + 1) := h; omega) fun k ↦ by
        rw [norm_smul, Function.comp_apply]
        exact mul_le_of_le_one_right (norm_nonneg _) ((ContinuousMap.norm_coe_le_norm
          (AddCircle.fourier (negSucc k)) _).trans_eq (AddCircle.fourier_norm (negSucc k)))
    have hneg : HasSum (fun k : ℕ ↦ if k = 0 then (0 : ℂ) else
        AddCircle.fourierCoeff g (-(k : ℤ)) • AddCircle.fourier (-(k : ℤ)) (θ : AddCircle
            (2 * Real.pi)))
        (∑' k : ℕ, AddCircle.fourierCoeff g (negSucc k) •
          AddCircle.fourier (negSucc k) (θ : AddCircle (2 * Real.pi))) := by
      rw [← hasSum_nat_add_iff' 1]
      simp only [Finset.sum_range_one, ↓reduceIte, sub_zero, Nat.add_eq_zero_iff, one_ne_zero,
        and_false]
      exact hneg0.hasSum.congr_fun fun m ↦ by dsimp only [negSucc]; push_cast; rfl
    have hcomb := hpos.hasSum.add hneg
    have htot := HasSum.of_nat_of_neg_add_one
      (f := fun n : ℤ ↦ AddCircle.fourierCoeff g n • AddCircle.fourier n (θ : AddCircle
          (2 * Real.pi)))
      hpos.hasSum (hneg0.hasSum.congr_fun fun k ↦ by dsimp only [negSucc])
    rw [htot.unique hpt, hg_coe] at hcomb
    have hre := hcomb.map Complex.reCLM Complex.reCLM.continuous
    simp only [G, hcosθ, Complex.reCLM_apply, Complex.ofReal_re] at hre
    refine Eq.trans ?_ hre.tsum_eq
    congr 1 with k
    simp only [Function.comp_def, ContinuousMap.evalCLM_apply, smul_apply,
      smul_eq_mul, Polynomial.toContinuousMapOn_apply, Polynomial.toContinuousMap_apply,
      Complex.reCLM_apply, ← hcosθ, T_real_cos, Int.cast_natCast]
    have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [a, hfc 0]
    · simp only [a, hk0, ↓reduceIte, hfc (k : ℤ), hfc (-(k : ℤ)), Int.natAbs_natCast,
        Int.natAbs_neg, AddCircle.fourier_coe_apply]
      set ψ : ℂ := (((k : ℝ) * θ : ℝ) : ℂ)
      rw [show 2 * ↑Real.pi * Complex.I * ↑(k : ℤ) * ↑θ / ↑(2 * Real.pi) = ψ * Complex.I by
          dsimp only [ψ]; push_cast; field_simp [hpi],
        show 2 * ↑Real.pi * Complex.I * ↑(-(k : ℤ)) * ↑θ / ↑(2 * Real.pi) = -ψ * Complex.I by
          dsimp only [ψ]; push_cast; field_simp [hpi], ← mul_add,
        show Complex.exp (ψ * Complex.I) + Complex.exp (-ψ * Complex.I) = 2 * Complex.cos ψ by
          rw [Complex.cos]; ring,
        show ψ = (((k : ℝ) * θ : ℝ) : ℂ) from rfl, ← Complex.ofReal_cos,
        show ((chebyshevCosCoeff f k / 2 : ℝ) : ℂ) * (2 * ↑(Real.cos (↑k * θ))) =
          ((chebyshevCosCoeff f k * Real.cos (↑k * θ) : ℝ) : ℂ) by push_cast; ring,
        Complex.ofReal_re]
  have hres := ha_sum.hasSum
  rw [htsum_eq] at hres
  exact hres

theorem hasSum_chebyshevCosCoeff_eval {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (-1) 1))
    (hsum : Summable (fun k : ℕ ↦ |chebyshevCosCoeff f k|)) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    HasSum (fun k : ℕ ↦
      (if k = 0 then chebyshevCosCoeff f 0 / 2 else chebyshevCosCoeff f k) * (T ℝ k).eval x)
      (f x) := by
  let x₀ : Set.Icc (-1 : ℝ) 1 := ⟨x, hx⟩
  have h := (hasSum_chebyshevCosCoeff hf hsum).map (ContinuousMap.evalCLM ℝ x₀)
    (ContinuousMap.evalCLM ℝ x₀).continuous
  refine h.congr_fun fun k ↦ ?_
  simp only [Function.comp_def, ContinuousMap.evalCLM_apply, smul_apply,
    smul_eq_mul, Polynomial.toContinuousMapOn_apply, Polynomial.toContinuousMap_apply]
  rfl

private lemma injective_two_mul_sub {n d : ℕ} (hn : 1 ≤ n) (hd : d < 2 * n) :
    Function.Injective (fun j : ℕ ↦ 2 * (j + 1) * n - d) := fun i j hij ↦ by
  have hi : d ≤ 2 * (i + 1) * n := by nlinarith
  have hj : d ≤ 2 * (j + 1) * n := by nlinarith
  zify [hi, hj] at hij
  have h1 : ((i : ℤ) - (j : ℤ)) * (2 * (n : ℤ)) = 0 := by linarith
  rcases mul_eq_zero.mp h1 with h | h
  · exact Int.ofNat.inj (sub_eq_zero.mp h)
  · omega

private lemma injective_two_mul_add {n d : ℕ} (hn : 1 ≤ n) :
    Function.Injective (fun j : ℕ ↦ 2 * (j + 1) * n + d) := fun i j hij ↦ by
  zify at hij
  have h1 : ((i : ℤ) - (j : ℤ)) * (2 * (n : ℤ)) = 0 := by linarith
  rcases mul_eq_zero.mp h1 with h | h
  · exact Int.ofNat.inj (sub_eq_zero.mp h)
  · omega

private lemma sum_range_two_mul_mul_chebyshevQuadCoeff_eval_T {n d J : ℕ} (hn : 1 ≤ n)
    (hd : d < 2 * n) (c : ℕ → ℝ) :
    let a : ℕ → ℝ := fun m ↦ if m = 0 then c 0 / 2 else c m
    ∑ m ∈ Finset.range (2 * (J + 1) * n),
        a m * chebyshevQuadCoeff (fun x ↦ (T ℝ m).eval x) n d =
      c d +
        (∑ j ∈ Finset.range J, (-1 : ℝ) ^ (j + 1) *
          (c (2 * (j + 1) * n - d) + c (2 * (j + 1) * n + d))) +
        (if d = 0 then 0 else (-1 : ℝ) ^ (J + 1) * c (2 * (J + 1) * n - d)) := by
  intro a
  simp_rw [fun m ↦ show a m * chebyshevQuadCoeff (fun x ↦ (T ℝ m).eval x) n d =
      a m * (if (2 * n) ∣ (m + d) then (-1 : ℝ) ^ ((m + d) / (2 * n)) else 0) +
      a m * (if (2 * (n : ℤ)) ∣ ((m : ℤ) - (d : ℤ)) then
        (-1 : ℝ) ^ (((m : ℤ) - (d : ℤ)) / (2 * (n : ℤ))) else 0) from by
    rw [chebyshevQuadCoeff_eval_T hn m d, mul_add], Finset.sum_add_distrib]
  have hS1_zero : d = 0 →
      ∑ m ∈ Finset.range (2 * (J + 1) * n),
        a m * (if (2 * n) ∣ (m + d) then (-1 : ℝ) ^ ((m + d) / (2 * n)) else 0) =
      c 0 / 2 + ∑ j ∈ Finset.range J, (-1 : ℝ) ^ (j + 1) * c (2 * (j + 1) * n) := by
    intro hd0; subst hd0
    have hfilter : ∑ m ∈ Finset.range (2 * (J + 1) * n),
        a m * (if (2 * n) ∣ (m + 0) then (-1 : ℝ) ^ ((m + 0) / (2 * n)) else 0) =
        ∑ q ∈ Finset.range (J + 1), a (2 * q * n) * (-1 : ℝ) ^ q := by
      simp_rw [mul_ite, mul_zero]; rw [← Finset.sum_filter]
      refine Finset.sum_nbij' (fun m ↦ m / (2 * n)) (fun q ↦ 2 * q * n)
        (fun m hm ↦ by simp only [Finset.mem_filter, Finset.mem_range] at hm
                       exact Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by linarith)))
        (fun q hq ↦ by simp only [Finset.mem_filter, Finset.mem_range, add_zero]
                       exact ⟨by nlinarith [Finset.mem_range.mp hq], ⟨q, by ring⟩⟩)
        (fun m hm ↦ by simp only [Finset.mem_filter, add_zero] at hm; obtain ⟨q, rfl⟩ := hm.2
                       rw [Nat.mul_div_right _ (by positivity)]; ring)
        (fun q _ ↦ by rw [show 2 * q * n = 2 * n * q by ring, Nat.mul_div_right _ (by positivity)])
        (fun m hm ↦ by
          simp only [Finset.mem_filter, add_zero] at hm; obtain ⟨q, hq⟩ := hm.2
          have hdiv : m / (2 * n) = q := by rw [hq, Nat.mul_div_right _ (by positivity)]
          simp only [add_zero, hdiv, show 2 * q * n = m by linarith])
    rw [hfilter, Finset.sum_range_succ']
    simp only [mul_zero, zero_mul, pow_zero, mul_one, a, ↓reduceIte]; rw [add_comm]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with h
    · exact absurd h (by positivity)
    · ring
  have hS1_pos : d ≠ 0 →
      ∑ m ∈ Finset.range (2 * (J + 1) * n),
        a m * (if (2 * n) ∣ (m + d) then (-1 : ℝ) ^ ((m + d) / (2 * n)) else 0) =
      ∑ j ∈ Finset.range (J + 1), (-1 : ℝ) ^ (j + 1) * c (2 * (j + 1) * n - d) := by
    intro hd0; simp_rw [mul_ite, mul_zero]; rw [← Finset.sum_filter]
    refine Finset.sum_nbij' (fun m ↦ (m + d) / (2 * n) - 1) (fun j ↦ 2 * (j + 1) * n - d)
      (fun m hm ↦ by
        simp only [Finset.mem_filter, Finset.mem_range] at hm; obtain ⟨q, hq⟩ := hm.2
        have hq1 : 1 ≤ q := by rcases Nat.eq_zero_or_pos q with rfl | hqp <;> omega
        have hlt_mul : 2 * n * q < 2 * n * (J + 2) := by
          have : m + d < 2 * (J + 1) * n + 2 * n := by omega
          linarith
        have hq_le : q ≤ J + 1 := by nlinarith
        rw [Finset.mem_range, hq, Nat.mul_div_right _ (by positivity)]; omega)
      (fun j hj ↦ by
        have hj' := Finset.mem_range.mp hj
        have hd_le : d ≤ 2 * (j + 1) * n := by nlinarith
        have hlt : 2 * (j + 1) * n - d < 2 * (J + 1) * n := by
          have : 2 * (j + 1) * n ≤ 2 * (J + 1) * n := by nlinarith
          omega
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨hlt, ⟨j + 1, by rw [Nat.sub_add_cancel hd_le]; ring⟩⟩)
      (fun m hm ↦ by
        simp only [Finset.mem_filter] at hm; obtain ⟨q, hq⟩ := hm.2
        have hq1 : 1 ≤ q := by rcases Nat.eq_zero_or_pos q with rfl | hqp <;> omega
        have hdiv : (m + d) / (2 * n) = q := by rw [hq, Nat.mul_div_right _ (by positivity)]
        rw [hdiv, show 2 * (q - 1 + 1) * n = 2 * n * q by rw [Nat.sub_add_cancel hq1]; ring]
        omega)
      (fun j _ ↦ by
        have : d ≤ 2 * (j + 1) * n := by nlinarith
        rw [Nat.sub_add_cancel this, show 2 * (j + 1) * n = 2 * n * (j + 1) by ring,
          Nat.mul_div_right _ (by positivity), Nat.add_sub_cancel])
      (fun m hm ↦ by
        simp only [Finset.mem_filter] at hm; obtain ⟨q, hq⟩ := hm.2
        have hq1 : 1 ≤ q := by rcases Nat.eq_zero_or_pos q with rfl | hqp <;> omega
        have hm_ne : m ≠ 0 := by
          rintro rfl
          have hle : 2 * n ≤ 2 * n * q := Nat.le_mul_of_pos_right _ hq1
          omega
        have hdiv : (m + d) / (2 * n) = q := by rw [hq, Nat.mul_div_right _ (by positivity)]
        have hm_eq : m = 2 * q * n - d := by
          zify [show d ≤ 2 * q * n by nlinarith]; linarith
        simp only [a, hm_ne, ↓reduceIte, hdiv, Nat.sub_add_cancel hq1, ← hm_eq]; ring)
  have hS2_zero : d = 0 →
      ∑ m ∈ Finset.range (2 * (J + 1) * n),
        a m * (if (2 * (n : ℤ)) ∣ ((m : ℤ) - (d : ℤ)) then
          (-1 : ℝ) ^ (((m : ℤ) - (d : ℤ)) / (2 * (n : ℤ))) else 0) =
      c 0 / 2 + ∑ j ∈ Finset.range J, (-1 : ℝ) ^ (j + 1) * c (2 * (j + 1) * n) := by
    intro hd0; subst hd0
    have hcongr : ∑ m ∈ Finset.range (2 * (J + 1) * n),
        a m * (if (2 * (n : ℤ)) ∣ ((m : ℤ) - (0 : ℕ)) then
          (-1 : ℝ) ^ (((m : ℤ) - (0 : ℕ)) / (2 * (n : ℤ))) else 0) =
        ∑ m ∈ Finset.range (2 * (J + 1) * n),
          a m * (if (2 * n) ∣ (m + 0) then (-1 : ℝ) ^ ((m + 0) / (2 * n)) else 0) :=
      Finset.sum_congr rfl fun m _ ↦ by
        have hdvd : (2 * (n : ℤ)) ∣ ((m : ℤ) - (0 : ℕ)) ↔ (2 * n) ∣ (m + 0) := by
          simp only [Nat.cast_zero, sub_zero, add_zero]
          exact_mod_cast Int.natCast_dvd_natCast
        by_cases h1 : (2 * (n : ℤ)) ∣ ((m : ℤ) - (0 : ℕ))
        · have h2 : (2 * n) ∣ (m + 0) := hdvd.mp h1
          rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h, ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
          simp only [Nat.cast_zero, sub_zero, add_zero]
          rw [show (m : ℤ) / (2 * (n : ℤ)) = ((m / (2 * n) : ℕ) : ℤ) from by norm_cast,
            zpow_natCast]
        · have h2 : ¬ ((2 * n) ∣ (m + 0)) := fun h ↦ h1 (hdvd.mpr h)
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_right_iff.mpr fun h ↦ absurd h h2]
    rw [hcongr, hS1_zero rfl]
  have hS2_pos : d ≠ 0 →
      ∑ m ∈ Finset.range (2 * (J + 1) * n),
        a m * (if (2 * (n : ℤ)) ∣ ((m : ℤ) - (d : ℤ)) then
          (-1 : ℝ) ^ (((m : ℤ) - (d : ℤ)) / (2 * (n : ℤ))) else 0) =
      c d + ∑ j ∈ Finset.range J, (-1 : ℝ) ^ (j + 1) * c (2 * (j + 1) * n + d) := by
    intro hd0; simp_rw [mul_ite, mul_zero]; rw [← Finset.sum_filter]
    have hbij : ∑ m ∈ (Finset.range (2 * (J + 1) * n)).filter
          (fun m : ℕ ↦ (2 * (n : ℤ)) ∣ ((m : ℤ) - (d : ℤ))),
          a m * (-1 : ℝ) ^ (((m : ℤ) - (d : ℤ)) / (2 * (n : ℤ))) =
        ∑ q ∈ Finset.range (J + 1), (-1 : ℝ) ^ q * c (2 * q * n + d) :=
      Finset.sum_nbij' (fun m : ℕ ↦ (m - d) / (2 * n)) (fun q : ℕ ↦ 2 * q * n + d)
        (fun m hm ↦ by
          simp only [Finset.mem_filter, Finset.mem_range] at hm; obtain ⟨q, hq⟩ := hm.2
          have hq0 : 0 ≤ q := by nlinarith
          lift q to ℕ using hq0
          have hm_eq : m = 2 * n * q + d := by zify; linarith
          rw [Finset.mem_range, hm_eq, Nat.add_sub_cancel, Nat.mul_div_right _ (by positivity)]
          nlinarith)
        (fun q hq ↦ by
          simp only [Finset.mem_filter, Finset.mem_range]
          exact ⟨by nlinarith [Finset.mem_range.mp hq], ⟨(q : ℤ), by push_cast; ring⟩⟩)
        (fun m hm ↦ by
          simp only [Finset.mem_filter] at hm; obtain ⟨q, hq⟩ := hm.2
          have hq0 : 0 ≤ q := by nlinarith
          lift q to ℕ using hq0
          have hm_eq : m = 2 * n * q + d := by zify; linarith
          rw [hm_eq, Nat.add_sub_cancel, Nat.mul_div_right _ (by positivity)]; ring)
        (fun q _ ↦ by
          rw [Nat.add_sub_cancel, show 2 * q * n = 2 * n * q by ring,
            Nat.mul_div_right _ (by positivity)])
        (fun m hm ↦ by
          simp only [Finset.mem_filter] at hm; obtain ⟨q, hq⟩ := hm.2
          have hq0 : 0 ≤ q := by nlinarith
          lift q to ℕ using hq0
          have hm_eq : m = 2 * n * q + d := by zify; linarith
          have hm_ne : m ≠ 0 := by omega
          have hdiv : ((m : ℤ) - (d : ℤ)) / (2 * (n : ℤ)) = (q : ℤ) := by
            rw [hq, Int.mul_ediv_cancel_left _ (by positivity)]
          have hdivN : (m - d) / (2 * n) = q := by
            rw [hm_eq, Nat.add_sub_cancel, Nat.mul_div_right _ (by positivity)]
          dsimp only [a]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm_ne, hdiv, hdivN, zpow_natCast,
            show 2 * q * n + d = m by linarith]
          ring)
    rw [hbij, Finset.sum_range_succ']; simp [add_comm]
  by_cases hd0 : d = 0
  · subst hd0; rw [hS1_zero rfl, hS2_zero rfl]
    simp only [↓reduceIte, Nat.sub_zero, add_zero]
    have hsum_add : (∑ j ∈ Finset.range J, (-1 : ℝ) ^ (j + 1) * c (2 * (j + 1) * n)) +
          (∑ j ∈ Finset.range J, (-1 : ℝ) ^ (j + 1) * c (2 * (j + 1) * n)) =
        ∑ j ∈ Finset.range J, (-1 : ℝ) ^ (j + 1) *
          (c (2 * (j + 1) * n) + c (2 * (j + 1) * n)) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    linarith
  · rw [hS1_pos hd0, hS2_pos hd0, Finset.sum_range_succ, ite_eq_right_iff.mpr fun h ↦ absurd h hd0]
    have hsum_add : (∑ j ∈ Finset.range J, (-1 : ℝ) ^ (j + 1) * c (2 * (j + 1) * n - d)) +
          (∑ j ∈ Finset.range J, (-1 : ℝ) ^ (j + 1) * c (2 * (j + 1) * n + d)) =
        ∑ j ∈ Finset.range J, (-1 : ℝ) ^ (j + 1) *
          (c (2 * (j + 1) * n - d) + c (2 * (j + 1) * n + d)) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    linarith

/-- **Fox–Parker aliasing theorem**: if `f` is continuous on `[-1, 1]` with absolutely summable
Chebyshev cosine coefficients, then for every `1 ≤ n` and `d < 2 * n`,
`c_{d, n}(f) - c_d(f) = ∑_{j=0}^∞ (-1)^{j+1} (c_{2(j+1)n - d}(f) + c_{2(j+1)n + d}(f))`. -/
theorem chebyshevQuadCoeff_sub_chebyshevCosCoeff_hasSum {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (-1) 1))
    (hsum : Summable (fun m : ℕ ↦ |chebyshevCosCoeff f m|))
    {n d : ℕ} (hn : 1 ≤ n) (hd : d < 2 * n) :
    HasSum (fun j : ℕ ↦ (-1 : ℝ) ^ (j + 1) *
        (chebyshevCosCoeff f (2 * (j + 1) * n - d) +
          chebyshevCosCoeff f (2 * (j + 1) * n + d)))
      (chebyshevQuadCoeff f n d - chebyshevCosCoeff f d) := by
  let c := chebyshevCosCoeff f
  let a : ℕ → ℝ := fun m ↦ if m = 0 then c 0 / 2 else c m
  have hquad_hasSum : HasSum (fun m : ℕ ↦ a m * chebyshevQuadCoeff (fun x ↦ (T ℝ m).eval x) n d)
      (chebyshevQuadCoeff f n d) := by
    have hsum_fin := (hasSum_sum fun l (_ : l ∈ (Finset.univ : Finset (Fin n))) ↦
      (hasSum_chebyshevCosCoeff_eval hf hsum (chebyshevQuadNode_mem_Icc n l)).mul_right
        ((T ℝ d).eval (chebyshevQuadNode n l))).mul_left (2 / (n : ℝ))
    rw [← chebyshevQuadCoeff_def] at hsum_fin
    refine hsum_fin.congr_fun fun m ↦ ?_
    rw [chebyshevQuadCoeff_def, ← mul_assoc, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    dsimp only [a]; ring
  let g : ℕ → ℝ := fun j ↦ (-1 : ℝ) ^ (j + 1) *
    (c (2 * (j + 1) * n - d) + c (2 * (j + 1) * n + d))
  have hinj1 := injective_two_mul_sub hn hd
  have hinj2 := injective_two_mul_add (d := d) hn
  have hg_sum : Summable g := (Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun j ↦ by
    dsimp only [g]; rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact abs_add_le _ _) ((hsum.comp_injective hinj1).add (hsum.comp_injective hinj2))).of_abs
  have ht1 := hquad_hasSum.tendsto_sum_nat.comp
    (Filter.tendsto_atTop_atTop.mpr fun B ↦ ⟨B, fun J hJ ↦ by nlinarith⟩ :
      Tendsto (fun J : ℕ ↦ 2 * (J + 1) * n) atTop atTop)
  have ht_tail : Tendsto (fun J : ℕ ↦ if d = 0 then (0 : ℝ) else
      (-1 : ℝ) ^ (J + 1) * c (2 * (J + 1) * n - d)) atTop (𝓝 0) := by
    by_cases hd0 : d = 0
    · simp [hd0]
    · simp only [hd0, ↓reduceIte]
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      have h0 : Tendsto (fun J ↦ |c (2 * (J + 1) * n - d)|) atTop (𝓝 0) :=
        (hsum.comp_injective hinj1).tendsto_atTop_zero
      simpa only [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] using h0
  have ht2 := ((tendsto_const_nhds (x := c d)).add hg_sum.hasSum.tendsto_sum_nat).add ht_tail
  have hcongr : (fun J : ℕ ↦ ∑ m ∈ Finset.range (2 * (J + 1) * n),
        a m * chebyshevQuadCoeff (fun x ↦ (T ℝ m).eval x) n d) =
      fun J : ℕ ↦ c d + (∑ j ∈ Finset.range J, g j) +
        (if d = 0 then (0 : ℝ) else (-1 : ℝ) ^ (J + 1) * c (2 * (J + 1) * n - d)) := by
    ext J
    exact sum_range_two_mul_mul_chebyshevQuadCoeff_eval_T hn hd c
  change Tendsto (fun J : ℕ ↦ ∑ m ∈ Finset.range (2 * (J + 1) * n),
      a m * chebyshevQuadCoeff (fun x ↦ (T ℝ m).eval x) n d) atTop
    (𝓝 (chebyshevQuadCoeff f n d)) at ht1
  rw [hcongr] at ht1
  have heq := tendsto_nhds_unique ht1 ht2
  rw [add_zero] at heq
  exact (show ∑' j : ℕ, g j = chebyshevQuadCoeff f n d - c d by linarith) ▸ hg_sum.hasSum

theorem chebyshevQuadCoeff_zero_sub_half_hasSum {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (-1) 1))
    (hsum : Summable (fun m : ℕ ↦ |chebyshevCosCoeff f m|))
    {n : ℕ} (hn : 1 ≤ n) :
    HasSum (fun j : ℕ ↦ (-1 : ℝ) ^ (j + 1) * chebyshevCosCoeff f (2 * (j + 1) * n))
      (chebyshevQuadCoeff f n 0 / 2 - chebyshevCosCoeff f 0 / 2) := by
  have h := (chebyshevQuadCoeff_sub_chebyshevCosCoeff_hasSum hf hsum hn (by omega : 0 < 2 * n)
    ).div_const 2
  rw [sub_div] at h
  exact h.congr_fun fun j ↦ by simp only [Nat.sub_zero, add_zero]; ring

theorem abs_chebyshevQuadCoeff_sub_chebyshevCosCoeff_le {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (-1) 1))
    (hsum : Summable (fun m : ℕ ↦ |chebyshevCosCoeff f m|))
    {n d : ℕ} (hn : 1 ≤ n) (hd : d < 2 * n) :
    |chebyshevQuadCoeff f n d - chebyshevCosCoeff f d| ≤
      ∑' j : ℕ, (|chebyshevCosCoeff f (2 * (j + 1) * n - d)| +
        |chebyshevCosCoeff f (2 * (j + 1) * n + d)|) := by
  have hs := chebyshevQuadCoeff_sub_chebyshevCosCoeff_hasSum hf hsum hn hd
  have hmaj := ((hsum.comp_injective (injective_two_mul_sub hn hd)).add
    (hsum.comp_injective (injective_two_mul_add (d := d) hn))).hasSum
  refine hs.norm_le_of_bounded hmaj fun j ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact abs_add_le _ _

theorem abs_half_chebyshevQuadCoeff_zero_sub_le {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (-1) 1))
    (hsum : Summable (fun m : ℕ ↦ |chebyshevCosCoeff f m|))
    {n : ℕ} (hn : 1 ≤ n) :
    |chebyshevQuadCoeff f n 0 / 2 - chebyshevCosCoeff f 0 / 2| ≤
      ∑' j : ℕ, |chebyshevCosCoeff f (2 * (j + 1) * n)| := by
  have hs := chebyshevQuadCoeff_zero_sub_half_hasSum hf hsum hn
  have hmaj := (hsum.comp_injective (injective_two_mul_add (d := 0) hn)).hasSum
  refine hs.norm_le_of_bounded hmaj fun j ↦ ?_
  simp only [Function.comp_apply, add_zero, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one,
    one_pow, one_mul, le_rfl]

/-- Pointwise $L^\infty$ aliasing-plus-truncation error decomposition on $[-1, 1]$
for `d < 2 * n`. -/
theorem abs_sub_chebyshevQuadPartialSum_unit_le {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (-1) 1))
    (hsum : Summable (fun m : ℕ ↦ |chebyshevCosCoeff g m|))
    {d n : ℕ} (hn : 1 ≤ n) (hd : d < 2 * n) {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    |g y - chebyshevQuadPartialSum g d n y| ≤
      (∑' j : ℕ, |chebyshevCosCoeff g (j + d + 1)|) +
        ∑' j : ℕ, ∑ i ∈ Finset.Icc (2 * (j + 1) * n - d) (2 * (j + 1) * n + d),
          |chebyshevCosCoeff g i| := by
  let c := chebyshevCosCoeff g
  let a : ℕ → ℝ := fun m ↦ if m = 0 then c 0 / 2 else c m
  have hg_split := (hasSum_nat_add_iff' (d + 1)).mpr (hasSum_chebyshevCosCoeff_eval hg hsum hy)
  have hsum_part : ∑ m ∈ Finset.range (d + 1), a m * (T ℝ m).eval y =
      (c 0 / 2) * (T ℝ 0).eval y + ∑ k ∈ Finset.Icc 1 d, c k * (T ℝ k).eval y := by
    rw [Finset.sum_range_succ']; simp only [a, ↓reduceIte]; rw [add_comm]; congr 1
    have hIco : Finset.image Nat.succ (Finset.range d) = Finset.Icc 1 d := by
      ext k; simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
      exact ⟨by rintro ⟨k', hk', rfl⟩; omega, fun hk ↦ ⟨k - 1, by omega, by omega⟩⟩
    rw [← hIco, Finset.sum_image (fun _ _ _ _ h ↦ Nat.succ.inj h)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero k)]
  have hT_bd : ∀ m : ℕ, |(T ℝ m).eval y| ≤ 1 := fun m ↦ by
    rw [← Real.cos_arccos hy.1 hy.2, T_real_cos]; exact Real.abs_cos_le_one _
  have htail_bd : |g y - ((c 0 / 2) * (T ℝ 0).eval y +
      ∑ k ∈ Finset.Icc 1 d, c k * (T ℝ k).eval y)| ≤ ∑' j : ℕ, |c (j + d + 1)| := by
    rw [← hsum_part, hg_split.tsum_eq.symm]
    have hmaj : Summable (fun j : ℕ ↦ |c (j + d + 1)|) :=
      ((summable_nat_add_iff (d + 1)).mpr hsum).congr fun j ↦ by simp [c, add_assoc]
    refine hg_split.summable.hasSum.norm_le_of_bounded hmaj.hasSum fun j ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), add_assoc]
    exact mul_le_of_le_one_right (abs_nonneg _) (hT_bd (j + (d + 1)))
  have hdiff_bd : |((c 0 / 2) * (T ℝ 0).eval y + ∑ k ∈ Finset.Icc 1 d, c k * (T ℝ k).eval y) -
      chebyshevQuadPartialSum g d n y| ≤
      |chebyshevQuadCoeff g n 0 / 2 - c 0 / 2| +
        ∑ k ∈ Finset.Icc 1 d, |chebyshevQuadCoeff g n k - c k| := by
    rw [chebyshevQuadPartialSum_def]
    have hrew : ((c 0 / 2) * (T ℝ 0).eval y + ∑ k ∈ Finset.Icc 1 d, c k * (T ℝ k).eval y) -
        ((chebyshevQuadCoeff g n 0 / 2) * (T ℝ 0).eval y +
          ∑ k ∈ Finset.Icc 1 d, chebyshevQuadCoeff g n k * (T ℝ k).eval y) =
        (c 0 / 2 - chebyshevQuadCoeff g n 0 / 2) * (T ℝ 0).eval y +
          ∑ k ∈ Finset.Icc 1 d, (c k - chebyshevQuadCoeff g n k) * (T ℝ k).eval y := by
      have hs : ∑ k ∈ Finset.Icc 1 d, c k * (T ℝ k).eval y -
            ∑ k ∈ Finset.Icc 1 d, chebyshevQuadCoeff g n k * (T ℝ k).eval y =
          ∑ k ∈ Finset.Icc 1 d, (c k - chebyshevQuadCoeff g n k) * (T ℝ k).eval y := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      linarith
    rw [hrew]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_sub_comm]; exact mul_le_of_le_one_right (abs_nonneg _) (hT_bd 0)
    · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [abs_mul, abs_sub_comm]; exact mul_le_of_le_one_right (abs_nonneg _) (hT_bd k)
  have halias_term : ∀ j : ℕ,
      |c (2 * (j + 1) * n)| + ∑ k ∈ Finset.Icc 1 d,
          (|c (2 * (j + 1) * n - k)| + |c (2 * (j + 1) * n + k)|) =
        ∑ i ∈ Finset.Icc (2 * (j + 1) * n - d) (2 * (j + 1) * n + d), |c i| := fun j ↦ by
    set M := 2 * (j + 1) * n
    have hdM : d ≤ M := by dsimp [M]; nlinarith
    have hsplit : Finset.Icc (M - d) (M + d) =
        Finset.cons M (Finset.image (fun k ↦ M - k) (Finset.Icc 1 d) ∪
          Finset.image (fun k ↦ M + k) (Finset.Icc 1 d)) (by
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc]
          rintro (⟨k, hk, h⟩ | ⟨k, hk, h⟩) <;> omega) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_cons, Finset.mem_union, Finset.mem_image]
      refine ⟨fun hi ↦ ?_, ?_⟩
      · rcases lt_trichotomy i M with hlt | rfl | hgt
        · exact Or.inr (Or.inl ⟨M - i, ⟨by omega, by omega⟩, by omega⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨i - M, ⟨by omega, by omega⟩, by omega⟩)
      · rintro (rfl | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) <;> omega
    have hdisj : Disjoint (Finset.image (fun k ↦ M - k) (Finset.Icc 1 d))
        (Finset.image (fun k ↦ M + k) (Finset.Icc 1 d)) :=
      Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
        simp only [Finset.mem_image, Finset.mem_Icc] at hx1 hx2
        obtain ⟨k₁, hk₁, rfl⟩ := hx1; obtain ⟨k₂, hk₂, h⟩ := hx2; omega
    rw [hsplit, Finset.sum_cons, Finset.sum_union hdisj,
      Finset.sum_image (fun k₁ hk₁ k₂ hk₂ h ↦ by
        simp only [Finset.coe_Icc, Set.mem_Icc] at hk₁ hk₂; omega),
      Finset.sum_image (fun k₁ _ k₂ _ h ↦ by omega), ← Finset.sum_add_distrib]
  have halias_bd : |chebyshevQuadCoeff g n 0 / 2 - c 0 / 2| +
      ∑ k ∈ Finset.Icc 1 d, |chebyshevQuadCoeff g n k - c k| ≤
      ∑' j : ℕ, ∑ i ∈ Finset.Icc (2 * (j + 1) * n - d) (2 * (j + 1) * n + d), |c i| := by
    have hsum0 : Summable (fun j : ℕ ↦ |c (2 * (j + 1) * n)|) :=
      (hsum.comp_injective (injective_two_mul_add (d := 0) hn)).congr fun j ↦ by simp [c]
    have hsum_k : ∀ k ∈ Finset.Icc 1 d,
        Summable (fun j : ℕ ↦ |c (2 * (j + 1) * n - k)| + |c (2 * (j + 1) * n + k)|) :=
      fun k hk ↦ (hsum.comp_injective (injective_two_mul_sub hn
        ((Finset.mem_Icc.mp hk).2.trans_lt hd))).add
        (hsum.comp_injective (injective_two_mul_add (d := k) hn))
    refine (add_le_add (abs_half_chebyshevQuadCoeff_zero_sub_le hg hsum hn)
      (Finset.sum_le_sum fun k hk ↦ abs_chebyshevQuadCoeff_sub_chebyshevCosCoeff_le hg hsum hn
        ((Finset.mem_Icc.mp hk).2.trans_lt hd))).trans_eq ?_
    rw [← Summable.tsum_finsetSum hsum_k, ← hsum0.tsum_add (summable_sum hsum_k)]
    exact tsum_congr fun j ↦ halias_term j
  exact (abs_sub_le _ ((c 0 / 2) * (T ℝ 0).eval y + ∑ k ∈ Finset.Icc 1 d, c k * (T ℝ k).eval y)
    _).trans (add_le_add htail_bd (hdiff_bd.trans halias_bd))

theorem abs_sub_chebyshevQuadPartialSum_le {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b))
    (hsum : Summable (fun m : ℕ ↦ |chebyshevCosCoeff (f ∘ affineIntervalMap a b) m|))
    {d n : ℕ} (hn : 1 ≤ n) (hd : d < 2 * n) {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    |f (affineIntervalMap a b y) - chebyshevQuadPartialSum (f ∘ affineIntervalMap a b) d n y| ≤
      (∑' j : ℕ, |chebyshevCosCoeff (f ∘ affineIntervalMap a b) (j + d + 1)|) +
        ∑' j : ℕ, ∑ i ∈ Finset.Icc (2 * (j + 1) * n - d) (2 * (j + 1) * n + d),
          |chebyshevCosCoeff (f ∘ affineIntervalMap a b) i| :=
  abs_sub_chebyshevQuadPartialSum_unit_le
    (hf.comp (continuous_affineIntervalMap a b).continuousOn (mapsTo_Icc_affineIntervalMap hab))
    hsum hn hd hy

/-! ### 2. Tail-rearrangement reductions for L^∞, L^1([a, b]), and Padé-Chebyshev bounds -/

private lemma sum_subset_Ici_le_tsum {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) (hsum : Summable a)
    {m : ℕ} (S : Finset ℕ) (hS : ∀ i ∈ S, m ≤ i) :
    ∑ i ∈ S, a i ≤ ∑' j : ℕ, a (j + m) := by
  let T : Finset ℕ := S.image (fun i ↦ i - m)
  have hrew : ∑ i ∈ S, a i = ∑ j ∈ T, a (j + m) :=
    Finset.sum_nbij' (fun i ↦ i - m) (fun j ↦ j + m)
      (fun i hi ↦ Finset.mem_image_of_mem _ hi)
      (fun j hj ↦ by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
        rwa [Nat.sub_add_cancel (hS i hi)])
      (fun i hi ↦ Nat.sub_add_cancel (hS i hi))
      (fun j _ ↦ Nat.add_sub_cancel j m)
      (fun i hi ↦ by rw [Nat.sub_add_cancel (hS i hi)])
  rw [hrew]
  exact ((summable_nat_add_iff m).mpr hsum).sum_le_tsum T (fun j _ ↦ ha (j + m))

theorem tsum_shift_le_of_le {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) (hsum : Summable a)
    {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    ∑' j : ℕ, a (j + m₂) ≤ ∑' j : ℕ, a (j + m₁) := by
  refine Real.tsum_le_of_sum_range_le (fun j ↦ ha _) fun J ↦ ?_
  have hrew : ∑ j ∈ Finset.range J, a (j + m₂) =
      ∑ i ∈ (Finset.range J).image (fun j ↦ j + m₂), a i := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
  rw [hrew]
  refine sum_subset_Ici_le_tsum ha hsum _ fun i hi ↦ ?_
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
  omega

theorem tsum_Icc_aliasing_le_of_lt {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) (hsum : Summable a)
    {n d : ℕ} (hd : d < n) :
    ∑' j : ℕ, ∑ i ∈ Finset.Icc (2 * (j + 1) * n - d) (2 * (j + 1) * n + d), a i ≤
      ∑' j : ℕ, a (j + d + 1) := by
  let B : ℕ → ℝ := fun j ↦ ∑ i ∈ Finset.Icc (2 * (j + 1) * n - d) (2 * (j + 1) * n + d), a i
  have hB_nonneg : ∀ j, 0 ≤ B j := fun j ↦ Finset.sum_nonneg fun _ _ ↦ ha _
  refine Real.tsum_le_of_sum_range_le hB_nonneg fun J ↦ ?_
  have hdisj : Set.PairwiseDisjoint (Finset.range J : Set ℕ)
      (fun j ↦ Finset.Icc (2 * (j + 1) * n - d) (2 * (j + 1) * n + d)) := fun j₁ _ j₂ _ hne ↦ by
    refine Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ ?_
    simp only [Finset.mem_Icc] at hi₁ hi₂
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h1 : 2 * (j₁ + 1) * n + d < 2 * (j₂ + 1) * n - d := by
        have : 2 * (j₁ + 1) * n + 2 * d < 2 * (j₂ + 1) * n := by
          have : 2 * (j₁ + 2) * n ≤ 2 * (j₂ + 1) * n := by nlinarith
          have : 2 * (j₁ + 2) * n = 2 * (j₁ + 1) * n + 2 * n := by ring
          omega
        omega
      omega
    · have h2 : 2 * (j₂ + 1) * n + d < 2 * (j₁ + 1) * n - d := by
        have : 2 * (j₂ + 1) * n + 2 * d < 2 * (j₁ + 1) * n := by
          have : 2 * (j₂ + 2) * n ≤ 2 * (j₁ + 1) * n := by nlinarith
          have : 2 * (j₂ + 2) * n = 2 * (j₂ + 1) * n + 2 * n := by ring
          omega
        omega
      omega
  rw [← Finset.sum_biUnion hdisj]
  have hsub := sum_subset_Ici_le_tsum ha hsum (m := d + 1)
    ((Finset.range J).biUnion fun j ↦ Finset.Icc (2 * (j + 1) * n - d) (2 * (j + 1) * n + d))
    fun i hi ↦ by
      obtain ⟨j, _, hi_mem⟩ := Finset.mem_biUnion.mp hi
      have hj := (Finset.mem_Icc.mp hi_mem).1
      have hle : d + 1 ≤ 2 * (j + 1) * n - d := by
        have : 2 * d < 2 * (j + 1) * n := by nlinarith
        omega
      omega
  simpa only [add_assoc] using hsub

private lemma sum_Icc_aliasing_range_le_of_le {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) (hsum : Summable a)
    {n d : ℕ} (hn : 1 ≤ n) (hd : d < 2 * n) (J : ℕ) :
    ∑ j ∈ Finset.range J,
        ∑ i ∈ Finset.Icc (2 * (j + 1) * n - d) (2 * (j + 1) * n + d), a i ≤
      2 * ∑' j : ℕ, a (j + (2 * n - d)) := by
  let S1 : ℕ → Finset ℕ := fun j ↦
    Finset.Icc (2 * (j + 1) * n - d) (min (2 * (j + 1) * n + d) (2 * (j + 2) * n - d - 1))
  let S2 : ℕ → Finset ℕ := fun j ↦
    Finset.Icc (2 * (j + 2) * n - d) (2 * (j + 1) * n + d)
  have hsplit : ∀ j,
      (∑ i ∈ Finset.Icc (2 * (j + 1) * n - d) (2 * (j + 1) * n + d), a i) =
        (∑ i ∈ S1 j, a i) + ∑ i ∈ S2 j, a i := fun j ↦ by
    have hdisj : Disjoint (S1 j) (S2 j) := Finset.disjoint_left.mpr fun i hi1 hi2 ↦ by
      simp only [S1, S2, Finset.mem_Icc] at hi1 hi2
      have hmin := (le_min_iff.mp hi1.2).2
      have hpos : 1 ≤ 2 * (j + 2) * n - d := by
        have : 2 * n < 2 * (j + 2) * n := by nlinarith
        omega
      omega
    have hunion : Finset.Icc (2 * (j + 1) * n - d) (2 * (j + 1) * n + d) = S1 j ∪ S2 j := by
      ext i; simp only [S1, S2, Finset.mem_Icc, Finset.mem_union, le_min_iff]
      have hord : 2 * (j + 1) * n - d ≤ 2 * (j + 2) * n - d := by
        have hle : d ≤ 2 * (j + 1) * n := by nlinarith
        have hinc : 2 * (j + 1) * n ≤ 2 * (j + 2) * n := by nlinarith
        omega
      omega
    rw [hunion, Finset.sum_union hdisj]
  have hsumJ : (∑ j ∈ Finset.range J,
      ∑ i ∈ Finset.Icc (2 * (j + 1) * n - d) (2 * (j + 1) * n + d), a i) =
      (∑ j ∈ Finset.range J, ∑ i ∈ S1 j, a i) + ∑ j ∈ Finset.range J, ∑ i ∈ S2 j, a i := by
    simp_rw [hsplit, Finset.sum_add_distrib]
  have hdisj1 : Set.PairwiseDisjoint (Finset.range J : Set ℕ) S1 := fun j₁ _ j₂ _ hne ↦ by
    refine Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ ?_
    simp only [S1, Finset.mem_Icc, le_min_iff] at hi₁ hi₂
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hle : d ≤ 2 * (j₁ + 2) * n := by
        have : 2 * n ≤ 2 * (j₁ + 2) * n := by nlinarith
        omega
      have h1 : 2 * (j₁ + 2) * n - d ≤ 2 * (j₂ + 1) * n - d := by
        have : 2 * (j₁ + 2) * n ≤ 2 * (j₂ + 1) * n := by nlinarith
        omega
      have hpos : 1 ≤ 2 * (j₁ + 2) * n - d := by
        have : 2 * n < 2 * (j₁ + 2) * n := by nlinarith
        omega
      omega
    · have hle : d ≤ 2 * (j₂ + 2) * n := by
        have : 2 * n ≤ 2 * (j₂ + 2) * n := by nlinarith
        omega
      have h2 : 2 * (j₂ + 2) * n - d ≤ 2 * (j₁ + 1) * n - d := by
        have : 2 * (j₂ + 2) * n ≤ 2 * (j₁ + 1) * n := by nlinarith
        omega
      have hpos : 1 ≤ 2 * (j₂ + 2) * n - d := by
        have : 2 * n < 2 * (j₂ + 2) * n := by nlinarith
        omega
      omega
  have hdisj2 : Set.PairwiseDisjoint (Finset.range J : Set ℕ) S2 := fun j₁ _ j₂ _ hne ↦ by
    refine Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ ?_
    simp only [S2, Finset.mem_Icc] at hi₁ hi₂
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h1 : 2 * (j₁ + 1) * n + d < 2 * (j₂ + 2) * n - d := by
        have : 2 * (j₁ + 1) * n + 2 * d < 2 * (j₂ + 2) * n := by
          have : 2 * (j₁ + 3) * n ≤ 2 * (j₂ + 2) * n := by nlinarith
          have : 2 * (j₁ + 3) * n = 2 * (j₁ + 1) * n + 4 * n := by ring
          omega
        omega
      omega
    · have h2 : 2 * (j₂ + 1) * n + d < 2 * (j₁ + 2) * n - d := by
        have : 2 * (j₂ + 1) * n + 2 * d < 2 * (j₁ + 2) * n := by
          have : 2 * (j₂ + 3) * n ≤ 2 * (j₁ + 2) * n := by nlinarith
          have : 2 * (j₂ + 3) * n = 2 * (j₂ + 1) * n + 4 * n := by ring
          omega
        omega
      omega
  have hle1 : ∑ j ∈ Finset.range J, ∑ i ∈ S1 j, a i ≤ ∑' j : ℕ, a (j + (2 * n - d)) := by
    rw [← Finset.sum_biUnion hdisj1]
    refine sum_subset_Ici_le_tsum ha hsum _ fun i hi ↦ ?_
    obtain ⟨j, _, hi_mem⟩ := Finset.mem_biUnion.mp hi
    have h1 := (Finset.mem_Icc.mp hi_mem).1
    have h2 : 2 * n - d ≤ 2 * (j + 1) * n - d := by
      have : 2 * n ≤ 2 * (j + 1) * n := by nlinarith
      omega
    omega
  have hle2 : ∑ j ∈ Finset.range J, ∑ i ∈ S2 j, a i ≤ ∑' j : ℕ, a (j + (2 * n - d)) := by
    rw [← Finset.sum_biUnion hdisj2]
    refine sum_subset_Ici_le_tsum ha hsum _ fun i hi ↦ ?_
    obtain ⟨j, _, hi_mem⟩ := Finset.mem_biUnion.mp hi
    have h1 := (Finset.mem_Icc.mp hi_mem).1
    have h2 : 2 * n - d ≤ 2 * (j + 2) * n - d := by
      have : 2 * n ≤ 2 * (j + 2) * n := by nlinarith
      omega
    omega
  rw [hsumJ]; linarith

private lemma summable_Icc_aliasing {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) (hsum : Summable a)
    {n d : ℕ} (hn : 1 ≤ n) (hd : d < 2 * n) :
    Summable (fun j : ℕ ↦ ∑ i ∈ Finset.Icc (2 * (j + 1) * n - d) (2 * (j + 1) * n + d), a i) :=
  summable_of_sum_range_le (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ ha _)
    (sum_Icc_aliasing_range_le_of_le ha hsum hn hd)

theorem tsum_Icc_aliasing_le_of_le {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) (hsum : Summable a)
    {n d : ℕ} (hn : 1 ≤ n) (hd : d < 2 * n) :
    ∑' j : ℕ, ∑ i ∈ Finset.Icc (2 * (j + 1) * n - d) (2 * (j + 1) * n + d), a i ≤
      2 * ∑' j : ℕ, a (j + (2 * n - d)) :=
  Real.tsum_le_of_sum_range_le (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ ha _)
    (sum_Icc_aliasing_range_le_of_le ha hsum hn hd)

theorem abs_sub_chebyshevQuadPartialSum_le_of_lt {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b))
    (hsum : Summable (fun m : ℕ ↦ |chebyshevCosCoeff (f ∘ affineIntervalMap a b) m|))
    {d n : ℕ} (hn : 1 ≤ n) (hd : d < n) {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    |f (affineIntervalMap a b y) - chebyshevQuadPartialSum (f ∘ affineIntervalMap a b) d n y| ≤
      2 * ∑' j : ℕ, |chebyshevCosCoeff (f ∘ affineIntervalMap a b) (j + d + 1)| := by
  have hbd := abs_sub_chebyshevQuadPartialSum_le hab hf hsum hn (by omega : d < 2 * n) hy
  have hal := tsum_Icc_aliasing_le_of_lt (fun _ ↦ abs_nonneg _) hsum hd
  linarith

theorem abs_sub_chebyshevQuadPartialSum_le_of_le {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b))
    (hsum : Summable (fun m : ℕ ↦ |chebyshevCosCoeff (f ∘ affineIntervalMap a b) m|))
    {d n : ℕ} (hn : 1 ≤ n) (hnd : n ≤ d) (hd : d < 2 * n)
    {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    |f (affineIntervalMap a b y) - chebyshevQuadPartialSum (f ∘ affineIntervalMap a b) d n y| ≤
      3 * ∑' j : ℕ, |chebyshevCosCoeff (f ∘ affineIntervalMap a b) (j + (2 * n - d))| := by
  have hbd := abs_sub_chebyshevQuadPartialSum_le hab hf hsum hn hd hy
  have hal := tsum_Icc_aliasing_le_of_le (fun _ ↦ abs_nonneg _) hsum hn hd
  have htr : ∑' j : ℕ, |chebyshevCosCoeff (f ∘ affineIntervalMap a b) (j + d + 1)| ≤
      ∑' j : ℕ, |chebyshevCosCoeff (f ∘ affineIntervalMap a b) (j + (2 * n - d))| := by
    have hsh := tsum_shift_le_of_le (a := fun m ↦ |chebyshevCosCoeff (f ∘ affineIntervalMap a b) m|)
      (fun _ ↦ abs_nonneg _) hsum (show 2 * n - d ≤ d + 1 by omega)
    simpa only [add_assoc] using hsh
  linarith

theorem integral_abs_sub_chebyshevQuadPartialSum_le_of_lt {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Set.Icc a b))
    (hsum : Summable (fun m : ℕ ↦ |chebyshevCosCoeff (f ∘ affineIntervalMap a b) m|))
    {d n : ℕ} (hn : 1 ≤ n) (hd : d < n) :
    ∫ x in a..b,
        |f x - chebyshevQuadPartialSum (f ∘ affineIntervalMap a b) d n (affineIntervalInv a b x)| ≤
      2 * (b - a) *
        ∑' j : ℕ, |chebyshevCosCoeff (f ∘ affineIntervalMap a b) (j + d + 1)| := by
  set C : ℝ := 2 * ∑' j : ℕ, |chebyshevCosCoeff (f ∘ affineIntervalMap a b) (j + d + 1)|
  have hcont : ContinuousOn (fun x ↦
      |f x - chebyshevQuadPartialSum (f ∘ affineIntervalMap a b) d n (affineIntervalInv a b x)|)
      (Set.Icc a b) :=
    (hf.sub (continuous_chebyshevQuadPartialSum_affineIntervalInv f a b d n).continuousOn).abs
  have hint : IntervalIntegrable (fun x ↦
      |f x - chebyshevQuadPartialSum (f ∘ affineIntervalMap a b) d n (affineIntervalInv a b x)|)
      volume a b := by
    rw [← Set.uIcc_of_le hab.le] at hcont; exact hcont.intervalIntegrable
  have hle : ∀ x ∈ Set.Icc a b,
      |f x - chebyshevQuadPartialSum (f ∘ affineIntervalMap a b) d n (affineIntervalInv a b x)| ≤
        C := fun x hx ↦ by
    have hy := affineIntervalInv_mem_Icc hab hx
    have hbd := abs_sub_chebyshevQuadPartialSum_le_of_lt hab.le hf hsum hn hd hy
    rwa [affineIntervalMap_affineIntervalInv hab.ne x] at hbd
  refine (intervalIntegral.integral_mono_on hab.le hint intervalIntegrable_const hle).trans_eq ?_
  rw [intervalIntegral.integral_const, smul_eq_mul]; dsimp only [C]; ring

theorem integral_abs_sub_chebyshevQuadPartialSum_le_of_le {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Set.Icc a b))
    (hsum : Summable (fun m : ℕ ↦ |chebyshevCosCoeff (f ∘ affineIntervalMap a b) m|))
    {d n : ℕ} (hn : 1 ≤ n) (hnd : n ≤ d) (hd : d < 2 * n) :
    ∫ x in a..b,
        |f x - chebyshevQuadPartialSum (f ∘ affineIntervalMap a b) d n (affineIntervalInv a b x)| ≤
      3 * (b - a) *
        ∑' j : ℕ, |chebyshevCosCoeff (f ∘ affineIntervalMap a b) (j + (2 * n - d))| := by
  set C : ℝ := 3 * ∑' j : ℕ, |chebyshevCosCoeff (f ∘ affineIntervalMap a b) (j + (2 * n - d))|
  have hcont : ContinuousOn (fun x ↦
      |f x - chebyshevQuadPartialSum (f ∘ affineIntervalMap a b) d n (affineIntervalInv a b x)|)
      (Set.Icc a b) :=
    (hf.sub (continuous_chebyshevQuadPartialSum_affineIntervalInv f a b d n).continuousOn).abs
  have hint : IntervalIntegrable (fun x ↦
      |f x - chebyshevQuadPartialSum (f ∘ affineIntervalMap a b) d n (affineIntervalInv a b x)|)
      volume a b := by
    rw [← Set.uIcc_of_le hab.le] at hcont; exact hcont.intervalIntegrable
  have hle : ∀ x ∈ Set.Icc a b,
      |f x - chebyshevQuadPartialSum (f ∘ affineIntervalMap a b) d n (affineIntervalInv a b x)| ≤
        C := fun x hx ↦ by
    have hy := affineIntervalInv_mem_Icc hab hx
    have hbd := abs_sub_chebyshevQuadPartialSum_le_of_le hab.le hf hsum hn hnd hd hy
    rwa [affineIntervalMap_affineIntervalInv hab.ne x] at hbd
  refine (intervalIntegral.integral_mono_on hab.le hint intervalIntegrable_const hle).trans_eq ?_
  rw [intervalIntegral.integral_const, smul_eq_mul]; dsimp only [C]; ring

private lemma sum_abs_chebyshevQuadCoeff_step {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (-1) 1))
    (hsum : Summable (fun m : ℕ ↦ |chebyshevCosCoeff g m|))
    {n p₁ p₂ : ℕ} (hn : 1 ≤ n) (hp₁ : 1 ≤ p₁) (hp₂ : p₂ < 2 * n) :
    ∑ k ∈ Finset.Icc p₁ p₂, |chebyshevQuadCoeff g n k| ≤
      (∑ k ∈ Finset.Icc p₁ p₂, |chebyshevCosCoeff g k|) +
        ∑' j : ℕ, ∑ i ∈ Finset.Icc (2 * (j + 1) * n - p₂) (2 * (j + 1) * n + p₂),
          |chebyshevCosCoeff g i| := by
  let c := chebyshevCosCoeff g
  have htri : ∑ k ∈ Finset.Icc p₁ p₂, |chebyshevQuadCoeff g n k| ≤
      (∑ k ∈ Finset.Icc p₁ p₂, |c k|) +
        ∑ k ∈ Finset.Icc p₁ p₂, |chebyshevQuadCoeff g n k - c k| := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    simpa [sub_eq_add_neg, add_comm] using abs_add_le (c k) (chebyshevQuadCoeff g n k - c k)
  have hsum_k : ∀ k ∈ Finset.Icc p₁ p₂,
      Summable (fun j : ℕ ↦ |c (2 * (j + 1) * n - k)| + |c (2 * (j + 1) * n + k)|) :=
    fun k hk ↦ (hsum.comp_injective (injective_two_mul_sub hn
      ((Finset.mem_Icc.mp hk).2.trans_lt hp₂))).add
      (hsum.comp_injective (injective_two_mul_add (d := k) hn))
  have hsum_Icc : Summable (fun j : ℕ ↦
      ∑ i ∈ Finset.Icc (2 * (j + 1) * n - p₂) (2 * (j + 1) * n + p₂), |c i|) :=
    summable_Icc_aliasing (fun _ ↦ abs_nonneg _) hsum hn hp₂
  have hterm : ∀ j : ℕ, ∑ k ∈ Finset.Icc p₁ p₂,
      (|c (2 * (j + 1) * n - k)| + |c (2 * (j + 1) * n + k)|) ≤
      ∑ i ∈ Finset.Icc (2 * (j + 1) * n - p₂) (2 * (j + 1) * n + p₂), |c i| := fun j ↦ by
    set M := 2 * (j + 1) * n
    have hp₂M : p₂ ≤ M := by dsimp [M]; nlinarith
    have hdisj : Disjoint (Finset.image (fun k ↦ M - k) (Finset.Icc p₁ p₂))
        (Finset.image (fun k ↦ M + k) (Finset.Icc p₁ p₂)) :=
      Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
        simp only [Finset.mem_image, Finset.mem_Icc] at hx1 hx2
        obtain ⟨k₁, hk₁, rfl⟩ := hx1; obtain ⟨k₂, hk₂, h⟩ := hx2; omega
    have hsplit : ∑ k ∈ Finset.Icc p₁ p₂, (|c (M - k)| + |c (M + k)|) =
        ∑ i ∈ Finset.image (fun k ↦ M - k) (Finset.Icc p₁ p₂) ∪
          Finset.image (fun k ↦ M + k) (Finset.Icc p₁ p₂), |c i| := by
      rw [Finset.sum_union hdisj,
        Finset.sum_image (fun k₁ hk₁ k₂ hk₂ h ↦ by
          simp only [Finset.coe_Icc, Set.mem_Icc] at hk₁ hk₂; omega),
        Finset.sum_image (fun k₁ _ k₂ _ h ↦ by omega), ← Finset.sum_add_distrib]
    rw [hsplit]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun x hx ↦ by
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc] at hx ⊢
      rcases hx with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ <;> omega) (fun _ _ _ ↦ abs_nonneg _)
  have htail : ∑ k ∈ Finset.Icc p₁ p₂, |chebyshevQuadCoeff g n k - c k| ≤
      ∑' j : ℕ, ∑ i ∈ Finset.Icc (2 * (j + 1) * n - p₂) (2 * (j + 1) * n + p₂), |c i| := by
    refine (Finset.sum_le_sum fun k hk ↦ abs_chebyshevQuadCoeff_sub_chebyshevCosCoeff_le hg hsum hn
      ((Finset.mem_Icc.mp hk).2.trans_lt hp₂)).trans ?_
    rw [← Summable.tsum_finsetSum hsum_k]
    exact (summable_sum hsum_k).tsum_le_tsum hterm hsum_Icc
  exact htri.trans (add_le_add_right htail _)

theorem sum_abs_chebyshevQuadCoeff_le_of_lt {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (-1) 1))
    (hsum : Summable (fun m : ℕ ↦ |chebyshevCosCoeff g m|))
    {n p₁ p₂ : ℕ} (hn : 1 ≤ n) (hp₁ : 1 ≤ p₁) (hp₂ : p₂ < n) :
    ∑ k ∈ Finset.Icc p₁ p₂, |chebyshevQuadCoeff g n k| ≤
      ∑' j : ℕ, |chebyshevCosCoeff g (j + p₁)| := by
  by_cases hp12 : p₂ < p₁
  · have hEmpty : Finset.Icc p₁ p₂ = ∅ := Finset.Icc_eq_empty_of_lt hp12
    rw [hEmpty, Finset.sum_empty]
    exact tsum_nonneg fun _ ↦ abs_nonneg _
  have hp_le : p₁ ≤ p₂ := le_of_not_gt hp12
  let c := chebyshevCosCoeff g
  have hstep := sum_abs_chebyshevQuadCoeff_step hg hsum hn hp₁ (by omega : p₂ < 2 * n)
  let B : ℕ → ℝ := fun j ↦ ∑ i ∈ Finset.Icc (2 * (j + 1) * n - p₂) (2 * (j + 1) * n + p₂), |c i|
  have hsumB : Summable B := summable_Icc_aliasing (fun _ ↦ abs_nonneg _) hsum hn (by omega)
  have hbd : ∀ J : ℕ, (∑ k ∈ Finset.Icc p₁ p₂, |c k|) + ∑ j ∈ Finset.range J, B j ≤
      ∑' j : ℕ, |c (j + p₁)| := fun J ↦ by
    have hdisj : Set.PairwiseDisjoint (Finset.range J : Set ℕ)
        (fun j ↦ Finset.Icc (2 * (j + 1) * n - p₂) (2 * (j + 1) * n + p₂)) := fun j₁ _ j₂ _ hne ↦ by
      refine Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ ?_
      simp only [Finset.mem_Icc] at hi₁ hi₂
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have : 2 * (j₁ + 1) * n + p₂ < 2 * (j₂ + 1) * n - p₂ := by
          have : 2 * (j₁ + 1) * n + 2 * p₂ < 2 * (j₂ + 1) * n := by
            have : 2 * (j₁ + 2) * n ≤ 2 * (j₂ + 1) * n := by nlinarith
            have : 2 * (j₁ + 2) * n = 2 * (j₁ + 1) * n + 2 * n := by ring
            omega
          omega
        omega
      · have : 2 * (j₂ + 1) * n + p₂ < 2 * (j₁ + 1) * n - p₂ := by
          have : 2 * (j₂ + 1) * n + 2 * p₂ < 2 * (j₁ + 1) * n := by
            have : 2 * (j₂ + 2) * n ≤ 2 * (j₁ + 1) * n := by nlinarith
            have : 2 * (j₂ + 2) * n = 2 * (j₂ + 1) * n + 2 * n := by ring
            omega
          omega
        omega
    have hdisj0 : Disjoint (Finset.Icc p₁ p₂)
        ((Finset.range J).biUnion fun j ↦
          Finset.Icc (2 * (j + 1) * n - p₂) (2 * (j + 1) * n + p₂)) := by
      rw [Finset.disjoint_left]; intro i hi₁ hi₂
      rw [Finset.mem_biUnion] at hi₂; obtain ⟨j, _, hj⟩ := hi₂
      simp only [Finset.mem_Icc] at hi₁ hj
      have : p₂ < 2 * (j + 1) * n - p₂ := by
        have : 2 * p₂ < 2 * (j + 1) * n := by nlinarith
        omega
      omega
    dsimp only [B]
    rw [← Finset.sum_biUnion hdisj, ← Finset.sum_union hdisj0]
    refine sum_subset_Ici_le_tsum (fun _ ↦ abs_nonneg _) hsum _ fun i hi ↦ ?_
    rcases Finset.mem_union.mp hi with hi1 | hi2
    · exact (Finset.mem_Icc.mp hi1).1
    · rw [Finset.mem_biUnion] at hi2; obtain ⟨j, _, hj⟩ := hi2
      have h1 := (Finset.mem_Icc.mp hj).1
      have : p₁ < 2 * (j + 1) * n - p₂ := by
        have : p₁ + p₂ < 2 * (j + 1) * n := by nlinarith
        omega
      omega
  have ht := (tendsto_const_nhds (x := ∑ k ∈ Finset.Icc p₁ p₂, |c k|)).add
    hsumB.hasSum.tendsto_sum_nat
  exact hstep.trans (le_of_tendsto ht (Filter.Eventually.of_forall hbd))

theorem sum_abs_chebyshevQuadCoeff_le_of_le {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (-1) 1))
    (hsum : Summable (fun m : ℕ ↦ |chebyshevCosCoeff g m|))
    {n p₁ p₂ : ℕ} (hn : 1 ≤ n) (hp₁ : 1 ≤ p₁) (hp₂ : p₂ < 2 * n) :
    ∑ k ∈ Finset.Icc p₁ p₂, |chebyshevQuadCoeff g n k| ≤
      2 * ∑' j : ℕ, |chebyshevCosCoeff g (j + min p₁ (2 * n - p₂))| := by
  let c := chebyshevCosCoeff g
  have hstep := sum_abs_chebyshevQuadCoeff_step hg hsum hn hp₁ hp₂
  let B : ℕ → ℝ := fun j ↦ ∑ i ∈ Finset.Icc (2 * (j + 1) * n - p₂) (2 * (j + 1) * n + p₂), |c i|
  have hsumB : Summable B := summable_Icc_aliasing (fun _ ↦ abs_nonneg _) hsum hn hp₂
  let S1 : ℕ → Finset ℕ := fun j ↦
    Finset.Icc (2 * (j + 1) * n - p₂) (min (2 * (j + 1) * n + p₂) (2 * (j + 2) * n - p₂ - 1))
  let S2 : ℕ → Finset ℕ := fun j ↦
    Finset.Icc (2 * (j + 2) * n - p₂) (2 * (j + 1) * n + p₂)
  have hsplit : ∀ j, B j = (∑ i ∈ S1 j, |c i|) + ∑ i ∈ S2 j, |c i| := fun j ↦ by
    have hdisj : Disjoint (S1 j) (S2 j) := Finset.disjoint_left.mpr fun i hi1 hi2 ↦ by
      simp only [S1, S2, Finset.mem_Icc] at hi1 hi2
      have hmin := (le_min_iff.mp hi1.2).2
      have hpos : 1 ≤ 2 * (j + 2) * n - p₂ := by
        have : 2 * n < 2 * (j + 2) * n := by nlinarith
        omega
      omega
    have hunion : Finset.Icc (2 * (j + 1) * n - p₂) (2 * (j + 1) * n + p₂) = S1 j ∪ S2 j := by
      ext i; simp only [S1, S2, Finset.mem_Icc, Finset.mem_union, le_min_iff]
      have hord : 2 * (j + 1) * n - p₂ ≤ 2 * (j + 2) * n - p₂ := by
        have hle : p₂ ≤ 2 * (j + 1) * n := by nlinarith
        have hinc : 2 * (j + 1) * n ≤ 2 * (j + 2) * n := by nlinarith
        omega
      omega
    dsimp only [B]; rw [hunion, Finset.sum_union hdisj]
  have hbd : ∀ J : ℕ, (∑ k ∈ Finset.Icc p₁ p₂, |c k|) + ∑ j ∈ Finset.range J, B j ≤
      2 * ∑' j : ℕ, |c (j + min p₁ (2 * n - p₂))| := fun J ↦ by
    have hdisj1 : Set.PairwiseDisjoint (Finset.range J : Set ℕ) S1 := fun j₁ _ j₂ _ hne ↦ by
      refine Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ ?_
      simp only [S1, Finset.mem_Icc, le_min_iff] at hi₁ hi₂
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have hle : p₂ ≤ 2 * (j₁ + 2) * n := by
          have : 2 * n ≤ 2 * (j₁ + 2) * n := by nlinarith
          omega
        have h1 : 2 * (j₁ + 2) * n - p₂ ≤ 2 * (j₂ + 1) * n - p₂ := by
          have : 2 * (j₁ + 2) * n ≤ 2 * (j₂ + 1) * n := by nlinarith
          omega
        have hpos : 1 ≤ 2 * (j₁ + 2) * n - p₂ := by
          have : 2 * n < 2 * (j₁ + 2) * n := by nlinarith
          omega
        omega
      · have hle : p₂ ≤ 2 * (j₂ + 2) * n := by
          have : 2 * n ≤ 2 * (j₂ + 2) * n := by nlinarith
          omega
        have h2 : 2 * (j₂ + 2) * n - p₂ ≤ 2 * (j₁ + 1) * n - p₂ := by
          have : 2 * (j₂ + 2) * n ≤ 2 * (j₁ + 1) * n := by nlinarith
          omega
        have hpos : 1 ≤ 2 * (j₂ + 2) * n - p₂ := by
          have : 2 * n < 2 * (j₂ + 2) * n := by nlinarith
          omega
        omega
    have hdisj2 : Set.PairwiseDisjoint (Finset.range J : Set ℕ) S2 := fun j₁ _ j₂ _ hne ↦ by
      refine Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ ?_
      simp only [S2, Finset.mem_Icc] at hi₁ hi₂
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have h1 : 2 * (j₁ + 1) * n + p₂ < 2 * (j₂ + 2) * n - p₂ := by
          have : 2 * (j₁ + 1) * n + 2 * p₂ < 2 * (j₂ + 2) * n := by
            have : 2 * (j₁ + 3) * n ≤ 2 * (j₂ + 2) * n := by nlinarith
            have : 2 * (j₁ + 3) * n = 2 * (j₁ + 1) * n + 4 * n := by ring
            omega
          omega
        omega
      · have h2 : 2 * (j₂ + 1) * n + p₂ < 2 * (j₁ + 2) * n - p₂ := by
          have : 2 * (j₂ + 1) * n + 2 * p₂ < 2 * (j₁ + 2) * n := by
            have : 2 * (j₂ + 3) * n ≤ 2 * (j₁ + 2) * n := by nlinarith
            have : 2 * (j₂ + 3) * n = 2 * (j₂ + 1) * n + 4 * n := by ring
            omega
          omega
        omega
    have hdisj0 : Disjoint (Finset.Icc p₁ p₂) ((Finset.range J).biUnion S2) := by
      rw [Finset.disjoint_left]; intro i hi₁ hi₂
      rw [Finset.mem_biUnion] at hi₂; obtain ⟨j, _, hj⟩ := hi₂
      simp only [S2, Finset.mem_Icc] at hi₁ hj
      have : p₂ < 2 * (j + 2) * n - p₂ := by
        have : 2 * p₂ < 2 * (j + 2) * n := by
          have : 4 * n ≤ 2 * (j + 2) * n := by nlinarith
          omega
        omega
      omega
    have hle1 : ∑ j ∈ Finset.range J, ∑ i ∈ S1 j, |c i| ≤
        ∑' j : ℕ, |c (j + min p₁ (2 * n - p₂))| := by
      rw [← Finset.sum_biUnion hdisj1]
      refine sum_subset_Ici_le_tsum (fun _ ↦ abs_nonneg _) hsum _ fun i hi ↦ ?_
      obtain ⟨j, _, hi_mem⟩ := Finset.mem_biUnion.mp hi
      have h1 := (Finset.mem_Icc.mp hi_mem).1
      have h2 : 2 * n - p₂ ≤ 2 * (j + 1) * n - p₂ := by
        have : 2 * n ≤ 2 * (j + 1) * n := by nlinarith
        omega
      exact (min_le_right _ _).trans (h2.trans h1)
    have hle2 : (∑ k ∈ Finset.Icc p₁ p₂, |c k|) + ∑ j ∈ Finset.range J, ∑ i ∈ S2 j, |c i| ≤
        ∑' j : ℕ, |c (j + min p₁ (2 * n - p₂))| := by
      rw [← Finset.sum_biUnion hdisj2, ← Finset.sum_union hdisj0]
      refine sum_subset_Ici_le_tsum (fun _ ↦ abs_nonneg _) hsum _ fun i hi ↦ ?_
      rcases Finset.mem_union.mp hi with hi1 | hi2
      · exact (min_le_left _ _).trans (Finset.mem_Icc.mp hi1).1
      · rw [Finset.mem_biUnion] at hi2; obtain ⟨j, _, hj⟩ := hi2
        have h1 := (Finset.mem_Icc.mp hj).1
        have h2 : 2 * n - p₂ ≤ 2 * (j + 2) * n - p₂ := by
          have : 2 * n ≤ 2 * (j + 2) * n := by nlinarith
          omega
        exact (min_le_right _ _).trans (h2.trans h1)
    have hsumJ : ∑ j ∈ Finset.range J, B j =
        (∑ j ∈ Finset.range J, ∑ i ∈ S1 j, |c i|) + ∑ j ∈ Finset.range J, ∑ i ∈ S2 j, |c i| := by
      simp_rw [hsplit, Finset.sum_add_distrib]
    linarith
  have ht := (tendsto_const_nhds (x := ∑ k ∈ Finset.Icc p₁ p₂, |c k|)).add
    hsumB.hasSum.tendsto_sum_nat
  exact hstep.trans (le_of_tendsto ht (Filter.Eventually.of_forall hbd))

end Polynomial.Chebyshev
