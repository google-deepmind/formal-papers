module

public import PaperLib.NumericalAnalysis.Approximation.BernsteinEllipse
public import Mathlib.Analysis.BoundedVariation

import PaperLib.Analysis.Approximation.Jackson.Basic
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Uniform Trefethen Bounded-Variation Chebyshev Interpolation Rates

This module develops Trefethen's log-free `O(V / n^m)` convergence theory for
Chebyshev–Lobatto (Clenshaw–Curtis) polynomial interpolation on `[-1, 1]` when the `m`-th
derivative has bounded variation:

- real Chebyshev cosine coefficients `chebyshevCosCoeff`;
- the `2 ∑_{k > n} |c_k(f)|` Clenshaw–Curtis aliasing tail bound;
- Jordan-decomposition oscillatory cosine and sine integral bounds for functions of bounded
  variation;
- the Chebyshev derivative recurrence `c_k(u) = (c_{k - 1}(u') - c_{k + 1}(u')) / (2 k)`;
- the uniform `O(V / n^m)` bounded-variation convergence theorem.

## Main declarations

* `Polynomial.Chebyshev.chebyshevCosCoeff`, `Polynomial.Chebyshev.chebyshevCosCoeff_def`
* `Polynomial.Chebyshev.chebyshevCosCoeff_id_one`
* `Polynomial.Chebyshev.norm_sub_clenshawCurtisProjector_le_tsum_chebyshevCosCoeff`
* `Polynomial.Chebyshev.abs_integral_mul_cos_le_of_boundedVariationOn`
* `Polynomial.Chebyshev.abs_integral_mul_sin_le_of_boundedVariationOn`
* `Polynomial.Chebyshev.chebyshevCosCoeff_eq_sub_of_hasDerivWithinAt`
* `Polynomial.Chebyshev.exists_norm_sub_clenshawCurtisProjector_le_of_boundedVariation`

## References

* Daniele Avitabile, *Projection methods for Neural Field equations*, arXiv:2112.03244 (2021)
  (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set Topology
open scoped Polynomial Real ENNReal

namespace Polynomial.Chebyshev

/-- The `k`-th **real Chebyshev cosine coefficient** of `f : ℝ → ℝ` on `[-1, 1]`:
`c_k(f) = (2 / π) ∫_0^π f(cos θ) cos(k θ) dθ`. -/
noncomputable def chebyshevCosCoeff (f : ℝ → ℝ) (k : ℕ) : ℝ :=
  (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, f (Real.cos θ) * Real.cos ((k : ℝ) * θ)

/-- Definitional equation for `Polynomial.Chebyshev.chebyshevCosCoeff`. -/
theorem chebyshevCosCoeff_def (f : ℝ → ℝ) (k : ℕ) :
    chebyshevCosCoeff f k =
      (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, f (Real.cos θ) * Real.cos ((k : ℝ) * θ) := by rfl

@[simp]
theorem chebyshevCosCoeff_zero_fun (k : ℕ) : chebyshevCosCoeff (fun _ ↦ 0) k = 0 := by
  simp [chebyshevCosCoeff]

@[simp]
theorem chebyshevCosCoeff_const_zero (c : ℝ) : chebyshevCosCoeff (fun _ ↦ c) 0 = 2 * c := by
  simp [chebyshevCosCoeff]; field_simp [Real.pi_ne_zero]

/-- Non-vacuity witness: the first Chebyshev cosine coefficient of the identity is `1`. -/
theorem chebyshevCosCoeff_id_one : chebyshevCosCoeff id 1 = 1 := by
  rw [chebyshevCosCoeff_def]
  have hpt : ∀ θ : ℝ, id (Real.cos θ) * Real.cos (((1 : ℕ) : ℝ) * θ) =
      (1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.cos (2 * θ) := fun θ ↦ by
    rw [id_eq, Nat.cast_one, one_mul, Real.cos_two_mul]; ring
  simp_rw [hpt]
  have hint_cos : ∫ θ in (0 : ℝ)..Real.pi, Real.cos (2 * θ) = 0 := by
    have hd : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
        HasDerivAt (fun s ↦ Real.sin (2 * s) / 2) (Real.cos (2 * θ)) θ := fun θ _ ↦ by
      have h1 := ((Real.hasDerivAt_sin (2 * θ)).comp θ
        (by simpa using (hasDerivAt_id θ).const_mul (2 : ℝ))).div_const (2 : ℝ)
      exact h1.congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
    simp
  have hi1 : IntervalIntegrable (fun _ : ℝ ↦ (1 / 2 : ℝ)) volume 0 Real.pi :=
    intervalIntegrable_const
  have hi2 : IntervalIntegrable (fun θ : ℝ ↦ (1 / 2 : ℝ) * Real.cos (2 * θ)) volume 0 Real.pi :=
    (by fun_prop : Continuous fun θ : ℝ ↦ (1 / 2 : ℝ) * Real.cos (2 * θ)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, hint_cos]
  simp only [sub_zero, smul_eq_mul, mul_zero, add_zero]; field_simp [Real.pi_ne_zero]

private lemma norm_T_toContinuousMapOn_Icc_le_one (k : ℤ) :
    ‖(T ℝ k).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)‖ ≤ 1 := by
  refine (ContinuousMap.norm_le _ zero_le_one).mpr fun x ↦ ?_
  rw [Real.norm_eq_abs, Polynomial.toContinuousMapOn_apply, Polynomial.toContinuousMap_apply,
    ← Real.cos_arccos x.property.1 x.property.2, T_real_cos]
  exact Real.abs_cos_le_one _

/-- **Chebyshev–Lobatto aliasing series bound**: if `f` is continuous on `[-1, 1]` and its
Chebyshev cosine coefficients are absolutely summable, then for every `n ≥ 1`,
`‖f - L_n^{CC} f‖ ≤ 2 ∑_{k=0}^∞ |c_{k + n + 1}(f)|`. -/
theorem norm_sub_clenshawCurtisProjector_le_tsum_chebyshevCosCoeff {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (-1) 1))
    (hsum : Summable (fun k : ℕ ↦ |chebyshevCosCoeff f k|)) {n : ℕ} (hn : 1 ≤ n) :
    ‖(⟨fun x ↦ f x.val, hf.comp_continuous continuous_subtypeVal fun x ↦ x.property⟩ :
        C(Set.Icc (-1 : ℝ) 1, ℝ)) -
      clenshawCurtisProjector n
        ⟨fun x ↦ f x.val, hf.comp_continuous continuous_subtypeVal fun x ↦ x.property⟩‖ ≤
      2 * ∑' k : ℕ, |chebyshevCosCoeff f (k + (n + 1))| := by
  let hT : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  let G : ℝ → ℂ := fun θ ↦ (f (Real.cos θ) : ℂ)
  have hG_per : Function.Periodic G (2 * Real.pi) := fun θ ↦ by simp [G, Real.cos_periodic θ]
  have hG_cont : Continuous G := Complex.continuous_ofReal.comp
    (hf.comp_continuous Real.continuous_cos fun θ ↦ ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩)
  set g := AddCircle.liftPeriodic (T := 2 * Real.pi) G hG_per hG_cont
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
        ∫ x in (-Real.pi)..Real.pi, h_int x := by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      dsimp only [h_int, g]; rw [AddCircle.liftPeriodic_coe]
    have hsplit_int : ∫ x in (-Real.pi)..Real.pi, h_int x =
        ∫ θ in (0 : ℝ)..Real.pi, (h_int (-θ) + h_int θ) := by
      have hneg_int : ∫ x in (-Real.pi)..(0 : ℝ), h_int x =
          ∫ θ in (0 : ℝ)..Real.pi, h_int (-θ) := by
        have hc := intervalIntegral.integral_comp_neg (a := 0) (b := Real.pi) h_int
        simp only [neg_zero] at hc; exact hc.symm
      have hfun_neg : Continuous (fun θ : ℝ ↦ h_int (-θ)) := hint_cont.comp continuous_neg
      rw [← intervalIntegral.integral_add_adjacent_intervals
          (hint_cont.intervalIntegrable (-Real.pi) 0) (hint_cont.intervalIntegrable 0 Real.pi),
        hneg_int, ← intervalIntegral.integral_add (hfun_neg.intervalIntegrable 0 Real.pi)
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
    push_cast
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hpi]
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
    refine (mul_le_of_le_one_right (abs_nonneg _) (norm_T_toContinuousMapOn_Icc_le_one k)).trans ?_
    dsimp only [a]; split_ifs with hk
    · subst hk; rw [abs_div, abs_two]; linarith [abs_nonneg (chebyshevCosCoeff f 0)]
    · exact le_rfl
  have hf_series : HasSum (fun k : ℕ ↦ a k • (T ℝ k).toContinuousMapOn (Set.Icc (-1) 1))
      f_cont := by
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
          AddCircle.fourierCoeff g k • AddCircle.fourier (k : ℤ) (θ : AddCircle
              (2 * Real.pi))) := by
        refine Summable.of_norm_bounded (hsum_fc.norm.comp_injective Nat.cast_injective)
          fun k ↦ ?_
        rw [norm_smul, Function.comp_apply]
        exact mul_le_of_le_one_right (norm_nonneg _)
          ((ContinuousMap.norm_coe_le_norm (AddCircle.fourier (k : ℤ)) _).trans_eq
              (AddCircle.fourier_norm (k : ℤ)))
      let negSucc : ℕ → ℤ := fun k ↦ -((k : ℤ) + 1)
      have hneg_inj : Function.Injective negSucc := fun i j hij ↦ by dsimp [negSucc] at hij; omega
      have hneg0 : Summable (fun k : ℕ ↦ AddCircle.fourierCoeff g (negSucc k) •
          AddCircle.fourier (negSucc k) (θ : AddCircle (2 * Real.pi))) := by
        refine Summable.of_norm_bounded (hsum_fc.norm.comp_injective hneg_inj) fun k ↦ ?_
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
      rw [htot.unique hpt, show g (θ : AddCircle (2 * Real.pi)) = G θ from
        AddCircle.liftPeriodic_coe G hG_per hG_cont θ] at hcomb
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
        have he1 : 2 * ↑Real.pi * Complex.I * ↑(k : ℤ) * ↑θ / ↑(2 * Real.pi) = ψ * Complex.I := by
          dsimp only [ψ]; push_cast; field_simp [hpi]
        have he2 : 2 * ↑Real.pi * Complex.I * ↑(-(k : ℤ)) * ↑θ / ↑(2 * Real.pi) =
            -ψ * Complex.I := by dsimp only [ψ]; push_cast; field_simp [hpi]
        rw [he1, he2, ← mul_add,
          show Complex.exp (ψ * Complex.I) + Complex.exp (-ψ * Complex.I) = 2 * Complex.cos ψ by
            rw [Complex.cos]; ring,
          show ψ = (((k : ℝ) * θ : ℝ) : ℂ) from rfl, ← Complex.ofReal_cos]
        have hsimpl : ((chebyshevCosCoeff f k / 2 : ℝ) : ℂ) * (2 * ↑(Real.cos (↑k * θ))) =
            ((chebyshevCosCoeff f k * Real.cos (↑k * θ) : ℝ) : ℂ) := by push_cast; ring
        rw [hsimpl, Complex.ofReal_re]
    exact htsum_eq ▸ ha_sum.hasSum
  let Op : C(Set.Icc (-1 : ℝ) 1, ℝ) →L[ℝ] C(Set.Icc (-1 : ℝ) 1, ℝ) :=
    ContinuousLinearMap.id ℝ _ - clenshawCurtisProjector n
  have hsum_op := hf_series.map Op Op.continuous
  have hvanish : ∑ k ∈ Finset.range (n + 1),
      Op (a k • (T ℝ k).toContinuousMapOn (Set.Icc (-1) 1)) = 0 := by
    rw [← map_sum]
    set P_part : ℝ[X] := ∑ k ∈ Finset.range (n + 1), a k • T ℝ k
    have hP_deg : P_part ∈ Polynomial.degreeLE ℝ n := by
      refine Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem _ _ ?_
      rw [Polynomial.mem_degreeLE, degree_T, Int.natAbs_natCast]
      exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hP_map : (∑ k ∈ Finset.range (n + 1), a k • (T ℝ k).toContinuousMapOn (Set.Icc (-1) 1)) =
        P_part.toContinuousMapOn (Set.Icc (-1) 1) := by
      ext x; simp [P_part, Polynomial.toContinuousMapOn, Polynomial.eval_finsetSum]
    rw [hP_map]; simp [Op, clenshawCurtisProjector_toContinuousMapOn n hP_deg]
  have htail : HasSum (fun k : ℕ ↦
      Op (a (k + (n + 1)) • (T ℝ (k + (n + 1) : ℕ)).toContinuousMapOn (Set.Icc (-1) 1)))
      (f_cont - clenshawCurtisProjector n f_cont) := by
    have ht := (hasSum_nat_add_iff' (n + 1)).mpr hsum_op
    simp only [Function.comp_def] at ht; rw [hvanish, sub_zero] at ht
    simpa only [Op, sub_apply, ContinuousLinearMap.id_apply] using ht
  have hmaj : HasSum (fun k : ℕ ↦ 2 * |chebyshevCosCoeff f (k + (n + 1))|)
      (2 * ∑' k : ℕ, |chebyshevCosCoeff f (k + (n + 1))|) :=
    (((summable_nat_add_iff (n + 1)).mpr hsum).hasSum).mul_left 2
  refine htail.norm_le_of_bounded hmaj fun k ↦ ?_
  have hak : a (k + (n + 1)) = chebyshevCosCoeff f (k + (n + 1)) :=
    ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
  simp only [Op, map_smul, sub_apply, ContinuousLinearMap.id_apply, hak, norm_smul,
    Real.norm_eq_abs]
  have hdiff : ‖(T ℝ (k + (n + 1) : ℕ)).toContinuousMapOn (Set.Icc (-1) 1) -
      clenshawCurtisProjector n ((T ℝ (k + (n + 1) : ℕ)).toContinuousMapOn (Set.Icc (-1) 1))‖ ≤
      2 := (norm_sub_le _ _).trans ((add_le_add (norm_T_toContinuousMapOn_Icc_le_one _)
        (norm_clenshawCurtisProjector_T_le_one hn _)).trans_eq (by norm_num))
  nlinarith [abs_nonneg (chebyshevCosCoeff f (k + (n + 1)))]

/-- Riemann-sum summation by parts for a monotone function against an exact continuous derivative
on `[a, b]`. -/
private lemma abs_integral_mul_deriv_le_of_monotoneOn {a b M : ℝ} (hab : a ≤ b)
    {φ ψ Ψ : ℝ → ℝ} (hφ : MonotoneOn φ (Set.Icc a b)) (hψ : ContinuousOn ψ (Set.Icc a b))
    (hΨ_deriv : ∀ t ∈ Set.Icc a b, HasDerivAt Ψ (ψ t) t)
    (hΨ_bd : ∀ t ∈ Set.Icc a b, |Ψ t| ≤ M) :
    |∫ t in a..b, φ t * ψ t| ≤ |φ b * Ψ b - φ a * Ψ a| + M * (φ b - φ a) := by
  have hφ_bv : BoundedVariationOn φ (Set.Icc a b) :=
    hφ.boundedVariationOn (C := max |φ a| |φ b|) fun x hx ↦ abs_le.mpr
      ⟨by linarith [hφ ⟨le_rfl, hab⟩ hx hx.1, neg_abs_le (φ a), le_max_left |φ a| |φ b|],
       by linarith [hφ hx ⟨hab, le_rfl⟩ hx.2, le_abs_self (φ b), le_max_right |φ a| |φ b|]⟩
  have hφ_int : ∀ c d, a ≤ c → c ≤ d → d ≤ b →
      IntervalIntegrable (fun t ↦ φ t * ψ t) volume c d := fun c d hac hcd hdb ↦
    (hφ_bv.intervalIntegrable (by rw [Set.uIcc_of_le hcd]; exact Set.Icc_subset_Icc hac hdb)
      ).mul_continuousOn (hψ.mono (by rw [Set.uIcc_of_le hcd]; exact Set.Icc_subset_Icc hac hdb))
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hψ
  have hstep : ∀ N : ℕ, 1 ≤ N →
      |∫ t in a..b, φ t * ψ t| ≤ |φ b * Ψ b - φ a * Ψ a| + M * (φ b - φ a) +
        (φ b - φ a) * K * (b - a) / (N : ℝ) := by
    intro N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    let u : ℕ → ℝ := fun j ↦ a + (j : ℝ) * (b - a) / (N : ℝ)
    have hu0 : u 0 = a := by simp [u]
    have huN : u N = b := by dsimp only [u]; field_simp [hN_pos.ne']; ring
    have hu_mono : ∀ {i j}, i ≤ j → u i ≤ u j := fun hij ↦ by dsimp only [u]; gcongr
    have hu_mem : ∀ j ≤ N, u j ∈ Set.Icc a b := fun j hj ↦
      ⟨hu0 ▸ hu_mono (Nat.zero_le j), huN ▸ hu_mono hj⟩
    have hpart : ∫ t in a..b, φ t * ψ t =
        ∑ j ∈ Finset.range N, ∫ t in u j..u (j + 1), φ t * ψ t := by
      rw [← hu0, ← huN]
      exact (intervalIntegral.sum_integral_adjacent_intervals fun j hj ↦
        hφ_int _ _ (hu_mem j (Nat.le_of_lt hj)).1 (hu_mono (Nat.le_succ j))
          (hu_mem (j + 1) hj).2).symm
    have hsub_int : ∀ j < N, ∫ t in u j..u (j + 1), φ (u j) * ψ t =
        φ (u j) * (Ψ (u (j + 1)) - Ψ (u j)) := fun j hj ↦ by
      have hsub_icc : Set.uIcc (u j) (u (j + 1)) ⊆ Set.Icc a b := by
        rw [Set.uIcc_of_le (hu_mono (Nat.le_succ j))]
        exact Set.Icc_subset_Icc (hu_mem j hj.le).1 (hu_mem (j + 1) hj).2
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht ↦ hΨ_deriv t (hsub_icc ht)) ((hψ.mono hsub_icc).intervalIntegrable)]
    have hsbp : ∀ m : ℕ, ∑ j ∈ Finset.range m, φ (u j) * (Ψ (u (j + 1)) - Ψ (u j)) =
        φ (u m) * Ψ (u m) - φ (u 0) * Ψ (u 0) -
          ∑ j ∈ Finset.range m, (φ (u (j + 1)) - φ (u j)) * Ψ (u (j + 1)) := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ihm => rw [Finset.sum_range_succ, Finset.sum_range_succ, ihm]; ring
    have hriem_term : ∀ j ∈ Finset.range N,
        |(∫ t in u j..u (j + 1), φ t * ψ t) - φ (u j) * (Ψ (u (j + 1)) - Ψ (u j))| ≤
          (φ (u (j + 1)) - φ (u j)) * K * ((b - a) / (N : ℝ)) := by
      intro j hj
      have hjN := Finset.mem_range.mp hj
      have huj_le := hu_mono (Nat.le_succ j)
      have hsub_icc : Set.uIcc (u j) (u (j + 1)) ⊆ Set.Icc a b := by
        rw [Set.uIcc_of_le huj_le]
        exact Set.Icc_subset_Icc (hu_mem j hjN.le).1 (hu_mem (j + 1) hjN).2
      rw [← hsub_int j hjN, ← intervalIntegral.integral_sub
        (hφ_int _ _ (hu_mem j hjN.le).1 huj_le (hu_mem (j + 1) hjN).2)
        (((hψ.mono hsub_icc).const_mul _).intervalIntegrable), ← Real.norm_eq_abs,
        ← (show |u (j + 1) - u j| = (b - a) / (N : ℝ) by
          rw [show u (j + 1) - u j = (b - a) / (N : ℝ) by dsimp only [u]; push_cast; ring,
            abs_of_nonneg (div_nonneg (sub_nonneg.mpr hab) hN_pos.le)])]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
      rw [Set.uIoc_of_le huj_le] at ht
      have ht_ab : t ∈ Set.Icc a b :=
        ⟨(hu_mem j hjN.le).1.trans ht.1.le, ht.2.trans (hu_mem (j + 1) hjN).2⟩
      rw [← sub_mul, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (sub_nonneg.mpr (hφ (hu_mem j hjN.le) ht_ab ht.1.le))]
      exact mul_le_mul (sub_le_sub_right (hφ ht_ab (hu_mem (j + 1) hjN) ht.2) _)
        (by simpa [Real.norm_eq_abs] using hK t ht_ab) (abs_nonneg _)
        (sub_nonneg.mpr (hφ (hu_mem j hjN.le) (hu_mem (j + 1) hjN) huj_le))
    have hriem_err : |(∫ t in a..b, φ t * ψ t) -
        ∑ j ∈ Finset.range N, φ (u j) * (Ψ (u (j + 1)) - Ψ (u j))| ≤
        (φ b - φ a) * K * (b - a) / (N : ℝ) := by
      rw [hpart, ← Finset.sum_sub_distrib]
      refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hriem_term)).trans_eq ?_
      rw [← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_range_sub (fun j ↦ φ (u j)), huN, hu0]
      ring
    have hsbp_bd : |∑ j ∈ Finset.range N, φ (u j) * (Ψ (u (j + 1)) - Ψ (u j))| ≤
        |φ b * Ψ b - φ a * Ψ a| + M * (φ b - φ a) := by
      rw [hsbp N, huN, hu0]
      refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
      have hterm_bd : ∀ j ∈ Finset.range N,
          |(φ (u (j + 1)) - φ (u j)) * Ψ (u (j + 1))| ≤ (φ (u (j + 1)) - φ (u j)) * M := by
        intro j hj
        have hjN := Finset.mem_range.mp hj
        have hnn := sub_nonneg.mpr (hφ (hu_mem j hjN.le) (hu_mem (j + 1) hjN)
          (hu_mono (Nat.le_succ j)))
        rw [abs_mul, abs_of_nonneg hnn]
        exact mul_le_mul_of_nonneg_left (hΨ_bd _ (hu_mem (j + 1) hjN)) hnn
      refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm_bd)).trans_eq ?_
      rw [← Finset.sum_mul, Finset.sum_range_sub (fun j ↦ φ (u j)), huN, hu0, mul_comm]
    have htri := abs_add_le
      ((∫ t in a..b, φ t * ψ t) - ∑ j ∈ Finset.range N, φ (u j) * (Ψ (u (j + 1)) - Ψ (u j)))
      (∑ j ∈ Finset.range N, φ (u j) * (Ψ (u (j + 1)) - Ψ (u j)))
    rw [sub_add_cancel] at htri; linarith
  have htend : Tendsto (fun N : ℕ ↦ |φ b * Ψ b - φ a * Ψ a| + M * (φ b - φ a) +
      (φ b - φ a) * K * (b - a) / (N : ℝ)) atTop
      (𝓝 (|φ b * Ψ b - φ a * Ψ a| + M * (φ b - φ a) + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  rw [add_zero] at htend
  exact ge_of_tendsto htend ((eventually_ge_atTop 1).mono fun N hN ↦ hstep N hN)

/-- Jordan decomposition + monotone summation-by-parts oscillatory bound for BV functions. -/
private lemma abs_integral_mul_deriv_le_of_boundedVariationOn {a b M : ℝ} (hab : a ≤ b)
    {g ψ Ψ : ℝ → ℝ} (hg : BoundedVariationOn g (Set.Icc a b)) (hψ : ContinuousOn ψ (Set.Icc a b))
    (hΨ_deriv : ∀ t ∈ Set.Icc a b, HasDerivAt Ψ (ψ t) t)
    (hΨ_bd : ∀ t ∈ Set.Icc a b, |Ψ t| ≤ M) :
    |∫ t in a..b, g t * ψ t| ≤
      |g b * Ψ b - g a * Ψ a| + (2 * |Ψ b| + M) * (eVariationOn g (Set.Icc a b)).toReal := by
  have ha : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Set.Icc a b := ⟨hab, le_rfl⟩
  let p : ℝ → ℝ := fun x ↦ (variationOnFromTo g (Set.Icc a b) a x + g x - g a) / 2
  let q : ℝ → ℝ := fun x ↦ (variationOnFromTo g (Set.Icc a b) a x - (g x - g a)) / 2
  have hp_mono : MonotoneOn p (Set.Icc a b) := fun x hx y hy hxy ↦ by
    have h := variationOnFromTo.add_self_monotoneOn hg.locallyBoundedVariationOn ha hx hy hxy
    simp only [Pi.add_apply] at h; dsimp only [p]; linarith
  have hq_mono : MonotoneOn q (Set.Icc a b) := fun x hx y hy hxy ↦ by
    have h := variationOnFromTo.sub_self_monotoneOn hg.locallyBoundedVariationOn ha hx hy hxy
    simp only [Pi.sub_apply] at h; dsimp only [q]; linarith
  have hpa : p a = 0 := by simp [p, variationOnFromTo.self]
  have hqa : q a = 0 := by simp [q, variationOnFromTo.self]
  have hpb_nn : 0 ≤ p b := hpa ▸ hp_mono ha hb hab
  have hqb_nn : 0 ≤ q b := hqa ▸ hq_mono ha hb hab
  have hpq_sum : p b + q b = (eVariationOn g (Set.Icc a b)).toReal := by
    dsimp only [p, q]
    have hv : variationOnFromTo g (Set.Icc a b) a b = (eVariationOn g (Set.Icc a b)).toReal := by
      rw [variationOnFromTo.eq_of_le _ _ hab, Set.inter_self]
    linarith
  have hp_bv : BoundedVariationOn p (Set.Icc a b) :=
    hp_mono.boundedVariationOn (C := p b) fun x hx ↦ abs_le.mpr
      ⟨by linarith [hp_mono ha hx hx.1], hp_mono hx hb hx.2⟩
  have hq_bv : BoundedVariationOn q (Set.Icc a b) :=
    hq_mono.boundedVariationOn (C := q b) fun x hx ↦ abs_le.mpr
      ⟨by linarith [hq_mono ha hx hx.1], hq_mono hx hb hx.2⟩
  have hint_ψ : IntervalIntegrable ψ volume a b := hψ.intervalIntegrable_of_Icc hab
  have hint_p : IntervalIntegrable (fun t ↦ p t * ψ t) volume a b :=
    (hp_bv.intervalIntegrable (by rw [Set.uIcc_of_le hab])).mul_continuousOn
      (by rwa [Set.uIcc_of_le hab])
  have hint_q : IntervalIntegrable (fun t ↦ q t * ψ t) volume a b :=
    (hq_bv.intervalIntegrable (by rw [Set.uIcc_of_le hab])).mul_continuousOn
      (by rwa [Set.uIcc_of_le hab])
  let Ψb : ℝ → ℝ := fun t ↦ Ψ t - Ψ b
  have hΨb_b : Ψb b = 0 := sub_self _
  have hΨb_deriv : ∀ t ∈ Set.Icc a b, HasDerivAt Ψb (ψ t) t := fun t ht ↦
    (hΨ_deriv t ht).sub_const (Ψ b)
  have hΨb_bd : ∀ t ∈ Set.Icc a b, |Ψb t| ≤ M + |Ψ b| := fun t ht ↦
    (abs_sub _ _).trans (add_le_add (hΨ_bd t ht) le_rfl)
  have hp_int := abs_integral_mul_deriv_le_of_monotoneOn hab hp_mono hψ hΨb_deriv hΨb_bd
  have hq_int := abs_integral_mul_deriv_le_of_monotoneOn hab hq_mono hψ hΨb_deriv hΨb_bd
  rw [hΨb_b, hpa, mul_zero, zero_mul, sub_self, abs_zero, zero_add, sub_zero] at hp_int
  rw [hΨb_b, hqa, mul_zero, zero_mul, sub_self, abs_zero, zero_add, sub_zero] at hq_int
  have hg_decomp : ∀ t : ℝ, g t * ψ t = g a * ψ t + p t * ψ t - q t * ψ t := fun t ↦ by
    dsimp only [p, q]; ring
  simp_rw [hg_decomp]
  rw [intervalIntegral.integral_sub ((hint_ψ.const_mul _).add hint_p) hint_q,
    intervalIntegral.integral_add (hint_ψ.const_mul _) hint_p, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ hΨ_deriv t (by rwa [Set.uIcc_of_le hab] at ht)) hint_ψ]
  have hgb_sub : |g b - g a| ≤ p b + q b := by
    rw [show g b - g a = p b - q b by dsimp only [p, q]; ring]
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg hpb_nn, abs_of_nonneg hqb_nn])
  have hga_bd : |g a * (Ψ b - Ψ a)| ≤ |g b * Ψ b - g a * Ψ a| + |Ψ b| * (p b + q b) := by
    rw [show g a * (Ψ b - Ψ a) = (g b * Ψ b - g a * Ψ a) - (g b - g a) * Ψ b by ring]
    refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_left hgb_sub (abs_nonneg _)
  have htri : |(g a * (Ψ b - Ψ a) + ∫ x in a..b, p x * ψ x) - ∫ x in a..b, q x * ψ x| ≤
      |g a * (Ψ b - Ψ a)| + |∫ x in a..b, p x * ψ x| + |∫ x in a..b, q x * ψ x| :=
    calc |(g a * (Ψ b - Ψ a) + ∫ x in a..b, p x * ψ x) - ∫ x in a..b, q x * ψ x|
        ≤ |g a * (Ψ b - Ψ a) + ∫ x in a..b, p x * ψ x| + |∫ x in a..b, q x * ψ x| :=
          abs_sub _ _
      _ ≤ |g a * (Ψ b - Ψ a)| + |∫ x in a..b, p x * ψ x| + |∫ x in a..b, q x * ψ x| :=
          add_le_add (abs_add_le _ _) le_rfl
  calc |(g a * (Ψ b - Ψ a) + ∫ x in a..b, p x * ψ x) - ∫ x in a..b, q x * ψ x|
      ≤ |g a * (Ψ b - Ψ a)| + |∫ x in a..b, p x * ψ x| + |∫ x in a..b, q x * ψ x| := htri
    _ ≤ (|g b * Ψ b - g a * Ψ a| + |Ψ b| * (p b + q b)) + (M + |Ψ b|) * p b +
        (M + |Ψ b|) * q b := add_le_add (add_le_add hga_bd hp_int) hq_int
    _ = |g b * Ψ b - g a * Ψ a| + (2 * |Ψ b| + M) * (eVariationOn g (Set.Icc a b)).toReal := by
      rw [← hpq_sum]; ring

/-- **Oscillatory cosine integral bound for functions of bounded variation**:
if `g` has bounded variation on `[a, b]` (`a ≤ b`) and `ω > 0`, then
`|∫_a^b g(θ) cos(ω θ) dθ| ≤
  (|g(b) sin(ω b) - g(a) sin(ω a)| + (2 |sin(ω b)| + 1) V_a^b(g)) / ω`. -/
theorem abs_integral_mul_cos_le_of_boundedVariationOn {a b ω : ℝ} (hab : a ≤ b) (hω : 0 < ω)
    {g : ℝ → ℝ} (hg : BoundedVariationOn g (Set.Icc a b)) :
    |∫ θ in a..b, g θ * Real.cos (ω * θ)| ≤
      (|g b * Real.sin (ω * b) - g a * Real.sin (ω * a)| +
        (2 * |Real.sin (ω * b)| + 1) * (eVariationOn g (Set.Icc a b)).toReal) / ω := by
  have hψ : ContinuousOn (fun t : ℝ ↦ Real.cos (ω * t)) (Set.Icc a b) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn
  have h := abs_integral_mul_deriv_le_of_boundedVariationOn (M := 1 / ω) hab hg hψ
    (Ψ := fun t ↦ Real.sin (ω * t) / ω)
    (fun t _ ↦ by
      have hd := ((Real.hasDerivAt_sin (ω * t)).comp t
        (by simpa using (hasDerivAt_id t).const_mul ω)).div_const ω
      exact hd.congr_deriv (by field_simp [hω.ne']))
    (fun t _ ↦ by
      rw [abs_div, abs_of_pos hω]; exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hω.le)
  refine h.trans_eq ?_
  have h1 : |g b * (Real.sin (ω * b) / ω) - g a * (Real.sin (ω * a) / ω)| =
      |g b * Real.sin (ω * b) - g a * Real.sin (ω * a)| / ω := by
    rw [show g b * (Real.sin (ω * b) / ω) - g a * (Real.sin (ω * a) / ω) =
      (g b * Real.sin (ω * b) - g a * Real.sin (ω * a)) / ω by ring, abs_div, abs_of_pos hω]
  rw [h1, abs_div, abs_of_pos hω]; field_simp [hω.ne']

/-- **Oscillatory sine integral bound for functions of bounded variation**:
if `g` has bounded variation on `[a, b]` (`a ≤ b`) and `ω > 0`, then
`|∫_a^b g(θ) sin(ω θ) dθ| ≤
  (|g(a) cos(ω a) - g(b) cos(ω b)| + (2 |cos(ω b)| + 1) V_a^b(g)) / ω`. -/
theorem abs_integral_mul_sin_le_of_boundedVariationOn {a b ω : ℝ} (hab : a ≤ b) (hω : 0 < ω)
    {g : ℝ → ℝ} (hg : BoundedVariationOn g (Set.Icc a b)) :
    |∫ θ in a..b, g θ * Real.sin (ω * θ)| ≤
      (|g a * Real.cos (ω * a) - g b * Real.cos (ω * b)| +
        (2 * |Real.cos (ω * b)| + 1) * (eVariationOn g (Set.Icc a b)).toReal) / ω := by
  have hψ : ContinuousOn (fun t : ℝ ↦ Real.sin (ω * t)) (Set.Icc a b) :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn
  have h := abs_integral_mul_deriv_le_of_boundedVariationOn (M := 1 / ω) hab hg hψ
    (Ψ := fun t ↦ -Real.cos (ω * t) / ω)
    (fun t _ ↦ by
      have hd := (((Real.hasDerivAt_cos (ω * t)).comp t
        (by simpa using (hasDerivAt_id t).const_mul ω)).neg).div_const ω
      exact hd.congr_deriv (by field_simp [hω.ne']))
    (fun t _ ↦ by
      rw [abs_div, abs_neg, abs_of_pos hω]
      exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hω.le)
  refine h.trans_eq ?_
  have h1 : |g b * (-Real.cos (ω * b) / ω) - g a * (-Real.cos (ω * a) / ω)| =
      |g a * Real.cos (ω * a) - g b * Real.cos (ω * b)| / ω := by
    rw [show g b * (-Real.cos (ω * b) / ω) - g a * (-Real.cos (ω * a) / ω) =
      (g a * Real.cos (ω * a) - g b * Real.cos (ω * b)) / ω by ring, abs_div, abs_of_pos hω]
  rw [h1, abs_div, abs_neg, abs_of_pos hω]; field_simp [hω.ne']

/-- **Chebyshev derivative recurrence**: if `u` has within-interval derivative `u'` on `[-1, 1]`
and `u' ∘ cos` is interval-integrable on `[0, π]`, then for every `k ≥ 1`,
`c_k(u) = (c_{k - 1}(u') - c_{k + 1}(u')) / (2 k)`. -/
theorem chebyshevCosCoeff_eq_sub_of_hasDerivWithinAt {u u' : ℝ → ℝ}
    (hderiv : ∀ x ∈ Set.Icc (-1 : ℝ) 1, HasDerivWithinAt u (u' x) (Set.Icc (-1) 1) x)
    (hint : IntervalIntegrable (fun θ ↦ u' (Real.cos θ)) volume 0 Real.pi) {k : ℕ} (hk : 1 ≤ k) :
    chebyshevCosCoeff u k =
      (chebyshevCosCoeff u' (k - 1) - chebyshevCosCoeff u' (k + 1)) / (2 * (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hcomp : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi, HasDerivWithinAt (fun s ↦ u (Real.cos s))
      (u' (Real.cos θ) * (-Real.sin θ)) (Set.uIcc 0 Real.pi) θ := fun θ _ ↦ by
    simpa only [Function.comp_def, smul_eq_mul, mul_comm (-Real.sin θ)] using
      (hderiv (Real.cos θ) ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩).scomp θ
        (Real.hasDerivAt_cos θ).hasDerivWithinAt
        (fun s _ ↦ ⟨Real.neg_one_le_cos s, Real.cos_le_one s⟩)
  have hv : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi, HasDerivWithinAt
      (fun s ↦ Real.sin ((k : ℝ) * s) / (k : ℝ)) (Real.cos ((k : ℝ) * θ))
      (Set.uIcc 0 Real.pi) θ := fun θ _ ↦ by
    have hd := ((Real.hasDerivAt_sin ((k : ℝ) * θ)).comp θ
      (by simpa using (hasDerivAt_id θ).const_mul (k : ℝ))).div_const (k : ℝ)
    exact (hd.congr_deriv (by field_simp [hk_pos.ne'])).hasDerivWithinAt
  have hu'_int : IntervalIntegrable (fun θ ↦ u' (Real.cos θ) * (-Real.sin θ)) volume 0 Real.pi :=
    hint.mul_continuousOn Real.continuous_sin.neg.continuousOn
  have hv'_int : IntervalIntegrable (fun θ ↦ Real.cos ((k : ℝ) * θ)) volume 0 Real.pi :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
    hcomp hv hu'_int hv'_int
  rw [Real.sin_nat_mul_pi, mul_zero, Real.sin_zero, zero_div, mul_zero, mul_zero, sub_self,
    zero_sub] at hibp
  have htrig : ∀ θ : ℝ, -(u' (Real.cos θ) * (-Real.sin θ) * (Real.sin ((k : ℝ) * θ) / (k : ℝ))) =
      (1 / (2 * (k : ℝ))) * (u' (Real.cos θ) * Real.cos (((k - 1 : ℕ) : ℝ) * θ) -
        u' (Real.cos θ) * Real.cos (((k + 1 : ℕ) : ℝ) * θ)) := fun θ ↦ by
    rw [Nat.cast_sub hk, Nat.cast_add, Nat.cast_one]
    have hc1 := Real.cos_sub ((k : ℝ) * θ) θ
    have hc2 := Real.cos_add ((k : ℝ) * θ) θ
    rw [show (k : ℝ) * θ - θ = ((k : ℝ) - 1) * θ by ring] at hc1
    rw [show (k : ℝ) * θ + θ = ((k : ℝ) + 1) * θ by ring] at hc2
    have hdiff_cos : Real.cos (((k : ℝ) - 1) * θ) - Real.cos (((k : ℝ) + 1) * θ) =
        2 * Real.sin ((k : ℝ) * θ) * Real.sin θ := by rw [hc1, hc2]; ring
    calc -(u' (Real.cos θ) * (-Real.sin θ) * (Real.sin ((k : ℝ) * θ) / (k : ℝ)))
        = (1 / (2 * (k : ℝ))) * (u' (Real.cos θ) * (2 * Real.sin ((k : ℝ) * θ) * Real.sin θ)) := by
          field_simp [hk_pos.ne']
      _ = (1 / (2 * (k : ℝ))) * (u' (Real.cos θ) * Real.cos (((k : ℝ) - 1) * θ) -
          u' (Real.cos θ) * Real.cos (((k : ℝ) + 1) * θ)) := by rw [← hdiff_cos]; ring
  have hc_int : ∀ m : ℕ, IntervalIntegrable
      (fun θ ↦ u' (Real.cos θ) * Real.cos ((m : ℝ) * θ)) volume 0 Real.pi := fun m ↦
    hint.mul_continuousOn
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn
  rw [chebyshevCosCoeff_def, hibp, ← intervalIntegral.integral_neg]
  simp_rw [htrig]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (hc_int _) (hc_int _),
    chebyshevCosCoeff_def, chebyshevCosCoeff_def]
  field_simp [Real.pi_ne_zero, hk_pos.ne']

private noncomputable def fallingProd (k r : ℕ) : ℝ :=
  ∏ i ∈ Finset.range r, ((k - i : ℕ) : ℝ)

private lemma fallingProd_pos {k r : ℕ} (h : r ≤ k) : 0 < fallingProd k r :=
  Finset.prod_pos fun i hi ↦ Nat.cast_pos.mpr (by have := Finset.mem_range.mp hi; omega)

private lemma fallingProd_succ_left (k r : ℕ) :
    fallingProd k (r + 1) = (k : ℝ) * fallingProd (k - 1) r := by
  dsimp only [fallingProd]
  rw [Finset.prod_range_succ', Nat.sub_zero, mul_comm]
  congr 1; exact Finset.prod_congr rfl fun i _ ↦ by congr 1; omega

private lemma fallingProd_mono_left {a b : ℕ} (hab : a ≤ b) (r : ℕ) :
    fallingProd a r ≤ fallingProd b r := by
  induction r with
  | zero => simp [fallingProd]
  | succ r ihr =>
    simp only [fallingProd, Finset.prod_range_succ]
    exact mul_le_mul ihr (Nat.cast_le.mpr (by omega)) (Nat.cast_nonneg _)
      (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)

/-- **Uniform Trefethen bounded-variation Chebyshev–Lobatto convergence theorem**:
for every integer $m \ge 1$, there exists $C > 0$ (depending only on $m$) such that for every
$V \ge 0$, every $f \in C^{m - 1}([-1, 1])$ whose $(m - 1)$-th within-interval derivative has
everywhere within-interval derivative $f^{(m)}$ on $[-1, 1]$ with total variation
$\mathrm{Var}_{[-1, 1]}(f^{(m)}) \le V$, and every degree $n > m$,
$\|f - L_n^{\mathrm{CC}} f\|_{C([-1, 1])} \le C V / n^m$. -/
theorem exists_norm_sub_clenshawCurtisProjector_le_of_boundedVariation {m : ℕ} (hm : 1 ≤ m) :
    ∃ C > 0, ∀ (f : ℝ → ℝ) (V : ℝ), 0 ≤ V →
      (hf : ContDiffOn ℝ (m - 1) f (Set.Icc (-1) 1)) →
      (∀ x ∈ Set.Icc (-1) 1,
        HasDerivWithinAt (iteratedDerivWithin (m - 1) f (Set.Icc (-1) 1))
          (iteratedDerivWithin m f (Set.Icc (-1) 1) x) (Set.Icc (-1) 1) x) →
      eVariationOn (iteratedDerivWithin m f (Set.Icc (-1) 1)) (Set.Icc (-1) 1) ≤
        ENNReal.ofReal V →
      ∀ n : ℕ, m < n →
        ‖(⟨fun x ↦ f x.val,
            hf.continuousOn.comp_continuous continuous_subtypeVal fun x ↦ x.property⟩ :
              C(Set.Icc (-1 : ℝ) 1, ℝ)) -
          clenshawCurtisProjector n
            ⟨fun x ↦ f x.val,
              hf.continuousOn.comp_continuous continuous_subtypeVal fun x ↦ x.property⟩‖ ≤
          C * V / (n : ℝ) ^ m := by
  have hu : UniqueDiffOn ℝ (Set.Icc (-1 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  set C_T : ℝ := 4 * ((m : ℝ) + 1) ^ m / (Real.pi * (m : ℝ))
  refine ⟨C_T, by positivity, fun f V hV hf hderiv_top hvar n hmn ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  set gm : ℝ → ℝ := fun θ ↦ iteratedDerivWithin m f (Set.Icc (-1) 1) (Real.cos θ)
  have hgm_var : eVariationOn gm (Set.Icc 0 Real.pi) ≤ ENNReal.ofReal V :=
    (eVariationOn.comp_le_of_antitoneOn (iteratedDerivWithin m f (Set.Icc (-1) 1))
      (s := Set.Icc (-1) 1) (t := Set.Icc 0 Real.pi) Real.cos Real.strictAntiOn_cos.antitoneOn
      (fun θ _ ↦ ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩)).trans hvar
  have hgm_bv : BoundedVariationOn gm (Set.Icc 0 Real.pi) :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hgm_var
  have hgm_toReal : (eVariationOn gm (Set.Icc 0 Real.pi)).toReal ≤ V :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hgm_var).trans_eq (ENNReal.toReal_ofReal hV)
  have hcoeff_bd : ∀ r ≤ m, ∀ k : ℕ, r < k →
      |chebyshevCosCoeff (iteratedDerivWithin (m - r) f (Set.Icc (-1) 1)) k| ≤
        2 * V / (Real.pi * fallingProd k (r + 1)) := by
    intro r hrm
    induction r with
    | zero =>
      intro k hk
      have hk1 : 1 ≤ k := hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
      rw [Nat.sub_zero, chebyshevCosCoeff_def, abs_mul,
        abs_of_pos (by positivity : 0 < 2 / Real.pi)]
      have hosc := abs_integral_mul_cos_le_of_boundedVariationOn (a := 0) (b := Real.pi)
        (ω := (k : ℝ)) Real.pi_pos.le hk_pos hgm_bv
      rw [mul_zero, Real.sin_zero, Real.sin_nat_mul_pi, mul_zero, mul_zero, sub_self, abs_zero,
        zero_add, mul_zero, zero_add, one_mul] at hosc
      rw [show fallingProd k 1 = (k : ℝ) by simp [fallingProd]]
      calc (2 / Real.pi) * |∫ θ in (0 : ℝ)..Real.pi, gm θ * Real.cos ((k : ℝ) * θ)|
          ≤ (2 / Real.pi) * ((eVariationOn gm (Set.Icc 0 Real.pi)).toReal / (k : ℝ)) :=
            mul_le_mul_of_nonneg_left hosc (by positivity)
        _ ≤ (2 / Real.pi) * (V / (k : ℝ)) := by gcongr
        _ = 2 * V / (Real.pi * (k : ℝ)) := by ring
    | succ r ihr =>
      intro k hk
      have hk1 : 1 ≤ k := by omega
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
      have hstep_deriv : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
          HasDerivWithinAt (iteratedDerivWithin (m - (r + 1)) f (Set.Icc (-1) 1))
            (iteratedDerivWithin (m - r) f (Set.Icc (-1) 1) x) (Set.Icc (-1) 1) x := by
        rcases Nat.eq_zero_or_pos r with rfl | hr_pos
        · simpa using hderiv_top
        · intro x hx
          have hdiff : DifferentiableOn ℝ
              (iteratedDerivWithin (m - (r + 1)) f (Set.Icc (-1) 1)) (Set.Icc (-1) 1) :=
            hf.differentiableOn_iteratedDerivWithin (Nat.cast_lt.mpr (by omega)) hu
          rw [show m - r = m - (r + 1) + 1 by omega, iteratedDerivWithin_succ]
          exact (hdiff x hx).hasDerivWithinAt
      have hstep_int : IntervalIntegrable
          (fun θ ↦ iteratedDerivWithin (m - r) f (Set.Icc (-1) 1) (Real.cos θ))
          volume 0 Real.pi := by
        rcases Nat.eq_zero_or_pos r with rfl | hr_pos
        · rw [Nat.sub_zero]
          exact hgm_bv.intervalIntegrable (by rw [Set.uIcc_of_le Real.pi_pos.le])
        · exact ((hf.continuousOn_iteratedDerivWithin (Nat.cast_le.mpr (by omega)) hu
            ).comp_continuous Real.continuous_cos
              fun θ ↦ ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩).intervalIntegrable _ _
      rw [chebyshevCosCoeff_eq_sub_of_hasDerivWithinAt hstep_deriv hstep_int hk1, abs_div,
        abs_of_pos (by positivity : 0 < 2 * (k : ℝ))]
      have hb1 := ihr (Nat.le_of_succ_le hrm) (k - 1) (by omega)
      have hb2 := ihr (Nat.le_of_succ_le hrm) (k + 1) (by omega)
      have hfp_lo : 0 < fallingProd (k - 1) (r + 1) := fallingProd_pos (by omega)
      have hfp_mono : fallingProd (k - 1) (r + 1) ≤ fallingProd (k + 1) (r + 1) :=
        fallingProd_mono_left (by omega) (r + 1)
      have hb2' := hb2.trans (by gcongr : _ ≤ 2 * V / (Real.pi * fallingProd (k - 1) (r + 1)))
      have htri : |chebyshevCosCoeff (iteratedDerivWithin (m - r) f (Set.Icc (-1) 1)) (k - 1) -
          chebyshevCosCoeff (iteratedDerivWithin (m - r) f (Set.Icc (-1) 1)) (k + 1)| ≤
          4 * V / (Real.pi * fallingProd (k - 1) (r + 1)) :=
        (abs_sub _ _).trans ((add_le_add hb1 hb2').trans_eq (by ring))
      exact (div_le_div_of_nonneg_right htri (by positivity)).trans_eq (by
        rw [fallingProd_succ_left k (r + 1)]
        field_simp [Real.pi_ne_zero, hk_pos.ne', hfp_lo.ne']; ring)
  have hf_bd : ∀ k : ℕ, m < k →
      |chebyshevCosCoeff f k| ≤ 2 * V / (Real.pi * fallingProd k (m + 1)) := fun k hk ↦ by
    simpa only [Nat.sub_self, iteratedDerivWithin_zero] using hcoeff_bd m le_rfl k hk
  have htele_term : ∀ k : ℕ, m < k →
      2 * V / (Real.pi * fallingProd k (m + 1)) =
        (2 * V / (Real.pi * (m : ℝ))) *
          (1 / fallingProd (k - 1) m - 1 / fallingProd k m) := fun k hk ↦ by
    have hk1 : 1 ≤ k := by omega
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    have hkm_pos : (0 : ℝ) < ((k - m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hfp1 : 0 < fallingProd (k - 1) m := fallingProd_pos (by omega)
    have hfp2 : 0 < fallingProd k m := fallingProd_pos (by omega)
    have hfp3 : 0 < fallingProd k (m + 1) := fallingProd_pos (by omega)
    have heq1 : 1 / fallingProd (k - 1) m = (k : ℝ) / fallingProd k (m + 1) := by
      rw [fallingProd_succ_left k m]; field_simp [hk_pos.ne', hfp1.ne']
    have heq2 : 1 / fallingProd k m = ((k - m : ℕ) : ℝ) / fallingProd k (m + 1) := by
      rw [show fallingProd k (m + 1) = fallingProd k m * ((k - m : ℕ) : ℝ) by
        simp only [fallingProd, Finset.prod_range_succ]]; field_simp [hkm_pos.ne', hfp2.ne']
    rw [heq1, heq2, ← sub_div, Nat.cast_sub hk.le, sub_sub_cancel]
    field_simp [Real.pi_ne_zero, hm_pos.ne', hfp3.ne']
  have hpart_le : ∀ N : ℕ, ∑ j ∈ Finset.range N, |chebyshevCosCoeff f (j + (n + 1))| ≤
      2 * V / (Real.pi * (m : ℝ) * fallingProd n m) := fun N ↦ by
    have hfp_n : 0 < fallingProd n m := fallingProd_pos hmn.le
    have hfp_Nn : 0 < fallingProd (N + n) m := fallingProd_pos (by omega)
    refine (Finset.sum_le_sum (g := fun j ↦ (2 * V / (Real.pi * (m : ℝ))) *
      (1 / fallingProd (j + n) m - 1 / fallingProd (j + 1 + n) m)) fun j _ ↦ ?_).trans ?_
    · refine (hf_bd (j + (n + 1)) (by omega)).trans_eq ?_
      rw [htele_term (j + (n + 1)) (by omega), show j + (n + 1) - 1 = j + n by omega,
        show j + (n + 1) = j + 1 + n by omega]
    · rw [← Finset.mul_sum, Finset.sum_range_sub' (fun j ↦ 1 / fallingProd (j + n) m), zero_add]
      exact (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)).trans_eq
        (by ring)
  have htail_sum : Summable (fun j : ℕ ↦ |chebyshevCosCoeff f (j + (n + 1))|) :=
    summable_of_sum_range_le (fun _ ↦ abs_nonneg _) hpart_le
  have hsum_all : Summable (fun k : ℕ ↦ |chebyshevCosCoeff f k|) :=
    (summable_nat_add_iff (n + 1)).mp htail_sum
  have htsum_le : ∑' j : ℕ, |chebyshevCosCoeff f (j + (n + 1))| ≤
      2 * V / (Real.pi * (m : ℝ) * fallingProd n m) :=
    Real.tsum_le_of_sum_range_le (fun _ ↦ abs_nonneg _) hpart_le
  have hfp_ge : ((n : ℝ) / ((m : ℝ) + 1)) ^ m ≤ fallingProd n m := by
    have hterm : ∀ i < m, (n : ℝ) / ((m : ℝ) + 1) ≤ ((n - i : ℕ) : ℝ) := fun i hi_lt ↦ by
      rw [div_le_iff₀ (by positivity)]
      exact_mod_cast (show n ≤ (n - i) * (m + 1) by zify [show i ≤ n by omega]; nlinarith)
    have hind : ∀ r ≤ m, ((n : ℝ) / ((m : ℝ) + 1)) ^ r ≤ fallingProd n r := by
      intro r hr; induction r with
      | zero => simp [fallingProd]
      | succ r ihr =>
        rw [pow_succ, show fallingProd n (r + 1) = fallingProd n r * ((n - r : ℕ) : ℝ) by
          simp [fallingProd, Finset.prod_range_succ]]
        exact mul_le_mul (ihr (Nat.le_of_succ_le hr)) (hterm r hr) (by positivity)
          (fallingProd_pos ((Nat.le_of_succ_le hr).trans hmn.le)).le
    exact hind m le_rfl
  have hfp_pos : 0 < fallingProd n m := fallingProd_pos hmn.le
  refine ((norm_sub_clenshawCurtisProjector_le_tsum_chebyshevCosCoeff hf.continuousOn hsum_all hn1
    ).trans (mul_le_mul_of_nonneg_left htsum_le two_pos.le)).trans ?_
  refine (by gcongr : _ ≤ 2 * (2 * V / (Real.pi * (m : ℝ) * ((n : ℝ) / ((m : ℝ) + 1)) ^ m))
    ).trans_eq ?_
  dsimp only [C_T]; rw [div_pow]
  field_simp [Real.pi_ne_zero, hm_pos.ne', (pow_pos hn_pos m).ne',
    (pow_pos (by positivity : (0 : ℝ) < (m : ℝ) + 1) m).ne']
  ring

end Polynomial.Chebyshev

end
