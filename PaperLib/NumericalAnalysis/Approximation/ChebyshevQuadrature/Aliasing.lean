module

public import PaperLib.NumericalAnalysis.Approximation.ChebyshevQuadrature.Basic

import Mathlib.Analysis.Fourier.AddCircle

/-!
# Discrete Orthogonality, Gauss–Chebyshev Aliasing, and $L^1$ Tail Bounds

This module establishes the discrete-orthogonality, harmonic-analysis, and quadrature-aliasing
foundations for truncated Chebyshev polynomial approximations on compact intervals $[a, b]$:

* All-frequency discrete Gauss–Chebyshev nodal sums (`sum_eval_T_gaussChebyshevNode`).
* Pointwise Chebyshev cosine series expansion and unweighted $L^1([a, b])$ truncation bounds
  (`hasSum_intervalChebyshevSeries`, `integral_abs_sub_chebyshevPartialSum_le_tsum`).
* The Fox–Parker Gauss–Chebyshev aliasing identity (`hasSum_intervalGaussChebyshevCoeff_sub`,
  `intervalGaussChebyshevCoeff_sub_eq_tsum`) under sharp paired-coefficient summability.
* Unweighted $L^1([a, b])$ quadrature-aliasing bounds and combined $2(b - a)$ ($d = n - l$) and
  $3(b - a)$ ($d = n + l$) tail estimates (`integral_abs_chebyshevPartialSum_sub_approx_le`,
  `integral_abs_sub_chebyshevApproxPartialSum_le_two_mul_tsum`,
  `integral_abs_sub_chebyshevApproxPartialSum_le_three_mul_tsum`).
* The right-continuous bounded-variation witness `rightContSign` showing that continuity on
  $[a, b]$ cannot be dropped from the aliasing identity or the $L^1$ quadrature-aliasing bound.

## Main declarations

* `Polynomial.Chebyshev.sum_eval_T_gaussChebyshevNode`
* `Polynomial.Chebyshev.hasSum_intervalChebyshevSeries`,
  `Polynomial.Chebyshev.abs_sub_chebyshevPartialSum_le_tsum`,
  `Polynomial.Chebyshev.integral_abs_sub_chebyshevPartialSum_le_tsum`,
  `Polynomial.Chebyshev.toReal_eLpNorm_sub_chebyshevPartialSum_le_tsum`
* `Polynomial.Chebyshev.hasSum_intervalGaussChebyshevCoeff_sub`,
  `Polynomial.Chebyshev.intervalGaussChebyshevCoeff_sub_eq_tsum`,
  `Polynomial.Chebyshev.intervalGaussChebyshevCoeff_sub_eq_tsum_of_summable`
* `Polynomial.Chebyshev.integral_abs_chebyshevPartialSum_sub_approx_le`,
  `Polynomial.Chebyshev.toReal_eLpNorm_chebyshevPartialSum_sub_approx_le`,
  `Polynomial.Chebyshev.integral_abs_sub_chebyshevApproxPartialSum_le_two_mul_tsum`,
  `Polynomial.Chebyshev.toReal_eLpNorm_sub_chebyshevApproxPartialSum_le_two_mul_tsum`,
  `Polynomial.Chebyshev.integral_abs_sub_chebyshevApproxPartialSum_le_three_mul_tsum`,
  `Polynomial.Chebyshev.toReal_eLpNorm_sub_chebyshevApproxPartialSum_le_three_mul_tsum`
* `Polynomial.Chebyshev.rightContSign`, `Polynomial.Chebyshev.boundedVariationOn_rightContSign`,
  `Polynomial.Chebyshev.integrableOn_rightContSign`,
  `Polynomial.Chebyshev.continuousWithinAt_rightContSign_Ici`,
  `Polynomial.Chebyshev.intervalChebyshevCoeff_rightContSign_two_mul`,
  `Polynomial.Chebyshev.intervalGaussChebyshevCoeff_rightContSign_one_zero`,
  `Polynomial.Chebyshev.integral_abs_chebyshevPartialSum_sub_approx_rightContSign`

## References

* S Akansha, *Exploring Chebyshev Polynomial Approximations: Error Estimates for Functions of
  Bounded Variation*, arXiv:2404.18723 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set Topology
open scoped Polynomial Real ENNReal

namespace Polynomial.Chebyshev

/-! ### All-frequency discrete Gauss–Chebyshev nodal sums -/

/-- All-frequency discrete Gauss–Chebyshev sum: for $n \ge 1$ and every $r \in \mathbb{N}$,
$\sum_{l=0}^{n-1} T_r(t_l) = (-1)^{r / (2n)} n$ when $2n \mid r$, and $0$ otherwise. -/
theorem sum_eval_T_gaussChebyshevNode {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    ∑ l : Fin n, (T ℝ r).eval (gaussChebyshevNode n l) =
      if 2 * n ∣ r then (-1 : ℝ) ^ (r / (2 * n)) * (n : ℝ) else 0 := by
  have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  by_cases hdvd : 2 * n ∣ r
  · simp only [hdvd, ↓reduceIte]; obtain ⟨j, rfl⟩ := hdvd
    rw [Nat.mul_div_right j (by positivity)]
    have hterm : ∀ l : Fin n,
        (T ℝ (2 * n * j : ℕ)).eval (gaussChebyshevNode n l) = (-1 : ℝ) ^ j := fun l ↦ by
      rw [gaussChebyshevNode_def, T_real_cos, Int.cast_natCast, show ((2 * n * j : ℕ) : ℝ) *
        (((2 * (l : ℕ) + 1 : ℝ) * Real.pi) / (2 * (n : ℝ))) =
        (((2 * (l : ℕ) + 1) * j : ℕ) : ℝ) * Real.pi by push_cast; field_simp [h2n_pos.ne'],
        Real.cos_nat_mul_pi, pow_mul,
        show (-1 : ℝ) ^ (2 * (l : ℕ) + 1) = -1 by rw [pow_add, pow_mul]; norm_num]
    simp_rw [hterm]; simp [mul_comm]
  · simp only [hdvd, ↓reduceIte]
    let α : ℝ := (r : ℝ) * Real.pi / (2 * (n : ℝ))
    have hsin_ne : Real.sin α ≠ 0 := by
      let q : ℕ := r / (2 * n); let m : ℕ := r % (2 * n)
      have hm_pos : (0 : ℝ) < (m : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun hm0 ↦ hdvd (Nat.dvd_of_mod_eq_zero hm0))
      have hm_lt : (m : ℝ) < 2 * (n : ℝ) := by exact_mod_cast Nat.mod_lt r (by positivity)
      let β : ℝ := (m : ℝ) * Real.pi / (2 * (n : ℝ))
      have hβ_lt : β < Real.pi := (div_lt_iff₀ h2n_pos).mpr (by nlinarith [Real.pi_pos])
      have hα_eq : α = β + (q : ℝ) * Real.pi := by
        dsimp only [α, β]; rw [← Nat.div_add_mod r (2 * n)]
        push_cast; field_simp [h2n_pos.ne']; ring
      rw [hα_eq, Real.sin_add, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi, mul_zero, add_zero]
      exact mul_ne_zero (Real.sin_pos_of_pos_of_lt_pi (by positivity) hβ_lt).ne'
        (pow_ne_zero _ (by norm_num))
    apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hsin_ne)
    have hcongr : ∑ l ∈ Finset.range n,
        2 * Real.sin α * (T ℝ r).eval (Real.cos (((2 * (l : ℝ) + 1) * Real.pi) / (2 * (n : ℝ)))) =
        ∑ l ∈ Finset.range n,
          (Real.sin ((2 * ((l + 1 : ℕ) : ℝ)) * α) - Real.sin ((2 * (l : ℝ)) * α)) :=
      Finset.sum_congr rfl fun l _ ↦ by
        rw [T_real_cos, Int.cast_natCast, Real.sin_sub_sin,
          show (2 * ((l + 1 : ℕ) : ℝ) * α - 2 * (l : ℝ) * α) / 2 = α by push_cast; ring,
          show (2 * ((l + 1 : ℕ) : ℝ) * α + 2 * (l : ℝ) * α) / 2 =
            (r : ℝ) * (((2 * (l : ℝ) + 1) * Real.pi) / (2 * (n : ℝ))) by
            dsimp only [α]; push_cast; field_simp [h2n_pos.ne']; ring]
    simp_rw [gaussChebyshevNode_def]
    rw [mul_zero, Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun l : ℕ ↦ 2 * Real.sin α *
        (T ℝ r).eval (Real.cos (((2 * (l : ℝ) + 1) * Real.pi) / (2 * (n : ℝ))))),
      hcongr, Finset.sum_range_sub (fun l : ℕ ↦ Real.sin ((2 * (l : ℝ)) * α)),
      show 2 * (n : ℝ) * α = (r : ℝ) * Real.pi by dsimp only [α]; field_simp [h2n_pos.ne'],
      Real.sin_nat_mul_pi]
    simp

/-- At frequency $r = 0$, the discrete Gauss–Chebyshev nodal sum equals $n$. -/
theorem sum_eval_T_gaussChebyshevNode_zero (n : ℕ) :
    ∑ l : Fin n, (T ℝ 0).eval (gaussChebyshevNode n l) = (n : ℝ) := by simp

/-- At frequency $r = 2 j n$ ($n \ge 1$), the Gauss–Chebyshev nodal sum equals $(-1)^j n$. -/
@[simp]
theorem sum_eval_T_gaussChebyshevNode_two_mul_mul {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    ∑ l : Fin n, (T ℝ (2 * (j : ℤ) * (n : ℤ))).eval (gaussChebyshevNode n l) =
      (-1 : ℝ) ^ j * (n : ℝ) := by
  have h := sum_eval_T_gaussChebyshevNode hn (2 * j * n)
  have hdvd : 2 * n ∣ 2 * j * n := ⟨j, by ring⟩
  have hdiv : 2 * j * n / (2 * n) = j := by
    rw [show 2 * j * n = 2 * n * j by ring]; exact Nat.mul_div_right j (by positivity)
  simp only [hdvd, ↓reduceIte, hdiv, Nat.cast_mul, Nat.cast_ofNat] at h; exact h

/-- Whenever $2n \nmid r$ ($n \ge 1$), the discrete Gauss–Chebyshev nodal sum vanishes. -/
@[simp]
theorem sum_eval_T_gaussChebyshevNode_of_not_dvd {n : ℕ} (hn : 1 ≤ n) {r : ℕ} (hr : ¬ 2 * n ∣ r) :
    ∑ l : Fin n, (T ℝ r).eval (gaussChebyshevNode n l) = 0 := by
  rw [sum_eval_T_gaussChebyshevNode hn r]; simp [hr]

/-! ### Private harmonic-analysis, measure-theory, and combinatorial helpers -/

private lemma abs_eval_T_le_one {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) (m : ℕ) :
    |(T ℝ m).eval t| ≤ 1 := by
  rw [← Real.cos_arccos ht.1 ht.2, T_real_cos]; exact Real.abs_cos_le_one _

private lemma sum_range_succ_eq_zero_add_sum_Icc {M : Type*} [AddCommMonoid M] (g : ℕ → M) (d : ℕ) :
    ∑ j ∈ Finset.range (d + 1), g j = g 0 + ∑ j ∈ Finset.Icc 1 d, g j := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega : 1 ≤ d + 1), add_assoc]

private lemma toReal_eLpNorm_sub_Icc_eq_intervalIntegral {a b : ℝ} (hab : a ≤ b) {g₁ g₂ : ℝ → ℝ}
    (hg₁ : ContinuousOn g₁ (Set.Icc a b)) (hg₂ : ContinuousOn g₂ (Set.Icc a b)) :
    (eLpNorm (fun x ↦ g₁ x - g₂ x) 1 (volume.restrict (Set.Icc a b))).toReal =
      ∫ x in a..b, |g₁ x - g₂ x| := by
  have hint : IntegrableOn (fun x ↦ g₁ x - g₂ x) (Set.Icc a b) volume :=
    (hg₁.sub hg₂).integrableOn_Icc
  rw [eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable,
    ← integral_norm_eq_lintegral_eNorm hint.aestronglyMeasurable,
    intervalIntegral.integral_of_le hab, MeasureTheory.integral_Icc_eq_integral_Ioc]
  simp_rw [Real.norm_eq_abs]

private lemma fourier_add_fourier_neg_coe (m : ℤ) (θ : ℝ) :
    (AddCircle.fourier m (θ : AddCircle (2 * Real.pi)) : ℂ) +
        AddCircle.fourier (-m) (θ : AddCircle (2 * Real.pi)) =
      ((2 * Real.cos ((m.natAbs : ℝ) * θ) : ℝ) : ℂ) := by
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
  set ψ : ℂ := (((m : ℝ) * θ : ℝ) : ℂ)
  have hcos_abs : Real.cos ((m : ℝ) * θ) = Real.cos ((m.natAbs : ℝ) * θ) := by
    rcases le_or_gt 0 m with hm0 | hm0
    · rw [← Int.cast_natCast, Int.natAbs_of_nonneg hm0]
    · rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos hm0.le, Int.cast_neg, neg_mul,
        Real.cos_neg]
  rw [AddCircle.fourier_coe_apply, AddCircle.fourier_coe_apply,
    show 2 * ↑Real.pi * Complex.I * ↑m * ↑θ / ↑(2 * Real.pi) = ψ * Complex.I by
      dsimp only [ψ]; push_cast; field_simp [hpi],
    show 2 * ↑Real.pi * Complex.I * ↑(-m) * ↑θ / ↑(2 * Real.pi) = -ψ * Complex.I by
      dsimp only [ψ]; push_cast; field_simp [hpi],
    show Complex.exp (ψ * Complex.I) + Complex.exp (-ψ * Complex.I) = 2 * Complex.cos ψ by
      rw [Complex.cos]; ring,
    show ψ = (((m : ℝ) * θ : ℝ) : ℂ) from rfl, ← Complex.ofReal_cos, hcos_abs]
  push_cast; ring

private lemma hasSum_re_pos_add_neg_of_hasSum_int {u : ℤ → ℂ} {S : ℂ}
    (hu : Summable u) (hS : HasSum u S) :
    HasSum (fun j : ℕ ↦ (u ((j + 1 : ℕ) : ℤ) + u (-((j : ℤ) + 1))).re) (S.re - (u 0).re) := by
  have hu_pos : Summable (fun j : ℕ ↦ u ((j + 1 : ℕ) : ℤ)) := hu.comp_injective fun _ _ h ↦ by omega
  have hu_neg : Summable (fun j : ℕ ↦ u (-((j : ℤ) + 1))) := hu.comp_injective fun _ _ h ↦ by omega
  have hnat : HasSum (fun m : ℕ ↦ u (m : ℤ)) (u 0 + ∑' j : ℕ, u ((j + 1 : ℕ) : ℤ)) := by
    rw [← hasSum_nat_add_iff' 1]
    simpa only [Finset.sum_range_one, Nat.cast_zero, add_sub_cancel_left] using hu_pos.hasSum
  have htot := (HasSum.of_nat_of_neg_add_one hnat hu_neg.hasSum).unique hS
  have hval : (∑' j : ℕ, u ((j + 1 : ℕ) : ℤ)) + (∑' j : ℕ, u (-((j : ℤ) + 1))) = S - u 0 := by
    linear_combination htot
  have hre := (hval ▸ (hu_pos.hasSum.add hu_neg.hasSum)).map Complex.reCLM Complex.reCLM.continuous
  simpa only [Function.comp_def, Complex.reCLM_apply, Complex.sub_re] using hre

private noncomputable def liftPeriodicTwoPi (G : ℝ → ℂ)
    (hper : Function.Periodic G (2 * Real.pi)) (hcont : Continuous G) :
    C(AddCircle (2 * Real.pi), ℂ) := ⟨hper.lift, continuous_coinduced_dom.mpr hcont⟩

private lemma liftPeriodicTwoPi_coe (G : ℝ → ℂ) (hper : Function.Periodic G (2 * Real.pi))
    (hcont : Continuous G) (x : ℝ) :
    liftPeriodicTwoPi G hper hcont (x : AddCircle (2 * Real.pi)) = G x := rfl

private lemma fourierCoeff_liftPeriodic_even {F : ℝ → ℝ}
    (hper : Function.Periodic (fun θ ↦ (F θ : ℂ)) (2 * Real.pi))
    (hcont : Continuous (fun θ ↦ (F θ : ℂ))) (heven : ∀ θ : ℝ, F (-θ) = F θ) (m : ℤ) :
    let _ : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
    AddCircle.fourierCoeff (liftPeriodicTwoPi (fun θ ↦ (F θ : ℂ)) hper hcont) m =
      (((1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, F θ * Real.cos ((m.natAbs : ℝ) * θ) : ℝ) : ℂ) := by
  intro hT; set g := liftPeriodicTwoPi (fun θ ↦ (F θ : ℂ)) hper hcont
  rw [AddCircle.fourierCoeff_eq_intervalIntegral g m (-Real.pi),
    show -Real.pi + 2 * Real.pi = Real.pi by ring]
  set h_int : ℝ → ℂ := fun x ↦ AddCircle.fourier (-m) (x : AddCircle (2 * Real.pi)) • (F x : ℂ)
  have hint_cont : Continuous h_int :=
    ((AddCircle.fourier (-m)).continuous.comp (AddCircle.continuous_mk' _)).smul hcont
  have hg_int : (∫ x in (-Real.pi)..Real.pi,
      AddCircle.fourier (-m) (x : AddCircle (2 * Real.pi)) • g (x : AddCircle (2 * Real.pi))) =
      ∫ x in (-Real.pi)..Real.pi, h_int x := intervalIntegral.integral_congr fun _ _ ↦ rfl
  have hneg_int : ∫ x in (-Real.pi)..(0 : ℝ), h_int x = ∫ θ in (0 : ℝ)..Real.pi, h_int (-θ) := by
    simpa only [neg_zero] using
      (intervalIntegral.integral_comp_neg (a := 0) (b := Real.pi) h_int).symm
  have hfun_neg : Continuous (fun θ : ℝ ↦ h_int (-θ)) := hint_cont.comp continuous_neg
  rw [hg_int, ← intervalIntegral.integral_add_adjacent_intervals
      (hint_cont.intervalIntegrable (-Real.pi) 0) (hint_cont.intervalIntegrable 0 Real.pi),
    hneg_int, ← intervalIntegral.integral_add (hfun_neg.intervalIntegrable 0 Real.pi)
      (hint_cont.intervalIntegrable 0 Real.pi)]
  have hpair : ∀ θ : ℝ, h_int (-θ) + h_int θ =
      ((2 * (F θ * Real.cos ((m.natAbs : ℝ) * θ)) : ℝ) : ℂ) := fun θ ↦ by
    have hfm : (AddCircle.fourier (-m) ((-θ : ℝ) : AddCircle (2 * Real.pi)) : ℂ) =
        AddCircle.fourier m (θ : AddCircle (2 * Real.pi)) := by
      rw [QuotientAddGroup.mk_neg, AddCircle.fourier_apply, neg_smul_neg,
        ← AddCircle.fourier_apply]
    simp only [h_int, heven θ, smul_eq_mul, ← add_mul, hfm, fourier_add_fourier_neg_coe]
    push_cast; ring
  simp_rw [hpair, intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul,
    Complex.real_smul]
  push_cast; field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

/-! ### Pointwise Chebyshev series expansion and $L^1([a, b])$ truncation bounds -/

/-- **Pointwise Chebyshev series expansion on $[a, b]$**: if $a < b$, $f$ is continuous on $[a, b]$,
and $\sum_{j=0}^\infty |c_j| < \infty$, then for every $x \in [a, b]$,
$c_0 / 2 + \sum_{j=1}^\infty c_j T_j(G^{-1}(x)) = f(x)$. -/
theorem hasSum_intervalChebyshevSeries {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b))
    (hsum : Summable (fun j : ℕ ↦ |intervalChebyshevCoeff a b f j|))
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    HasSum (fun j : ℕ ↦
      if j = 0 then intervalChebyshevCoeff a b f 0 / 2
      else intervalChebyshevCoeff a b f j * (T ℝ j).eval (affineInv a b x)) (f x) := by
  let hT : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  let F : ℝ → ℝ := fun θ ↦ f (affineMap a b (Real.cos θ))
  have hF_per : Function.Periodic (fun θ ↦ (F θ : ℂ)) (2 * Real.pi) := fun θ ↦ by
    simp [F, Real.cos_periodic θ]
  have hF_cont : Continuous (fun θ ↦ (F θ : ℂ)) := Complex.continuous_ofReal.comp
    (hf.comp_continuous ((continuous_affineMap a b).comp Real.continuous_cos)
      fun θ ↦ affineMap_mem_Icc hab.le ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩)
  set g := liftPeriodicTwoPi (fun θ ↦ (F θ : ℂ)) hF_per hF_cont
  have hfc : ∀ m : ℤ,
      AddCircle.fourierCoeff g m = ((intervalChebyshevCoeff a b f m.natAbs / 2 : ℝ) : ℂ) :=
          fun m ↦ by
    rw [fourierCoeff_liftPeriodic_even hF_per hF_cont (fun θ ↦ by simp [F, Real.cos_neg]) m,
      intervalChebyshevCoeff_eq_integral_cos]; congr 1; ring
  have hsum_fc : Summable (AddCircle.fourierCoeff g) := by
    refine Summable.of_norm (Summable.of_nat_of_neg_add_one ?_ ?_)
    · refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) (hsum.div_const 2)
      rw [hfc (j : ℤ), Int.natAbs_natCast, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_two]
    · refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
        (((summable_nat_add_iff 1).mpr hsum).div_const 2)
      rw [hfc (-((j : ℤ) + 1)), show (-((j : ℤ) + 1)).natAbs = j + 1 by omega,
        Complex.norm_real, Real.norm_eq_abs, abs_div, abs_two]
  have ht_mem : affineInv a b x ∈ Set.Icc (-1 : ℝ) 1 := affineInv_mem_Icc hab hx
  set θ : ℝ := Real.arccos (affineInv a b x)
  have hcosθ : Real.cos θ = affineInv a b x := Real.cos_arccos ht_mem.1 ht_mem.2
  let u : ℤ → ℂ :=
      fun m ↦ AddCircle.fourierCoeff g m • AddCircle.fourier m (θ : AddCircle (2 * Real.pi))
  have hu_sum : Summable u := Summable.of_norm_bounded hsum_fc.norm fun m ↦ by
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _)
      ((ContinuousMap.norm_coe_le_norm (AddCircle.fourier m) _).trans_eq (AddCircle.fourier_norm m))
  have htail := hasSum_re_pos_add_neg_of_hasSum_int hu_sum
    (AddCircle.hasSum_fourier_series_apply_of_summable hsum_fc (θ : AddCircle (2 * Real.pi)))
  have hgθ : (g (θ : AddCircle (2 * Real.pi))).re = f x := by
    rw [liftPeriodicTwoPi_coe]; dsimp only [F]
    rw [hcosθ, affineMap_affineInv hab.ne x, Complex.ofReal_re]
  have hu0 : (u 0).re = intervalChebyshevCoeff a b f 0 / 2 := by simp [u, hfc 0]
  rw [hgθ, hu0] at htail; rw [← hasSum_nat_add_iff' 1]; simp only [Finset.sum_range_one, ↓reduceIte]
  refine htail.congr_fun fun j ↦ ?_
  have hj_nz : j + 1 ≠ 0 := by omega
  simp only [u, hj_nz, ↓reduceIte, ← hcosθ, T_real_cos, Int.cast_natCast, hfc ((j + 1 : ℕ) : ℤ),
    hfc (-((j : ℤ) + 1)), Int.natAbs_natCast, show (-((j : ℤ) + 1)).natAbs = j + 1 by omega,
    smul_eq_mul]
  rw [← mul_add, show (-((j : ℤ) + 1)) = -((j + 1 : ℕ) : ℤ) by push_cast; ring,
    fourier_add_fourier_neg_coe, Int.natAbs_natCast,
    show ((intervalChebyshevCoeff a b f (j + 1) / 2 : ℝ) : ℂ) *
      ((2 * Real.cos (((j + 1 : ℕ) : ℝ) * θ) : ℝ) : ℂ) =
      ((intervalChebyshevCoeff a b f (j + 1) * Real.cos (((j + 1 : ℕ) : ℝ) * θ) : ℝ) : ℂ) by
      push_cast; ring, Complex.ofReal_re]

/-- Pointwise truncation bound for the degree-$d$ Chebyshev partial sum on $[a, b]$: if $a < b$,
$f$ is continuous on $[a, b]$, and $\sum_{j=0}^\infty |c_j| < \infty$, then for all $x \in [a, b]$,
$|f(x) - C_d[f](x)| \le \sum_{j=0}^\infty |c_{j + d + 1}|$. -/
theorem abs_sub_chebyshevPartialSum_le_tsum {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b))
    (hsum : Summable (fun j : ℕ ↦ |intervalChebyshevCoeff a b f j|))
    (d : ℕ) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    |f x - chebyshevPartialSum a b f d x| ≤
      ∑' j : ℕ, |intervalChebyshevCoeff a b f (j + d + 1)| := by
  let term : ℕ → ℝ := fun j ↦
    if j = 0 then intervalChebyshevCoeff a b f 0 / 2
    else intervalChebyshevCoeff a b f j * (T ℝ j).eval (affineInv a b x)
  have hpart : ∑ j ∈ Finset.range (d + 1), term j = chebyshevPartialSum a b f d x := by
    rw [sum_range_succ_eq_zero_add_sum_Icc, chebyshevPartialSum_def]; congr 1
    exact Finset.sum_congr rfl fun j hj ↦ by
      have hj0 : j ≠ 0 := by have := (Finset.mem_Icc.mp hj).1; omega
      simp [term, hj0]
  have htail : HasSum (fun j : ℕ ↦ term (j + d + 1)) (f x - chebyshevPartialSum a b f d x) := by
    have ht := (hasSum_nat_add_iff' (d + 1)).mpr (hasSum_intervalChebyshevSeries hab hf hsum hx)
    rw [hpart] at ht; exact ht.congr_fun fun _ ↦ by dsimp only [term]; rw [add_assoc]
  have hmaj_sum : Summable (fun j : ℕ ↦ |intervalChebyshevCoeff a b f (j + d + 1)|) := by
    simpa only [Function.comp_def, add_assoc] using (summable_nat_add_iff (d + 1)).mpr hsum
  rw [← Real.norm_eq_abs]
  refine htail.norm_le_of_bounded hmaj_sum.hasSum fun j ↦ ?_
  have hj0 : j + d + 1 ≠ 0 := by omega
  simp only [term, hj0, ↓reduceIte, Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_eval_T_le_one (affineInv_mem_Icc hab hx) _)

/-- Unweighted $L^1([a, b])$ truncation bound for the degree-$d$ Chebyshev partial sum: if $a < b$,
$f$ is continuous on $[a, b]$, and $\sum_{j=0}^\infty |c_j| < \infty$, then
$\int_a^b |f(x) - C_d[f](x)|\,\mathrm{d}x \le (b - a)\sum_{j=0}^\infty |c_{j + d + 1}|$. -/
theorem integral_abs_sub_chebyshevPartialSum_le_tsum {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b))
    (hsum : Summable (fun j : ℕ ↦ |intervalChebyshevCoeff a b f j|)) (d : ℕ) :
    ∫ x in a..b, |f x - chebyshevPartialSum a b f d x| ≤
      (b - a) * ∑' j : ℕ, |intervalChebyshevCoeff a b f (j + d + 1)| := by
  have hcont : ContinuousOn (fun x ↦ |f x - chebyshevPartialSum a b f d x|) (Set.Icc a b) :=
    (hf.sub (continuous_chebyshevPartialSum a b f d).continuousOn).abs
  refine (intervalIntegral.integral_mono_on hab.le (hcont.intervalIntegrable_of_Icc hab.le)
    intervalIntegrable_const fun x hx ↦ abs_sub_chebyshevPartialSum_le_tsum hab hf hsum d hx
    ).trans_eq ?_
  rw [intervalIntegral.integral_const, smul_eq_mul]

/-- `MeasureTheory.eLpNorm` companion to `integral_abs_sub_chebyshevPartialSum_le_tsum`. -/
theorem toReal_eLpNorm_sub_chebyshevPartialSum_le_tsum {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b))
    (hsum : Summable (fun j : ℕ ↦ |intervalChebyshevCoeff a b f j|)) (d : ℕ) :
    (MeasureTheory.eLpNorm (fun x ↦ f x - chebyshevPartialSum a b f d x) 1
      (MeasureTheory.volume.restrict (Set.Icc a b))).toReal ≤
      (b - a) * ∑' j : ℕ, |intervalChebyshevCoeff a b f (j + d + 1)| := by
  rw [toReal_eLpNorm_sub_Icc_eq_intervalIntegral hab.le hf
    (continuous_chebyshevPartialSum a b f d).continuousOn]
  exact integral_abs_sub_chebyshevPartialSum_le_tsum hab hf hsum d

/-! ### Fox–Parker Gauss–Chebyshev aliasing identity -/

private lemma fourierCoeff_translate {T : ℝ} [Fact (0 < T)] (g₀ : C(AddCircle T, ℂ))
    (c : AddCircle T) (M : ℤ) :
    AddCircle.fourierCoeff (fun x : AddCircle T ↦ g₀ (x + c)) M =
        AddCircle.fourier M c * AddCircle.fourierCoeff g₀ M := by
  have hshift : ∀ u : AddCircle T,
      AddCircle.fourier (-M) (u - c) • g₀ u =
          AddCircle.fourier M c * (AddCircle.fourier (-M) u • g₀ u) := fun u ↦ by
    have hmul : (AddCircle.fourier (-M) (u - c) : ℂ) =
        AddCircle.fourier M c * AddCircle.fourier (-M) u := by
      rw [sub_eq_add_neg, AddCircle.fourier_apply, zsmul_add, AddCircle.toCircle_add,
        Circle.coe_mul, neg_smul_neg, ← AddCircle.fourier_apply, ← AddCircle.fourier_apply,
        mul_comm]
    simp only [smul_eq_mul, hmul, mul_assoc]
  calc AddCircle.fourierCoeff (fun x : AddCircle T ↦ g₀ (x + c)) M
      = ∫ x : AddCircle T, AddCircle.fourier (-M) ((x + c) - c) • g₀ (x +
          c) ∂AddCircle.haarAddCircle := by
          simp only [AddCircle.fourierCoeff, add_sub_cancel_right]
    _ = ∫ u : AddCircle T, AddCircle.fourier (-M) (u - c) • g₀ u ∂AddCircle.haarAddCircle :=
          MeasureTheory.integral_add_right_eq_self
            (fun u : AddCircle T ↦ AddCircle.fourier (-M) (u - c) • g₀ u) c
    _ = AddCircle.fourier M c * AddCircle.fourierCoeff g₀ M := by
          simp_rw [hshift]; exact MeasureTheory.integral_const_mul _ _

private lemma sum_fourier_roots_of_unity {n : ℕ} (hn : 1 ≤ n) (M : ℤ) :
    let _ : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
    ∑ m ∈ Finset.range (2 * n),
        (AddCircle.fourier M (((m : ℝ) * Real.pi / (n : ℝ) : ℝ) : AddCircle (2 * Real.pi)) : ℂ) =
      if (2 * (n : ℤ)) ∣ M then (2 * (n : ℂ)) else 0 := by
  let hT : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
  let ζ : ℂ := Complex.exp (Complex.I * Real.pi * (M : ℂ) / (n : ℂ))
  have hterm : ∀ m : ℕ,
      (AddCircle.fourier M (((m : ℝ) * Real.pi / (n : ℝ) : ℝ) : AddCircle (2 * Real.pi)) : ℂ) =
          ζ ^ m :=
    fun m ↦ by
      rw [AddCircle.fourier_coe_apply, ← Complex.exp_natCast_mul]
      congr 1; push_cast; field_simp [hpi, hn_ne]
  simp_rw [hterm]
  by_cases hdvd : (2 * (n : ℤ)) ∣ M
  · simp only [hdvd, ↓reduceIte]; obtain ⟨z, rfl⟩ := hdvd
    have hζ1 : ζ = 1 := by
      dsimp only [ζ]
      rw [show Complex.I * ↑Real.pi * ↑(2 * (n : ℤ) * z) / (n : ℂ) =
        (z : ℂ) * (2 * ↑Real.pi * Complex.I) by push_cast; field_simp [hn_ne],
        Complex.exp_int_mul_two_pi_mul_I]
    simp [hζ1, mul_comm]
  · simp only [hdvd, ↓reduceIte]
    have hζ_ne : ζ ≠ 1 := fun h1 ↦ by
      obtain ⟨z, hz⟩ := Complex.exp_eq_one_iff.mp h1
      have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hz' := congr_arg (· * (n : ℂ)) hz; rw [div_mul_cancel₀ _ hn_ne] at hz'
      have hmul : Complex.I * ↑Real.pi * (M : ℂ) =
          Complex.I * ↑Real.pi * ((2 * (n : ℤ) * z : ℤ) : ℂ) := by push_cast; linear_combination hz'
      exact hdvd ⟨z, Int.cast_inj.mp
        (mul_left_cancel₀ (mul_ne_zero Complex.I_ne_zero hpi_ne) hmul)⟩
    rw [geom_sum_eq hζ_ne, show ζ ^ (2 * n) = 1 by
      dsimp only [ζ]
      rw [← Complex.exp_natCast_mul, show ((2 * n : ℕ) : ℂ) * (Complex.I * ↑Real.pi * (M : ℂ) /
          (n : ℂ))
        = (M : ℂ) * (2 * ↑Real.pi * Complex.I) by push_cast; field_simp [hn_ne],
        Complex.exp_int_mul_two_pi_mul_I]]; simp

private lemma sum_two_mul_even_periodic {G : ℝ → ℝ} (hper : Function.Periodic G (2 * Real.pi))
    (heven : ∀ θ : ℝ, G (-θ) = G θ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ m ∈ Finset.range (2 * n), G (((2 * (m : ℝ) + 1) * Real.pi) / (2 * (n : ℝ))) =
      2 * ∑ l ∈ Finset.range n, G (((2 * (l : ℝ) + 1) * Real.pi) / (2 * (n : ℝ))) := by
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [show Finset.range (2 * (n' + 1)) = Finset.range ((n' + 1) + (n' + 1)) by congr 1; omega,
    Finset.sum_range_add]
  have hrefl : ∑ i ∈ Finset.range (n' + 1),
      G (((2 * ((n' + 1 + i : ℕ) : ℝ) + 1) * Real.pi) / (2 * ((n' + 1 : ℕ) : ℝ))) =
      ∑ l ∈ Finset.range (n' + 1),
        G (((2 * (l : ℝ) + 1) * Real.pi) / (2 * ((n' + 1 : ℕ) : ℝ))) := by
    rw [← Finset.sum_flip]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hln : l ≤ n' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    rw [show ((2 * ((n' + 1 + (n' - l) : ℕ) : ℝ) + 1) * Real.pi) / (2 * ((n' + 1 : ℕ) : ℝ)) =
      -(((2 * (l : ℝ) + 1) * Real.pi) / (2 * ((n' + 1 : ℕ) : ℝ))) + 2 * Real.pi by
        rw [Nat.cast_add, Nat.cast_sub hln, Nat.cast_add, Nat.cast_one]; field_simp [hn_ne]; ring,
      hper, heven]
  rw [hrefl, ← two_mul]

private lemma integral_cos_mul_cos_eq_half_add {a b : ℝ} {f : ℝ → ℝ}
    (hf_cos_cont : Continuous (fun θ ↦ f (affineMap a b (Real.cos θ)))) {k r : ℕ} (hkr : k ≤ r) :
    (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi,
        (f (affineMap a b (Real.cos θ)) * Real.cos ((k : ℝ) * θ)) * Real.cos ((r : ℝ) * θ) =
      (intervalChebyshevCoeff a b f (r - k) + intervalChebyshevCoeff a b f (r + k)) / 2 := by
  have hprod : ∀ θ : ℝ,
      (f (affineMap a b (Real.cos θ)) * Real.cos ((k : ℝ) * θ)) * Real.cos ((r : ℝ) * θ) =
      (1 / 2 : ℝ) * (f (affineMap a b (Real.cos θ)) * Real.cos (((r - k : ℕ) : ℝ) * θ) +
        f (affineMap a b (Real.cos θ)) * Real.cos (((r + k : ℕ) : ℝ) * θ)) := fun θ ↦ by
    rw [Nat.cast_sub hkr, Nat.cast_add]
    have hc1 := Real.cos_sub ((r : ℝ) * θ) ((k : ℝ) * θ)
    have hc2 := Real.cos_add ((r : ℝ) * θ) ((k : ℝ) * θ)
    rw [← sub_mul] at hc1; rw [← add_mul] at hc2
    linear_combination -(1 / 2 : ℝ) * f (affineMap a b (Real.cos θ)) * (hc1 + hc2)
  have hint_c : ∀ m : ℕ, IntervalIntegrable
      (fun θ ↦ f (affineMap a b (Real.cos θ)) * Real.cos ((m : ℝ) * θ)) volume 0 Real.pi :=
    fun _ ↦ (hf_cos_cont.mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  simp_rw [hprod]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hint_c _) (hint_c _),
    intervalChebyshevCoeff_eq_integral_cos, intervalChebyshevCoeff_eq_integral_cos]
  ring

/-- **Fox–Parker Gauss–Chebyshev aliasing identity (`HasSum` form)**: if $a \le b$, $n \ge 1$,
$0 \le k < 2n$, $f$ is continuous on $[a, b]$, and $|c_{2(j+1)n - k} + c_{2(j+1)n + k}|$ is
summable over $j \in \mathbb{N}$, then
$\sum_{j=0}^\infty (-1)^{j+1} (c_{2(j+1)n - k} + c_{2(j+1)n + k}) = c_{k, n} - c_k$. -/
theorem hasSum_intervalGaussChebyshevCoeff_sub {a b : ℝ} (hab : a ≤ b) {n k : ℕ}
    (hn : 1 ≤ n) (hk : k < 2 * n) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b))
    (hsum : Summable (fun j : ℕ ↦
      |intervalChebyshevCoeff a b f (2 * (j + 1) * n - k) +
        intervalChebyshevCoeff a b f (2 * (j + 1) * n + k)|)) :
    HasSum (fun j : ℕ ↦
      (-1 : ℝ) ^ (j + 1) *
        (intervalChebyshevCoeff a b f (2 * (j + 1) * n - k) +
          intervalChebyshevCoeff a b f (2 * (j + 1) * n + k)))
      (intervalGaussChebyshevCoeff a b n f k - intervalChebyshevCoeff a b f k) := by
  let hT : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  have hn_ne_R : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hn_ne_C : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let G : ℝ → ℝ := fun θ ↦ f (affineMap a b (Real.cos θ)) * Real.cos ((k : ℝ) * θ)
  have hG_per_R : Function.Periodic G (2 * Real.pi) := fun θ ↦ by
    dsimp only [G]
    rw [Real.cos_periodic θ, show (k : ℝ) * (θ + 2 * Real.pi) =
      (k : ℝ) * θ + (k : ℕ) * (2 * Real.pi) by ring, Real.cos_add_nat_mul_two_pi]
  have hG_per : Function.Periodic (fun θ ↦ (G θ : ℂ)) (2 * Real.pi) := fun θ ↦
    congr_arg Complex.ofReal (hG_per_R θ)
  have hG_even : ∀ θ : ℝ, G (-θ) = G θ := fun θ ↦ by
    dsimp only [G]; rw [Real.cos_neg, mul_neg, Real.cos_neg]
  have hf_cos_cont : Continuous (fun θ ↦ f (affineMap a b (Real.cos θ))) :=
    hf.comp_continuous ((continuous_affineMap a b).comp Real.continuous_cos)
      fun θ ↦ affineMap_mem_Icc hab ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
  have hG_cont : Continuous (fun θ ↦ (G θ : ℂ)) := Complex.continuous_ofReal.comp
    (hf_cos_cont.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
  set g₀ : C(AddCircle (2 * Real.pi), ℂ) := liftPeriodicTwoPi (fun θ ↦ (G θ : ℂ)) hG_per hG_cont
  let shiftMap : ℕ → C(AddCircle (2 * Real.pi), ℂ) := fun m ↦
    g₀.comp ⟨fun x ↦ x + (((m : ℝ) * Real.pi / (n : ℝ) : ℝ) : AddCircle (2 * Real.pi)),
      continuous_id.add continuous_const⟩
  let h : C(AddCircle (2 * Real.pi), ℂ) :=
    ((1 / (n : ℝ) : ℝ) : ℂ) • ∑ m ∈ Finset.range (2 * n), shiftMap m
  have hh_fc : ∀ M : ℤ, AddCircle.fourierCoeff (h : AddCircle (2 * Real.pi) → ℂ) M =
      if (2 * (n : ℤ)) ∣ M then 2 * AddCircle.fourierCoeff g₀ M else 0 := fun M ↦ by
    have h_coe : (h : AddCircle (2 * Real.pi) → ℂ) = ((1 / (n : ℝ) : ℝ) : ℂ) •
        ∑ m ∈ Finset.range (2 * n), (shiftMap m : AddCircle (2 * Real.pi) → ℂ) := by ext x; simp [h]
    have hint_m : ∀ m ∈ Finset.range (2 * n),
        Integrable (shiftMap m : AddCircle (2 * Real.pi) → ℂ) AddCircle.haarAddCircle :=
      fun m _ ↦ (shiftMap m).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [h_coe, AddCircle.fourierCoeff_const_smul, smul_eq_mul,
      AddCircle.fourierCoeff_sum (Finset.range (2 * n)) _ hint_m, Finset.sum_apply]
    have htr : ∀ m : ℕ, AddCircle.fourierCoeff (shiftMap m : AddCircle (2 * Real.pi) → ℂ) M =
        AddCircle.fourier M (((m : ℝ) * Real.pi / (n : ℝ) : ℝ) : AddCircle (2 * Real.pi)) *
          AddCircle.fourierCoeff g₀ M := fun m ↦ fourierCoeff_translate g₀ _ M
    simp_rw [htr, ← Finset.sum_mul, sum_fourier_roots_of_unity hn M]
    split_ifs
    · push_cast; field_simp [hn_ne_C]
    · simp
  have hg₀_zero : 2 * AddCircle.fourierCoeff g₀ 0 = ((intervalChebyshevCoeff a b f k : ℝ) : ℂ) := by
    rw [fourierCoeff_liftPeriodic_even hG_per hG_cont hG_even 0,
      intervalChebyshevCoeff_eq_integral_cos]
    simp only [Int.natAbs_zero, Nat.cast_zero, zero_mul, Real.cos_zero, mul_one]; push_cast; ring
  have hg₀_nz : ∀ z : ℤ, z ≠ 0 → 2 * AddCircle.fourierCoeff g₀ (2 * (n : ℤ) * z) =
      (((intervalChebyshevCoeff a b f (2 * z.natAbs * n - k) +
          intervalChebyshevCoeff a b f (2 * z.natAbs * n + k)) / 2 : ℝ) : ℂ) := fun z hz ↦ by
    rw [fourierCoeff_liftPeriodic_even hG_per hG_cont hG_even (2 * (n : ℤ) * z)]
    have hr_eq : (2 * (n : ℤ) * z).natAbs = 2 * z.natAbs * n := by
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast]; ring
    have hz_pos : 1 ≤ z.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hz)
    rw [hr_eq, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, show (2 : ℝ) *
      ((1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, G θ * Real.cos (((2 * z.natAbs * n : ℕ) : ℝ) * θ)) =
      (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, G θ * Real.cos (((2 * z.natAbs * n : ℕ) : ℝ) * θ) by
      ring, integral_cos_mul_cos_eq_half_add hf_cos_cont (by nlinarith)]
  let emb : ℤ → ℤ := fun z ↦ 2 * (n : ℤ) * z
  have hemb_inj : Function.Injective emb := fun _ _ hz ↦
    mul_left_cancel₀ (by omega : (2 * (n : ℤ)) ≠ 0) hz
  have hh_supp : ∀ M : ℤ, M ∉ Set.range emb →
      AddCircle.fourierCoeff (h : AddCircle (2 * Real.pi) → ℂ) M = 0 := fun M hM ↦ by
    simp [hh_fc M, show ¬ (2 * (n : ℤ)) ∣ M from fun ⟨z, hz⟩ ↦ hM ⟨z, hz.symm⟩]
  have hsum_fc : Summable (AddCircle.fourierCoeff (h : AddCircle (2 * Real.pi) → ℂ)) := by
    rw [← hemb_inj.summable_iff hh_supp]
    refine Summable.of_norm (Summable.of_nat_of_neg_add_one ?_ ?_)
    · rw [← summable_nat_add_iff 1]
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) (hsum.div_const 2)
      have hj_nz : ((j + 1 : ℕ) : ℤ) ≠ 0 := by positivity
      simp only [Function.comp_apply, emb, hh_fc, dvd_mul_right, ↓reduceIte, hg₀_nz _ hj_nz,
        Int.natAbs_natCast, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_two, le_rfl]
    · refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) (hsum.div_const 2)
      have hj_nz : -((j : ℤ) + 1) ≠ 0 := by omega
      simp only [Function.comp_apply, emb, hh_fc, dvd_mul_right, ↓reduceIte, hg₀_nz _ hj_nz,
        show (-((j : ℤ) + 1)).natAbs = j + 1 by omega, Complex.norm_real, Real.norm_eq_abs,
        abs_div, abs_two, le_rfl]
  let φ₀ : ℝ := Real.pi / (2 * (n : ℝ))
  have hh_eval : (h (φ₀ : AddCircle (2 * Real.pi))).re =
      intervalGaussChebyshevCoeff a b n f k := by
    have hterm_coe : ∀ m : ℕ, shiftMap m (φ₀ : AddCircle (2 * Real.pi)) =
        (G (((2 * (m : ℝ) + 1) * Real.pi) / (2 * (n : ℝ))) : ℂ) := fun m ↦ by
      change g₀ ((φ₀ : AddCircle (2 * Real.pi)) +
        (((m : ℝ) * Real.pi / (n : ℝ) : ℝ) : AddCircle (2 * Real.pi))) = _
      rw [← AddCircle.coe_add, liftPeriodicTwoPi_coe]; congr 2; dsimp only [φ₀]
      field_simp [hn_ne_R]; ring
    simp only [h, smul_apply, sum_apply, smul_eq_mul, hterm_coe,
      ← Complex.ofReal_sum, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hfin : (∑ l : Fin n, f (affineMap a b (gaussChebyshevNode n l)) *
        (T ℝ k).eval (gaussChebyshevNode n l)) =
        ∑ l ∈ Finset.range n, G (((2 * (l : ℝ) + 1) * Real.pi) / (2 * (n : ℝ))) := by
      rw [← Fin.sum_univ_eq_sum_range
        (fun l : ℕ ↦ G (((2 * (l : ℝ) + 1) * Real.pi) / (2 * (n : ℝ))))]
      exact Finset.sum_congr rfl fun l _ ↦ by
        rw [gaussChebyshevNode_def, T_real_cos, Int.cast_natCast]
    rw [sum_two_mul_even_periodic hG_per_R hG_even hn, intervalGaussChebyshevCoeff_def,
      gaussChebyshevApproxCoeff_def, hfin]; ring
  let termM : ℤ → ℂ := fun M ↦
    AddCircle.fourierCoeff (h : AddCircle (2 * Real.pi) →
        ℂ) M • AddCircle.fourier M (φ₀ : AddCircle (2 * Real.pi))
  have htermM_sum : Summable (termM ∘ emb) :=
    Summable.of_norm_bounded (hsum_fc.norm.comp_injective hemb_inj) fun z ↦ by
      simp only [Function.comp_apply, termM, norm_smul]
      exact mul_le_of_le_one_right (norm_nonneg _)
        ((ContinuousMap.norm_coe_le_norm (AddCircle.fourier (emb z)) _).trans_eq
            (AddCircle.fourier_norm (emb z)))
  have hre := hasSum_re_pos_add_neg_of_hasSum_int htermM_sum
    ((hemb_inj.hasSum_iff fun M hM ↦ by simp [termM, hh_supp M hM]).mpr
      (AddCircle.hasSum_fourier_series_apply_of_summable hsum_fc (φ₀ : AddCircle (2 * Real.pi))))
  have h0_re : (termM (emb 0)).re = intervalChebyshevCoeff a b f k := by
    simp [termM, emb, hh_fc 0, hg₀_zero]
  rw [hh_eval, Function.comp_apply, h0_re] at hre
  refine hre.congr_fun fun j ↦ ?_
  have hj_pos_nz : ((j + 1 : ℕ) : ℤ) ≠ 0 := by positivity
  have hj_neg_nz : -((j : ℤ) + 1) ≠ 0 := by omega
  simp only [Function.comp_apply, termM, smul_eq_mul, emb, hh_fc, dvd_mul_right, ↓reduceIte,
    hg₀_nz _ hj_pos_nz, hg₀_nz _ hj_neg_nz, Int.natAbs_natCast,
    show (-((j : ℤ) + 1)).natAbs = j + 1 by omega]
  have hang : (((2 * (n : ℤ) * ((j + 1 : ℕ) : ℤ)).natAbs : ℝ) * φ₀) =
      ((j + 1 : ℕ) : ℝ) * Real.pi := by
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
    dsimp only [φ₀]; push_cast; field_simp [hn_ne_R]
  rw [← mul_add, show 2 * (n : ℤ) * -((j : ℤ) + 1) = -(2 * (n : ℤ) * ((j + 1 : ℕ) : ℤ)) by
      push_cast; ring, fourier_add_fourier_neg_coe, hang, Real.cos_nat_mul_pi, show
    (((intervalChebyshevCoeff a b f (2 * (j + 1) * n - k) +
      intervalChebyshevCoeff a b f (2 * (j + 1) * n + k)) / 2 : ℝ) : ℂ) *
      ((2 * (-1 : ℝ) ^ (j + 1) : ℝ) : ℂ) =
    (((-1 : ℝ) ^ (j + 1) * (intervalChebyshevCoeff a b f (2 * (j + 1) * n - k) +
      intervalChebyshevCoeff a b f (2 * (j + 1) * n + k)) : ℝ) : ℂ) by push_cast; ring,
    Complex.ofReal_re]

/-- **Fox–Parker Gauss–Chebyshev aliasing identity (`tsum` form)**: if $a \le b$, $n \ge 1$,
$0 \le k < 2n$, $f$ is continuous on $[a, b]$, and $|c_{2(j+1)n - k} + c_{2(j+1)n + k}|$ is
summable over $j \in \mathbb{N}$, then
$c_{k, n} - c_k = \sum_{j=0}^\infty (-1)^{j+1} (c_{2(j+1)n - k} + c_{2(j+1)n + k})$. -/
theorem intervalGaussChebyshevCoeff_sub_eq_tsum {a b : ℝ} (hab : a ≤ b) {n k : ℕ}
    (hn : 1 ≤ n) (hk : k < 2 * n) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b))
    (hsum : Summable (fun j : ℕ ↦
      |intervalChebyshevCoeff a b f (2 * (j + 1) * n - k) +
        intervalChebyshevCoeff a b f (2 * (j + 1) * n + k)|)) :
    intervalGaussChebyshevCoeff a b n f k - intervalChebyshevCoeff a b f k =
      ∑' j : ℕ, (-1 : ℝ) ^ (j + 1) *
        (intervalChebyshevCoeff a b f (2 * (j + 1) * n - k) +
          intervalChebyshevCoeff a b f (2 * (j + 1) * n + k)) :=
  (hasSum_intervalGaussChebyshevCoeff_sub hab hn hk hf hsum).tsum_eq.symm

/-- **Fox–Parker Gauss–Chebyshev aliasing identity under full absolute summability**: if $a \le b$,
$n \ge 1$, $0 \le k < 2n$, $f$ is continuous on $[a, b]$, and $\sum_{m=0}^\infty |c_m| < \infty$,
then $c_{k, n} - c_k = \sum_{j=0}^\infty (-1)^{j+1} (c_{2(j+1)n - k} + c_{2(j+1)n + k})$. -/
theorem intervalGaussChebyshevCoeff_sub_eq_tsum_of_summable {a b : ℝ} (hab : a ≤ b) {n k : ℕ}
    (hn : 1 ≤ n) (hk : k < 2 * n) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b))
    (hsum : Summable (fun m : ℕ ↦ |intervalChebyshevCoeff a b f m|)) :
    intervalGaussChebyshevCoeff a b n f k - intervalChebyshevCoeff a b f k =
      ∑' j : ℕ, (-1 : ℝ) ^ (j + 1) *
        (intervalChebyshevCoeff a b f (2 * (j + 1) * n - k) +
          intervalChebyshevCoeff a b f (2 * (j + 1) * n + k)) := by
  have hinj1 : Function.Injective (fun j : ℕ ↦ 2 * (j + 1) * n - k) := fun j₁ j₂ h ↦ by
    dsimp only at h
    have hle1 : k ≤ 2 * (j₁ + 1) * n := by nlinarith
    have hle2 : k ≤ 2 * (j₂ + 1) * n := by nlinarith
    have : 2 * (j₁ + 1) * n = 2 * (j₂ + 1) * n := by omega
    nlinarith
  have hinj2 : Function.Injective (fun j : ℕ ↦ 2 * (j + 1) * n + k) := fun _ _ h ↦ by
    dsimp only at h; nlinarith
  exact intervalGaussChebyshevCoeff_sub_eq_tsum hab hn hk hf
    (Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_add_le _ _)
      ((hsum.comp_injective hinj1).add (hsum.comp_injective hinj2)))

/-! ### $L^1([a, b])$ quadrature-aliasing partial-sum and combined tail bounds -/

private lemma center_add_sum_Icc_sub_add_eq_sum_Icc (g : ℕ → ℝ) {M d : ℕ} (hd : d ≤ M) :
    g M + ∑ k ∈ Finset.Icc 1 d, (g (M - k) + g (M + k)) =
      ∑ i ∈ Finset.Icc (M - d) (M + d), g i := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h_ins : Finset.Icc (M - (d + 1)) (M + d) =
        insert (M - (d + 1)) (Finset.Icc (M - d) (M + d)) := by
      ext; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ d + 1), ← add_assoc, ih (by omega),
      show M + (d + 1) = (M + d) + 1 by omega,
      Finset.sum_Icc_succ_top (by omega : M - (d + 1) ≤ (M + d) + 1),
      h_ins, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    ring

private lemma block_summable_and_tsum_le {c : ℕ → ℝ} (hc_nn : ∀ i, 0 ≤ c i) (hc_sum : Summable c)
    {n d m₀ s r : ℕ} (hd : d < s * n) (hlo₀ : m₀ ≤ 2 * (r + 1) * n - d) :
    Summable (fun q ↦ ∑ i ∈ Finset.Icc (2 * (s * q + r + 1) * n - d)
        (2 * (s * q + r + 1) * n + d), c i) ∧
      (∑' q : ℕ, ∑ i ∈ Finset.Icc (2 * (s * q + r + 1) * n - d)
        (2 * (s * q + r + 1) * n + d), c i) ≤ ∑' j : ℕ, c (j + m₀) := by
  let I : ℕ → Finset ℕ := fun q ↦
    Finset.Icc (2 * (s * q + r + 1) * n - d) (2 * (s * q + r + 1) * n + d)
  have h_lo : ∀ q, ∀ i ∈ I q, m₀ ≤ i := fun q i hi ↦ by
    have h1 := (Finset.mem_Icc.mp hi).1
    have hmon : 2 * (r + 1) * n ≤ 2 * (s * q + r + 1) * n := Nat.mul_le_mul_right n (by omega)
    omega
  have hlt_disj : ∀ {q₁ q₂ : ℕ}, q₁ < q₂ → Disjoint (I q₁) (I q₂) := fun {q₁ q₂} hlt ↦ by
    rw [Finset.disjoint_left]; intro i hi₁ hi₂
    have hhi := (Finset.mem_Icc.mp hi₁).2; have hlo := (Finset.mem_Icc.mp hi₂).1
    have hgap : 2 * (s * q₁ + r + 1) * n + 2 * (s * n) ≤ 2 * (s * q₂ + r + 1) * n :=
      (show 2 * (s * q₁ + r + 1) * n + 2 * (s * n) = 2 * (s * (q₁ + 1) + r + 1) * n by
        ring).trans_le (Nat.mul_le_mul_right n (by nlinarith))
    omega
  have h_disj : Pairwise fun q₁ q₂ ↦ Disjoint (I q₁) (I q₂) := fun _ _ hne ↦
    hne.lt_or_gt.elim hlt_disj fun h ↦ (hlt_disj h).symm
  have htail_sum : Summable (fun j : ℕ ↦ c (j + m₀)) := (summable_nat_add_iff m₀).mpr hc_sum
  have hpart : ∀ N : ℕ, ∑ q ∈ Finset.range N, ∑ i ∈ I q, c i ≤ ∑' j : ℕ, c (j + m₀) := fun N ↦ by
    let S : Finset ℕ := (Finset.range N).biUnion I
    have hmem_lo : ∀ i ∈ S, m₀ ≤ i := fun i hi ↦ by
      obtain ⟨q, _, hqi⟩ := Finset.mem_biUnion.mp hi; exact h_lo q i hqi
    have hinj_on : Set.InjOn (fun i : ℕ ↦ i - m₀) S := fun i₁ hi₁ i₂ hi₂ heq ↦ by
      dsimp only at heq
      have := hmem_lo i₁ (Finset.mem_coe.mp hi₁); have := hmem_lo i₂ (Finset.mem_coe.mp hi₂); omega
    rw [← Finset.sum_biUnion (h_disj.set_pairwise _),
      ← (show ∑ j ∈ S.image (fun i ↦ i - m₀), c (j + m₀) = ∑ i ∈ S, c i by
        rw [Finset.sum_image hinj_on]
        exact Finset.sum_congr rfl fun i hi ↦ by rw [Nat.sub_add_cancel (hmem_lo i hi)])]
    exact htail_sum.sum_le_tsum _ fun _ _ ↦ hc_nn _
  have hnn_block : ∀ q, 0 ≤ ∑ i ∈ I q, c i := fun _ ↦ Finset.sum_nonneg fun i _ ↦ hc_nn i
  exact ⟨summable_of_sum_range_le hnn_block hpart, Real.tsum_le_of_sum_range_le hnn_block hpart⟩

private lemma integral_abs_sub_approx_le_add {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (n d : ℕ) :
    ∫ x in a..b, |f x - chebyshevApproxPartialSum a b n f d x| ≤
      (∫ x in a..b, |f x - chebyshevPartialSum a b f d x|) +
        ∫ x in a..b, |chebyshevPartialSum a b f d x - chebyshevApproxPartialSum a b n f d x| := by
  have hi_tot : ContinuousOn
      (fun x ↦ |f x - chebyshevApproxPartialSum a b n f d x|) (Set.Icc a b) :=
    (hf.sub (continuous_chebyshevApproxPartialSum a b n f d).continuousOn).abs
  have hi_1 : ContinuousOn (fun x ↦ |f x - chebyshevPartialSum a b f d x|) (Set.Icc a b) :=
    (hf.sub (continuous_chebyshevPartialSum a b f d).continuousOn).abs
  have hi_2 : ContinuousOn
      (fun x ↦ |chebyshevPartialSum a b f d x - chebyshevApproxPartialSum a b n f d x|)
      (Set.Icc a b) :=
    ((continuous_chebyshevPartialSum a b f d).sub
      (continuous_chebyshevApproxPartialSum a b n f d)).abs.continuousOn
  rw [← intervalIntegral.integral_add (hi_1.intervalIntegrable_of_Icc hab)
    (hi_2.intervalIntegrable_of_Icc hab)]
  refine intervalIntegral.integral_mono_on hab (hi_tot.intervalIntegrable_of_Icc hab)
    ((hi_1.add hi_2).intervalIntegrable_of_Icc hab) fun x _ ↦ ?_
  simpa only [Pi.add_apply, sub_add_sub_cancel] using
    abs_add_le (f x - chebyshevPartialSum a b f d x)
      (chebyshevPartialSum a b f d x - chebyshevApproxPartialSum a b n f d x)

/-- **Unweighted $L^1([a, b])$ quadrature-aliasing partial-sum bound**: if $a \le b$, $n \ge 1$,
$d < 2n$, $f$ is continuous on $[a, b]$, and the block sums
$\sum_{i = 2(j+1)n - d}^{2(j+1)n + d} |c_i|$ are summable over $j \in \mathbb{N}$, then
$\int_a^b |C_d[f](x) - C_{d, n}[f](x)|\,\mathrm{d}x \le
  (b - a) \sum_{j=0}^\infty \sum_{i = 2(j+1)n - d}^{2(j+1)n + d} |c_i|$. -/
theorem integral_abs_chebyshevPartialSum_sub_approx_le {a b : ℝ} (hab : a ≤ b) {n d : ℕ}
    (hn : 1 ≤ n) (hd : d < 2 * n) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b))
    (hsum : Summable (fun j : ℕ ↦
      ∑ i ∈ Finset.Icc (2 * (j + 1) * n - d) (2 * (j + 1) * n + d),
        |intervalChebyshevCoeff a b f i|)) :
    ∫ x in a..b, |chebyshevPartialSum a b f d x - chebyshevApproxPartialSum a b n f d x| ≤
      (b - a) * ∑' j : ℕ,
        ∑ i ∈ Finset.Icc (2 * (j + 1) * n - d) (2 * (j + 1) * n + d),
          |intervalChebyshevCoeff a b f i| := by
  rcases hab.eq_or_lt with rfl | hab_lt
  · simp
  · let B : ℕ → ℝ := fun j ↦ ∑ i ∈ Finset.Icc (2 * (j + 1) * n - d) (2 * (j + 1) * n + d),
        |intervalChebyshevCoeff a b f i|
    have hsingle_le : ∀ (j m : ℕ), 2 * (j + 1) * n - d ≤ m → m ≤ 2 * (j + 1) * n + d →
        |intervalChebyshevCoeff a b f m| ≤ B j := fun j m hlo hhi ↦
      Finset.single_le_sum (f := fun i ↦ |intervalChebyshevCoeff a b f i|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_Icc.mpr ⟨hlo, hhi⟩)
    have hsingle_sum : ∀ {k : ℕ}, k ≤ d →
        Summable (fun j : ℕ ↦ |intervalChebyshevCoeff a b f (2 * (j + 1) * n - k)|) ∧
          Summable (fun j : ℕ ↦ |intervalChebyshevCoeff a b f (2 * (j + 1) * n + k)|) :=
      fun {k} hkd ↦
        ⟨Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
          (fun j ↦ hsingle_le j _ (by omega) ((Nat.sub_le _ _).trans (Nat.le_add_right _ _))) hsum,
         Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
          (fun j ↦ hsingle_le j _ ((Nat.sub_le _ _).trans (Nat.le_add_right _ _)) (by omega)) hsum⟩
    have hk_bd : ∀ {k : ℕ}, k ≤ d →
        |intervalGaussChebyshevCoeff a b n f k - intervalChebyshevCoeff a b f k| ≤
          ∑' j : ℕ, (|intervalChebyshevCoeff a b f (2 * (j + 1) * n - k)| +
            |intervalChebyshevCoeff a b f (2 * (j + 1) * n + k)|) := fun {k} hkd ↦ by
      obtain ⟨hs_sub, hs_add⟩ := hsingle_sum hkd
      have hpair_k := Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_add_le _ _)
        (hs_sub.add hs_add)
      have hmaj_k : ∀ j : ℕ, ‖(-1 : ℝ) ^ (j + 1) *
          (intervalChebyshevCoeff a b f (2 * (j + 1) * n - k) +
            intervalChebyshevCoeff a b f (2 * (j + 1) * n + k))‖ ≤
          |intervalChebyshevCoeff a b f (2 * (j + 1) * n - k)| +
            |intervalChebyshevCoeff a b f (2 * (j + 1) * n + k)| := fun j ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        exact abs_add_le _ _
      have hs_norm := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hmaj_k (hs_sub.add hs_add)
      rw [intervalGaussChebyshevCoeff_sub_eq_tsum hab hn (by omega) hf hpair_k,
        ← Real.norm_eq_abs]
      exact (norm_tsum_le_tsum_norm hs_norm).trans (hs_norm.tsum_le_tsum hmaj_k (hs_sub.add hs_add))
    have h0_bd : |intervalGaussChebyshevCoeff a b n f 0 - intervalChebyshevCoeff a b f 0| / 2 ≤
        ∑' j : ℕ, |intervalChebyshevCoeff a b f (2 * (j + 1) * n)| := by
      have h0 := hk_bd (Nat.zero_le d)
      simp only [Nat.sub_zero, add_zero, ← two_mul, tsum_mul_left] at h0; linarith
    have hpt_bd : ∀ x ∈ Set.Icc a b,
        |chebyshevPartialSum a b f d x - chebyshevApproxPartialSum a b n f d x| ≤
          ∑' j : ℕ, B j := fun x hx ↦ by
      rw [chebyshevPartialSum_def, chebyshevApproxPartialSum_def, show
        (intervalChebyshevCoeff a b f 0 / 2 + ∑ k ∈ Finset.Icc 1 d,
          intervalChebyshevCoeff a b f k * (T ℝ k).eval (affineInv a b x)) -
        (intervalGaussChebyshevCoeff a b n f 0 / 2 + ∑ k ∈ Finset.Icc 1 d,
          intervalGaussChebyshevCoeff a b n f k * (T ℝ k).eval (affineInv a b x)) =
        (intervalChebyshevCoeff a b f 0 - intervalGaussChebyshevCoeff a b n f 0) / 2 +
          ∑ k ∈ Finset.Icc 1 d,
            (intervalChebyshevCoeff a b f k - intervalGaussChebyshevCoeff a b n f k) *
              (T ℝ k).eval (affineInv a b x) by simp_rw [sub_mul, Finset.sum_sub_distrib]; ring]
      have htri1 : |(intervalChebyshevCoeff a b f 0 - intervalGaussChebyshevCoeff a b n f 0) / 2 +
          ∑ k ∈ Finset.Icc 1 d,
            (intervalChebyshevCoeff a b f k - intervalGaussChebyshevCoeff a b n f k) *
              (T ℝ k).eval (affineInv a b x)| ≤
          |intervalGaussChebyshevCoeff a b n f 0 - intervalChebyshevCoeff a b f 0| / 2 +
            ∑ k ∈ Finset.Icc 1 d,
              |intervalGaussChebyshevCoeff a b n f k - intervalChebyshevCoeff a b f k| := by
        refine (abs_add_le _ _).trans (add_le_add (by rw [abs_div, abs_two, abs_sub_comm]) ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
        rw [abs_mul, abs_sub_comm]
        exact mul_le_of_le_one_right (abs_nonneg _)
          (abs_eval_T_le_one (affineInv_mem_Icc hab_lt hx) k)
      refine htri1.trans ((add_le_add h0_bd
        (Finset.sum_le_sum fun k hk ↦ hk_bd (Finset.mem_Icc.mp hk).2)).trans_eq ?_)
      have hs0 := (hsingle_sum (Nat.zero_le d)).2; simp only [add_zero] at hs0
      have hsum_Icc : ∀ k ∈ Finset.Icc 1 d,
          Summable (fun j : ℕ ↦ |intervalChebyshevCoeff a b f (2 * (j + 1) * n - k)| +
            |intervalChebyshevCoeff a b f (2 * (j + 1) * n + k)|) := fun k hk ↦
        (hsingle_sum (Finset.mem_Icc.mp hk).2).1.add (hsingle_sum (Finset.mem_Icc.mp hk).2).2
      rw [← Summable.tsum_finsetSum hsum_Icc, ← hs0.tsum_add (summable_sum hsum_Icc)]
      exact tsum_congr fun j ↦ center_add_sum_Icc_sub_add_eq_sum_Icc
        (fun i ↦ |intervalChebyshevCoeff a b f i|)
        (hd.le.trans (Nat.mul_le_mul_right n (by omega)))
    have hcont_diff : ContinuousOn
        (fun x ↦ |chebyshevPartialSum a b f d x - chebyshevApproxPartialSum a b n f d x|)
        (Set.Icc a b) :=
      ((continuous_chebyshevPartialSum a b f d).sub
        (continuous_chebyshevApproxPartialSum a b n f d)).abs.continuousOn
    refine (intervalIntegral.integral_mono_on hab (hcont_diff.intervalIntegrable_of_Icc hab)
      intervalIntegrable_const hpt_bd).trans_eq ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]

/-- `MeasureTheory.eLpNorm` companion to `integral_abs_chebyshevPartialSum_sub_approx_le`. -/
theorem toReal_eLpNorm_chebyshevPartialSum_sub_approx_le {a b : ℝ} (hab : a ≤ b) {n d : ℕ}
    (hn : 1 ≤ n) (hd : d < 2 * n) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b))
    (hsum : Summable (fun j : ℕ ↦
      ∑ i ∈ Finset.Icc (2 * (j + 1) * n - d) (2 * (j + 1) * n + d),
        |intervalChebyshevCoeff a b f i|)) :
    (MeasureTheory.eLpNorm
      (fun x ↦ chebyshevPartialSum a b f d x - chebyshevApproxPartialSum a b n f d x) 1
      (MeasureTheory.volume.restrict (Set.Icc a b))).toReal ≤
      (b - a) * ∑' j : ℕ,
        ∑ i ∈ Finset.Icc (2 * (j + 1) * n - d) (2 * (j + 1) * n + d),
          |intervalChebyshevCoeff a b f i| := by
  rw [toReal_eLpNorm_sub_Icc_eq_intervalIntegral hab
    (continuous_chebyshevPartialSum a b f d).continuousOn
    (continuous_chebyshevApproxPartialSum a b n f d).continuousOn]
  exact integral_abs_chebyshevPartialSum_sub_approx_le hab hn hd hf hsum

/-- **Combined $L^1([a, b])$ Chebyshev quadrature-approximation tail bound ($d = n - l$)**:
if $a < b$, $1 \le l \le n$, $f$ is continuous on $[a, b]$, and $\sum_{m=0}^\infty |c_m| < \infty$,
then $\int_a^b |f(x) - C_{n - l, n}[f](x)|\,\mathrm{d}x \le
  2(b - a)\sum_{j=0}^\infty |c_{j + (n - l + 1)}|$. -/
theorem integral_abs_sub_chebyshevApproxPartialSum_le_two_mul_tsum {a b : ℝ} (hab : a < b)
    {n l : ℕ} (hl_pos : 1 ≤ l) (hln : l ≤ n) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b))
    (hsum : Summable (fun m : ℕ ↦ |intervalChebyshevCoeff a b f m|)) :
    ∫ x in a..b, |f x - chebyshevApproxPartialSum a b n f (n - l) x| ≤
      2 * (b - a) * ∑' j : ℕ, |intervalChebyshevCoeff a b f (j + (n - l + 1))| := by
  have hn1 : 1 ≤ n := hl_pos.trans hln
  obtain ⟨hI_sum, hI_le⟩ := block_summable_and_tsum_le (fun _ ↦ abs_nonneg _) hsum
    (n := n) (d := n - l) (m₀ := n - l + 1) (s := 1) (r := 0) (by omega) (by omega)
  simp only [one_mul, add_zero] at hI_sum hI_le
  have htri_int := integral_abs_sub_approx_le_add hab.le hf n (n - l)
  have hb1 : ∫ x in a..b, |f x - chebyshevPartialSum a b f (n - l) x| ≤
      (b - a) * ∑' j : ℕ, |intervalChebyshevCoeff a b f (j + (n - l + 1))| :=
    (integral_abs_sub_chebyshevPartialSum_le_tsum hab hf hsum (n - l)).trans_eq
      (congr_arg ((b - a) * ·) (tsum_congr fun _ ↦ by rw [add_assoc]))
  have hb2 := (integral_abs_chebyshevPartialSum_sub_approx_le hab.le hn1 (by omega) hf hI_sum).trans
    (mul_le_mul_of_nonneg_left hI_le (sub_nonneg.mpr hab.le))
  linarith

/-- `MeasureTheory.eLpNorm` companion to
`integral_abs_sub_chebyshevApproxPartialSum_le_two_mul_tsum`. -/
theorem toReal_eLpNorm_sub_chebyshevApproxPartialSum_le_two_mul_tsum {a b : ℝ} (hab : a < b)
    {n l : ℕ} (hl_pos : 1 ≤ l) (hln : l ≤ n) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b))
    (hsum : Summable (fun m : ℕ ↦ |intervalChebyshevCoeff a b f m|)) :
    (MeasureTheory.eLpNorm (fun x ↦ f x - chebyshevApproxPartialSum a b n f (n - l) x) 1
      (MeasureTheory.volume.restrict (Set.Icc a b))).toReal ≤
      2 * (b - a) * ∑' j : ℕ, |intervalChebyshevCoeff a b f (j + (n - l + 1))| := by
  rw [toReal_eLpNorm_sub_Icc_eq_intervalIntegral hab.le hf
    (continuous_chebyshevApproxPartialSum a b n f (n - l)).continuousOn]
  exact integral_abs_sub_chebyshevApproxPartialSum_le_two_mul_tsum hab hl_pos hln hf hsum

/-- **Combined $L^1([a, b])$ Chebyshev quadrature-approximation tail bound ($d = n + l$)**:
if $a < b$, $0 \le l < n$, $f$ is continuous on $[a, b]$, and $\sum_{m=0}^\infty |c_m| < \infty$,
then $\int_a^b |f(x) - C_{n + l, n}[f](x)|\,\mathrm{d}x \le
  3(b - a)\sum_{j=0}^\infty |c_{j + (n - l)}|$. -/
theorem integral_abs_sub_chebyshevApproxPartialSum_le_three_mul_tsum {a b : ℝ} (hab : a < b)
    {n l : ℕ} (hln : l < n) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b))
    (hsum : Summable (fun m : ℕ ↦ |intervalChebyshevCoeff a b f m|)) :
    ∫ x in a..b, |f x - chebyshevApproxPartialSum a b n f (n + l) x| ≤
      3 * (b - a) * ∑' j : ℕ, |intervalChebyshevCoeff a b f (j + (n - l))| := by
  have hn1 : 1 ≤ n := by omega
  let d : ℕ := n + l
  obtain ⟨heven_sum, heven_le⟩ := block_summable_and_tsum_le (fun _ ↦ abs_nonneg _) hsum
    (n := n) (d := d) (m₀ := n - l) (s := 2) (r := 0) (by dsimp [d]; omega) (by dsimp [d]; omega)
  obtain ⟨hodd_sum, hodd_le⟩ := block_summable_and_tsum_le (fun _ ↦ abs_nonneg _) hsum
    (n := n) (d := d) (m₀ := n - l) (s := 2) (r := 1) (by dsimp [d]; omega) (by dsimp [d]; omega)
  simp only [add_zero] at heven_sum heven_le
  let u : ℕ → ℝ := fun j ↦
    ∑ i ∈ Finset.Icc (2 * (j + 1) * n - d) (2 * (j + 1) * n + d), |intervalChebyshevCoeff a b f i|
  have hu_nn : ∀ j, 0 ≤ u j := fun _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hrange_two : ∀ N : ℕ, ∑ j ∈ Finset.range (2 * N), u j =
      (∑ q ∈ Finset.range N, u (2 * q)) + ∑ q ∈ Finset.range N, u (2 * q + 1) := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
        Finset.sum_range_succ, Finset.sum_range_succ]; ring
  have hu_part : ∀ N : ℕ, ∑ j ∈ Finset.range N, u j ≤
      2 * ∑' j : ℕ, |intervalChebyshevCoeff a b f (j + (n - l))| := fun N ↦ by
    have hsub : ∑ j ∈ Finset.range N, u j ≤ ∑ j ∈ Finset.range (2 * N), u j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ ↦ hu_nn _
    have hev_part := heven_sum.sum_le_tsum (Finset.range N) fun _ _ ↦ hu_nn _
    have hod_part := hodd_sum.sum_le_tsum (Finset.range N) fun _ _ ↦ hu_nn _
    rw [hrange_two N] at hsub; linarith
  have hu_sum : Summable u := summable_of_sum_range_le hu_nn hu_part
  have hu_tsum_le : ∑' j : ℕ, u j ≤ 2 * ∑' j : ℕ, |intervalChebyshevCoeff a b f (j + (n - l))| :=
    Real.tsum_le_of_sum_range_le hu_nn hu_part
  have htrunc_tail : ∑' j : ℕ, |intervalChebyshevCoeff a b f (j + d + 1)| ≤
      ∑' j : ℕ, |intervalChebyshevCoeff a b f (j + (n - l))| := by
    have htail_nl : Summable (fun j : ℕ ↦ |intervalChebyshevCoeff a b f (j + (n - l))|) :=
      (summable_nat_add_iff (n - l)).mpr hsum
    have hinj : Function.Injective (fun j : ℕ ↦ j + (2 * l + 1)) := fun _ _ h ↦ by
      dsimp only at h; omega
    rw [show (fun j : ℕ ↦ |intervalChebyshevCoeff a b f (j + d + 1)|) =
      fun j : ℕ ↦ |intervalChebyshevCoeff a b f ((j + (2 * l + 1)) + (n - l))| by
        ext j; congr 2; dsimp only [d]; omega]
    exact (htail_nl.comp_injective hinj).tsum_le_tsum_of_inj _ hinj
      (fun _ _ ↦ abs_nonneg _) (fun _ ↦ le_rfl) htail_nl
  have htri_int := integral_abs_sub_approx_le_add hab.le hf n d
  have hb1 := (integral_abs_sub_chebyshevPartialSum_le_tsum hab hf hsum d).trans
    (mul_le_mul_of_nonneg_left htrunc_tail (sub_nonneg.mpr hab.le))
  have hb2 := (integral_abs_chebyshevPartialSum_sub_approx_le hab.le hn1
    (by dsimp only [d]; omega) hf hu_sum).trans
    (mul_le_mul_of_nonneg_left hu_tsum_le (sub_nonneg.mpr hab.le))
  linarith

/-- `MeasureTheory.eLpNorm` companion to
`integral_abs_sub_chebyshevApproxPartialSum_le_three_mul_tsum`. -/
theorem toReal_eLpNorm_sub_chebyshevApproxPartialSum_le_three_mul_tsum {a b : ℝ} (hab : a < b)
    {n l : ℕ} (hln : l < n) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b))
    (hsum : Summable (fun m : ℕ ↦ |intervalChebyshevCoeff a b f m|)) :
    (MeasureTheory.eLpNorm (fun x ↦ f x - chebyshevApproxPartialSum a b n f (n + l) x) 1
      (MeasureTheory.volume.restrict (Set.Icc a b))).toReal ≤
      3 * (b - a) * ∑' j : ℕ, |intervalChebyshevCoeff a b f (j + (n - l))| := by
  rw [toReal_eLpNorm_sub_Icc_eq_intervalIntegral hab.le hf
    (continuous_chebyshevApproxPartialSum a b n f (n + l)).continuousOn]
  exact integral_abs_sub_chebyshevApproxPartialSum_le_three_mul_tsum hab hln hf hsum

/-! ### Discontinuity sharpness witness (`rightContSign`) -/

/-- Right-continuous sign function on $\mathbb{R}$, equal to $-1$ for $t < 0$ and $1$ for
$t \ge 0$. -/
noncomputable def rightContSign (t : ℝ) : ℝ := if t < 0 then -1 else 1

/-- Definitional formula for `Polynomial.Chebyshev.rightContSign`. -/
theorem rightContSign_def (t : ℝ) : rightContSign t = if t < 0 then -1 else 1 := by rfl

@[simp, grind =]
theorem rightContSign_of_lt_zero {t : ℝ} (ht : t < 0) : rightContSign t = -1 := by
  rw [rightContSign_def]; simp [ht]

@[simp, grind =]
theorem rightContSign_of_nonneg {t : ℝ} (ht : 0 ≤ t) : rightContSign t = 1 := by
  rw [rightContSign_def]; simp [not_lt.mpr ht]

private lemma monotone_rightContSign : Monotone rightContSign := fun _ _ ht ↦ by
  rw [rightContSign_def, rightContSign_def]; split_ifs <;> linarith

/-- `rightContSign` has bounded variation on $[-1, 1]$. -/
theorem boundedVariationOn_rightContSign : BoundedVariationOn rightContSign (Set.Icc (-1) 1) :=
  (monotone_rightContSign.monotoneOn _).boundedVariationOn (C := 1) fun t _ ↦ by
    rw [rightContSign_def]; split_ifs <;> norm_num

/-- `rightContSign` is Lebesgue integrable on $[-1, 1]$. -/
theorem integrableOn_rightContSign : IntegrableOn rightContSign (Set.Icc (-1) 1) volume :=
  monotone_rightContSign.locallyIntegrable.integrableOn_isCompact isCompact_Icc

/-- `rightContSign` is everywhere right-continuous on $\mathbb{R}$. -/
theorem continuousWithinAt_rightContSign_Ici (t : ℝ) :
    ContinuousWithinAt rightContSign (Set.Ici t) t := by
  rcases lt_or_ge t 0 with ht | ht
  · exact continuousWithinAt_const.congr_of_eventuallyEq
      (Filter.eventually_of_mem (nhdsWithin_le_nhds (Iio_mem_nhds ht))
        fun _ hs ↦ rightContSign_of_lt_zero hs) (rightContSign_of_lt_zero ht)
  · exact continuousWithinAt_const.congr
      (fun _ hs ↦ rightContSign_of_nonneg (ht.trans hs)) (rightContSign_of_nonneg ht)

/-- Every even Chebyshev cosine coefficient of `rightContSign` on $[-1, 1]$ vanishes:
$c_{2j}(\mathrm{rightContSign}) = 0$ for all $j \in \mathbb{N}$. -/
theorem intervalChebyshevCoeff_rightContSign_two_mul (j : ℕ) :
    intervalChebyshevCoeff (-1) 1 rightContSign (2 * j) = 0 := by
  rw [intervalChebyshevCoeff_eq_integral_cos]; simp_rw [affineMap_neg_one_one]
  have hf_bv : BoundedVariationOn (fun θ : ℝ ↦ rightContSign (Real.cos θ)) (Set.Icc 0 Real.pi) :=
    ne_top_of_le_ne_top boundedVariationOn_rightContSign
      (eVariationOn.comp_le_of_antitoneOn rightContSign Real.cos Real.strictAntiOn_cos.antitoneOn
        fun θ _ ↦ ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩)
  have hc_cont : Continuous (fun θ : ℝ ↦ Real.cos (((2 * j : ℕ) : ℝ) * θ)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hint_sub : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → v ≤ Real.pi → IntervalIntegrable
      (fun θ : ℝ ↦ rightContSign (Real.cos θ) * Real.cos (((2 * j : ℕ) : ℝ) * θ)) volume u v :=
    fun {u v} hu huv hv ↦ (hf_bv.intervalIntegrable
      (by rw [Set.uIcc_of_le huv]; exact Set.Icc_subset_Icc hu hv)).mul_continuousOn
      hc_cont.continuousOn
  have hpi2_pos : 0 ≤ Real.pi / 2 := by positivity
  have hpi2_le : Real.pi / 2 ≤ Real.pi := by linarith [Real.pi_pos]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hint_sub le_rfl hpi2_pos hpi2_le) (hint_sub hpi2_pos hpi2_le le_rfl)]
  have hleft : (∫ θ in (0 : ℝ)..(Real.pi / 2),
      rightContSign (Real.cos θ) * Real.cos (((2 * j : ℕ) : ℝ) * θ)) =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos (((2 * j : ℕ) : ℝ) * θ) :=
    intervalIntegral.integral_congr fun θ hθ ↦ by
      rw [Set.uIcc_of_le hpi2_pos] at hθ
      rw [rightContSign_of_nonneg (Real.cos_nonneg_of_mem_Icc
        ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩), one_mul]
  have hright : (∫ θ in (Real.pi / 2)..Real.pi,
      rightContSign (Real.cos θ) * Real.cos (((2 * j : ℕ) : ℝ) * θ)) =
      -(∫ θ in (Real.pi / 2)..Real.pi, Real.cos (((2 * j : ℕ) : ℝ) * θ)) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(by simp [ae_iff] : ∀ᵐ θ ∂volume, θ ≠ Real.pi / 2)] with θ _ hθ_mem
    rw [Set.uIoc_of_le hpi2_le] at hθ_mem
    have hcos_neg : Real.cos θ < 0 := hθ_mem.2.eq_or_lt.elim (fun h ↦ by simp [h])
      fun hlt ↦ Real.cos_neg_of_pi_div_two_lt_of_lt hθ_mem.1 (by linarith [hlt, Real.pi_pos])
    rw [rightContSign_of_lt_zero hcos_neg, neg_one_mul]
  rw [hleft, hright]
  rcases eq_or_ne j 0 with rfl | hj0
  · simp only [mul_zero, Nat.cast_zero, zero_mul, Real.cos_zero, intervalIntegral.integral_const,
      smul_eq_mul, mul_one]; ring
  · have h2j_ne : ((2 * j : ℕ) : ℝ) ≠ 0 := by positivity
    have hint_cos : ∀ u v : ℕ, ∫ θ in ((u : ℝ) * (Real.pi / 2))..((v : ℝ) * (Real.pi / 2)),
        Real.cos (((2 * j : ℕ) : ℝ) * θ) = 0 := fun u v ↦ by
      have hd : ∀ θ ∈ Set.uIcc ((u : ℝ) * (Real.pi / 2)) ((v : ℝ) * (Real.pi / 2)), HasDerivAt
          (fun s : ℝ ↦ Real.sin (((2 * j : ℕ) : ℝ) * s) / ((2 * j : ℕ) : ℝ))
          (Real.cos (((2 * j : ℕ) : ℝ) * θ)) θ := fun θ _ ↦
        (((Real.hasDerivAt_sin (((2 * j : ℕ) : ℝ) * θ)).comp θ
          (by simpa using (hasDerivAt_id θ).const_mul ((2 * j : ℕ) : ℝ))).div_const
            ((2 * j : ℕ) : ℝ)).congr_deriv (by field_simp [h2j_ne]; push_cast; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc_cont.intervalIntegrable _ _),
        show ((2 * j : ℕ) : ℝ) * ((v : ℝ) * (Real.pi / 2)) = ((j * v : ℕ) : ℝ) * Real.pi by
          push_cast; ring,
        show ((2 * j : ℕ) : ℝ) * ((u : ℝ) * (Real.pi / 2)) = ((j * u : ℕ) : ℝ) * Real.pi by
          push_cast; ring,
        Real.sin_nat_mul_pi, Real.sin_nat_mul_pi, zero_div, sub_self]
    have h01 := hint_cos 0 1; simp only [Nat.cast_zero, zero_mul, Nat.cast_one, one_mul] at h01
    have h12 := hint_cos 1 2
    rw [Nat.cast_one, one_mul, Nat.cast_ofNat, show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring]
      at h12
    rw [h01, h12]; ring

/-- With $n = 1$ quadrature node ($t_0 = \cos(\pi / 2) = 0$) and $k = 0$, the Gauss–Chebyshev
approximate coefficient of `rightContSign` on $[-1, 1]$ equals $2$, strictly disagreeing with
$c_0 + \sum_{j=1}^\infty (-1)^j (c_{2j} + c_{2j}) = 0$. -/
theorem intervalGaussChebyshevCoeff_rightContSign_one_zero :
    intervalGaussChebyshevCoeff (-1) 1 1 rightContSign 0 = 2 := by
  rw [intervalGaussChebyshevCoeff_neg_one_one, gaussChebyshevApproxCoeff_def, Fin.sum_univ_one,
    gaussChebyshevNode_def]
  simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_add, Nat.cast_one, mul_one, one_mul,
    Real.cos_pi_div_two, rightContSign_of_nonneg le_rfl, T_zero, Polynomial.eval_one]
  norm_num

/-- Sharpness witness for `integral_abs_chebyshevPartialSum_sub_approx_le`: for `rightContSign`
on $[-1, 1]$ with $n = 1$ and $d = 0$, the $L^1([-1, 1])$ error between $C_0$ and $C_{0, 1}$ is
$2$, whereas the formal aliasing tail $(1 - (-1))\sum_{j=1}^\infty |c_{2j}|$ equals $0$. -/
theorem integral_abs_chebyshevPartialSum_sub_approx_rightContSign :
    ∫ x in (-1 : ℝ)..1,
      |chebyshevPartialSum (-1) 1 rightContSign 0 x -
        chebyshevApproxPartialSum (-1) 1 1 rightContSign 0 x| = 2 := by
  have hc0 : intervalChebyshevCoeff (-1) 1 rightContSign 0 = 0 := by
    simpa using intervalChebyshevCoeff_rightContSign_two_mul 0
  have hpt : ∀ x : ℝ,
      |chebyshevPartialSum (-1) 1 rightContSign 0 x -
        chebyshevApproxPartialSum (-1) 1 1 rightContSign 0 x| = 1 := fun x ↦ by
    rw [chebyshevPartialSum_def, chebyshevApproxPartialSum_def, hc0,
      intervalGaussChebyshevCoeff_rightContSign_one_zero]; norm_num
  simp_rw [hpt, intervalIntegral.integral_const, smul_eq_mul]; norm_num

end Polynomial.Chebyshev

end
