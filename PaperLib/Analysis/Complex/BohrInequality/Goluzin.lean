/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.BohrInequality.Basic

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Complex.TaylorSeries
import TauCeti.Analysis.Complex.Conformal.Moebius

/-!
# Rogosinski Partial-Sum Subordination and Goluzin's Sharp Subdisk Area Bound

Establishes Rogosinski's partial-sum $L^2$ subordination inequality via an exact shifted-polynomial
identity, Goluzin's truncated Parseval bound, and Goluzin's sharp weighted quadratic coefficient /
subdisk area inequality on $0 \le r \le 1 / \sqrt{2}$, together with equality on
`Complex.bohrExtremal` and sharpness of the radius threshold $1 / \sqrt{2}$.

## Main declarations

* `Complex.rogosinski_partialSum_norm_sq_le`: Rogosinski's partial-sum $L^2$ subordination
  inequality $\sum_{k=1}^N |a_k(G \circ \omega)|^2 \le \sum_{k=1}^N |a_k(G)|^2$.
* `Complex.IsBoundedByOneOnDisc.sum_norm_taylorCoeffAtZero_sq_le`,
  `Complex.IsUnitDiscSelfMap.sum_norm_taylorCoeffAtZero_sq_le`: Goluzin's truncated Parseval
  inequality $\sum_{k=1}^N |a_k(f)|^2 \le (1 - |f(0)|^2)(1 - |f(0)|^{2N})$.
* `Complex.IsBoundedByOneOnDisc.tsum_mul_norm_taylorCoeffAtZero_sq_le`,
  `Complex.IsUnitDiscSelfMap.tsum_mul_norm_taylorCoeffAtZero_sq_le`,
  `Complex.IsBoundedByOneOnDisc.discSubdiskArea_div_pi_le_inv_sqrt_two`,
  `Complex.IsUnitDiscSelfMap.discSubdiskArea_div_pi_le_inv_sqrt_two`: Goluzin's sharp subdisk
  area inequality on $0 \le r \le 1 / \sqrt{2}$.
* `Complex.tsum_mul_norm_taylorCoeffAtZero_sq_bohrExtremal`,
  `Complex.exists_isUnitDiscSelfMap_discSubdiskArea_div_pi_gt`: exact evaluation on
  `Complex.bohrExtremal` and sharpness of the $1 / \sqrt{2}$ threshold via $z \mapsto z^2$.

## References

* Molla Basir Ahamed, Sujoy Majumder, Nabadwip Sarkar, Ming-Sheng Liu, *Multidimensional
  analogues of the improved Bohr's inequality*, arXiv:2512.06419 (2025) (source licensed under
  CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal NNReal Real

namespace Complex

/-! ### Section 1: Circle Integrals and Radial Parseval for Holomorphic Maps -/

section RadialParseval

private lemma taylorCoeffAtZero_eq_of_hasSum_ball {f : ℂ → ℂ} {c : ℕ → ℂ}
    (h : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun k : ℕ ↦ c k * z ^ k) (f z)) (k : ℕ) :
    taylorCoeffAtZero f k = c k := by
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ c
  have hp : HasFPowerSeriesAt f p 0 := hasFPowerSeriesAt_iff.mpr <|
    (eventually_of_mem (ball_mem_nhds 0 zero_lt_one) h).mono fun z hz ↦ by
      rw [zero_add]; exact hz.congr_fun fun n ↦ by simp [p, mul_comm]
  simpa [p, taylorCoeffAtZero_def, div_eq_inv_mul, mul_comm] using congrArg
    (fun q : FormalMultilinearSeries ℂ ℂ ℂ ↦ q.coeff k)
    (hp.analyticAt.hasFPowerSeriesAt.eq_formalMultilinearSeries hp)

private lemma taylorCoeffAtZero_sub {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) (k : ℕ) :
    taylorCoeffAtZero (fun z ↦ f z - g z) k = taylorCoeffAtZero f k - taylorCoeffAtZero g k :=
  taylorCoeffAtZero_eq_of_hasSum_ball (c := fun j ↦ taylorCoeffAtZero f j - taylorCoeffAtZero g j)
    (fun _ hz ↦ ((hasSum_taylorCoeffAtZero_mul_pow hf hz).sub
      (hasSum_taylorCoeffAtZero_mul_pow hg hz)).congr_fun fun n ↦ by ring) k

private lemma intervalIntegral_exp_int_mul_I (k : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (((k : ℤ) : ℂ) * ((θ : ℂ) * Complex.I)) =
      if k = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  split_ifs with hk
  · subst hk; simp [Complex.real_smul]
  · set c : ℂ := ((k : ℤ) : ℂ) * Complex.I
    have hc : c ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hk) Complex.I_ne_zero
    have hderiv : ∀ θ ∈ uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ)) / c)
          (Complex.exp (((k : ℤ) : ℂ) * ((θ : ℂ) * Complex.I))) θ := fun θ _ ↦
      ((((by simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul c :
        HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c θ).cexp).div_const c).congr_deriv
        (by rw [mul_div_cancel_right₀ _ hc]; congr 1; dsimp only [c]; ring))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun θ : ℝ ↦
        Complex.exp (((k : ℤ) : ℂ) * ((θ : ℂ) * Complex.I))).intervalIntegrable 0 _),
      show c * ((2 * Real.pi : ℝ) : ℂ) = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by
        dsimp only [c]; push_cast; ring, Complex.exp_int_mul_two_pi_mul_I]
    simp

private lemma intervalIntegral_holomorphic_circle_eq_zero {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (ball (0 : ℂ) 1)) (hF0 : F 0 = 0)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      F ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) = 0 := by
  let a : ℕ → ℂ := taylorCoeffAtZero F
  have ha0 : a 0 = 0 := by simp [a, hF0]
  have hsum_abs := summable_norm_taylorCoeffAtZero_mul_pow hF (by rwa [abs_of_nonneg hρ0])
  set M : ℝ := ∑' n : ℕ, ‖a n‖ * ρ ^ n
  let S : ℕ → ℝ → ℂ := fun N θ ↦
    ∑ n ∈ Finset.range N, a n * ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ n
  have hcm_norm : ∀ θ : ℝ, ‖(ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = ρ := fun θ ↦ by
    rw [norm_mul, Complex.norm_of_nonneg hρ0, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hcm_mem : ∀ θ : ℝ, (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ ball (0 : ℂ) 1 :=
    fun θ ↦ by rw [mem_ball_zero_iff, hcm_norm]; exact hρ1
  have htend : Tendsto (fun N : ℕ ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), S N θ) atTop
      (𝓝 (∫ θ in (0 : ℝ)..(2 * Real.pi),
        F ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M)
      (Eventually.of_forall fun N ↦
        (by dsimp only [S]; fun_prop : Continuous (S N)).aestronglyMeasurable)
      (Eventually.of_forall fun N ↦ Eventually.of_forall fun θ _ ↦ ?_) intervalIntegrable_const
      (Eventually.of_forall fun θ _ ↦
        (hasSum_taylorCoeffAtZero_mul_pow hF (hcm_mem θ)).tendsto_sum_nat)
    dsimp only [S]
    exact (norm_sum_le _ _).trans <|
      (Finset.sum_congr rfl fun n _ ↦ by rw [norm_mul, norm_pow, hcm_norm]).trans_le <|
        hsum_abs.sum_le_tsum (Finset.range N) fun _ _ ↦
          mul_nonneg (norm_nonneg _) (pow_nonneg hρ0 _)
  have hint_zero : ∀ N : ℕ, ∫ θ in (0 : ℝ)..(2 * Real.pi), S N θ = 0 := fun N ↦ by
    dsimp only [S]
    rw [intervalIntegral.integral_finsetSum fun _ _ ↦
      (by fun_prop : Continuous _).intervalIntegrable _ _]
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    have hterm : ∀ θ : ℝ, a n * ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ n =
        (a n * (ρ : ℂ) ^ n) *
          Complex.exp (((n : ℤ) : ℂ) * ((θ : ℂ) * Complex.I)) := fun θ ↦ by
      rw [mul_pow, ← exp_natCast_mul]; push_cast; ring
    simp_rw [hterm, intervalIntegral.integral_const_mul, intervalIntegral_exp_int_mul_I]
    rcases eq_or_ne n 0 with rfl | hn
    · simp [ha0]
    · simp [hn]
  exact tendsto_nhds_unique htend (by simp [hint_zero])

private lemma intervalIntegral_norm_sq_partialSum (a : ℕ → ℂ) (r : ℝ) (N : ℕ) :
    (2 * Real.pi)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖∑ n ∈ Finset.range N, a n * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ n‖ ^ 2 =
      ∑ n ∈ Finset.range N, ‖a n‖ ^ 2 * r ^ (2 * n) := by
  let S : ℝ → ℂ := fun θ ↦
    ∑ n ∈ Finset.range N, a n * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ n
  have hS_cont : Continuous S := by dsimp only [S]; fun_prop
  have hint_re : ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖S θ‖ ^ 2 =
      (∫ θ in (0 : ℝ)..(2 * Real.pi), S θ * conj (S θ)).re := by
    simp_rw [show ∀ θ : ℝ, ‖S θ‖ ^ 2 = (S θ * conj (S θ)).re from fun θ ↦ by
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]]
    exact Complex.reCLM.intervalIntegral_comp_comm
      ((hS_cont.mul (continuous_conj.comp hS_cont)).intervalIntegrable _ _)
  have hexpand : ∀ θ : ℝ, S θ * conj (S θ) =
      ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
        (a n * conj (a m) * (r : ℂ) ^ (n + m)) *
          Complex.exp ((((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * ((θ : ℂ) * Complex.I)) := fun θ ↦ by
    dsimp only [S]; rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hconj_cm : conj ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
        (r : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I)) := by
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
        Complex.conj_I, mul_neg]
    rw [map_mul, map_pow, hconj_cm, mul_pow, mul_pow, ← exp_natCast_mul,
      ← exp_natCast_mul]
    have hexp : Complex.exp ((n : ℂ) * ((θ : ℂ) * Complex.I)) *
        Complex.exp ((m : ℂ) * -((θ : ℂ) * Complex.I)) =
        Complex.exp ((((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * ((θ : ℂ) * Complex.I)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [← hexp, pow_add]; ring
  have hint_expand :
      ∫ θ in (0 : ℝ)..(2 * Real.pi), S θ * conj (S θ) =
        ∑ n ∈ Finset.range N,
          (a n * conj (a n) * (r : ℂ) ^ (2 * n)) * ((2 * Real.pi : ℝ) : ℂ) := by
    simp_rw [hexpand]
    rw [intervalIntegral.integral_finsetSum fun _ _ ↦
      (by fun_prop : Continuous _).intervalIntegrable _ _]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [intervalIntegral.integral_finsetSum fun _ _ ↦
      (by fun_prop : Continuous _).intervalIntegrable _ _, Finset.sum_eq_single n]
    · rw [intervalIntegral.integral_const_mul, intervalIntegral_exp_int_mul_I]; simp [two_mul]
    · intro m _ hmn
      rw [intervalIntegral.integral_const_mul, intervalIntegral_exp_int_mul_I,
        ite_eq_right (sub_ne_zero.mpr (Int.ofNat_inj.not.mpr hmn.symm)), mul_zero]
    · intro hmem; exact absurd hn hmem
  have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  change (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖S θ‖ ^ 2 = _
  rw [hint_re, hint_expand, Complex.re_sum,
    Finset.sum_congr rfl (g := fun n ↦ (2 * Real.pi) * (‖a n‖ ^ 2 * r ^ (2 * n))) fun n _ ↦ by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
        ← Complex.ofReal_mul, Complex.ofReal_re]; ring,
    ← Finset.mul_sum, inv_mul_cancel_left₀ h2pi_ne]

private lemma hasSum_norm_taylorCoeffAtZero_sq_mul_pow_interval {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun n : ℕ ↦ ‖taylorCoeffAtZero f n‖ ^ 2 * r ^ (2 * n))
      ((2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2) := by
  let a : ℕ → ℂ := taylorCoeffAtZero f
  let F : ℕ → ℝ → ℝ := fun N θ ↦
    ‖∑ n ∈ Finset.range N, a n * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ n‖ ^ 2
  have hsum_abs := summable_norm_taylorCoeffAtZero_mul_pow hf (by rwa [abs_of_nonneg hr0])
  set M : ℝ := ∑' n : ℕ, ‖a n‖ * r ^ n
  have hcm_norm : ∀ θ : ℝ, ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = r := fun θ ↦ by
    rw [norm_mul, Complex.norm_of_nonneg hr0, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hcm_mem : ∀ θ : ℝ, (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ ball (0 : ℂ) 1 :=
    fun θ ↦ by rw [mem_ball_zero_iff, hcm_norm]; exact hr1
  have htend : Tendsto (fun N : ℕ ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), F N θ) atTop
      (𝓝 (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M ^ 2)
      (Eventually.of_forall fun N ↦
        (by dsimp only [F]; fun_prop : Continuous (F N)).aestronglyMeasurable)
      (Eventually.of_forall fun N ↦ Eventually.of_forall fun θ _ ↦ ?_) intervalIntegrable_const
      (Eventually.of_forall fun θ _ ↦
        ((hasSum_taylorCoeffAtZero_mul_pow hf (hcm_mem θ)).tendsto_sum_nat.norm).pow 2)
    dsimp only [F]; rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans <|
      (Finset.sum_congr rfl fun n _ ↦ by rw [norm_mul, norm_pow, hcm_norm]).trans_le <|
        hsum_abs.sum_le_tsum (Finset.range N) fun _ _ ↦
          mul_nonneg (norm_nonneg _) (pow_nonneg hr0 _)) 2
  rw [hasSum_iff_tendsto_nat_of_nonneg fun n ↦ mul_nonneg (sq_nonneg _) (pow_nonneg hr0 _)]
  exact (htend.const_mul (2 * Real.pi)⁻¹).congr (intervalIntegral_norm_sq_partialSum a r)

end RadialParseval

/-! ### Section 2: Rogosinski Partial-Sum Subordination Inequality -/

section Rogosinski

private lemma hasFPowerSeriesOnBall_ofScalars_of_summable {c : ℕ → ℂ}
    (hc : ∀ r : ℝ, 0 ≤ r → r < 1 → Summable fun k : ℕ ↦ ‖c k‖ * r ^ k) :
    HasFPowerSeriesOnBall (FormalMultilinearSeries.ofScalars ℂ c).sum
      (FormalMultilinearSeries.ofScalars ℂ c) 0 1 := by
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ c
  have hrad : (1 : ℝ≥0∞) ≤ p.radius := by
    refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
    lift r to ℝ≥0 using ne_top_of_lt hr
    refine p.le_radius_of_summable_norm ?_
    simpa [p, FormalMultilinearSeries.ofScalars_norm] using
      hc (r : ℝ) r.val_nonneg (by exact_mod_cast hr)
  exact (p.hasFPowerSeriesOnBall (zero_lt_one.trans_le hrad)).mono zero_lt_one hrad

private lemma summable_norm_taylorCoeffAtZero_shift {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) (m : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun j : ℕ ↦ ‖taylorCoeffAtZero f (m + j)‖ * r ^ j := by
  rcases eq_or_lt_of_le hr0 with rfl | hr0_pos
  · refine summable_of_ne_finset_zero (s := {0}) fun j hj ↦ ?_
    have hj0 : j ≠ 0 := Finset.notMem_singleton.mp hj
    simp [hj0]
  · have hsh := (summable_nat_add_iff m).mpr
      (summable_norm_taylorCoeffAtZero_mul_pow hf (by rwa [abs_of_nonneg hr0]))
    have hrew : (fun j : ℕ ↦ ‖taylorCoeffAtZero f (m + j)‖ * r ^ j) =
        fun j : ℕ ↦ (r ^ m)⁻¹ * (‖taylorCoeffAtZero f (j + m)‖ * r ^ (j + m)) :=
      funext fun j ↦ by
        rw [add_comm j m, pow_add]
        field_simp [pow_ne_zero m hr0_pos.ne']
    rw [hrew]
    exact hsh.mul_left _

private lemma taylorCoeffAtZero_comp_poly_eq {G ω : ℂ → ℂ}
    (hG : DifferentiableOn ℂ G (ball (0 : ℂ) 1)) (hG0 : G 0 = 0)
    (hω : IsUnitDiscSelfMap ω) (hω0 : ω 0 = 0) (N : ℕ) :
    let P : ℂ → ℂ := fun w ↦ ∑ m ∈ Finset.Icc 1 N, taylorCoeffAtZero G m * w ^ m
    ∀ k ≤ N, taylorCoeffAtZero (P ∘ ω) k = taylorCoeffAtZero (G ∘ ω) k := by
  intro P k hkN
  let cR : ℕ → ℂ := fun j ↦ taylorCoeffAtZero G (N + 1 + j)
  let cw : ℕ → ℂ := fun j ↦ taylorCoeffAtZero ω (1 + j)
  have hpR := hasFPowerSeriesOnBall_ofScalars_of_summable
    (fun r hr0 hr1 ↦ summable_norm_taylorCoeffAtZero_shift hG (N + 1) hr0 hr1)
  have hpw := hasFPowerSeriesOnBall_ofScalars_of_summable
    (fun r hr0 hr1 ↦ summable_norm_taylorCoeffAtZero_shift hω.1 1 hr0 hr1)
  let R : ℂ → ℂ := (FormalMultilinearSeries.ofScalars ℂ cR).sum
  let wt : ℂ → ℂ := (FormalMultilinearSeries.ofScalars ℂ cw).sum
  have heball : Metric.eball (0 : ℂ) 1 = ball (0 : ℂ) 1 := by
    ext w
    rw [Metric.mem_eball, edist_dist, dist_zero_right, mem_ball_zero_iff,
      ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
  have hR_diff : DifferentiableOn ℂ R (ball (0 : ℂ) 1) :=
    heball ▸ hpR.analyticOnNhd.differentiableOn
  have hwt_diff : DifferentiableOn ℂ wt (ball (0 : ℂ) 1) :=
    heball ▸ hpw.analyticOnNhd.differentiableOn
  have hGP_fac : ∀ w ∈ ball (0 : ℂ) 1, G w - P w = w ^ (N + 1) * R w := fun w hw ↦ by
    have hGw := hasSum_taylorCoeffAtZero_mul_pow hG hw
    have hsplit := (hasSum_nat_add_iff' (f := fun j ↦ taylorCoeffAtZero G j * w ^ j) (N + 1)).mpr
      hGw
    have hIco : Finset.Ico 1 (N + 1) = Finset.Icc 1 N := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    have hfin : (∑ j ∈ Finset.range (N + 1), taylorCoeffAtZero G j * w ^ j) = P w := by
      rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos N), taylorCoeffAtZero_zero, hG0,
        pow_zero, mul_one, zero_add, hIco]
    have hRw : HasSum (fun j : ℕ ↦ cR j * w ^ j) (R w) := by
      simpa [R, cR, zero_add, smul_eq_mul, mul_comm] using hpR.hasSum (heball.symm ▸ hw)
    have hRw_mul : HasSum (fun j : ℕ ↦ taylorCoeffAtZero G (j + (N + 1)) * w ^ (j + (N + 1)))
        (w ^ (N + 1) * R w) :=
      (hRw.mul_left (w ^ (N + 1))).congr_fun fun j ↦ by
        simp [cR, pow_add, add_comm (N + 1) j]; ring
    rw [hfin] at hsplit
    exact hsplit.unique hRw_mul
  have hω_fac : ∀ z ∈ ball (0 : ℂ) 1, ω z = z * wt z := fun z hz ↦ by
    have hωz := hasSum_taylorCoeffAtZero_mul_pow hω.1 hz
    have hsplit := (hasSum_nat_add_iff' (f := fun j ↦ taylorCoeffAtZero ω j * z ^ j) 1).mpr hωz
    have hfin : (∑ j ∈ Finset.range 1, taylorCoeffAtZero ω j * z ^ j) = 0 := by simp [hω0]
    have hwtz : HasSum (fun j : ℕ ↦ cw j * z ^ j) (wt z) := by
      simpa [wt, cw, zero_add, smul_eq_mul, mul_comm] using hpw.hasSum (heball.symm ▸ hz)
    have hwtz_mul : HasSum (fun j : ℕ ↦ taylorCoeffAtZero ω (j + 1) * z ^ (j + 1))
        (z * wt z) :=
      (hwtz.mul_left z).congr_fun fun j ↦ by simp [cw, pow_add, add_comm 1 j]; ring
    rw [hfin, sub_zero] at hsplit
    exact hsplit.unique hwtz_mul
  let ψ : ℂ → ℂ := fun z ↦ wt z ^ (N + 1) * R (ω z)
  have hψ_diff : DifferentiableOn ℂ ψ (ball (0 : ℂ) 1) :=
    (hwt_diff.pow (N + 1)).mul (hR_diff.comp hω.1 hω.2)
  have hdiff_eq : ∀ z ∈ ball (0 : ℂ) 1, (G ∘ ω) z - (P ∘ ω) z = z ^ (N + 1) * ψ z :=
    fun z hz ↦ by
      dsimp only [Function.comp_apply, ψ]
      rw [hGP_fac (ω z) (hω.2 hz), hω_fac z hz, mul_pow, mul_assoc]
  have hsub_coeff : taylorCoeffAtZero (fun z ↦ (G ∘ ω) z - (P ∘ ω) z) k = 0 := by
    let csub : ℕ → ℂ := fun j ↦ if j < N + 1 then 0 else taylorCoeffAtZero ψ (j - (N + 1))
    refine (taylorCoeffAtZero_eq_of_hasSum_ball (c := csub) (fun z hz ↦ ?_) k).trans ?_
    · rw [hdiff_eq z hz]
      have hψz := (hasSum_taylorCoeffAtZero_mul_pow hψ_diff hz).mul_left (z ^ (N + 1))
      have hsh : HasSum (fun j : ℕ ↦ csub (j + (N + 1)) * z ^ (j + (N + 1)))
          (z ^ (N + 1) * ψ z) :=
        hψz.congr_fun fun j ↦ by
          simp only [csub, show ¬ (j + (N + 1) < N + 1) by omega, ↓reduceIte, Nat.add_sub_cancel]
          rw [pow_add]; ring
      have hzero_fin : ∑ x ∈ Finset.range (N + 1), csub x * z ^ x = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by
          have hx' : x < N + 1 := Finset.mem_range.mp hx
          dsimp only [csub]
          split_ifs
          exact zero_mul _
      refine (hasSum_nat_add_iff' (N + 1)).mp ?_
      rwa [hzero_fin, sub_zero]
    · dsimp only [csub]
      split_ifs
      · rfl
      · omega
  have hP_diff : DifferentiableOn ℂ (P ∘ ω) (ball (0 : ℂ) 1) := by
    have hP_ent : Differentiable ℂ P := by
      dsimp only [P]
      exact Differentiable.fun_sum fun m _ ↦ (differentiable_id.pow m).const_mul _
    exact hP_ent.differentiableOn.comp hω.1 hω.2
  have hGω_diff : DifferentiableOn ℂ (G ∘ ω) (ball (0 : ℂ) 1) := hG.comp hω.1 hω.2
  rw [taylorCoeffAtZero_sub hGω_diff hP_diff] at hsub_coeff
  exact (sub_eq_zero.mp hsub_coeff).symm

private lemma rogosinski_poly_identity (d : ℕ → ℂ) (N : ℕ) (w : ℂ) :
    let P : ℂ → ℂ := fun u ↦ ∑ k ∈ Finset.Icc 1 N, d k * u ^ k
    let S : ℕ → ℂ → ℂ := fun j u ↦ ∑ k ∈ Finset.Icc j N, d k * u ^ (k - j)
    let Q : ℂ → ℂ := fun u ↦ ∑ j ∈ Finset.Icc 1 (N - 1), conj (d j) * (u * S (j + 1) u)
    ‖P w‖ ^ 2 + (1 - ‖w‖ ^ 2) * ∑ j ∈ Finset.Icc 1 N, ‖S j w‖ ^ 2 =
      (∑ k ∈ Finset.Icc 1 N, ‖d k‖ ^ 2) + 2 * (Q w).re := by
  intro P S Q
  rcases eq_or_ne N 0 with rfl | hN
  · simp [P, S, Q]
  have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN
  have hPS : P w = w * S 1 w := by
    dsimp only [P, S]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    rw [mul_left_comm, ← pow_succ', Nat.sub_add_cancel hk1]
  have hS_rec : ∀ j ∈ Finset.Icc 1 N, S j w = d j + w * S (j + 1) w := fun j hj ↦ by
    have hjN : j ≤ N := (Finset.mem_Icc.mp hj).2
    have hIcc_step : Finset.Icc j N = insert j (Finset.Icc (j + 1) N) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    dsimp only [S]
    rw [hIcc_step, Finset.sum_insert (by simp), Nat.sub_self, pow_zero, mul_one, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hjk : j + 1 ≤ k := (Finset.mem_Icc.mp hk).1
    rw [mul_left_comm, ← pow_succ', show k - (j + 1) + 1 = k - j by omega]
  have hstep : ∀ j ∈ Finset.Icc 1 N,
      ‖S j w‖ ^ 2 - ‖w‖ ^ 2 * ‖S (j + 1) w‖ ^ 2 =
        ‖d j‖ ^ 2 + 2 * (conj (d j) * (w * S (j + 1) w)).re := fun j hj ↦ by
    rw [hS_rec j hj, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_add,
      Complex.normSq_mul, mul_re, conj_re, conj_im]
    simp only [Complex.normSq_apply, mul_re, conj_re, conj_im]
    ring
  have hSN1 : S (N + 1) w = 0 := by simp [S]
  have hQ_eq : ∑ j ∈ Finset.Icc 1 N, (conj (d j) * (w * S (j + 1) w)).re = (Q w).re := by
    have hIcc_split : Finset.Icc 1 N = insert N (Finset.Icc 1 (N - 1)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hN_not_mem : N ∉ Finset.Icc 1 (N - 1) := by simp; omega
    rw [hIcc_split, Finset.sum_insert hN_not_mem, hSN1, mul_zero, mul_zero, zero_re, zero_add,
      Complex.re_sum]
  have hsum_rhs : ∑ j ∈ Finset.Icc 1 N, (‖S j w‖ ^ 2 - ‖w‖ ^ 2 * ‖S (j + 1) w‖ ^ 2) =
      (∑ k ∈ Finset.Icc 1 N, ‖d k‖ ^ 2) + 2 * (Q w).re := by
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ← Finset.mul_sum, hQ_eq]
  have htelesc : ∑ j ∈ Finset.Icc 1 N, (‖S j w‖ ^ 2 - ‖w‖ ^ 2 * ‖S (j + 1) w‖ ^ 2) =
      ‖P w‖ ^ 2 + (1 - ‖w‖ ^ 2) * ∑ j ∈ Finset.Icc 1 N, ‖S j w‖ ^ 2 := by
    have hIcc1 : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hIccN : Finset.Icc 1 N = insert N (Finset.Icc 1 (N - 1)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hshift : ∑ j ∈ Finset.Icc 1 N, ‖S (j + 1) w‖ ^ 2 = ∑ j ∈ Finset.Icc 2 N, ‖S j w‖ ^ 2 := by
      rw [hIccN, Finset.sum_insert (by simp; omega), hSN1, norm_zero, zero_pow two_ne_zero,
        zero_add]
      refine Finset.sum_bij' (fun j _ ↦ j + 1) (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
      · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
      · intro j _; omega
      · intro j hj; simp only [Finset.mem_Icc] at hj; omega
      · intro _ _; rfl
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hshift, hIcc1,
      Finset.sum_insert (by simp)]
    rw [hPS, norm_mul, mul_pow]
    ring
  rw [← htelesc, hsum_rhs]

/-- **Rogosinski's partial-sum $L^2$ subordination inequality**: if $G$ is holomorphic on
`Metric.ball (0 : ℂ) 1` with $G(0) = 0$ and $\omega$ is holomorphic on `Metric.ball (0 : ℂ) 1`
with $|\omega(z)| \le 1$ on the unit disc and $\omega(0) = 0$, then for every $N \in \mathbb{N}$,
$\sum_{k=1}^N |a_k(G \circ \omega)|^2 \le \sum_{k=1}^N |a_k(G)|^2$. -/
theorem rogosinski_partialSum_norm_sq_le {G ω : ℂ → ℂ}
    (hG : DifferentiableOn ℂ G (ball (0 : ℂ) 1)) (hG0 : G 0 = 0)
    (hω : IsBoundedByOneOnDisc ω) (hω0 : ω 0 = 0) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, ‖taylorCoeffAtZero (G ∘ ω) k‖ ^ 2 ≤
      ∑ k ∈ Finset.Icc 1 N, ‖taylorCoeffAtZero G k‖ ^ 2 := by
  have hω_self : IsUnitDiscSelfMap ω :=
    hω.isUnitDiscSelfMap_or_eqOn_const.resolve_right fun h ↦ by simp [hω0] at h
  let d : ℕ → ℂ := taylorCoeffAtZero G
  let P : ℂ → ℂ := fun u ↦ ∑ k ∈ Finset.Icc 1 N, d k * u ^ k
  let S : ℕ → ℂ → ℂ := fun j u ↦ ∑ k ∈ Finset.Icc j N, d k * u ^ (k - j)
  let Q : ℂ → ℂ := fun u ↦ ∑ j ∈ Finset.Icc 1 (N - 1), conj (d j) * (u * S (j + 1) u)
  have hP_ent : Differentiable ℂ P := by
    dsimp only [P]
    exact Differentiable.fun_sum fun k _ ↦ (differentiable_id.pow k).const_mul _
  have hS_ent : ∀ j, Differentiable ℂ (S j) := fun j ↦ by
    dsimp only [S]
    exact Differentiable.fun_sum fun k _ ↦ (differentiable_id.pow (k - j)).const_mul _
  have hQ_ent : Differentiable ℂ Q := by
    dsimp only [Q]
    exact Differentiable.fun_sum fun j _ ↦
      (differentiable_id.mul (hS_ent (j + 1))).const_mul _
  have hQ0 : Q 0 = 0 := by simp [Q]
  have hPω_diff : DifferentiableOn ℂ (P ∘ ω) (ball (0 : ℂ) 1) :=
    hP_ent.differentiableOn.comp hω_self.1 hω_self.2
  have hQω_diff : DifferentiableOn ℂ (Q ∘ ω) (ball (0 : ℂ) 1) :=
    hQ_ent.differentiableOn.comp hω_self.1 hω_self.2
  have hQω0 : (Q ∘ ω) 0 = 0 := by simp [Function.comp_apply, hω0, hQ0]
  have hρ_le : ∀ ρ ∈ Ioo (0 : ℝ) 1,
      ∑ k ∈ Finset.Icc 1 N, ‖taylorCoeffAtZero (G ∘ ω) k‖ ^ 2 * ρ ^ (2 * k) ≤
        ∑ k ∈ Finset.Icc 1 N, ‖d k‖ ^ 2 := by
    rintro ρ ⟨hρ0, hρ1⟩
    have hpt : ∀ θ : ℝ,
        ‖(P ∘ ω) ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 ≤
          (∑ k ∈ Finset.Icc 1 N, ‖d k‖ ^ 2) +
            2 * ((Q ∘ ω) ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re := fun θ ↦ by
      have hz_mem : (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hρ0.le,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hρ1
      have hω_lt : ‖ω ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ < 1 :=
        hω_self.norm_lt_one hz_mem
      have hnonneg : 0 ≤ (1 - ‖ω ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2) *
          ∑ j ∈ Finset.Icc 1 N,
            ‖S j (ω ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))‖ ^ 2 :=
        mul_nonneg (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) hω_lt.le))
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hid := rogosinski_poly_identity d N (ω ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
      dsimp only [Function.comp_apply]
      linarith
    have hc1 : Continuous fun θ : ℝ ↦
        ‖(P ∘ ω) ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 :=
      ((hPω_diff.continuousOn.comp_continuous (by fun_prop) fun θ ↦ by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hρ0.le,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hρ1).norm).pow 2
    have hc_re : Continuous fun θ : ℝ ↦
        ((Q ∘ ω) ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re :=
      Complex.continuous_re.comp (hQω_diff.continuousOn.comp_continuous (by fun_prop) fun θ ↦ by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hρ0.le,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hρ1)
    have hc2 : Continuous fun θ : ℝ ↦ (∑ k ∈ Finset.Icc 1 N, ‖d k‖ ^ 2) +
        2 * ((Q ∘ ω) ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re :=
      continuous_const.add (continuous_const.mul hc_re)
    have hint_mono := intervalIntegral.integral_mono_on (μ := volume) Real.two_pi_pos.le
      (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _) fun θ _ ↦ hpt θ
    have hint_Q_c : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (Q ∘ ω) ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) = 0 :=
      intervalIntegral_holomorphic_circle_eq_zero hQω_diff hQω0 hρ0.le hρ1
    have hint_Q : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((Q ∘ ω) ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re = 0 := by
      have hc_Q : Continuous fun θ : ℝ ↦
          (Q ∘ ω) ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :=
        hQω_diff.continuousOn.comp_continuous (by fun_prop) fun θ ↦ by
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hρ0.le,
            Complex.norm_exp_ofReal_mul_I, mul_one]
          exact hρ1
      have hcomm := Complex.reCLM.intervalIntegral_comp_comm
        (hc_Q.intervalIntegrable (μ := volume) 0 (2 * Real.pi))
      change (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((Q ∘ ω) ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re) =
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          (Q ∘ ω) ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re at hcomm
      rw [hcomm, hint_Q_c, Complex.zero_re]
    have hint_rhs : (2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ((∑ k ∈ Finset.Icc 1 N, ‖d k‖ ^ 2) +
            2 * ((Q ∘ ω) ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re) =
        ∑ k ∈ Finset.Icc 1 N, ‖d k‖ ^ 2 := by
      rw [intervalIntegral.integral_add (intervalIntegrable_const (μ := volume))
          ((hc_re.const_mul 2).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, hint_Q, mul_zero, add_zero,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul]
    have hparse := hasSum_norm_taylorCoeffAtZero_sq_mul_pow_interval hPω_diff hρ0.le hρ1
    have htsum_le : (2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖(P ∘ ω) ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 ≤
        ∑ k ∈ Finset.Icc 1 N, ‖d k‖ ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hint_mono (inv_nonneg.mpr Real.two_pi_pos.le)
      linarith
    have hfin_le : ∑ k ∈ Finset.Icc 1 N, ‖taylorCoeffAtZero (P ∘ ω) k‖ ^ 2 * ρ ^ (2 * k) ≤
        ∑' k : ℕ, ‖taylorCoeffAtZero (P ∘ ω) k‖ ^ 2 * ρ ^ (2 * k) :=
      hparse.summable.sum_le_tsum _ fun _ _ ↦ mul_nonneg (sq_nonneg _) (pow_nonneg hρ0.le _)
    have hcongr_sum :
        ∑ k ∈ Finset.Icc 1 N, ‖taylorCoeffAtZero (G ∘ ω) k‖ ^ 2 * ρ ^ (2 * k) =
          ∑ k ∈ Finset.Icc 1 N, ‖taylorCoeffAtZero (P ∘ ω) k‖ ^ 2 * ρ ^ (2 * k) :=
      Finset.sum_congr rfl fun k hk ↦ by
        rw [taylorCoeffAtZero_comp_poly_eq hG hG0 hω_self hω0 N k (Finset.mem_Icc.mp hk).2]
    rw [hcongr_sum]
    linarith [hparse.tsum_eq]
  have hcont : Continuous fun ρ : ℝ ↦
      ∑ k ∈ Finset.Icc 1 N, ‖taylorCoeffAtZero (G ∘ ω) k‖ ^ 2 * ρ ^ (2 * k) := by fun_prop
  have hval : (∑ k ∈ Finset.Icc 1 N, ‖taylorCoeffAtZero (G ∘ ω) k‖ ^ 2 * (1 : ℝ) ^ (2 * k)) =
      ∑ k ∈ Finset.Icc 1 N, ‖taylorCoeffAtZero (G ∘ ω) k‖ ^ 2 := by simp
  have hneBot : (𝓝[<] (1 : ℝ)).NeBot := nhdsLT_neBot (1 : ℝ)
  exact le_of_tendsto (hval ▸ hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) hρ_le)

end Rogosinski

/-! ### Section 3: Goluzin's Truncated Parseval and Subdisk Area Inequalities -/

section GoluzinBounds

/-- **Goluzin's truncated Parseval inequality** for `IsBoundedByOneOnDisc`: for every `N : ℕ`,
$\sum_{k=1}^N |a_k(f)|^2 \le (1 - |f(0)|^2)(1 - |f(0)|^{2N})$. -/
theorem IsBoundedByOneOnDisc.sum_norm_taylorCoeffAtZero_sq_le {f : ℂ → ℂ}
    (hf : IsBoundedByOneOnDisc f) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, ‖taylorCoeffAtZero f k‖ ^ 2 ≤
      (1 - ‖f 0‖ ^ 2) * (1 - ‖f 0‖ ^ (2 * N)) := by
  rcases eq_or_lt_of_le hf.norm_apply_zero_le_one with hf1 | ha0
  · have hs0 : ∑ k ∈ Finset.Icc 1 N, ‖taylorCoeffAtZero f k‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        simp [hf.taylorCoeffAtZero_eq_zero_of_norm_zero_eq_one hf1 (Finset.mem_Icc.mp hk).1]
    rw [hs0, hf1]
    norm_num
  have hself : IsUnitDiscSelfMap f :=
    hf.isUnitDiscSelfMap_or_eqOn_const.resolve_right fun h ↦ ha0.ne h.1
  set a₀ : ℂ := f 0
  let ω : ℂ → ℂ := fun z ↦ (f z - a₀) / (1 - conj a₀ * f z)
  have hω : IsUnitDiscSelfMap ω :=
    ⟨(TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one ha0).comp hself.1 hself.2,
      (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ha0).comp hself.2⟩
  have hω0 : ω 0 = 0 := by simp [ω, a₀]
  let c : ℝ := 1 - ‖a₀‖ ^ 2
  have hc_pos : 0 < c := sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) ha0 two_ne_zero)
  let G : ℂ → ℂ := fun w ↦ (c : ℂ) * w / (1 + conj a₀ * w)
  have hG_diff : DifferentiableOn ℂ G (ball (0 : ℂ) 1) := by
    refine ((differentiableOn_const _).mul differentiableOn_id).div
      ((differentiableOn_const _).add ((differentiableOn_const _).mul differentiableOn_id))
      fun w hw ↦ ?_
    simpa [map_neg, neg_mul, sub_neg_eq_add] using
      TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
        (mem_ball_zero_iff.mp hw).le (w := -a₀) (by simpa using ha0)
  have hG0 : G 0 = 0 := by simp [G]
  have hG_eq : EqOn (G ∘ ω) (fun z ↦ f z - a₀) (ball (0 : ℂ) 1) := fun z hz ↦ by
    dsimp only [Function.comp_apply, G]
    have hinv : (ω z + a₀) / (1 + conj a₀ * ω z) = f z := by
      simpa [ω, map_neg, neg_mul, sub_neg_eq_add] using
        TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one ha0 (hself.2 hz)
    have hden : 1 + conj a₀ * ω z ≠ 0 := by
      simpa [map_neg, neg_mul, sub_neg_eq_add] using
        TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
          (mem_ball_zero_iff.mp (hω.2 hz)).le (w := -a₀) (by simpa using ha0)
    have hc_eq : (c : ℂ) = 1 - a₀ * conj a₀ := by
      rw [Complex.mul_conj', Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow]
    rw [hc_eq, ← hinv]
    field_simp [hden]
    ring
  have hG_coeff : ∀ k : ℕ, 1 ≤ k →
      taylorCoeffAtZero G k = (c : ℂ) * (-conj a₀) ^ (k - 1) := fun k hk ↦ by
    let g : ℕ → ℂ := fun n ↦ match n with
      | 0 => 0
      | m + 1 => (c : ℂ) * (-conj a₀) ^ m
    refine (taylorCoeffAtZero_eq_of_hasSum_ball (c := g) (fun w hw ↦ ?_) k).trans ?_
    · have hnorm_lt : ‖-conj a₀ * w‖ < 1 := by
        rw [norm_mul, norm_neg, norm_conj]
        exact (mul_le_of_le_one_right (norm_nonneg _) (mem_ball_zero_iff.mp hw).le).trans_lt ha0
      have hgeom : HasSum (fun m : ℕ ↦ g (m + 1) * w ^ (m + 1)) (G w) := by
        have hgs := (hasSum_geometric_of_norm_lt_one hnorm_lt).mul_left ((c : ℂ) * w)
        have hval : (c : ℂ) * w * (1 - (-conj a₀ * w))⁻¹ = G w := by
          simp only [G, div_eq_mul_inv, neg_mul, sub_neg_eq_add]
        rw [hval] at hgs
        refine hgs.congr_fun fun m ↦ ?_
        dsimp only [g]
        rw [mul_pow, pow_succ]
        ring
      exact (hasSum_nat_add_iff' (f := fun n ↦ g n * w ^ n) 1).mp
        (by simpa [g, Finset.sum_range_one] using hgeom)
    · cases k with
      | zero => omega
      | succ m => rfl
  have hrog := rogosinski_partialSum_norm_sq_le hG_diff hG0 hω.isBoundedByOneOnDisc hω0 N
  have hlhs : ∑ k ∈ Finset.Icc 1 N, ‖taylorCoeffAtZero (G ∘ ω) k‖ ^ 2 =
      ∑ k ∈ Finset.Icc 1 N, ‖taylorCoeffAtZero f k‖ ^ 2 := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    rw [taylorCoeffAtZero_congr hG_eq k,
      taylorCoeffAtZero_sub hself.1 (differentiableOn_const a₀) k,
      taylorCoeffAtZero_const _ k, ite_eq_right (by omega), sub_zero]
  have hrhs : ∑ k ∈ Finset.Icc 1 N, ‖taylorCoeffAtZero G k‖ ^ 2 =
      (1 - ‖f 0‖ ^ 2) * (1 - ‖f 0‖ ^ (2 * N)) := by
    have hterm : ∀ k ∈ Finset.Icc 1 N,
        ‖taylorCoeffAtZero G k‖ ^ 2 = c ^ 2 * (‖a₀‖ ^ 2) ^ (k - 1) := fun k hk ↦ by
      rw [hG_coeff k (Finset.mem_Icc.mp hk).1, norm_mul, norm_pow, norm_neg, norm_conj,
        Complex.norm_of_nonneg hc_pos.le, mul_pow, ← pow_mul, mul_comm (k - 1) 2, pow_mul]
    rw [Finset.sum_congr rfl hterm]
    have hbij : ∑ k ∈ Finset.Icc 1 N, c ^ 2 * (‖a₀‖ ^ 2) ^ (k - 1) =
        c ^ 2 * ∑ j ∈ Finset.range N, (‖a₀‖ ^ 2) ^ j := by
      rw [← Finset.mul_sum]
      congr 1
      refine Finset.sum_bij' (fun k _ ↦ k - 1) (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
      · intro j hj; simp only [Finset.mem_range, Finset.mem_Icc] at hj ⊢; omega
      · intro k hk; simp only [Finset.mem_Icc] at hk; omega
      · intro j _; omega
      · intro _ _; rfl
    rw [hbij]
    have hgeom := geom_sum_mul (‖a₀‖ ^ 2) N
    rw [← pow_mul] at hgeom
    have hmul : (∑ j ∈ Finset.range N, (‖a₀‖ ^ 2) ^ j) * c = 1 - ‖a₀‖ ^ (2 * N) := by
      dsimp only [c]; linarith
    calc c ^ 2 * ∑ j ∈ Finset.range N, (‖a₀‖ ^ 2) ^ j
        = c * ((∑ j ∈ Finset.range N, (‖a₀‖ ^ 2) ^ j) * c) := by ring
      _ = c * (1 - ‖a₀‖ ^ (2 * N)) := by rw [hmul]
      _ = (1 - ‖f 0‖ ^ 2) * (1 - ‖f 0‖ ^ (2 * N)) := rfl
  rw [hlhs, hrhs] at hrog
  exact hrog

/-- **Goluzin's truncated Parseval inequality** for `IsUnitDiscSelfMap`. -/
theorem IsUnitDiscSelfMap.sum_norm_taylorCoeffAtZero_sq_le {f : ℂ → ℂ}
    (hf : IsUnitDiscSelfMap f) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, ‖taylorCoeffAtZero f k‖ ^ 2 ≤
      (1 - ‖f 0‖ ^ 2) * (1 - ‖f 0‖ ^ (2 * N)) :=
  hf.isBoundedByOneOnDisc.sum_norm_taylorCoeffAtZero_sq_le N

private lemma abel_summation_by_parts (μ x : ℕ → ℝ) (M : ℕ) :
    let A : ℕ → ℝ := fun k ↦ ∑ j ∈ Finset.Icc 1 k, x j
    ∑ k ∈ Finset.Icc 1 M, μ k * x k =
      (∑ k ∈ Finset.Ico 1 M, (μ k - μ (k + 1)) * A k) + μ M * A M := by
  intro A
  induction M with
  | zero => simp [A]
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | hm
    · simp [A]
    have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
    have hIcc_s : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hIco_s : Finset.Ico 1 (m + 1) = insert m (Finset.Ico 1 m) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hIcc_s, Finset.sum_insert (by simp), ih, hIco_s, Finset.sum_insert (by simp)]
    have hAm : A (m + 1) = A m + x (m + 1) := by
      dsimp only [A]
      rw [hIcc_s, Finset.sum_insert (by simp), add_comm]
    rw [hAm]
    ring

private lemma tsum_succ_mul_pow_mul_geom {a r : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * r ^ (2 * (k + 1)) * ((1 - a ^ 2) ^ 2 * (a ^ 2) ^ k) =
      r ^ 2 * (1 - a ^ 2) ^ 2 / (1 - a ^ 2 * r ^ 2) ^ 2 := by
  have har2_lt : ‖a ^ 2 * r ^ 2‖ < 1 := by
    rw [Real.norm_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_right (sq_nonneg a) (pow_lt_one₀ hr0 hr1 two_ne_zero).le).trans_lt
      (pow_lt_one₀ ha0 ha1 two_ne_zero)
  have hrew :
      (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * r ^ (2 * (k + 1)) * ((1 - a ^ 2) ^ 2 * (a ^ 2) ^ k)) =
        fun k : ℕ ↦ (r ^ 2 * (1 - a ^ 2) ^ 2) * ((k + 1).choose 1 * (a ^ 2 * r ^ 2) ^ k) :=
    funext fun k ↦ by
      simp only [Nat.choose_one_right, Nat.cast_add, Nat.cast_one]
      rw [mul_add, mul_one, pow_add, pow_mul r 2 k, mul_pow]
      ring
  rw [hrew, tsum_mul_left, tsum_choose_mul_geometric_of_norm_lt_one 1 har2_lt, mul_one_div]

/-- **Goluzin's sharp weighted quadratic coefficient inequality**: for every
`IsBoundedByOneOnDisc f` and every $0 \le r \le 1 / \sqrt{2}$,
$\sum_{k=0}^\infty k |a_k(f)|^2 r^{2k} \le r^2 (1 - |f(0)|^2)^2 / (1 - |f(0)|^2 r^2)^2$. -/
theorem IsBoundedByOneOnDisc.tsum_mul_norm_taylorCoeffAtZero_sq_le {f : ℂ → ℂ}
    (hf : IsBoundedByOneOnDisc f) {r : ℝ} (hr0 : 0 ≤ r) (hr2 : r ≤ 1 / Real.sqrt 2) :
    ∑' k : ℕ, (k : ℝ) * ‖taylorCoeffAtZero f k‖ ^ 2 * r ^ (2 * k) ≤
      r ^ 2 * (1 - ‖f 0‖ ^ 2) ^ 2 / (1 - ‖f 0‖ ^ 2 * r ^ 2) ^ 2 := by
  rcases eq_or_lt_of_le hr0 with rfl | hr0_pos
  · simp [show ∀ k : ℕ, (k : ℝ) * ‖taylorCoeffAtZero f k‖ ^ 2 * (0 : ℝ) ^ (2 * k) = 0 from
      fun k ↦ by cases k <;> simp]
  have hsq2_gt : (1 : ℝ) < Real.sqrt 2 :=
    (Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one (by norm_num : (1 : ℝ) < 2))
  have hr1 : r < 1 := hr2.trans_lt ((div_lt_one (by positivity)).mpr hsq2_gt)
  have hr2_sq : r ^ 2 ≤ 1 / 2 := by
    refine (pow_le_pow_left₀ hr0 hr2 2).trans_eq ?_
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  rcases eq_or_lt_of_le hf.norm_apply_zero_le_one with hf1 | ha0
  · have hzero : ∀ k : ℕ, (k : ℝ) * ‖taylorCoeffAtZero f k‖ ^ 2 * r ^ (2 * k) = 0 := fun k ↦ by
      rcases k with _ | k
      · simp
      · simp [hf.taylorCoeffAtZero_eq_zero_of_norm_zero_eq_one hf1 (by omega : 1 ≤ k + 1)]
    simp [hzero, hf1]
  let μ : ℕ → ℝ := fun k ↦ (k : ℝ) * r ^ (2 * k)
  let x : ℕ → ℝ := fun k ↦ ‖taylorCoeffAtZero f k‖ ^ 2
  let y : ℕ → ℝ := fun k ↦ (1 - ‖f 0‖ ^ 2) ^ 2 * (‖f 0‖ ^ 2) ^ (k - 1)
  have hμ_nonneg : ∀ k : ℕ, 0 ≤ μ k := fun k ↦ by dsimp [μ]; positivity
  have hμ_anti : ∀ k : ℕ, 1 ≤ k → μ (k + 1) ≤ μ k := fun k hk ↦ by
    dsimp [μ]
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_add,
      show ((k + 1 : ℕ) : ℝ) = k + 1 by push_cast; rfl]
    have hdiff : (k : ℝ) * r ^ (2 * k) - (k + 1 : ℝ) * (r ^ (2 * k) * r ^ 2) =
        r ^ (2 * k) * ((k : ℝ) * (1 - r ^ 2) - r ^ 2) := by ring
    have hk_r : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have h1r : 0 ≤ 1 - r ^ 2 := by linarith
    have hpos : 0 ≤ (k : ℝ) * (1 - r ^ 2) - r ^ 2 := by nlinarith
    have hpow_nn : 0 ≤ r ^ (2 * k) := pow_nonneg hr0 _
    linarith [mul_nonneg hpow_nn hpos]
  have hsum_xy : ∀ k : ℕ, (∑ j ∈ Finset.Icc 1 k, x j) ≤ ∑ j ∈ Finset.Icc 1 k, y j := fun k ↦ by
    refine (hf.sum_norm_taylorCoeffAtZero_sq_le k).trans_eq ?_
    have hy_bij : ∑ j ∈ Finset.Icc 1 k, y j =
        (1 - ‖f 0‖ ^ 2) ^ 2 * ∑ m ∈ Finset.range k, (‖f 0‖ ^ 2) ^ m := by
      dsimp only [y]; rw [← Finset.mul_sum]; congr 1
      refine Finset.sum_bij' (fun j _ ↦ j - 1) (fun m _ ↦ m + 1) ?_ ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega
      · intro m hm; simp only [Finset.mem_range, Finset.mem_Icc] at hm ⊢; omega
      · intro j hj; simp only [Finset.mem_Icc] at hj; omega
      · intro m _; omega
      · intro _ _; rfl
    rw [hy_bij]
    have hgeom := geom_sum_mul (‖f 0‖ ^ 2) k
    rw [← pow_mul] at hgeom
    have hpos : 0 < 1 - ‖f 0‖ ^ 2 := sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) ha0 two_ne_zero)
    apply mul_right_cancel₀ hpos.ne'
    calc ((1 - ‖f 0‖ ^ 2) * (1 - ‖f 0‖ ^ (2 * k))) * (1 - ‖f 0‖ ^ 2)
        = (1 - ‖f 0‖ ^ 2) ^ 2 * (1 - ‖f 0‖ ^ (2 * k)) := by ring
      _ = (1 - ‖f 0‖ ^ 2) ^ 2 * ((∑ m ∈ Finset.range k, (‖f 0‖ ^ 2) ^ m) * (1 - ‖f 0‖ ^ 2)) := by
            rw [← neg_sub (‖f 0‖ ^ (2 * k)) 1, ← hgeom]; ring
      _ = ((1 - ‖f 0‖ ^ 2) ^ 2 * ∑ m ∈ Finset.range k, (‖f 0‖ ^ 2) ^ m) * (1 - ‖f 0‖ ^ 2) := by
            ring
  have hpart_le : ∀ M : ℕ,
      ∑ k ∈ Finset.Icc 1 M, μ k * x k ≤ ∑ k ∈ Finset.Icc 1 M, μ k * y k := fun M ↦ by
    rw [abel_summation_by_parts μ x M, abel_summation_by_parts μ y M]
    refine add_le_add (Finset.sum_le_sum fun k hk ↦ ?_)
      (mul_le_mul_of_nonneg_left (hsum_xy M) (hμ_nonneg M))
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    exact mul_le_mul_of_nonneg_left (hsum_xy k) (sub_nonneg.mpr (hμ_anti k hk1))
  have hs_y : Summable fun k : ℕ ↦ μ (k + 1) * y (k + 1) := by
    have har2_lt : ‖‖f 0‖ ^ 2 * r ^ 2‖ < 1 := by
      rw [Real.norm_of_nonneg (by positivity)]
      exact (mul_le_of_le_one_right (sq_nonneg _) (pow_lt_one₀ hr0 hr1 two_ne_zero).le).trans_lt
        (pow_lt_one₀ (norm_nonneg _) ha0 two_ne_zero)
    exact ((summable_choose_mul_geometric_of_norm_lt_one 1 har2_lt).mul_left
      (r ^ 2 * (1 - ‖f 0‖ ^ 2) ^ 2)).congr fun k ↦ by
        simp only [μ, y, Nat.choose_one_right, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
        rw [mul_add, mul_one, pow_add, pow_mul r 2 k, mul_pow]
        ring
  have htsum_y : ∑' k : ℕ, μ (k + 1) * y (k + 1) =
      r ^ 2 * (1 - ‖f 0‖ ^ 2) ^ 2 / (1 - ‖f 0‖ ^ 2 * r ^ 2) ^ 2 :=
    tsum_succ_mul_pow_mul_geom (norm_nonneg _) ha0 hr0 hr1
  have hpart_bound : ∀ M : ℕ,
      ∑ k ∈ Finset.range (M + 1), (k : ℝ) * ‖taylorCoeffAtZero f k‖ ^ 2 * r ^ (2 * k) ≤
        r ^ 2 * (1 - ‖f 0‖ ^ 2) ^ 2 / (1 - ‖f 0‖ ^ 2 * r ^ 2) ^ 2 := fun M ↦ by
    have hIco : Finset.Ico 1 (M + 1) = Finset.Icc 1 M := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos M), Nat.cast_zero, zero_mul, zero_mul,
      zero_add, hIco]
    have hrew_x : ∑ k ∈ Finset.Icc 1 M, (k : ℝ) * ‖taylorCoeffAtZero f k‖ ^ 2 * r ^ (2 * k) =
        ∑ k ∈ Finset.Icc 1 M, μ k * x k :=
      Finset.sum_congr rfl fun k _ ↦ by dsimp [μ, x]; ring
    have hbij_y : ∑ k ∈ Finset.Icc 1 M, μ k * y k =
        ∑ k ∈ Finset.range M, μ (k + 1) * y (k + 1) := by
      refine Finset.sum_bij' (fun k _ ↦ k - 1) (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
      · intro k hk; simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢; omega
      · intro k hk; simp only [Finset.mem_Icc] at hk; omega
      · intro k _; omega
      · intro k hk; simp only [Finset.mem_Icc] at hk
        rw [show k - 1 + 1 = k by omega]
    have hle_tsum : ∑ k ∈ Finset.range M, μ (k + 1) * y (k + 1) ≤
        ∑' k : ℕ, μ (k + 1) * y (k + 1) :=
      hs_y.sum_le_tsum _ fun k _ ↦ mul_nonneg (hμ_nonneg _) (by dsimp [y]; positivity)
    rw [hrew_x]
    exact (hpart_le M).trans ((le_of_eq hbij_y).trans (hle_tsum.trans_eq htsum_y))
  have hs_x := summable_mul_norm_taylorCoeffAtZero_sq_mul_pow hf.1 (by rwa [abs_of_nonneg hr0])
  exact le_of_tendsto hs_x.hasSum.tendsto_sum_nat
    (Eventually.of_forall fun M ↦ by
      cases M with
      | zero => simp only [Finset.range_zero, Finset.sum_empty]; positivity
      | succ m => exact hpart_bound m)

/-- **Goluzin's sharp weighted quadratic coefficient inequality** for `IsUnitDiscSelfMap`. -/
theorem IsUnitDiscSelfMap.tsum_mul_norm_taylorCoeffAtZero_sq_le {f : ℂ → ℂ}
    (hf : IsUnitDiscSelfMap f) {r : ℝ} (hr0 : 0 ≤ r) (hr2 : r ≤ 1 / Real.sqrt 2) :
    ∑' k : ℕ, (k : ℝ) * ‖taylorCoeffAtZero f k‖ ^ 2 * r ^ (2 * k) ≤
      r ^ 2 * (1 - ‖f 0‖ ^ 2) ^ 2 / (1 - ‖f 0‖ ^ 2 * r ^ 2) ^ 2 :=
  hf.isBoundedByOneOnDisc.tsum_mul_norm_taylorCoeffAtZero_sq_le hr0 hr2

/-- **Goluzin's sharp subdisk area inequality** for `IsBoundedByOneOnDisc` on
$0 \le r \le 1 / \sqrt{2}$:
`discSubdiskArea f r / Real.pi ≤ r ^ 2 * (1 - ‖f 0‖ ^ 2) ^ 2 / (1 - ‖f 0‖ ^ 2 * r ^ 2) ^ 2`. -/
theorem IsBoundedByOneOnDisc.discSubdiskArea_div_pi_le_inv_sqrt_two {f : ℂ → ℂ}
    (hf : IsBoundedByOneOnDisc f) {r : ℝ} (hr0 : 0 ≤ r) (hr2 : r ≤ 1 / Real.sqrt 2) :
    discSubdiskArea f r / Real.pi ≤
      r ^ 2 * (1 - ‖f 0‖ ^ 2) ^ 2 / (1 - ‖f 0‖ ^ 2 * r ^ 2) ^ 2 := by
  have hsq2_gt : (1 : ℝ) < Real.sqrt 2 :=
    (Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one (by norm_num : (1 : ℝ) < 2))
  have hr1 : r < 1 := hr2.trans_lt ((div_lt_one (by positivity)).mpr hsq2_gt)
  rw [discSubdiskArea_div_pi_eq_tsum hf.1 hr0 hr1]
  exact hf.tsum_mul_norm_taylorCoeffAtZero_sq_le hr0 hr2

/-- **Goluzin's sharp subdisk area inequality** for `IsUnitDiscSelfMap` on
$0 \le r \le 1 / \sqrt{2}$. -/
theorem IsUnitDiscSelfMap.discSubdiskArea_div_pi_le_inv_sqrt_two {f : ℂ → ℂ}
    (hf : IsUnitDiscSelfMap f) {r : ℝ} (hr0 : 0 ≤ r) (hr2 : r ≤ 1 / Real.sqrt 2) :
    discSubdiskArea f r / Real.pi ≤
      r ^ 2 * (1 - ‖f 0‖ ^ 2) ^ 2 / (1 - ‖f 0‖ ^ 2 * r ^ 2) ^ 2 :=
  hf.isBoundedByOneOnDisc.discSubdiskArea_div_pi_le_inv_sqrt_two hr0 hr2

end GoluzinBounds

/-! ### Section 4: Extremal Equality and Sharpness of $1 / \sqrt{2}$ -/

section Sharpness

/-- Exact evaluation of the weighted quadratic sum on `Complex.bohrExtremal a` for `|a| < 1`
and `0 ≤ r < 1`, confirming equality in Goluzin's subdisk area inequality. -/
theorem tsum_mul_norm_taylorCoeffAtZero_sq_bohrExtremal {a : ℝ} (ha : |a| < 1) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑' k : ℕ, (k : ℝ) * ‖taylorCoeffAtZero (bohrExtremal a) k‖ ^ 2 * r ^ (2 * k) =
      r ^ 2 * (1 - a ^ 2) ^ 2 / (1 - a ^ 2 * r ^ 2) ^ 2 := by
  rw [← discSubdiskArea_div_pi_eq_tsum (isUnitDiscSelfMap_bohrExtremal ha).1 hr0 hr1]
  exact discSubdiskArea_bohrExtremal_div_pi ha hr0 hr1

/-- Sharpness of the radius threshold $1 / \sqrt{2}$ in Goluzin's subdisk area inequality:
for every $r \in (1 / \sqrt{2}, 1)$, the self-map $z \mapsto z^2$ violates the bound. -/
theorem exists_isUnitDiscSelfMap_discSubdiskArea_div_pi_gt {r : ℝ}
    (hr2 : 1 / Real.sqrt 2 < r) (hr1 : r < 1) :
    ∃ f : ℂ → ℂ, IsUnitDiscSelfMap f ∧
      r ^ 2 * (1 - ‖f 0‖ ^ 2) ^ 2 / (1 - ‖f 0‖ ^ 2 * r ^ 2) ^ 2 <
        discSubdiskArea f r / Real.pi := by
  refine ⟨fun z ↦ z ^ 2, isUnitDiscSelfMap_id.comp_pow (by norm_num), ?_⟩
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hr0 : 0 < r := (div_pos one_pos hsq2_pos).trans hr2
  have hcoeff : ∀ k : ℕ, taylorCoeffAtZero (fun z : ℂ ↦ z ^ 2) k = if k = 2 then 1 else 0 :=
    fun k ↦ taylorCoeffAtZero_eq_of_hasSum_ball (c := fun j ↦ if j = 2 then (1 : ℂ) else 0)
      (fun z _ ↦ (hasSum_ite_eq 2 (z ^ 2)).congr_fun fun j ↦ by
        split_ifs with hj <;> simp [hj]) k
  rw [discSubdiskArea_div_pi_eq_tsum
      (by fun_prop : DifferentiableOn ℂ (fun z : ℂ ↦ z ^ 2) (ball (0 : ℂ) 1)) hr0.le hr1,
    tsum_eq_single 2 (fun k hk ↦ by simp [hcoeff k, hk])]
  simp only [hcoeff 2, ↓reduceIte, norm_one, one_pow, mul_one, norm_zero, zero_pow two_ne_zero,
    sub_zero, zero_mul, div_one, Nat.cast_ofNat]
  have hr2_sq : 1 / 2 < r ^ 2 := by
    have hsq := pow_lt_pow_left₀ hr2 (by positivity) two_ne_zero
    rwa [div_pow, one_pow, Real.sq_sqrt (by norm_num)] at hsq
  have hr4_gt : r ^ 2 < 2 * r ^ 4 := by nlinarith [sq_nonneg r]
  simpa [show 2 * 2 = 4 by norm_num] using hr4_gt

end Sharpness

end Complex
