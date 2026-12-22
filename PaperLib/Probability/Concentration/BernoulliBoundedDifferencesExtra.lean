module

public import PaperLib.Probability.Concentration.BoundedDifferences
public import PaperLib.Probability.Concentration.Bennett
public import Mathlib.Probability.Distributions.SetBernoulli

import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.Tail

/-!
# Bounded Differences and Bernstein-Type Concentration on Bernoulli Products

This module establishes Warnke's (2016) variance-sensitive, Bernstein-type bounded-differences
concentration inequalities for observables on finite independent Bernoulli products `ι → Bool`
equipped with inhomogeneous product laws `Measure.pi (fun i ↦ bernoulliMeasure true false (p i))`,
together with a pushforward bridge to Mathlib's set-Bernoulli distribution `setBer(Set.univ, p)`.
All results are proved under standard Lean axioms.

1. **Single-coordinate Bernoulli Bennett MGF bound**
   (`ProbabilityTheory.integral_exp_mul_sub_bernoulliMeasure_le`): for `p : unitInterval` and
   `Y : Bool → ℝ` with `|Y true - Y false| ≤ K` (`0 ≤ K`), the centered moment-generating
   function satisfies `∫ b, exp (t * (Y b - ∫ b', Y b')) ∂bernoulliMeasure true false p ≤
   exp (p * (1 - p) * bennettPhi (t * K))` for all `t ≥ 0`.
2. **Product-space Bernoulli MGF bounds**
   (`ProbabilityTheory.HasBoundedDifferences.integral_exp_mul_sub_integral_le_bernoulli`,
   `ProbabilityTheory.HasBoundedDifferences.integral_exp_mul_sub_integral_le_bernoulli_const`):
   for `f : (ι → Bool) → ℝ` satisfying `HasBoundedDifferences f c` with `c i ≤ K` (`0 < K`),
   coordinatewise Fubini peeling yields
   `∫ x, exp (t * (f x - ∫ y, f y)) ≤ exp ((V / K ^ 2) * bennettPhi (t * K))` for all `t ≥ 0`,
   where `V = ∑ i, (p i : ℝ) * (1 - (p i : ℝ)) * c i ^ 2`.
3. **One-sided and two-sided Warnke bounded-differences tail bounds**:
   upper, lower, two-sided, and homogeneous-coordinate Bernstein-type tail bounds with denominator
   `2 * V + 2 * K * ε / 3`, including the degenerate zero-variance case `V = 0` where `f` is
   almost surely constant.
4. **Set-Bernoulli bridge**:
   pushforward identification `(Measure.pi fun _ ↦ bernoulliMeasure true false p).map
   (fun x ↦ {i | x i = true}) = setBer(Set.univ, p)` and two-sided concentration bounds for
   functions on `Set ι` and `Finset ι` under `setBer(Set.univ, p)`.
5. **Non-vacuity and sharpness witnesses**:
   a genuine inhomogeneous/homogeneous witness on `Fin 2 → Bool` (`p = 1 / 4`, `K = 1`) strictly
   improving over McDiarmid's Hoeffding variance and tail bound, a failure witness when the
   bounded-differences Lipschitz hypothesis is dropped, and a concrete `Fin 1 → Bool` witness
   demonstrating the necessity of the linear `2 * K * t / 3` regime.

## Main declarations

* `ProbabilityTheory.integral_exp_mul_sub_bernoulliMeasure_le`
* `ProbabilityTheory.HasBoundedDifferences.integral_exp_mul_sub_integral_le_bernoulli`,
  `ProbabilityTheory.HasBoundedDifferences.integral_exp_mul_sub_integral_le_bernoulli_const`
* `ProbabilityTheory.HasBoundedDifferences.measureReal_sub_integral_ge_le_bernoulli`,
  `ProbabilityTheory.HasBoundedDifferences.measureReal_sub_integral_le_neg_le_bernoulli`,
  `ProbabilityTheory.HasBoundedDifferences.measureReal_abs_sub_integral_ge_le_bernoulli`,
  `ProbabilityTheory.HasBoundedDifferences.measureReal_abs_sub_integral_ge_le_bernoulli_const`
* `ProbabilityTheory.map_setOf_bernoulliMeasure_pi`,
  `ProbabilityTheory.measureReal_abs_sub_integral_ge_le_setBernoulli_of_set`,
  `ProbabilityTheory.measureReal_abs_sub_integral_ge_le_setBernoulli`
* `ProbabilityTheory.not_bernoulliBoundedDifferences_without_lipschitz`,
  `ProbabilityTheory.exists_bernoulli_tail_gt_subgaussian_variance_bound`

## References

* L. Warnke, *On the Method of Typical Bounded Differences*, Combinatorics, Probability and
  Computing 25(2) (2016), 269–299, doi:10.1017/S0963548315000103.
* C. McDiarmid, *On the method of bounded differences*, Surveys in Combinatorics, 1989,
  Cambridge University Press, pp. 148–188, doi:10.1017/CBO9781107359949.008.
* S. Boucheron, G. Lugosi, and P. Massart, *Concentration Inequalities*, Oxford University Press,
  2013, doi:10.1093/acprof:oso/9780199535255.001.0001.
* D. P. Dubhashi and A. Panconesi, *Concentration of Measure for the Analysis of Randomized
  Algorithms*, Cambridge University Press, 2009, doi:10.1017/CBO9780511581274.
* Zur Luria, Michael Simkin, *A lower bound for the $n$-queens problem*, arXiv:2105.11431 (2021)
  (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace ProbabilityTheory

/-! ### 1. Single-Coordinate Bernoulli Bennett MGF Bound -/

section SingleCoordinate

/-- **Single-coordinate Bernoulli Bennett MGF bound.** If `Y : Bool → ℝ` satisfies
`|Y true - Y false| ≤ K` (`0 ≤ K`), then for every `p : unitInterval` and `t ≥ 0`,
`∫ b, exp (t * (Y b - ∫ b', Y b' ∂Ber(true, false, p))) ∂Ber(true, false, p) ≤
  exp ((p : ℝ) * (1 - (p : ℝ)) * bennettPhi (t * K))`. -/
theorem integral_exp_mul_sub_bernoulliMeasure_le (p : unitInterval) (Y : Bool → ℝ)
    {K : ℝ} (hK : 0 ≤ K) (hYK : |Y true - Y false| ≤ K) {t : ℝ} (ht : 0 ≤ t) :
    ∫ b, Real.exp (t * (Y b - ∫ b', Y b' ∂bernoulliMeasure true false p))
        ∂bernoulliMeasure true false p ≤
      Real.exp ((p : ℝ) * (1 - (p : ℝ)) * bennettPhi (t * K)) := by
  let μ := bernoulliMeasure true false p
  let m : ℝ := ∫ b', Y b' ∂μ
  have hm : m = (p : ℝ) * Y true + (1 - (p : ℝ)) * Y false := by
    simpa [μ, m, smul_eq_mul] using integral_bernoulliMeasure true false p Y
  let Z : Bool → ℝ := fun b ↦ Y b - m
  have hZt : Z true = (1 - (p : ℝ)) * (Y true - Y false) := by
    simp only [Z, hm]
    ring
  have hZf : Z false = -(p : ℝ) * (Y true - Y false) := by
    simp only [Z, hm]
    ring
  have hp0 : 0 ≤ (p : ℝ) := p.property.1
  have hp1 : (p : ℝ) ≤ 1 := p.property.2
  have h1p0 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr hp1
  rcases hK.eq_or_lt with rfl | hK_pos
  · have hYeq : Y true = Y false := sub_eq_zero.mp (abs_nonpos_iff.mp hYK)
    have hZ0 : ∀ b : Bool, Z b = 0 := by
      intro b
      cases b
      · simp [hZf, hYeq]
      · simp [hZt, hYeq]
    have hfun : (fun b : Bool ↦ Real.exp (t * (Y b - m))) = fun _ ↦ (1 : ℝ) := by
      funext b
      change Real.exp (t * Z b) = 1
      rw [hZ0 b, mul_zero, Real.exp_zero]
    change ∫ b, Real.exp (t * (Y b - m)) ∂μ ≤ _
    rw [hfun]
    simp [bennettPhi_zero]
  · have hZ_abs : ∀ b : Bool, |Z b| ≤ K := by
      intro b
      cases b
      · rw [hZf, abs_mul, abs_neg, abs_of_nonneg hp0]
        calc
          (p : ℝ) * |Y true - Y false| ≤ 1 * K :=
            mul_le_mul hp1 hYK (abs_nonneg _) zero_le_one
          _ = K := one_mul K
      · rw [hZt, abs_mul, abs_of_nonneg h1p0]
        calc
          (1 - (p : ℝ)) * |Y true - Y false| ≤ 1 * K :=
            mul_le_mul (by linarith) hYK (abs_nonneg _) zero_le_one
          _ = K := one_mul K
    have hZ_le : ∀ b : Bool, Z b ≤ K := fun b ↦ (le_abs_self (Z b)).trans (hZ_abs b)
    have hZ_lp : MemLp Z 2 μ :=
      MemLp.of_bound (Measurable.of_discrete.aestronglyMeasurable) K
        (ae_of_all _ fun b ↦ by simpa [Real.norm_eq_abs] using hZ_abs b)
    have hZ_mean : μ[Z] = 0 := by
      have hsub : (∫ b, Z b ∂μ) = (∫ b, Y b ∂μ) - ∫ _, m ∂μ :=
        integral_sub (integrable_bernoulliMeasure true false p Y) (integrable_const m)
      have hconst : (∫ _, m ∂μ) = m := by
        rw [integral_const, smul_eq_mul, probReal_univ, one_mul]
      change (∫ b, Z b ∂μ) = 0
      rw [hsub, hconst]
      simp [m]
    have hZ_sq : ∫ b, Z b ^ 2 ∂μ ≤ (p : ℝ) * (1 - (p : ℝ)) * K ^ 2 := by
      have hint : ∫ b, Z b ^ 2 ∂μ = (p : ℝ) * Z true ^ 2 + (1 - (p : ℝ)) * Z false ^ 2 := by
        simpa [μ, smul_eq_mul] using integral_bernoulliMeasure true false p (fun b ↦ Z b ^ 2)
      have hsq_eq : (p : ℝ) * Z true ^ 2 + (1 - (p : ℝ)) * Z false ^ 2 =
          (p : ℝ) * (1 - (p : ℝ)) * (Y true - Y false) ^ 2 := by
        rw [hZt, hZf]
        ring
      have hY_sq : (Y true - Y false) ^ 2 ≤ K ^ 2 := by
        rw [← sq_abs (Y true - Y false)]
        exact pow_le_pow_left₀ (abs_nonneg _) hYK 2
      rw [hint, hsq_eq]
      exact mul_le_mul_of_nonneg_left hY_sq (mul_nonneg hp0 h1p0)
    have hmgf := mgf_le_exp_bennettPhi_of_ae_le hZ_lp hZ_mean (ae_of_all _ hZ_le) hK_pos ht
    have hcoef_nonneg : 0 ≤ bennettPhi (t * K) / K ^ 2 :=
      div_nonneg (bennettPhi_nonneg _) (sq_nonneg _)
    have hexp_le : (bennettPhi (t * K) / K ^ 2) * ∫ b, Z b ^ 2 ∂μ ≤
        (p : ℝ) * (1 - (p : ℝ)) * bennettPhi (t * K) := by
      calc
        (bennettPhi (t * K) / K ^ 2) * ∫ b, Z b ^ 2 ∂μ
          ≤ (bennettPhi (t * K) / K ^ 2) * ((p : ℝ) * (1 - (p : ℝ)) * K ^ 2) :=
            mul_le_mul_of_nonneg_left hZ_sq hcoef_nonneg
        _ = (p : ℝ) * (1 - (p : ℝ)) * bennettPhi (t * K) := by
            field_simp [hK_pos.ne']
    exact hmgf.trans (Real.exp_le_exp.mpr hexp_le)

end SingleCoordinate

/-! ### 2. Product-Space Bernoulli MGF Bound -/

section ProductMGF

private lemma piFinSuccAbove_zero_symm_same {n : ℕ} (a : Bool) (w : Fin n → Bool) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Bool) 0).symm (a, w) 0 = a := by
  change (Fin.insertNthEquiv (fun _ : Fin (n + 1) ↦ Bool) 0 (a, w)) 0 = a
  rw [Fin.insertNthEquiv_apply, Fin.insertNth_apply_same]

private lemma piFinSuccAbove_zero_symm_succAbove {n : ℕ} (a : Bool) (w : Fin n → Bool)
    (k : Fin n) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Bool) 0).symm (a, w)
        (Fin.succAbove 0 k) = w k := by
  change (Fin.insertNthEquiv (fun _ : Fin (n + 1) ↦ Bool) 0 (a, w)) (Fin.succAbove 0 k) = w k
  rw [Fin.insertNthEquiv_apply, Fin.insertNth_apply_succAbove]

private lemma integrable_exp_mul_sub_bernoulli {ι : Type*} [Finite ι]
    {ν : Measure (ι → Bool)} [IsFiniteMeasure ν] {f : (ι → Bool) → ℝ} {c : ι → ℝ}
    (hbd : HasBoundedDifferences f c) (I t : ℝ) :
    Integrable (fun x ↦ Real.exp (t * (f x - I))) ν := by
  have : Fintype ι := Fintype.ofFinite ι
  let x₀ : ι → Bool := fun _ ↦ false
  set M : ℝ := (∑ i, c i) + |f x₀| + |I|
  refine integrable_exp_mul_of_mem_Icc (a := -M) (b := M)
    ((measurable_of_finite f).aemeasurable.sub_const I)
    (ae_of_all _ fun x ↦ abs_le.mp ((abs_sub (f x) I).trans ?_))
  linarith [hbd.abs_le_sum_add_abs x₀ x]

private lemma integral_exp_mul_centered_le_bernoulli_fin_succ {n : ℕ}
    (p : Fin (n + 1) → unitInterval) {f : (Fin (n + 1) → Bool) → ℝ} {c : Fin (n + 1) → ℝ}
    (hbd : HasBoundedDifferences f c) {K : ℝ} (hK : 0 < K) (hcK : ∀ i, c i ≤ K)
    {t : ℝ} (ht : 0 ≤ t)
    (ih : ∀ {g : (Fin n → Bool) → ℝ},
      HasBoundedDifferences g (fun j ↦ c (Fin.succAbove 0 j)) →
      ∫ w, Real.exp (t * (g w - ∫ w', g w' ∂Measure.pi
          (fun j ↦ bernoulliMeasure true false (p (Fin.succAbove 0 j)))))
          ∂Measure.pi (fun j ↦ bernoulliMeasure true false (p (Fin.succAbove 0 j))) ≤
        Real.exp (((∑ j : Fin n, (p (Fin.succAbove 0 j) : ℝ) *
          (1 - (p (Fin.succAbove 0 j) : ℝ)) * c (Fin.succAbove 0 j) ^ 2) / K ^ 2) *
          bennettPhi (t * K))) :
    ∫ x, Real.exp (t * (f x - ∫ y, f y ∂Measure.pi (fun i ↦ bernoulliMeasure true false (p i))))
        ∂Measure.pi (fun i ↦ bernoulliMeasure true false (p i)) ≤
      Real.exp (((∑ i : Fin (n + 1), (p i : ℝ) * (1 - (p i : ℝ)) * c i ^ 2) / K ^ 2) *
        bennettPhi (t * K)) := by
  let μ : Fin (n + 1) → Measure Bool := fun i ↦ bernoulliMeasure true false (p i)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Bool) 0
  let μ' : Fin n → Measure Bool := fun j ↦ μ (Fin.succAbove 0 j)
  let π' := Measure.pi μ'
  set I : ℝ := ∫ y, f y ∂Measure.pi μ with hI_def
  have hf : Measurable f := measurable_of_finite f
  have hf_prod_meas : Measurable (fun q : Bool × (Fin n → Bool) ↦ f (e.symm q)) :=
    hf.comp e.symm.measurable
  have hf_prod_int : Integrable (fun q ↦ f (e.symm q)) ((μ 0).prod π') :=
    TauCeti.integrable_pi_succ μ (hbd.integrable μ hf)
  let g : (Fin n → Bool) → ℝ := fun w ↦ ∫ a, f (e.symm (a, w)) ∂μ 0
  have hgf : I = ∫ w, g w ∂π' := by
    rw [hI_def, TauCeti.integral_pi_succ μ f, integral_prod_symm _ hf_prod_int]
  have hg_bd : HasBoundedDifferences g (fun j ↦ c (Fin.succAbove 0 j)) := by
    rw [hasBoundedDifferences_iff]
    intro j w w' hww'
    have hpt : ∀ a : Bool, |f (e.symm (a, w)) - f (e.symm (a, w'))| ≤ c (Fin.succAbove 0 j) := by
      intro a
      refine (hasBoundedDifferences_iff.mp hbd) (Fin.succAbove 0 j)
        (e.symm (a, w)) (e.symm (a, w')) fun l hl ↦ ?_
      rcases eq_or_ne l 0 with rfl | hl0
      · simp only [e, piFinSuccAbove_zero_symm_same]
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hl0
        have hkj : k ≠ j := fun h ↦ hl (congrArg (Fin.succAbove 0) h)
        simp only [e, piFinSuccAbove_zero_symm_succAbove]
        exact hww' k hkj
    have hsec_int : ∀ u : Fin n → Bool, Integrable (fun a : Bool ↦ f (e.symm (a, u))) (μ 0) :=
      fun _ ↦ integrable_bernoulliMeasure true false (p 0) _
    change |∫ a, f (e.symm (a, w)) ∂μ 0 - ∫ a, f (e.symm (a, w')) ∂μ 0| ≤ c (Fin.succAbove 0 j)
    rw [← integral_sub (hsec_int w) (hsec_int w')]
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const
        (ae_of_all (μ 0) fun a ↦ (Real.norm_eq_abs _).trans_le (hpt a))
  have hslice_osc : ∀ w : Fin n → Bool,
      |f (e.symm (true, w)) - f (e.symm (false, w))| ≤ c 0 := fun w ↦
    (hasBoundedDifferences_iff.mp hbd) 0 (e.symm (true, w)) (e.symm (false, w)) fun l hl ↦ by
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hl
      simp only [e, piFinSuccAbove_zero_symm_succAbove]
  have hc0 : 0 ≤ c 0 := hbd.nonneg 0
  have hp0_prod : 0 ≤ (p 0 : ℝ) * (1 - (p 0 : ℝ)) :=
    mul_nonneg (p 0).property.1 (sub_nonneg.mpr (p 0).property.2)
  have hphi_step :
      (p 0 : ℝ) * (1 - (p 0 : ℝ)) * bennettPhi (t * c 0) ≤
        (((p 0 : ℝ) * (1 - (p 0 : ℝ)) * c 0 ^ 2) / K ^ 2) * bennettPhi (t * K) := by
    have hben := bennettPhi_mul_le_div_sq_mul_bennettPhi hK ht (hcK 0)
    have hmul := mul_le_mul_of_nonneg_left hben hp0_prod
    refine hmul.trans_eq ?_
    ring
  have hslice : ∀ w : Fin n → Bool,
      ∫ a, Real.exp (t * (f (e.symm (a, w)) - g w)) ∂μ 0 ≤
        Real.exp ((((p 0 : ℝ) * (1 - (p 0 : ℝ)) * c 0 ^ 2) / K ^ 2) * bennettPhi (t * K)) := by
    intro w
    have h1 := integral_exp_mul_sub_bernoulliMeasure_le (p 0)
      (fun a ↦ f (e.symm (a, w))) hc0 (hslice_osc w) ht
    exact h1.trans (Real.exp_le_exp.mpr hphi_step)
  have hpoint : ∀ w : Fin n → Bool,
      ∫ a, Real.exp (t * (f (e.symm (a, w)) - I)) ∂μ 0 ≤
        Real.exp ((((p 0 : ℝ) * (1 - (p 0 : ℝ)) * c 0 ^ 2) / K ^ 2) * bennettPhi (t * K)) *
          Real.exp (t * (g w - I)) := by
    intro w
    have hsplit : (fun a ↦ Real.exp (t * (f (e.symm (a, w)) - I))) =
        fun a ↦ Real.exp (t * (f (e.symm (a, w)) - g w)) * Real.exp (t * (g w - I)) := by
      funext a
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hsplit, integral_mul_const]
    exact mul_le_mul_of_nonneg_right (hslice w) (Real.exp_nonneg _)
  have hexp_prod_int :
      Integrable (fun q ↦ Real.exp (t * (f (e.symm q) - I))) ((μ 0).prod π') :=
    TauCeti.integrable_pi_succ μ (integrable_exp_mul_sub_bernoulli hbd I t)
  have hR_int :
      Integrable (fun w ↦
        Real.exp ((((p 0 : ℝ) * (1 - (p 0 : ℝ)) * c 0 ^ 2) / K ^ 2) * bennettPhi (t * K)) *
          Real.exp (t * (g w - I))) π' :=
    (integrable_exp_mul_sub_bernoulli hg_bd I t).const_mul _
  have hL_meas :
      Measurable (fun w ↦ ∫ a, Real.exp (t * (f (e.symm (a, w)) - I)) ∂μ 0) :=
    (((hf_prod_meas.sub_const I).const_mul t).exp).stronglyMeasurable.integral_prod_left
      |>.measurable
  have hL_int :
      Integrable (fun w ↦ ∫ a, Real.exp (t * (f (e.symm (a, w)) - I)) ∂μ 0) π' := by
    refine hR_int.mono' hL_meas.aestronglyMeasurable (ae_of_all _ fun w ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ Real.exp_nonneg _)]
    exact hpoint w
  change ∫ x, Real.exp (t * (f x - I)) ∂Measure.pi μ ≤ _
  rw [TauCeti.integral_pi_succ μ (fun x ↦ Real.exp (t * (f x - I))),
    integral_prod_symm _ hexp_prod_int]
  calc
    ∫ w, ∫ a, Real.exp (t * (f (e.symm (a, w)) - I)) ∂μ 0 ∂π'
      ≤ ∫ w, Real.exp ((((p 0 : ℝ) * (1 - (p 0 : ℝ)) * c 0 ^ 2) / K ^ 2) * bennettPhi (t * K)) *
          Real.exp (t * (g w - I)) ∂π' :=
        integral_mono hL_int hR_int hpoint
    _ = Real.exp ((((p 0 : ℝ) * (1 - (p 0 : ℝ)) * c 0 ^ 2) / K ^ 2) * bennettPhi (t * K)) *
          ∫ w, Real.exp (t * (g w - I)) ∂π' :=
        integral_const_mul _ _
    _ ≤ Real.exp ((((p 0 : ℝ) * (1 - (p 0 : ℝ)) * c 0 ^ 2) / K ^ 2) * bennettPhi (t * K)) *
          Real.exp (((∑ j : Fin n, (p (Fin.succAbove 0 j) : ℝ) *
            (1 - (p (Fin.succAbove 0 j) : ℝ)) * c (Fin.succAbove 0 j) ^ 2) / K ^ 2) *
            bennettPhi (t * K)) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
        rw [hgf]
        exact ih hg_bd
    _ = Real.exp (((∑ i : Fin (n + 1), (p i : ℝ) * (1 - (p i : ℝ)) * c i ^ 2) / K ^ 2) *
          bennettPhi (t * K)) := by
        rw [← Real.exp_add]
        congr 1
        rw [Fin.sum_univ_succAbove (fun i ↦ (p i : ℝ) * (1 - (p i : ℝ)) * c i ^ 2) 0,
          add_div, add_mul]

private lemma integral_exp_mul_centered_le_bernoulli_fin :
    ∀ {n : ℕ} (p : Fin n → unitInterval) {f : (Fin n → Bool) → ℝ} {c : Fin n → ℝ},
      HasBoundedDifferences f c → ∀ {K : ℝ}, 0 < K → (∀ i, c i ≤ K) →
      ∀ {t : ℝ}, 0 ≤ t →
      ∫ x, Real.exp (t * (f x - ∫ y, f y ∂Measure.pi
          (fun i ↦ bernoulliMeasure true false (p i))))
          ∂Measure.pi (fun i ↦ bernoulliMeasure true false (p i)) ≤
        Real.exp (((∑ i : Fin n, (p i : ℝ) * (1 - (p i : ℝ)) * c i ^ 2) / K ^ 2) *
          bennettPhi (t * K))
  | 0, p, f, _, _, _, _, _, t, _ => by
      have hconst : ∀ x y : Fin 0 → Bool, f x = f y := fun x y ↦ by rw [Subsingleton.elim x y]
      have hInt : ∀ x : Fin 0 → Bool,
          (∫ y, f y ∂Measure.pi (fun i ↦ bernoulliMeasure true false (p i))) = f x := fun x ↦ by
        have hfun : (fun y ↦ f y) = fun _ ↦ f x := funext fun y ↦ hconst y x
        rw [hfun]
        simp
      have hone : (fun x : Fin 0 → Bool ↦
          Real.exp (t * (f x - ∫ y, f y ∂Measure.pi
            (fun i ↦ bernoulliMeasure true false (p i))))) = fun _ ↦ 1 := by
        funext x
        rw [hInt x]
        simp
      rw [hone]
      simp
  | n + 1, p, f, c, hbd, K, hK, hcK, t, ht =>
      integral_exp_mul_centered_le_bernoulli_fin_succ p hbd hK hcK ht fun hg_bd ↦
        integral_exp_mul_centered_le_bernoulli_fin (fun j ↦ p (Fin.succAbove 0 j))
          hg_bd hK (fun j ↦ hcK (Fin.succAbove 0 j)) ht

/-- **Product-space Bernoulli Bennett MGF bound.** For an observable `f : (ι → Bool) → ℝ` with
bounded differences `c` (`c i ≤ K`, `0 < K`) under a heterogeneous product of Bernoulli measures
`Measure.pi (fun i ↦ bernoulliMeasure true false (p i))`, for every `t ≥ 0`,
`∫ x, exp (t * (f x - ∫ y, f y)) ≤ exp ((V / K ^ 2) * bennettPhi (t * K))`,
where `V = ∑ i, (p i : ℝ) * (1 - (p i : ℝ)) * c i ^ 2`. -/
theorem HasBoundedDifferences.integral_exp_mul_sub_integral_le_bernoulli
    {ι : Type*} [Fintype ι] (p : ι → unitInterval) {f : (ι → Bool) → ℝ} {c : ι → ℝ}
    (hbd : HasBoundedDifferences f c) {K : ℝ} (hK : 0 < K) (hcK : ∀ i, c i ≤ K)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ x, Real.exp (t * (f x - ∫ y, f y ∂Measure.pi (fun i ↦ bernoulliMeasure true false (p i))))
        ∂Measure.pi (fun i ↦ bernoulliMeasure true false (p i)) ≤
      Real.exp (((∑ i : ι, (p i : ℝ) * (1 - (p i : ℝ)) * c i ^ 2) / K ^ 2) *
        bennettPhi (t * K)) := by
  let μ : ι → Measure Bool := fun i ↦ bernoulliMeasure true false (p i)
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let φ := MeasurableEquiv.piCongrLeft (fun _ : ι ↦ Bool) e
  have mp : MeasurePreserving φ (Measure.pi fun k ↦ μ (e k)) (Measure.pi μ) :=
    measurePreserving_piCongrLeft μ e
  have hbd_fin : HasBoundedDifferences (fun w ↦ f (φ w)) (fun k ↦ c (e k)) :=
    hbd.comp_measurableEquiv_piCongrLeft e
  have key := integral_exp_mul_centered_le_bernoulli_fin (fun k ↦ p (e k)) hbd_fin hK
    (fun k ↦ hcK (e k)) ht
  have hI : (∫ y, f y ∂Measure.pi μ) = ∫ w, f (φ w) ∂Measure.pi (fun k ↦ μ (e k)) :=
    (mp.integral_comp' f).symm
  have hOuter :
      (∫ x, Real.exp (t * (f x - ∫ y, f y ∂Measure.pi μ)) ∂Measure.pi μ) =
        ∫ w, Real.exp (t * (f (φ w) - ∫ y, f y ∂Measure.pi μ)) ∂Measure.pi (fun k ↦ μ (e k)) :=
    (mp.integral_comp' (fun x ↦ Real.exp (t * (f x - ∫ y, f y ∂Measure.pi μ)))).symm
  change ∫ x, Real.exp (t * (f x - ∫ y, f y ∂Measure.pi μ)) ∂Measure.pi μ ≤ _
  rw [hOuter, hI]
  rw [e.sum_comp (fun i ↦ (p i : ℝ) * (1 - (p i : ℝ)) * c i ^ 2)] at key
  exact key

/-- **Homogeneous-constant Bernoulli Bennett MGF bound.** Variant of
`HasBoundedDifferences.integral_exp_mul_sub_integral_le_bernoulli` for uniform coordinate bound
`c = fun _ ↦ K` (`0 ≤ K`, including `K = 0`). -/
theorem HasBoundedDifferences.integral_exp_mul_sub_integral_le_bernoulli_const
    {ι : Type*} [Fintype ι] (p : ι → unitInterval) {f : (ι → Bool) → ℝ} {K : ℝ}
    (hbd : HasBoundedDifferences f (fun _ ↦ K)) (hK : 0 ≤ K) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x, Real.exp (t * (f x - ∫ y, f y ∂Measure.pi (fun i ↦ bernoulliMeasure true false (p i))))
        ∂Measure.pi (fun i ↦ bernoulliMeasure true false (p i)) ≤
      Real.exp ((∑ i : ι, (p i : ℝ) * (1 - (p i : ℝ))) * bennettPhi (t * K)) := by
  let μ : ι → Measure Bool := fun i ↦ bernoulliMeasure true false (p i)
  rcases hK.eq_or_lt with rfl | hK_pos
  · let x₀ : ι → Bool := fun _ ↦ false
    have hconst : ∀ x : ι → Bool, f x = f x₀ := fun x ↦ by
      have hdiff := hbd.abs_sub_le_sum x x₀
      simp only [Finset.sum_const_zero, abs_nonpos_iff, sub_eq_zero] at hdiff
      exact hdiff
    have hf_eq : f = fun _ ↦ f x₀ := funext hconst
    change ∫ x, Real.exp (t * (f x - ∫ y, f y ∂Measure.pi μ)) ∂Measure.pi μ ≤ _
    rw [hf_eq]
    simp [bennettPhi_zero]
  · have hbound := hbd.integral_exp_mul_sub_integral_le_bernoulli p hK_pos (fun _ ↦ le_rfl) ht
    refine hbound.trans_eq ?_
    congr 1
    have hsum : (∑ i : ι, (p i : ℝ) * (1 - (p i : ℝ)) * K ^ 2) / K ^ 2 =
        ∑ i : ι, (p i : ℝ) * (1 - (p i : ℝ)) := by
      rw [← Finset.sum_mul, mul_div_cancel_right₀ _ (pow_ne_zero 2 hK_pos.ne')]
    rw [hsum]

end ProductMGF

/-! ### 3. One-Sided and Two-Sided Warnke Bounded-Differences Tail Bounds -/

section TailBounds

private lemma hasBoundedDifferences_eq_of_ne_imp_zero {ι : Type*} {α : ι → Type*}
    {f : (∀ i, α i) → ℝ} {c : ι → ℝ} (hbd : HasBoundedDifferences f c)
    {x₀ : ∀ i, α i} :
    ∀ (s : Finset ι) (x : ∀ i, α i),
      (∀ i ∉ s, x i = x₀ i) → (∀ i ∈ s, c i = 0) → f x = f x₀ := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty =>
      intro x hx _
      have heq : x = x₀ := funext fun i ↦ hx i (Finset.notMem_empty i)
      rw [heq]
  | @insert a s ha ih =>
      intro x hx hczero
      let x' : ∀ i, α i := Function.update x a (x₀ a)
      have hx' : ∀ i ∉ s, x' i = x₀ i := by
        intro i his
        by_cases hia : i = a
        · subst hia
          simp [x']
        · simp [x', Function.update_of_ne hia,
            hx i (Finset.mem_insert.not.mpr (not_or.mpr ⟨hia, his⟩))]
      have hfxx' : f x = f x' := by
        have hstep : |f x - f x'| ≤ c a :=
          (hasBoundedDifferences_iff.mp hbd) a x x' fun j hja ↦ by
            simp [x', Function.update_of_ne hja]
        rw [hczero a (Finset.mem_insert_self a s)] at hstep
        exact sub_eq_zero.mp (abs_nonpos_iff.mp hstep)
      have hfx' : f x' = f x₀ := ih x' hx' fun i hi ↦ hczero i (Finset.mem_insert_of_mem hi)
      exact hfxx'.trans hfx'

/-- **One-sided upper Warnke bounded-differences tail inequality.** For `f : (ι → Bool) → ℝ`
satisfying `HasBoundedDifferences f c` with `c i ≤ K` (`0 < K`) under a heterogeneous Bernoulli
product `Measure.pi (fun i ↦ bernoulliMeasure true false (p i))`, writing
`V = ∑ i, (p i : ℝ) * (1 - (p i : ℝ)) * c i ^ 2`, every `ε ≥ 0` satisfies
`(Measure.pi μ).real {x | ε ≤ f x - ∫ y, f y ∂Measure.pi μ} ≤
  exp (-ε ^ 2 / (2 * V + 2 * K * ε / 3))`. -/
theorem HasBoundedDifferences.measureReal_sub_integral_ge_le_bernoulli
    {ι : Type*} [Fintype ι] (p : ι → unitInterval) {f : (ι → Bool) → ℝ} {c : ι → ℝ}
    (hbd : HasBoundedDifferences f c) {K : ℝ} (hK : 0 < K) (hcK : ∀ i, c i ≤ K)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi (fun i ↦ bernoulliMeasure true false (p i))).real
        {x | ε ≤ f x - ∫ y, f y ∂Measure.pi (fun i ↦ bernoulliMeasure true false (p i))} ≤
      Real.exp (-ε ^ 2 /
        (2 * (∑ i : ι, (p i : ℝ) * (1 - (p i : ℝ)) * c i ^ 2) + 2 * K * ε / 3)) := by
  classical
  let μ : ι → Measure Bool := fun i ↦ bernoulliMeasure true false (p i)
  set V : ℝ := ∑ i : ι, (p i : ℝ) * (1 - (p i : ℝ)) * c i ^ 2
  have hV_nonneg : 0 ≤ V := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (mul_nonneg (p i).property.1 (sub_nonneg.mpr (p i).property.2)) (sq_nonneg _)
  rcases hV_nonneg.eq_or_lt with hV0 | hV_pos
  · rcases hε.eq_or_lt with rfl | hε_pos
    · have hle : (Measure.pi μ).real
          {x | (0 : ℝ) ≤ f x - ∫ y, f y ∂Measure.pi μ} ≤ 1 :=
        (measureReal_mono (Set.subset_univ _) (μ := Measure.pi μ)).trans_eq probReal_univ
      exact hle.trans_eq (by simp)
    · have hterm0 : ∀ i : ι, (p i : ℝ) * (1 - (p i : ℝ)) * c i ^ 2 = 0 := by
        have hsum0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
          mul_nonneg (mul_nonneg (p i).property.1 (sub_nonneg.mpr (p i).property.2))
              (sq_nonneg _)).mp hV0.symm
        exact fun i ↦ hsum0 i (Finset.mem_univ i)
      let x₀ : ι → Bool := fun i ↦ if (p i : ℝ) = 1 then true else false
      have hae_coord : ∀ i : ι, ∀ᵐ x ∂Measure.pi μ, c i ≠ 0 → x i = x₀ i := by
        intro i
        by_cases hci : c i = 0
        · exact ae_of_all _ fun _ hne ↦ absurd hci hne
        · have hp_cases : (p i : ℝ) = 0 ∨ (p i : ℝ) = 1 := by
            have hmul0 : (p i : ℝ) * (1 - (p i : ℝ)) = 0 :=
              (mul_eq_zero.mp (hterm0 i)).resolve_right (pow_ne_zero 2 hci)
            rcases mul_eq_zero.mp hmul0 with h0 | h1
            · exact Or.inl h0
            · exact Or.inr (by linarith)
          have hcoord_ae : ∀ᵐ b ∂μ i, b = x₀ i := by
            rcases hp_cases with hp0 | hp1
            · have hpi0 : p i = 0 := Subtype.ext hp0
              have hx0 : x₀ i = false :=
                ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith [hp0])
              have hμi : μ i = Measure.dirac false := by simp [μ, hpi0]
              rw [hμi, hx0, ae_dirac_iff (measurableSet_singleton false)]
            · have hpi1 : p i = 1 := Subtype.ext hp1
              have hx0 : x₀ i = true := ite_eq_left_iff.mpr fun h ↦ absurd hp1 h
              have hμi : μ i = Measure.dirac true := by simp [μ, hpi1]
              rw [hμi, hx0, ae_dirac_iff (measurableSet_singleton true)]
          have hmp := (measurePreserving_eval μ i).quasiMeasurePreserving.ae hcoord_ae
          filter_upwards [hmp] with x hx _
          exact hx
      have hae_all : ∀ᵐ x ∂Measure.pi μ, ∀ i : ι, c i ≠ 0 → x i = x₀ i :=
        ae_all_iff.mpr hae_coord
      have hae_f : ∀ᵐ x ∂Measure.pi μ, f x = f x₀ := by
        filter_upwards [hae_all] with x hx
        let s : Finset ι := Finset.univ.filter (fun i ↦ x i ≠ x₀ i)
        refine hasBoundedDifferences_eq_of_ne_imp_zero hbd s x ?_ ?_
        · intro i his
          by_contra hne
          exact his (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
        · intro i his
          by_contra hci
          exact (Finset.mem_filter.mp his).2 (hx i hci)
      have hI : (∫ y, f y ∂Measure.pi μ) = f x₀ := by
        rw [integral_congr_ae hae_f]
        simp
      have hnull : (Measure.pi μ).real {x | ε ≤ f x - ∫ y, f y ∂Measure.pi μ} = 0 := by
        rw [measureReal_eq_zero_iff]
        refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp hae_f)
        simp only [Set.mem_ofPred_eq, hI] at hx
        intro heq
        rw [heq, sub_self] at hx
        linarith
      change (Measure.pi μ).real {x | ε ≤ f x - ∫ y, f y ∂Measure.pi μ} ≤ _
      rw [hnull]
      exact Real.exp_nonneg _
  · set u : ℝ := K * ε / V
    have hu : 0 ≤ u := by positivity
    set t : ℝ := (1 / K) * Real.log (1 + u)
    have ht : 0 ≤ t := mul_nonneg (one_div_nonneg.mpr hK.le) (Real.log_nonneg (by linarith))
    set I : ℝ := ∫ y, f y ∂Measure.pi μ
    have hint : Integrable (fun x ↦ Real.exp (t * (f x - I))) (Measure.pi μ) :=
      integrable_exp_mul_sub_bernoulli hbd I t
    have hchernoff : (Measure.pi μ).real {x | ε ≤ f x - I} ≤
        Real.exp (-t * ε) * mgf (fun x ↦ f x - I) (Measure.pi μ) t :=
      measure_ge_le_exp_mul_mgf ε ht hint
    have hmgf : mgf (fun x ↦ f x - I) (Measure.pi μ) t ≤
        Real.exp ((V / K ^ 2) * bennettPhi (t * K)) :=
      hbd.integral_exp_mul_sub_integral_le_bernoulli p hK hcK ht
    have hcomb : (Measure.pi μ).real {x | ε ≤ f x - I} ≤
        Real.exp (-(V / K ^ 2) * bennettRate u) := by
      calc
        (Measure.pi μ).real {x | ε ≤ f x - I}
          ≤ Real.exp (-t * ε) * Real.exp ((V / K ^ 2) * bennettPhi (t * K)) :=
            hchernoff.trans (mul_le_mul_of_nonneg_left hmgf (Real.exp_nonneg _))
        _ = Real.exp (-t * ε + (V / K ^ 2) * bennettPhi (t * K)) := (Real.exp_add _ _).symm
        _ = Real.exp (-(V / K ^ 2) * bennettRate u) := by
            congr 1
            have htK : t * K = Real.log (1 + u) := by
              dsimp only [t]
              field_simp [hK.ne']
            have hte : t * ε = (V / K ^ 2) * (Real.log (1 + u) * u) := by
              dsimp only [t, u]
              field_simp [hK.ne', hV_pos.ne']
            have hdual := mul_sub_bennettPhi_log_one_add (u := u) (by linarith)
            rw [htK, neg_mul, hte, ← hdual]
            ring
    have hbern := bernstein_rate_le_bennettRate hu
    have hrate : -(V / K ^ 2) * bennettRate u ≤ -ε ^ 2 / (2 * V + 2 * K * ε / 3) := by
      have hmul := mul_le_mul_of_nonneg_left hbern (by positivity : 0 ≤ V / K ^ 2)
      have halg : (V / K ^ 2) * (u ^ 2 / (2 * (1 + u / 3))) =
          ε ^ 2 / (2 * V + 2 * K * ε / 3) := by
        have hden1 : 2 * (1 + u / 3) ≠ 0 := by positivity
        have hden2 : 2 * V + 2 * K * ε / 3 ≠ 0 := by positivity
        dsimp only [u]
        field_simp [hK.ne', hV_pos.ne', hden1, hden2]
      rw [halg] at hmul
      rw [neg_mul, neg_div]
      linarith
    exact hcomb.trans (Real.exp_le_exp.mpr hrate)

/-- **One-sided lower Warnke bounded-differences tail inequality.** For `0 ≤ ε`,
`(Measure.pi μ).real {x | f x - ∫ y, f y ∂Measure.pi μ ≤ -ε} ≤
  exp (-ε ^ 2 / (2 * V + 2 * K * ε / 3))`. -/
theorem HasBoundedDifferences.measureReal_sub_integral_le_neg_le_bernoulli
    {ι : Type*} [Fintype ι] (p : ι → unitInterval) {f : (ι → Bool) → ℝ} {c : ι → ℝ}
    (hbd : HasBoundedDifferences f c) {K : ℝ} (hK : 0 < K) (hcK : ∀ i, c i ≤ K)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi (fun i ↦ bernoulliMeasure true false (p i))).real
        {x | f x - ∫ y, f y ∂Measure.pi (fun i ↦ bernoulliMeasure true false (p i)) ≤ -ε} ≤
      Real.exp (-ε ^ 2 /
        (2 * (∑ i : ι, (p i : ℝ) * (1 - (p i : ℝ)) * c i ^ 2) + 2 * K * ε / 3)) := by
  let μ : ι → Measure Bool := fun i ↦ bernoulliMeasure true false (p i)
  have hset : {x : ι → Bool | f x - ∫ y, f y ∂Measure.pi μ ≤ -ε} =
      {x : ι → Bool | ε ≤ (-f x) - ∫ y, -f y ∂Measure.pi μ} := by
    ext x
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, integral_neg]
    constructor <;> intro h <;> linarith
  change (Measure.pi μ).real {x | f x - ∫ y, f y ∂Measure.pi μ ≤ -ε} ≤ _
  rw [hset]
  exact hbd.neg.measureReal_sub_integral_ge_le_bernoulli p hK hcK hε

/-- **Two-sided Warnke bounded-differences tail inequality.** For `0 ≤ ε`,
`(Measure.pi μ).real {x | ε ≤ |f x - ∫ y, f y ∂Measure.pi μ|} ≤
  2 * exp (-ε ^ 2 / (2 * V + 2 * K * ε / 3))`. -/
theorem HasBoundedDifferences.measureReal_abs_sub_integral_ge_le_bernoulli
    {ι : Type*} [Fintype ι] (p : ι → unitInterval) {f : (ι → Bool) → ℝ} {c : ι → ℝ}
    (hbd : HasBoundedDifferences f c) {K : ℝ} (hK : 0 < K) (hcK : ∀ i, c i ≤ K)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi (fun i ↦ bernoulliMeasure true false (p i))).real
        {x | ε ≤ |f x - ∫ y, f y ∂Measure.pi (fun i ↦ bernoulliMeasure true false (p i))|} ≤
      2 * Real.exp (-ε ^ 2 /
        (2 * (∑ i : ι, (p i : ℝ) * (1 - (p i : ℝ)) * c i ^ 2) + 2 * K * ε / 3)) := by
  let μ : ι → Measure Bool := fun i ↦ bernoulliMeasure true false (p i)
  have hupper := hbd.measureReal_sub_integral_ge_le_bernoulli p hK hcK hε
  have hlower := hbd.measureReal_sub_integral_le_neg_le_bernoulli p hK hcK hε
  have hset : {x : ι → Bool | ε ≤ -(f x - ∫ y, f y ∂Measure.pi μ)} =
      {x : ι → Bool | f x - ∫ y, f y ∂Measure.pi μ ≤ -ε} := by
    ext x
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  calc
    (Measure.pi μ).real {x | ε ≤ |f x - ∫ y, f y ∂Measure.pi μ|}
      ≤ (Measure.pi μ).real {x | ε ≤ f x - ∫ y, f y ∂Measure.pi μ} +
          (Measure.pi μ).real {x | ε ≤ -(f x - ∫ y, f y ∂Measure.pi μ)} :=
        TauCeti.measureReal_le_abs_le_add
    _ = (Measure.pi μ).real {x | ε ≤ f x - ∫ y, f y ∂Measure.pi μ} +
          (Measure.pi μ).real {x | f x - ∫ y, f y ∂Measure.pi μ ≤ -ε} := by rw [hset]
    _ ≤ _ := (add_le_add hupper hlower).trans_eq (by ring)

/-- **Homogeneous i.i.d. two-sided Warnke bounded-differences inequality.** When
`p : unitInterval` is constant across coordinates and `f : (ι → Bool) → ℝ` has uniform bounded
differences `fun _ ↦ K` (`0 < K`), every `t ≥ 0` satisfies
`(Measure.pi (fun _ ↦ Ber(true, false, p))).real {x | t ≤ |f x - ∫ y, f y|} ≤
  2 * exp (-t ^ 2 / (2 * (Fintype.card ι : ℝ) * (1 - (p : ℝ)) * (p : ℝ) * K ^ 2 +
    2 * K * t / 3))`. -/
theorem HasBoundedDifferences.measureReal_abs_sub_integral_ge_le_bernoulli_const
    {ι : Type*} [Fintype ι] (p : unitInterval) {f : (ι → Bool) → ℝ} {K t : ℝ}
    (hbd : HasBoundedDifferences f (fun _ ↦ K)) (hK : 0 < K) (ht : 0 ≤ t) :
    (Measure.pi (fun _ : ι ↦ bernoulliMeasure true false p)).real
        {x | t ≤ |f x - ∫ y, f y ∂Measure.pi (fun _ : ι ↦ bernoulliMeasure true false p)|} ≤
      2 * Real.exp (-t ^ 2 /
        (2 * (Fintype.card ι : ℝ) * (1 - (p : ℝ)) * (p : ℝ) * K ^ 2 + 2 * K * t / 3)) := by
  refine (hbd.measureReal_abs_sub_integral_ge_le_bernoulli (fun _ ↦ p) hK (fun _ ↦ le_rfl)
    ht).trans_eq ?_
  congr 3
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

end TailBounds

/-! ### 4. Pushforward Bridge to `setBernoulli Set.univ p` -/

section SetBernoulliBridge

/-- Pushing the i.i.d. product `Measure.pi (fun _ : ι ↦ bernoulliMeasure true false p)` forward
along `x ↦ {i | x i = true}` produces Mathlib's set-Bernoulli measure `setBer(Set.univ, p)`. -/
theorem map_setOf_bernoulliMeasure_pi {ι : Type*} [Fintype ι] (p : unitInterval) :
    (Measure.pi (fun _ : ι ↦ bernoulliMeasure true false p)).map
        (fun x : ι → Bool ↦ {i | x i = true}) =
      setBer((Set.univ : Set ι), p) := by
  rw [← Measure.infinitePi_eq_pi, setBernoulli_eq_map]
  have hcomp : (fun x : ι → Bool ↦ {i | x i = true}) =
      (fun q : ι → Prop ↦ {i | q i}) ∘ (fun x : ι → Bool ↦ fun i : ι ↦ x i = true) := rfl
  have hm1 : Measurable (fun q : ι → Prop ↦ {i | q i}) := measurable_setOfPred
  have hm2 : Measurable (fun x : ι → Bool ↦ fun i : ι ↦ x i = true) :=
    Measurable.of_eval fun i ↦
      (measurable_of_countable (fun b : Bool ↦ b = true)).comp (measurable_pi_apply i)
  rw [hcomp, ← Measure.map_map hm1 hm2,
    Measure.infinitePi_map_pi _ (fun _ : ι ↦ measurable_of_countable (fun b : Bool ↦ b = true))]
  congr 2 with i
  rw [map_bernoulliMeasure' true false (measurable_of_countable _) p]
  simp

/-- **Set-Bernoulli Warnke bounded-differences inequality (`Set ι → ℝ` form).** If `g : Set ι → ℝ`
changes by at most `K > 0` upon inserting any single element `i : ι`, then under `setBer(Set.univ,
p)`, for every `t ≥ 0`,
`(setBer(Set.univ, p)).real {R | t ≤ |g R - ∫ R', g R' ∂setBer(Set.univ, p)|} ≤
  2 * exp (-t ^ 2 / (2 * (Fintype.card ι : ℝ) * (1 - (p : ℝ)) * (p : ℝ) * K ^ 2 +
    2 * K * t / 3))`. -/
theorem measureReal_abs_sub_integral_ge_le_setBernoulli_of_set {ι : Type*} [Fintype ι]
    (p : unitInterval) (g : Set ι → ℝ) {K t : ℝ} (hK : 0 < K)
    (hg : ∀ (S : Set ι) (i : ι), |g (insert i S) - g S| ≤ K) (ht : 0 ≤ t) :
    (setBer((Set.univ : Set ι), p)).real
        {R : Set ι | t ≤ |g R - ∫ R', g R' ∂setBer((Set.univ : Set ι), p)|} ≤
      2 * Real.exp (-t ^ 2 /
        (2 * (Fintype.card ι : ℝ) * (1 - (p : ℝ)) * (p : ℝ) * K ^ 2 + 2 * K * t / 3)) := by
  let π := Measure.pi (fun _ : ι ↦ bernoulliMeasure true false p)
  let ψ : (ι → Bool) → Set ι := fun x ↦ {i | x i = true}
  have hmap : π.map ψ = setBer((Set.univ : Set ι), p) := map_setOf_bernoulliMeasure_pi p
  have hψ : Measurable ψ := measurable_of_finite ψ
  have hg_meas : Measurable g := measurable_of_finite g
  have hI : (∫ R', g R' ∂setBer((Set.univ : Set ι), p)) = ∫ y, g (ψ y) ∂π := by
    rw [← hmap, integral_map hψ.aemeasurable hg_meas.aestronglyMeasurable]
  let E : Set (Set ι) := {R : Set ι | t ≤ |g R - ∫ R', g R' ∂setBer((Set.univ : Set ι), p)|}
  have hE_meas : MeasurableSet E :=
    (continuous_abs.measurable.comp (hg_meas.sub_const _)) measurableSet_Ici
  have hpre : ψ ⁻¹' E = {x : ι → Bool | t ≤ |g (ψ x) - ∫ y, g (ψ y) ∂π|} := by
    ext x
    simp [E, hI]
  have hprob : (setBer((Set.univ : Set ι), p)).real E =
      π.real {x : ι → Bool | t ≤ |g (ψ x) - ∫ y, g (ψ y) ∂π|} := by
    rw [← hmap, measureReal_def, Measure.map_apply hψ hE_meas, hpre, ← measureReal_def]
  have hbd : HasBoundedDifferences (fun x ↦ g (ψ x)) (fun _ ↦ K) := by
    classical
    rw [hasBoundedDifferences_iff]
    intro i x x' hxx'
    let S : Set ι := {j : ι | j ≠ i ∧ x j = true}
    have hS_x : ψ x = if x i = true then insert i S else S := by
      ext j
      by_cases hji : j = i
      · subst hji
        cases hxi : x j <;> simp [ψ, S, hxi]
      · cases hxi : x i <;> simp [ψ, S, hji]
    have hS_x' : ψ x' = if x' i = true then insert i S else S := by
      ext j
      by_cases hji : j = i
      · subst hji
        cases hx'i : x' j <;> simp [ψ, S, hx'i]
      · have hxj : x' j = x j := (hxx' j hji).symm
        cases hx'i : x' i <;> simp [ψ, S, hji, hxj]
    rw [hS_x, hS_x']
    cases hxi : x i <;> cases hx'i : x' i
    · simp [hK.le]
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [abs_sub_comm]
      exact hg S i
    · simp only [↓reduceIte, Bool.false_eq_true]
      exact hg S i
    · simp [hK.le]
  rw [show (setBer((Set.univ : Set ι), p)).real E =
      π.real {x : ι → Bool | t ≤ |g (ψ x) - ∫ y, g (ψ y) ∂π|} from hprob]
  exact hbd.measureReal_abs_sub_integral_ge_le_bernoulli_const p hK ht

/-- **Set-Bernoulli Warnke bounded-differences inequality (`Finset ι → ℝ` form).** If
`g : Finset ι → ℝ` changes by at most `K > 0` upon inserting any element `i : ι`, then under
`setBer(Set.univ, p)`, for every `t ≥ 0`,
`(setBer(Set.univ, p)).real {R | t ≤ |g R.toFinset - ∫ R', g R'.toFinset ∂setBer(Set.univ, p)|} ≤
  2 * exp (-t ^ 2 / (2 * (Fintype.card ι : ℝ) * (1 - (p : ℝ)) * (p : ℝ) * K ^ 2 +
    2 * K * t / 3))`. -/
theorem measureReal_abs_sub_integral_ge_le_setBernoulli {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : unitInterval) (g : Finset ι → ℝ) {K t : ℝ} (hK : 0 < K)
    (hg : ∀ (S : Finset ι) (i : ι), |g (insert i S) - g S| ≤ K) (ht : 0 ≤ t) :
    (setBer((Set.univ : Set ι), p)).real
        {R : Set ι | t ≤ |g (by classical exact R.toFinset) -
          ∫ R', g (by classical exact R'.toFinset) ∂setBer((Set.univ : Set ι), p)|} ≤
      2 * Real.exp (-t ^ 2 /
        (2 * (Fintype.card ι : ℝ) * (1 - (p : ℝ)) * (p : ℝ) * K ^ 2 + 2 * K * t / 3)) := by
  refine measureReal_abs_sub_integral_ge_le_setBernoulli_of_set p
    (fun R : Set ι ↦ g (by classical exact R.toFinset)) hK (fun S i ↦ ?_) ht
  classical
  simpa only [Set.toFinset_insert] using hg S.toFinset i

end SetBernoulliBridge

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

-- Non-vacuity and strict variance/tail improvement witness on `Fin 2 → Bool`: taking
-- `p = 1 / 4` and `f(x) = 1_{x₀} + 1_{x₁}` with coordinate differences `c ≡ 1`, Warnke's variance
-- proxy `3 / 8` strictly improves over McDiarmid's Hoeffding proxy `1 / 2`, and the resulting tail
-- bound at `ε = 1 / 4` holds and strictly improves over McDiarmid's bound.
private theorem exists_nontrivial_bernoulliBoundedDifferences_witness :
    ∃ (p : Fin 2 → unitInterval) (f : (Fin 2 → Bool) → ℝ),
      Nontrivial (Fin 2 → Bool) ∧ (∃ x x', f x ≠ f x') ∧
        HasBoundedDifferences f (fun _ ↦ 1) ∧
        (∑ i : Fin 2, (p i : ℝ) * (1 - (p i : ℝ)) * (1 : ℝ) ^ 2) <
          (1 / 4 : ℝ) * ∑ _ : Fin 2, (1 : ℝ) ^ 2 ∧
        (Measure.pi fun i ↦ bernoulliMeasure true false (p i)).real
            {x | (1 / 4 : ℝ) ≤ |f x - ∫ y, f y ∂Measure.pi
              (fun i ↦ bernoulliMeasure true false (p i))|} ≤
          2 * Real.exp (-(1 / 4 : ℝ) ^ 2 /
            (2 * (∑ i : Fin 2, (p i : ℝ) * (1 - (p i : ℝ)) * (1 : ℝ) ^ 2) +
              2 * 1 * (1 / 4 : ℝ) / 3)) ∧
        2 * Real.exp (-(1 / 4 : ℝ) ^ 2 /
            (2 * (∑ i : Fin 2, (p i : ℝ) * (1 - (p i : ℝ)) * (1 : ℝ) ^ 2) +
              2 * 1 * (1 / 4 : ℝ) / 3)) <
          2 * Real.exp (-2 * (1 / 4 : ℝ) ^ 2 / ∑ _ : Fin 2, (1 : ℝ) ^ 2) := by
  let q : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
  let p : Fin 2 → unitInterval := fun _ ↦ q
  let f : (Fin 2 → Bool) → ℝ := fun x ↦ (if x 0 then 1 else 0) + (if x 1 then 1 else 0)
  have hnt : Nontrivial (Fin 2 → Bool) :=
    ⟨⟨fun _ ↦ false, fun _ ↦ true, fun h ↦ Bool.false_ne_true (congrFun h 0)⟩⟩
  have hnonconst : ∃ x x', f x ≠ f x' :=
    ⟨fun _ ↦ false, fun _ ↦ true, by norm_num [f]⟩
  have hbd : HasBoundedDifferences f (fun _ ↦ 1) := by
    rw [hasBoundedDifferences_iff]
    intro i x x' hxx'
    fin_cases i
    · have h1 : x 1 = x' 1 := hxx' 1 (by decide)
      simp only [f, Fin.isValue, h1, add_sub_add_right_eq_sub]
      cases x 0 <;> cases x' 0 <;> norm_num
    · have h0 : x 0 = x' 0 := hxx' 0 (by decide)
      simp only [f, Fin.isValue, h0, add_sub_add_left_eq_sub]
      cases x 1 <;> cases x' 1 <;> norm_num
  have hvar : (∑ i : Fin 2, (p i : ℝ) * (1 - (p i : ℝ)) * (1 : ℝ) ^ 2) <
      (1 / 4 : ℝ) * ∑ _ : Fin 2, (1 : ℝ) ^ 2 := by
    simp only [p, q, Fin.sum_univ_two]
    norm_num
  have htail := hbd.measureReal_abs_sub_integral_ge_le_bernoulli p zero_lt_one (fun _ ↦ le_rfl)
    (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have hbetter : 2 * Real.exp (-(1 / 4 : ℝ) ^ 2 /
      (2 * (∑ i : Fin 2, (p i : ℝ) * (1 - (p i : ℝ)) * (1 : ℝ) ^ 2) +
        2 * 1 * (1 / 4 : ℝ) / 3)) <
      2 * Real.exp (-2 * (1 / 4 : ℝ) ^ 2 / ∑ _ : Fin 2, (1 : ℝ) ^ 2) := by
    have hexp_eq1 : -(1 / 4 : ℝ) ^ 2 /
        (2 * (∑ i : Fin 2, (p i : ℝ) * (1 - (p i : ℝ)) * (1 : ℝ) ^ 2) +
          2 * 1 * (1 / 4 : ℝ) / 3) = -3 / 44 := by
      simp only [p, q, Fin.sum_univ_two]
      norm_num
    have hexp_eq2 : -2 * (1 / 4 : ℝ) ^ 2 / ∑ _ : Fin 2, (1 : ℝ) ^ 2 = -1 / 16 := by
      simp only [Fin.sum_univ_two]
      norm_num
    rw [hexp_eq1, hexp_eq2]
    have hlt : (-3 / 44 : ℝ) < -1 / 16 := by norm_num
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hlt) two_pos
  exact ⟨p, f, hnt, hnonconst, hbd, hvar, htail, hbetter⟩

private lemma two_mul_exp_neg_lt_of_nat_le {x : ℝ} {n : ℕ} {b : ℝ} (hn : (n : ℝ) ≤ x)
    (hb : 2 < (2 : ℝ) ^ n * b) (hb0 : 0 < b) :
    2 * Real.exp (-x) < b := by
  have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hexp_n : (2 : ℝ) ^ n ≤ Real.exp (n : ℝ) := by
    have h := pow_le_pow_left₀ (by norm_num) hexp1 n
    simpa [← Real.exp_natCast_mul] using h
  have hexp_x : (2 : ℝ) ^ n ≤ Real.exp x := hexp_n.trans (Real.exp_le_exp.mpr hn)
  rw [Real.exp_neg, mul_inv_lt_iff₀ (Real.exp_pos x)]
  nlinarith

/-- **Failure witness without the bounded-differences Lipschitz hypothesis.** On `Fin 1 → Bool`
with `p = 1 / 4`, the observable `f(x) = 10 * 1_{x₀}` fails `HasBoundedDifferences f (fun _ ↦ 1)`
and violates the `K = 1` Warnke tail bound at `t = 7`. -/
theorem not_bernoulliBoundedDifferences_without_lipschitz :
    ∃ (p : Fin 1 → unitInterval) (f : (Fin 1 → Bool) → ℝ),
      ¬ HasBoundedDifferences f (fun _ ↦ 1) ∧
        2 * Real.exp (-(7 : ℝ) ^ 2 /
            (2 * (∑ i : Fin 1, (p i : ℝ) * (1 - (p i : ℝ)) * (1 : ℝ) ^ 2) +
              2 * 1 * 7 / 3)) <
          (Measure.pi fun i ↦ bernoulliMeasure true false (p i)).real
            {x | (7 : ℝ) ≤ |f x - ∫ y, f y ∂Measure.pi
              (fun i ↦ bernoulliMeasure true false (p i))|} := by
  classical
  let q : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
  let p : Fin 1 → unitInterval := fun _ ↦ q
  let μ : Fin 1 → Measure Bool := fun i ↦ bernoulliMeasure true false (p i)
  let f : (Fin 1 → Bool) → ℝ := fun x ↦ if x 0 then 10 else 0
  have hnot : ¬ HasBoundedDifferences f (fun _ ↦ 1) := by
    intro hbd
    have h0 := (hasBoundedDifferences_iff.mp hbd) 0 (fun _ ↦ true) (fun _ ↦ false) fun j hj ↦
      absurd (Subsingleton.elim j 0) hj
    simp [f] at h0
  have hI : (∫ y, f y ∂Measure.pi μ) = 5 / 2 := by
    let e := MeasurableEquiv.piUnique (fun _ : Fin 1 ↦ Bool)
    have mp : MeasurePreserving e (Measure.pi μ) (μ 0) := measurePreserving_piUnique μ
    have hid : f = (fun b : Bool ↦ if b then (10 : ℝ) else 0) ∘ e := rfl
    have hb : ∫ b : Bool, (if b then (10 : ℝ) else 0) ∂μ 0 = 5 / 2 := by
      rw [show μ 0 = bernoulliMeasure true false q from rfl, integral_bernoulliMeasure]
      simp only [smul_eq_mul, ↓reduceIte, Bool.false_eq_true, mul_zero, add_zero]
      norm_num [q]
    rw [hid]
    exact (mp.integral_comp' (fun b : Bool ↦ if b then (10 : ℝ) else 0)).trans hb
  have htail_ge : (1 / 4 : ℝ) ≤
      (Measure.pi μ).real {x | (7 : ℝ) ≤ |f x - ∫ y, f y ∂Measure.pi μ|} := by
    have hsub : {x : Fin 1 → Bool | x 0 = true} ⊆
        {x : Fin 1 → Bool | (7 : ℝ) ≤ |f x - ∫ y, f y ∂Measure.pi μ|} := by
      intro x hx
      simp only [Set.mem_ofPred_eq, hI, f] at hx ⊢
      rw [hx]
      norm_num
    have heval : (Measure.pi μ).real {x : Fin 1 → Bool | x 0 = true} = 1 / 4 := by
      have hmp := measurePreserving_eval μ 0
      have hpre : (Function.eval (0 : Fin 1)) ⁻¹' ({true} : Set Bool) =
          {x : Fin 1 → Bool | x 0 = true} := rfl
      have hnull : NullMeasurableSet ({true} : Set Bool) (μ 0) :=
        (measurableSet_singleton (true : Bool)).nullMeasurableSet
      rw [← hpre, hmp.measureReal_preimage hnull]
      simp [μ, p, q]
    exact heval ▸ measureReal_mono hsub
  have hexp_lt : 2 * Real.exp (-(7 : ℝ) ^ 2 /
      (2 * (∑ i : Fin 1, (p i : ℝ) * (1 - (p i : ℝ)) * (1 : ℝ) ^ 2) + 2 * 1 * 7 / 3)) <
      1 / 4 := by
    have hnum : (9 : ℝ) ≤ (7 : ℝ) ^ 2 /
        (2 * (∑ i : Fin 1, (p i : ℝ) * (1 - (p i : ℝ)) * (1 : ℝ) ^ 2) + 2 * 1 * 7 / 3) := by
      simp only [p, q, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      norm_num
    have hlt := two_mul_exp_neg_lt_of_nat_le (n := 9) (b := 1 / 4) hnum
      (by norm_num) (by norm_num)
    simpa [neg_div] using hlt
  exact ⟨p, f, hnot, hexp_lt.trans_le htail_ge⟩

/-- **Necessity of the linear `2 * K * t / 3` tail regime.** On `Fin 1 → Bool` with `p = 1 / 100`
and `f(x) = 1_{x₀}`, `HasBoundedDifferences f (fun _ ↦ 1)` holds, yet at `t = 1 / 2` the true
tail probability `1 / 100` strictly exceeds the pure sub-Gaussian variance bound
`2 * exp (-t ^ 2 / (2 * V))`, showing that the linear `2 * K * t / 3` denominator term cannot be
omitted. -/
theorem exists_bernoulli_tail_gt_subgaussian_variance_bound :
    ∃ (p : Fin 1 → unitInterval) (f : (Fin 1 → Bool) → ℝ),
      HasBoundedDifferences f (fun _ ↦ 1) ∧
        2 * Real.exp (-(1 / 2 : ℝ) ^ 2 /
            (2 * ∑ i : Fin 1, (p i : ℝ) * (1 - (p i : ℝ)) * (1 : ℝ) ^ 2)) <
          (Measure.pi fun i ↦ bernoulliMeasure true false (p i)).real
            {x | (1 / 2 : ℝ) ≤ |f x - ∫ y, f y ∂Measure.pi
              (fun i ↦ bernoulliMeasure true false (p i))|} := by
  classical
  let q : unitInterval := ⟨1 / 100, by norm_num, by norm_num⟩
  let p : Fin 1 → unitInterval := fun _ ↦ q
  let μ : Fin 1 → Measure Bool := fun i ↦ bernoulliMeasure true false (p i)
  let f : (Fin 1 → Bool) → ℝ := fun x ↦ if x 0 then 1 else 0
  have hbd : HasBoundedDifferences f (fun _ ↦ 1) := by
    rw [hasBoundedDifferences_iff]
    intro i x x' _
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    simp only [f]
    cases x 0 <;> cases x' 0 <;> norm_num
  have hI : (∫ y, f y ∂Measure.pi μ) = 1 / 100 := by
    let e := MeasurableEquiv.piUnique (fun _ : Fin 1 ↦ Bool)
    have mp : MeasurePreserving e (Measure.pi μ) (μ 0) := measurePreserving_piUnique μ
    have hid : f = (fun b : Bool ↦ if b then (1 : ℝ) else 0) ∘ e := rfl
    have hb : ∫ b : Bool, (if b then (1 : ℝ) else 0) ∂μ 0 = 1 / 100 := by
      rw [show μ 0 = bernoulliMeasure true false q from rfl, integral_bernoulliMeasure]
      simp only [smul_eq_mul, ↓reduceIte, Bool.false_eq_true, mul_zero, add_zero]
      norm_num [q]
    rw [hid]
    exact (mp.integral_comp' (fun b : Bool ↦ if b then (1 : ℝ) else 0)).trans hb
  have htail_ge : (1 / 100 : ℝ) ≤
      (Measure.pi μ).real {x | (1 / 2 : ℝ) ≤ |f x - ∫ y, f y ∂Measure.pi μ|} := by
    have hsub : {x : Fin 1 → Bool | x 0 = true} ⊆
        {x : Fin 1 → Bool | (1 / 2 : ℝ) ≤ |f x - ∫ y, f y ∂Measure.pi μ|} := by
      intro x hx
      simp only [Set.mem_ofPred_eq, hI, f] at hx ⊢
      rw [hx]
      norm_num
    have heval : (Measure.pi μ).real {x : Fin 1 → Bool | x 0 = true} = 1 / 100 := by
      have hmp := measurePreserving_eval μ 0
      have hpre : (Function.eval (0 : Fin 1)) ⁻¹' ({true} : Set Bool) =
          {x : Fin 1 → Bool | x 0 = true} := rfl
      have hnull : NullMeasurableSet ({true} : Set Bool) (μ 0) :=
        (measurableSet_singleton (true : Bool)).nullMeasurableSet
      rw [← hpre, hmp.measureReal_preimage hnull]
      simp [μ, p, q]
    exact heval ▸ measureReal_mono hsub
  have hexp_lt : 2 * Real.exp (-(1 / 2 : ℝ) ^ 2 /
      (2 * ∑ i : Fin 1, (p i : ℝ) * (1 - (p i : ℝ)) * (1 : ℝ) ^ 2)) < 1 / 100 := by
    have hnum : (12 : ℝ) ≤ (1 / 2 : ℝ) ^ 2 /
        (2 * ∑ i : Fin 1, (p i : ℝ) * (1 - (p i : ℝ)) * (1 : ℝ) ^ 2) := by
      simp only [p, q, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      norm_num
    have hlt := two_mul_exp_neg_lt_of_nat_le (n := 12) (b := 1 / 100) hnum
      (by norm_num) (by norm_num)
    simpa [neg_div] using hlt
  exact ⟨p, f, hbd, hexp_lt.trans_le htail_ge⟩

end Witnesses

end ProbabilityTheory
