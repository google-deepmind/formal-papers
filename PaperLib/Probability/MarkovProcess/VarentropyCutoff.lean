/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Entropy.Varentropy
public import PaperLib.Probability.MarkovChain.CheegerMixing
public import PaperLib.Probability.MarkovProcess.ContinuousMixing
public import PaperLib.Probability.MarkovProcess.LocalPoincare

/-!
# Unbounded Local Poincaré Inequalities and Varentropy Cutoff Criteria

Extends the Bakry–Émery local Poincaré inequality from bounded measurable observables to arbitrary
measurable observables via symmetric truncation, establishes continuous-time $L^2(\pi)$ spectral-gap
contraction and Salez's varentropy mixing-window bound for reversible finite-state Markov chains,
and formalizes continuous-time total-variation cutoff (`HasContCutoff`) together with Salez's
varentropy cutoff criterion and non-vacuity / non-tautology witnesses.

## Main declarations

* `ProbabilityTheory.symmTrunc`, `ProbabilityTheory.eCarreDuChamp`: symmetric $[-n, n]$-truncation
  and extended nonnegative carré du champ.
* `ProbabilityTheory.memLp_and_variance_le_two_mul_of_nonneg_iter_bound`,
  `ProbabilityTheory.memLp_and_variance_le_inv_mul_of_pos_iter_bound`: unbounded Bakry–Émery local
  Poincaré inequalities for nonnegative and strictly positive curvature.
* `ProbabilityTheory.rateOneGenerator`, `ProbabilityTheory.isMarkovGenerator_toMatrix_sub_one`,
  `ProbabilityTheory.poissonSemigroup_eq_mulVec_exp`, `ProbabilityTheory.ctmcRowMeasure`:
  rate-$1$ generator $P - I$ of a finite Markov kernel and its time-$t$ row laws.
* `ProbabilityTheory.stationaryVar_poissonSemigroup_le`: continuous-time $L^2(\pi)$ Poincaré
  contraction.
* `ProbabilityTheory.tvDistVec_vecMul_exp_add_le_of_relVarentropy`,
  `ProbabilityTheory.ctmcMixingTime_sub_le_of_relVarentropy`: Salez's varentropy mixing-window
  bounds.
* `ProbabilityTheory.HasContCutoff`, `ProbabilityTheory.hasContCutoff_of_window_ratio_tendsto_zero`,
  `ProbabilityTheory.hasContCutoff_of_mixingTime_div_relaxationTime_varentropy`: continuous-time
  cutoff and varentropy cutoff criterion.

## References

* Hong-Quan Tran, *Cutoff for the Glauber-Exclusion process in the full high-temperature regime:
  an information percolation approach*, arXiv:2310.15810 (2023) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped BigOperators ENNReal Matrix Topology ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. Symmetric truncation and unbounded Bakry–Émery local Poincaré inequalities -/

section SymmTrunc

variable {E : Type*}

/-- Symmetric $[-n, n]$-truncation `max (min (f x) n) (-n)` of a real-valued observable
$f : E \to \mathbb{R}$. -/
def symmTrunc (n : ℕ) (f : E → ℝ) (x : E) : ℝ :=
  max (min (f x) (n : ℝ)) (-(n : ℝ))

/-- Definitional unfolding of `ProbabilityTheory.symmTrunc`. -/
lemma symmTrunc_def (n : ℕ) (f : E → ℝ) :
    symmTrunc n f = fun x ↦ max (min (f x) (n : ℝ)) (-(n : ℝ)) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.symmTrunc`. -/
@[simp, grind =]
lemma symmTrunc_apply (n : ℕ) (f : E → ℝ) (x : E) :
    symmTrunc n f x = max (min (f x) (n : ℝ)) (-(n : ℝ)) := rfl

/-- Uniform pointwise bound $|f_n(x)| \le n$ for the symmetric truncation. -/
lemma abs_symmTrunc_le (n : ℕ) (f : E → ℝ) (x : E) :
    |symmTrunc n f x| ≤ (n : ℝ) := by
  rw [symmTrunc_apply, abs_le]
  exact ⟨le_max_right _ _, max_le (min_le_right _ _) (by linarith)⟩

private lemma symmTrunc_lipschitz (n : ℕ) (a b : ℝ) :
    |max (min a (n : ℝ)) (-(n : ℝ)) - max (min b (n : ℝ)) (-(n : ℝ))| ≤ |a - b| := by
  have hmin : |min a (n : ℝ) - min b (n : ℝ)| ≤ |a - b| := by
    rw [abs_le]
    rcases le_total a (n : ℝ) with ha | ha <;> rcases le_total b (n : ℝ) with hb | hb
    · rw [min_eq_left ha, min_eq_left hb]; exact abs_le.mp le_rfl
    · rw [min_eq_left ha, min_eq_right hb]
      exact ⟨by linarith [neg_abs_le (a - b)], by linarith [abs_nonneg (a - b)]⟩
    · rw [min_eq_right ha, min_eq_left hb]
      exact ⟨by linarith [abs_nonneg (a - b)],
        by linarith [le_abs_self (a - b), neg_le_abs (a - b)]⟩
    · rw [min_eq_right ha, min_eq_right hb, sub_self]
      exact ⟨by linarith [abs_nonneg (a - b)], abs_nonneg _⟩
  exact (abs_max_sub_max_le_abs _ _ _).trans hmin

/-- Monotonicity of squared increments under symmetric truncation:
$n \mapsto (f_n(x) - f_n(y))^2$ is nondecreasing. -/
theorem sq_sub_symmTrunc_mono (f : E → ℝ) (x y : E) :
    Monotone (fun n : ℕ ↦ (symmTrunc n f x - symmTrunc n f y) ^ 2) := by
  intro m n hmn
  have hcast : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
  have hcomp (z : E) :
      max (min (symmTrunc n f z) (m : ℝ)) (-(m : ℝ)) = symmTrunc m f z := by
    simp only [symmTrunc_apply]
    rcases le_total (f z) (-(n : ℝ)) with hz1 | hz1
    · rw [min_eq_left (hz1.trans (by linarith)), max_eq_right hz1,
        min_eq_left (by linarith), max_eq_right (by linarith),
        min_eq_left (hz1.trans (by linarith)), max_eq_right (hz1.trans (by linarith))]
    · rcases le_total (f z) (n : ℝ) with hz2 | hz2
      · rw [min_eq_left hz2, max_eq_left hz1]
      · have hn_nn : -(n : ℝ) ≤ (n : ℝ) := by linarith
        have hm_nn : -(m : ℝ) ≤ (m : ℝ) := by linarith
        rw [min_eq_right hz2, max_eq_left hn_nn, min_eq_right hcast,
          max_eq_left hm_nn, min_eq_right (hcast.trans hz2), max_eq_left hm_nn]
  have habs : |symmTrunc m f x - symmTrunc m f y| ≤ |symmTrunc n f x - symmTrunc n f y| := by
    rw [← hcomp x, ← hcomp y]
    exact symmTrunc_lipschitz m (symmTrunc n f x) (symmTrunc n f y)
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2

/-- Upper bound $(f_n(x) - f_n(y))^2 \le (f(x) - f(y))^2$ for all $n \in \mathbb{N}$. -/
lemma sq_sub_symmTrunc_le (n : ℕ) (f : E → ℝ) (x y : E) :
    (symmTrunc n f x - symmTrunc n f y) ^ 2 ≤ (f x - f y) ^ 2 := by
  simpa only [symmTrunc_apply, sq_abs] using
    pow_le_pow_left₀ (abs_nonneg _) (symmTrunc_lipschitz n (f x) (f y)) 2

/-- Pointwise convergence $(f_n(x) - f_n(y))^2 \to (f(x) - f(y))^2$ as $n \to \infty$. -/
theorem tendsto_sq_sub_symmTrunc (f : E → ℝ) (x y : E) :
    Tendsto (fun n : ℕ ↦ (symmTrunc n f x - symmTrunc n f y) ^ 2)
      atTop (𝓝 ((f x - f y) ^ 2)) := by
  obtain ⟨N, hN⟩ := exists_nat_ge (max |f x| |f y|)
  refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
  have hle : max |f x| |f y| ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
  have hx : |f x| ≤ (n : ℝ) := (le_max_left _ _).trans hle
  have hy : |f y| ≤ (n : ℝ) := (le_max_right _ _).trans hle
  rw [symmTrunc_apply, min_eq_left (abs_le.mp hx).2, max_eq_left (abs_le.mp hx).1,
    symmTrunc_apply, min_eq_left (abs_le.mp hy).2, max_eq_left (abs_le.mp hy).1]

end SymmTrunc

section UnboundedLocalPoincare

variable {E : Type*} [MeasurableSpace E]

/-- Symmetric truncation preserves measurability and upgrades it to
`MeasureTheory.IsBoundedMeasurable`. -/
lemma isBoundedMeasurable_symmTrunc (n : ℕ) {f : E → ℝ} (hf : Measurable f) :
    IsBoundedMeasurable (symmTrunc n f) :=
  ⟨(hf.min measurable_const).max measurable_const, (n : ℝ), abs_symmTrunc_le n f⟩

/-- Extended nonnegative diagonal carré du champ of a transition kernel $\kappa$ for an arbitrary
observable $f : E \to \mathbb{R}$,
$\Gamma_\kappa^+(f)(y) = \frac{1}{2} \int_E (f(z) - f(y))^2\,\kappa(y, \mathrm{d}z)$,
requiring no $\kappa(y, \cdot)$-integrability of $f$. -/
noncomputable def eCarreDuChamp (κ : Kernel E E) (f : E → ℝ) (y : E) : ℝ≥0∞ :=
  (1 / 2 : ℝ≥0∞) * ∫⁻ z, ENNReal.ofReal ((f z - f y) ^ 2) ∂(κ y)

/-- Definitional unfolding of `ProbabilityTheory.eCarreDuChamp`. -/
lemma eCarreDuChamp_def (κ : Kernel E E) (f : E → ℝ) :
    eCarreDuChamp κ f =
      fun y ↦ (1 / 2 : ℝ≥0∞) * ∫⁻ z, ENNReal.ofReal ((f z - f y) ^ 2) ∂(κ y) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.eCarreDuChamp`. -/
@[simp, grind =]
lemma eCarreDuChamp_apply (κ : Kernel E E) (f : E → ℝ) (y : E) :
    eCarreDuChamp κ f y = (1 / 2 : ℝ≥0∞) * ∫⁻ z, ENNReal.ofReal ((f z - f y) ^ 2) ∂(κ y) := rfl

/-- Measurability of $y \mapsto \Gamma_\kappa^+(f)(y)$ when $f : E \to \mathbb{R}$ is measurable. -/
lemma measurable_eCarreDuChamp (κ : Kernel E E) [IsSFiniteKernel κ] {f : E → ℝ}
    (hf : Measurable f) : Measurable (eCarreDuChamp κ f) := by
  have hjoint : Measurable (fun p : E × E ↦ ENNReal.ofReal ((f p.2 - f p.1) ^ 2)) :=
    (((hf.comp measurable_snd).sub (hf.comp measurable_fst)).pow_const 2).ennreal_ofReal
  exact measurable_const.mul hjoint.lintegral_kernel_prod_right

/-- Monotonicity of `eCarreDuChamp` under symmetric truncation. -/
lemma eCarreDuChamp_symmTrunc_mono (κ : Kernel E E) (f : E → ℝ) (y : E) :
    Monotone (fun n : ℕ ↦ eCarreDuChamp κ (symmTrunc n f) y) := fun _ _ hmn ↦
  mul_le_mul_of_nonneg_left
    (lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal (sq_sub_symmTrunc_mono f z y hmn)) zero_le

/-- Domination `eCarreDuChamp κ (symmTrunc n f) y ≤ eCarreDuChamp κ f y`. -/
lemma eCarreDuChamp_symmTrunc_le (κ : Kernel E E) (n : ℕ) (f : E → ℝ) (y : E) :
    eCarreDuChamp κ (symmTrunc n f) y ≤ eCarreDuChamp κ f y :=
  mul_le_mul_of_nonneg_left
    (lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal (sq_sub_symmTrunc_le n f z y)) zero_le

/-- Identification of `eCarreDuChamp` with `ENNReal.ofReal (markovCarreDuChamp κ f f y)` whenever
$f$ and $f^2$ are $\kappa(y, \cdot)$-integrable. -/
theorem eCarreDuChamp_eq_ofReal_markovCarreDuChamp (κ : Kernel E E) [IsMarkovKernel κ]
    {f : E → ℝ} {y : E} (hf : Integrable f (κ y))
    (hf2 : Integrable (fun z ↦ (f z) ^ 2) (κ y)) :
    eCarreDuChamp κ f y = ENNReal.ofReal (markovCarreDuChamp κ f f y) := by
  have hsq_int : Integrable (fun z ↦ (f z - f y) ^ 2) (κ y) := by
    have hrew : (fun z ↦ (f z - f y) ^ 2) =
        fun z ↦ (f z) ^ 2 - 2 * f y * f z + (f y) ^ 2 := by ext z; ring
    rw [hrew]
    exact (hf2.sub (hf.const_mul (2 * f y))).add (integrable_const ((f y) ^ 2))
  rw [eCarreDuChamp_apply,
    ← ofReal_integral_eq_lintegral_ofReal hsq_int (ae_of_all _ fun _ ↦ sq_nonneg _),
    ← two_mul_markovCarreDuChamp_self_eq_integral_sq κ hf hf2,
    ENNReal.ofReal_mul (by norm_num), ← mul_assoc, one_div,
    show (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal 2 = 1 by
      rw [ENNReal.ofReal_ofNat, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top],
    one_mul]

private lemma ofReal_variance_eq_half_lintegral_prod {ν : Measure E} [IsProbabilityMeasure ν]
    {g : E → ℝ} (hg_Lp : MemLp g 2 ν) :
    ENNReal.ofReal Var[g; ν] =
      (1 / 2 : ℝ≥0∞) * ∫⁻ z, ENNReal.ofReal ((g z.1 - g z.2) ^ 2) ∂(ν.prod ν) := by
  have hg_int : Integrable g ν := hg_Lp.integrable one_le_two
  have hg2_int : Integrable (fun y ↦ (g y) ^ 2) ν := hg_Lp.integrable_sq
  have h1 : Integrable (fun z : E × E ↦ (g z.1) ^ 2) (ν.prod ν) := hg2_int.comp_fst ν
  have h2 : Integrable (fun z : E × E ↦ (g z.2) ^ 2) (ν.prod ν) := hg2_int.comp_snd ν
  have h12 : Integrable (fun z : E × E ↦ (g z.1) ^ 2 + (g z.2) ^ 2) (ν.prod ν) := h1.add h2
  have h3 : Integrable (fun z : E × E ↦ 2 * (g z.1 * g z.2)) (ν.prod ν) :=
    (hg_int.mul_prod hg_int).const_mul 2
  have hrew : ∀ z : E × E, (g z.1 - g z.2) ^ 2 =
      (g z.1) ^ 2 + (g z.2) ^ 2 - 2 * (g z.1 * g z.2) := fun z ↦ by ring
  have hdiff_int : Integrable (fun z : E × E ↦ (g z.1 - g z.2) ^ 2) (ν.prod ν) := by
    simp_rw [hrew]; exact h12.sub h3
  have hprod_eq : ∫ z : E × E, (g z.1 - g z.2) ^ 2 ∂(ν.prod ν) = 2 * Var[g; ν] := by
    simp_rw [hrew]
    rw [integral_sub h12 h3, integral_add h1 h2,
      integral_fun_fst (fun y ↦ (g y) ^ 2), integral_fun_snd (fun y ↦ (g y) ^ 2),
      integral_const_mul, integral_prod_mul, probReal_univ, one_smul, variance_eq_sub hg_Lp]
    simp only [Pi.pow_apply]; ring
  rw [← ofReal_integral_eq_lintegral_ofReal hdiff_int (ae_of_all _ fun _ ↦ sq_nonneg _),
    hprod_eq, ENNReal.ofReal_mul (by norm_num), ← mul_assoc, one_div,
    show (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal 2 = 1 by
      rw [ENNReal.ofReal_ofNat, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top],
    one_mul]

private lemma memLp_of_bm {ν : Measure E} [IsFiniteMeasure ν] {g : E → ℝ}
    (hg : IsBoundedMeasurable g) : MemLp g 2 ν :=
  hg.exists_abs_le.elim fun M hM ↦ MemLp.of_bound hg.measurable.aestronglyMeasurable M
    (ae_of_all _ fun y ↦ by simpa only [Real.norm_eq_abs] using hM y)

private lemma memLp_and_variance_le_of_iter_prefactor (κ : Kernel E E) [IsMarkovKernel κ]
    (ν : Measure E) [IsProbabilityMeasure ν] {f : E → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : 0 ≤ C)
    (hstep : ∀ n : ℕ, Var[symmTrunc n f; ν] ≤
      C * ∫ y, markovCarreDuChamp κ (symmTrunc n f) (symmTrunc n f) y ∂ν)
    (hΓ_fin : ∫⁻ y, eCarreDuChamp κ f y ∂ν < ⊤) :
    MemLp f 2 ν ∧ Var[f; ν] ≤ C * (∫⁻ y, eCarreDuChamp κ f y ∂ν).toReal := by
  have hprod_le : (1 / 2 : ℝ≥0∞) * ∫⁻ z, ENNReal.ofReal ((f z.1 - f z.2) ^ 2) ∂(ν.prod ν) ≤
      ENNReal.ofReal C * ∫⁻ y, eCarreDuChamp κ f y ∂ν := by
    have hmeas_n : ∀ n : ℕ,
        Measurable (fun z : E × E ↦
          ENNReal.ofReal ((symmTrunc n f z.1 - symmTrunc n f z.2) ^ 2)) :=
      fun n ↦
        ((((isBoundedMeasurable_symmTrunc n hf).measurable.comp measurable_fst).sub
          ((isBoundedMeasurable_symmTrunc n hf).measurable.comp measurable_snd)).pow_const
            2).ennreal_ofReal
    have htend := lintegral_tendsto_of_tendsto_of_monotone (μ := ν.prod ν)
      (fun n ↦ (hmeas_n n).aemeasurable)
      (ae_of_all _ fun z _ _ hmn ↦ ENNReal.ofReal_le_ofReal (sq_sub_symmTrunc_mono f z.1 z.2 hmn))
      (ae_of_all _ fun z ↦ ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_sq_sub_symmTrunc f z.1 z.2))
    refine le_of_tendsto (ENNReal.Tendsto.const_mul htend (Or.inr (by simp)))
      (Eventually.of_forall fun n ↦ ?_)
    set g := symmTrunc n f
    have hg_bm : IsBoundedMeasurable g := isBoundedMeasurable_symmTrunc n hf
    have hΓ_bm : IsBoundedMeasurable (markovCarreDuChamp κ g g) :=
      isBoundedMeasurable_markovCarreDuChamp κ hg_bm hg_bm
    have hΓ_nn : ∀ y, 0 ≤ markovCarreDuChamp κ g g y := fun y ↦
      markovCarreDuChamp_self_nonneg κ hg_bm.integrable_finite (hg_bm.pow 2).integrable_finite
    have hΓ_eq : ENNReal.ofReal (∫ y, markovCarreDuChamp κ g g y ∂ν) =
        ∫⁻ y, eCarreDuChamp κ g y ∂ν := by
      rw [ofReal_integral_eq_lintegral_ofReal hΓ_bm.integrable_finite (ae_of_all _ hΓ_nn)]
      exact lintegral_congr fun y ↦
        (eCarreDuChamp_eq_ofReal_markovCarreDuChamp κ hg_bm.integrable_finite
          (hg_bm.pow 2).integrable_finite).symm
    rw [← ofReal_variance_eq_half_lintegral_prod (memLp_of_bm hg_bm)]
    calc ENNReal.ofReal Var[g; ν]
        ≤ ENNReal.ofReal (C * ∫ y, markovCarreDuChamp κ g g y ∂ν) :=
          ENNReal.ofReal_le_ofReal (hstep n)
      _ = ENNReal.ofReal C * ∫⁻ y, eCarreDuChamp κ g y ∂ν := by rw [ENNReal.ofReal_mul hC, hΓ_eq]
      _ ≤ ENNReal.ofReal C * ∫⁻ y, eCarreDuChamp κ f y ∂ν :=
          mul_le_mul_of_nonneg_left
            (lintegral_mono fun y ↦ eCarreDuChamp_symmTrunc_le κ n f y) zero_le
  have hprod_lt_top : ∫⁻ z, ENNReal.ofReal ((f z.1 - f z.2) ^ 2) ∂(ν.prod ν) < ⊤ := by
    have hmul_lt := hprod_le.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hΓ_fin)
    by_contra htop
    rw [top_le_iff.mp (not_lt.mp htop), ENNReal.mul_top (by norm_num)] at hmul_lt
    exact lt_irrefl ⊤ hmul_lt
  have hmeas_diff : Measurable (fun z : E × E ↦ ENNReal.ofReal ((f z.1 - f z.2) ^ 2)) :=
    (((hf.comp measurable_fst).sub (hf.comp measurable_snd)).pow_const 2).ennreal_ofReal
  rw [lintegral_prod _ hmeas_diff.aemeasurable] at hprod_lt_top
  obtain ⟨y₀, hy₀⟩ := (ae_lt_top hmeas_diff.lintegral_prod_right' hprod_lt_top.ne).exists
  have hf_Lp : MemLp f 2 ν := by
    have hsub_int : Integrable (fun x ↦ (f x - f y₀) ^ 2) ν := by
      refine ⟨((hf.sub measurable_const).pow_const 2).aestronglyMeasurable, ?_⟩
      simpa only [HasFiniteIntegral, ← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _),
        sub_sq_comm] using hy₀
    have hsub_Lp : MemLp (fun x ↦ f x - f y₀) 2 ν :=
      (memLp_two_iff_integrable_sq (hf.sub measurable_const).aestronglyMeasurable).mpr hsub_int
    have hfeq : f = (fun x ↦ f x - f y₀) + fun _ ↦ f y₀ := by ext x; simp
    exact hfeq ▸ hsub_Lp.add (memLp_const (f y₀))
  refine ⟨hf_Lp, ?_⟩
  have hle_ofReal : ENNReal.ofReal Var[f; ν] ≤
      ENNReal.ofReal (C * (∫⁻ y, eCarreDuChamp κ f y ∂ν).toReal) := by
    rw [ofReal_variance_eq_half_lintegral_prod hf_Lp, ENNReal.ofReal_mul hC,
      ENNReal.ofReal_toReal hΓ_fin.ne]
    exact hprod_le
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC ENNReal.toReal_nonneg)).mp hle_ofReal

/-- **Unbounded Bakry–Émery local Poincaré inequality (nonnegative curvature)**:
for any Markov kernel $\kappa$, probability measure $\nu$ representing $\mathcal{P}_t(\cdot)(x)$
on bounded measurable functions ($t \ge 0$), and measurable observable $f : E \to \mathbb{R}$,
if $\kappa$ has nonnegative Bakry–Émery curvature and $\int_E \Gamma_\kappa^+(f)\,\mathrm{d}\nu <
\infty$, then $f \in L^2(\nu)$ and $\mathrm{Var}_\nu(f) \le 2 t \int_E
\Gamma_\kappa^+(f)\,\mathrm{d}\nu$. -/
theorem memLp_and_variance_le_two_mul_of_nonneg_iter_bound (κ : Kernel E E) [IsMarkovKernel κ]
    (ν : Measure E) [IsProbabilityMeasure ν] {f : E → ℝ} {t : ℝ} {x : E}
    (ht : 0 ≤ t)
    (hBE : ∀ g : E → ℝ, IsBoundedMeasurable g → ∀ y : E, 0 ≤ markovCarreDuChampIter κ g g y)
    (hf : Measurable f)
    (hν : ∀ g : E → ℝ, IsBoundedMeasurable g → ∫ y, g y ∂ν = poissonSemigroup κ t g x)
    (hΓ_fin : ∫⁻ y, eCarreDuChamp κ f y ∂ν < ⊤) :
    MemLp f 2 ν ∧ Var[f; ν] ≤ 2 * t * (∫⁻ y, eCarreDuChamp κ f y ∂ν).toReal := by
  refine memLp_and_variance_le_of_iter_prefactor κ ν hf (mul_nonneg zero_le_two ht)
    (fun n ↦ ?_) hΓ_fin
  set g := symmTrunc n f
  have hg_bm : IsBoundedMeasurable g := isBoundedMeasurable_symmTrunc n hf
  have hloc := poissonSemigroup_sq_sub_sq_le_of_iter_bound κ hg_bm ht
    (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) (Icc 0 t))
    (fun s _ y ↦ by
      simpa using hBE (poissonSemigroup κ s g) (isBoundedMeasurable_poissonSemigroup κ s hg_bm) y)
    x
  have hint : 2 * ∫ s in (0 : ℝ)..t, Real.exp (-2 * ∫ _ in (0 : ℝ)..s, (0 : ℝ) ∂volume) =
      2 * t := by simp
  rw [hint, ← hν (fun y ↦ (g y) ^ 2) (hg_bm.pow 2), ← hν g hg_bm,
    ← hν (markovCarreDuChamp κ g g) (isBoundedMeasurable_markovCarreDuChamp κ hg_bm hg_bm)] at hloc
  have hvar : Var[g; ν] = ∫ y, (g y) ^ 2 ∂ν - (∫ y, g y ∂ν) ^ 2 :=
    variance_eq_sub (memLp_of_bm hg_bm)
  exact hvar.symm ▸ hloc

/-- Integrable-carré-du-champ specialization of the nonnegative-curvature unbounded local Poincaré
inequality. -/
theorem memLp_and_variance_le_two_mul_of_nonneg_iter_bound_integrable (κ : Kernel E E)
    [IsMarkovKernel κ] (ν : Measure E) [IsProbabilityMeasure ν] {f : E → ℝ} {t : ℝ} {x : E}
    (ht : 0 ≤ t)
    (hBE : ∀ g : E → ℝ, IsBoundedMeasurable g → ∀ y : E, 0 ≤ markovCarreDuChampIter κ g g y)
    (hf : Measurable f)
    (hν : ∀ g : E → ℝ, IsBoundedMeasurable g → ∫ y, g y ∂ν = poissonSemigroup κ t g x)
    (hf_int : ∀ y : E, Integrable f (κ y) ∧ Integrable (fun z ↦ (f z) ^ 2) (κ y))
    (hΓ_int : Integrable (fun y ↦ markovCarreDuChamp κ f f y) ν) :
    MemLp f 2 ν ∧ Var[f; ν] ≤ 2 * t * ∫ y, markovCarreDuChamp κ f f y ∂ν := by
  have hΓ_nn : ∀ y, 0 ≤ markovCarreDuChamp κ f f y :=
    fun y ↦ markovCarreDuChamp_self_nonneg κ (hf_int y).1 (hf_int y).2
  have hΓ_eq : (fun y ↦ eCarreDuChamp κ f y) =
      fun y ↦ ENNReal.ofReal (markovCarreDuChamp κ f f y) :=
    funext fun y ↦ eCarreDuChamp_eq_ofReal_markovCarreDuChamp κ (hf_int y).1 (hf_int y).2
  have hΓ_fin : ∫⁻ y, eCarreDuChamp κ f y ∂ν < ⊤ := by
    rw [hΓ_eq, ← ofReal_integral_eq_lintegral_ofReal hΓ_int (ae_of_all _ hΓ_nn)]
    exact ENNReal.ofReal_lt_top
  obtain ⟨hLp, hvar⟩ :=
    memLp_and_variance_le_two_mul_of_nonneg_iter_bound κ ν ht hBE hf hν hΓ_fin
  rw [hΓ_eq, ← ofReal_integral_eq_lintegral_ofReal hΓ_int (ae_of_all _ hΓ_nn),
    ENNReal.toReal_ofReal (integral_nonneg hΓ_nn)] at hvar
  exact ⟨hLp, hvar⟩

/-- **Unbounded Bakry–Émery local Poincaré inequality (positive curvature)**:
under $\Gamma_{2,\kappa}(g, g) \ge \rho\,\Gamma_\kappa(g, g)$ ($\rho > 0$) for bounded measurable
$g$, if $\int_E \Gamma_\kappa^+(f)\,\mathrm{d}\nu < \infty$, then $f \in L^2(\nu)$ and
$\mathrm{Var}_\nu(f) \le \frac{1 - e^{-2\rho t}}{\rho} \int_E \Gamma_\kappa^+(f)\,\mathrm{d}\nu$.
-/
theorem memLp_and_variance_le_inv_mul_of_pos_iter_bound (κ : Kernel E E) [IsMarkovKernel κ]
    (ν : Measure E) [IsProbabilityMeasure ν] {f : E → ℝ} {ρ t : ℝ} {x : E}
    (hρ : 0 < ρ) (ht : 0 ≤ t)
    (hBE : ∀ g : E → ℝ, IsBoundedMeasurable g → ∀ y : E,
      ρ * markovCarreDuChamp κ g g y ≤ markovCarreDuChampIter κ g g y)
    (hf : Measurable f)
    (hν : ∀ g : E → ℝ, IsBoundedMeasurable g → ∫ y, g y ∂ν = poissonSemigroup κ t g x)
    (hΓ_fin : ∫⁻ y, eCarreDuChamp κ f y ∂ν < ⊤) :
    MemLp f 2 ν ∧
      Var[f; ν] ≤ ((1 - Real.exp (-2 * ρ * t)) / ρ) *
        (∫⁻ y, eCarreDuChamp κ f y ∂ν).toReal := by
  have hC : 0 ≤ (1 - Real.exp (-2 * ρ * t)) / ρ :=
    div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))) hρ.le
  refine memLp_and_variance_le_of_iter_prefactor κ ν hf hC (fun n ↦ ?_) hΓ_fin
  set g := symmTrunc n f
  have hg_bm : IsBoundedMeasurable g := isBoundedMeasurable_symmTrunc n hf
  have hloc := poissonSemigroup_sq_sub_sq_le_of_const_iter_bound κ hg_bm hρ ht
    (fun s _ y ↦ hBE (poissonSemigroup κ s g) (isBoundedMeasurable_poissonSemigroup κ s hg_bm) y) x
  rw [← hν (fun y ↦ (g y) ^ 2) (hg_bm.pow 2), ← hν g hg_bm,
    ← hν (markovCarreDuChamp κ g g) (isBoundedMeasurable_markovCarreDuChamp κ hg_bm hg_bm)] at hloc
  have hvar : Var[g; ν] = ∫ y, (g y) ^ 2 ∂ν - (∫ y, g y ∂ν) ^ 2 :=
    variance_eq_sub (memLp_of_bm hg_bm)
  exact hvar.symm ▸ hloc

/-- Uniform-in-time positive-curvature local Poincaré inequality
$\mathrm{Var}_\nu(f) \le \frac{1}{\rho} \int_E \Gamma_\kappa^+(f)\,\mathrm{d}\nu$. -/
theorem memLp_and_variance_le_one_div_mul_of_pos_iter_bound (κ : Kernel E E) [IsMarkovKernel κ]
    (ν : Measure E) [IsProbabilityMeasure ν] {f : E → ℝ} {ρ t : ℝ} {x : E}
    (hρ : 0 < ρ) (ht : 0 ≤ t)
    (hBE : ∀ g : E → ℝ, IsBoundedMeasurable g → ∀ y : E,
      ρ * markovCarreDuChamp κ g g y ≤ markovCarreDuChampIter κ g g y)
    (hf : Measurable f)
    (hν : ∀ g : E → ℝ, IsBoundedMeasurable g → ∫ y, g y ∂ν = poissonSemigroup κ t g x)
    (hΓ_fin : ∫⁻ y, eCarreDuChamp κ f y ∂ν < ⊤) :
    MemLp f 2 ν ∧ Var[f; ν] ≤ (1 / ρ) * (∫⁻ y, eCarreDuChamp κ f y ∂ν).toReal := by
  obtain ⟨hLp, hvar⟩ := memLp_and_variance_le_inv_mul_of_pos_iter_bound κ ν hρ ht hBE hf hν hΓ_fin
  refine ⟨hLp, hvar.trans (mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg)⟩
  exact div_le_div_of_nonneg_right (sub_le_self 1 (Real.exp_nonneg _)) hρ.le

end UnboundedLocalPoincare

/-! ### 2. Continuous-time spectral-gap contraction and Salez varentropy mixing window -/

section ContinuousTimeSpectralAndSalez

variable {S : Type*}

/-- Rate-$1$ continuous-time Markov generator $Q = P - I$ associated with a kernel $\kappa$,
defined as `κ.toMatrix.map NNReal.toReal - 1`. -/
noncomputable def rateOneGenerator [DecidableEq S] [MeasurableSpace S]
    (κ : Kernel S S) : Matrix S S ℝ :=
  κ.toMatrix.map NNReal.toReal - (1 : Matrix S S ℝ)

/-- Definitional unfolding of `ProbabilityTheory.rateOneGenerator`. -/
lemma rateOneGenerator_def [DecidableEq S] [MeasurableSpace S] (κ : Kernel S S) :
    rateOneGenerator κ = κ.toMatrix.map NNReal.toReal - (1 : Matrix S S ℝ) := rfl

/-- Entrywise evaluation of `ProbabilityTheory.rateOneGenerator`. -/
@[simp, grind =]
lemma rateOneGenerator_apply [DecidableEq S] [MeasurableSpace S]
    (κ : Kernel S S) (x y : S) :
    rateOneGenerator κ x y = (κ x).real {y} - (1 : Matrix S S ℝ) x y := by
  rw [rateOneGenerator, Matrix.sub_apply, Matrix.map_apply, Kernel.toMatrix_apply, Measure.real_def]
  rfl

/-- The rate-$1$ generator `rateOneGenerator κ` of a finite Markov kernel is a
`Matrix.IsMarkovGenerator`. -/
theorem isMarkovGenerator_toMatrix_sub_one [Fintype S] [DecidableEq S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ] :
    (rateOneGenerator κ).IsMarkovGenerator := by
  rw [Matrix.isMarkovGenerator_iff]
  refine ⟨Matrix.isMetzler_iff.mpr fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · simp [hij, measureReal_nonneg]
  · simp only [rateOneGenerator_apply, Matrix.one_apply, Finset.sum_sub_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, MeasureTheory.sum_measureReal_singleton, Finset.coe_univ,
      probReal_univ, sub_self]

/-- Any $\kappa$-invariant finite measure $\pi$ gives a left-null row vector for
`rateOneGenerator κ`. -/
theorem vecMul_toMatrix_sub_one_eq_zero [Fintype S] [DecidableEq S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {κ : Kernel S S} [IsFiniteKernel κ] {π : Measure S}
    [IsFiniteMeasure π] (hπ : κ.Invariant π) :
    (fun x ↦ π.real {x}) ᵥ* rateOneGenerator κ = 0 := by
  ext y
  simp only [Matrix.vecMul, dotProduct, rateOneGenerator_apply, Matrix.one_apply, mul_sub,
    mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, Pi.zero_apply]
  have h := Kernel.invariant_iff_singleton.mp hπ y
  rw [tsum_fintype] at h
  have hsum : (∑ x : S, π.real {x} * (κ x).real {y}) = π.real {y} := by
    rw [Measure.real_def, ← h, ENNReal.toReal_sum]
    · exact Finset.sum_congr rfl fun _ _ ↦ by rw [ENNReal.toReal_mul, Measure.real_def]; rfl
    · intro x _; exact ENNReal.mul_ne_top (measure_ne_top π {x}) (measure_ne_top (κ x) {y})
  linarith

/-- Identification of the rate-$1$ Poisson-continuized semigroup `poissonSemigroup κ t g` with the
matrix exponential action `(NormedSpace.exp (t • rateOneGenerator κ)).mulVec g`. -/
theorem poissonSemigroup_eq_mulVec_exp [Fintype S] [DecidableEq S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] (κ : Kernel S S) [IsMarkovKernel κ] (t : ℝ) (g : S → ℝ) :
    poissonSemigroup κ t g = (NormedSpace.exp (t • rateOneGenerator κ)).mulVec g := by
  ext x
  have hsum := Matrix.hasSum_exp_smul_uniformizedChain_apply (rateOneGenerator κ)
    (by norm_num : (1 : ℝ) ≠ 0) t
  have hunif : Matrix.uniformizedChain (rateOneGenerator κ) 1 =
      κ.toMatrix.map NNReal.toReal := by
    ext i j
    rw [Matrix.uniformizedChain_apply, rateOneGenerator_apply, Matrix.map_apply,
      Kernel.toMatrix_apply]
    by_cases hij : i = j
    · subst hij
      rw [Matrix.one_apply_eq, inv_one, one_mul, add_sub_cancel, Measure.real_def]
      rfl
    · rw [Matrix.one_apply_ne hij, sub_zero, zero_add, inv_one, one_mul, Measure.real_def]
      rfl
  have hpow_eq : ∀ n : ℕ, ∀ y : S,
      (Matrix.uniformizedChain (rateOneGenerator κ) 1 ^ n) x y = ((κ ^ n) x).real {y} := by
    intro n y
    rw [hunif]
    have hmap_pow : (κ.toMatrix.map NNReal.toReal) ^ n =
        (κ ^ n).toMatrix.map NNReal.toReal := by
      rw [Kernel.toMatrix_pow]
      induction n with
      | zero => ext a b; by_cases hab : a = b <;> simp [hab]
      | succ k ih =>
        rw [pow_succ, pow_succ, ih]; ext a b; simp [Matrix.mul_apply]
    rw [hmap_pow, Matrix.map_apply, Kernel.toMatrix_apply]; rfl
  have hexp_mulVec : (NormedSpace.exp (t • rateOneGenerator κ)).mulVec g x =
      ∑' n : ℕ, Real.exp (-t) * (t ^ n / (n.factorial : ℝ)) *
        ∑ y : S, ((κ ^ n) x).real {y} * g y := by
    rw [Matrix.mulVec, dotProduct]
    have hy (y : S) : HasSum (fun n : ℕ ↦
        Real.exp (-t) * (t ^ n / (n.factorial : ℝ)) * (((κ ^ n) x).real {y} * g y))
        (NormedSpace.exp (t • rateOneGenerator κ) x y * g y) := by
      refine ((hsum x y).mul_right (g y)).congr_fun fun n ↦ ?_
      rw [one_mul, hpow_eq n y]; ring
    rw [← (hasSum_sum fun y _ ↦ hy y).tsum_eq]
    refine tsum_congr fun n ↦ ?_
    rw [Finset.mul_sum]
  rw [hexp_mulVec, poissonSemigroup_apply, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [← Kernel.stationaryMean_eq_integral ((κ ^ n) x) g, Kernel.stationaryMean_def]
  ring

/-- Time-$t$ row distribution of a continuous-time matrix semigroup started at $x_0 \in S$,
constructed as a measure on $S$ without proof obligations in its arguments. -/
noncomputable def ctmcRowMeasure [Fintype S] [DecidableEq S] [MeasurableSpace S]
    (Q : Matrix S S ℝ) (x₀ : S) (t : ℝ) : Measure S :=
  Measure.sum fun y : S ↦ ENNReal.ofReal (NormedSpace.exp (t • Q) x₀ y) • Measure.dirac y

/-- Definitional unfolding of `ProbabilityTheory.ctmcRowMeasure`. -/
lemma ctmcRowMeasure_def [Fintype S] [DecidableEq S] [MeasurableSpace S]
    (Q : Matrix S S ℝ) (x₀ : S) (t : ℝ) :
    ctmcRowMeasure Q x₀ t =
      Measure.sum fun y : S ↦ ENNReal.ofReal (NormedSpace.exp (t • Q) x₀ y) • Measure.dirac y :=
  rfl

/-- Singleton measure of `ProbabilityTheory.ctmcRowMeasure`. -/
@[simp, grind =]
lemma ctmcRowMeasure_apply_singleton [Fintype S] [DecidableEq S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (Q : Matrix S S ℝ) (x₀ : S) (t : ℝ) (y : S) :
    ctmcRowMeasure Q x₀ t {y} = ENNReal.ofReal (NormedSpace.exp (t • Q) x₀ y) := by
  rw [ctmcRowMeasure_def, Measure.sum_apply _ (measurableSet_singleton y), tsum_fintype]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton y)]
  rw [Finset.sum_eq_single y (fun z _ hzy ↦ by simp [hzy])
    (fun h ↦ False.elim (h (Finset.mem_univ y)))]
  simp

/-- Real singleton mass of `ProbabilityTheory.ctmcRowMeasure` when the exponential matrix is
entrywise nonnegative. -/
lemma ctmcRowMeasure_real_singleton [Fintype S] [DecidableEq S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) (x₀ : S)
    {t : ℝ} (ht : 0 ≤ t) (y : S) :
    (ctmcRowMeasure Q x₀ t).real {y} = NormedSpace.exp (t • Q) x₀ y := by
  rw [Measure.real, ctmcRowMeasure_apply_singleton,
    ENNReal.toReal_ofReal ((Matrix.isStochasticMatrix_exp_smul hQ ht).nonneg x₀ y)]

/-- `ProbabilityTheory.ctmcRowMeasure` is a probability measure whenever $Q$ is a Markov
generator and $t \ge 0$. -/
lemma isProbabilityMeasure_ctmcRowMeasure [Fintype S] [DecidableEq S] [MeasurableSpace S]
    {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) (x₀ : S)
    {t : ℝ} (ht : 0 ≤ t) : IsProbabilityMeasure (ctmcRowMeasure Q x₀ t) := by
  refine ⟨?_⟩
  rw [ctmcRowMeasure_def, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun y _ ↦
      (Matrix.isStochasticMatrix_exp_smul hQ ht).nonneg x₀ y,
    (Matrix.isStochasticMatrix_exp_smul hQ ht).row_sum x₀, ENNReal.ofReal_one]

/-- Detailed balance transfers from a finite kernel $\kappa$ to the continuous-time transition
semigroup `NormedSpace.exp (s • rateOneGenerator κ)`. -/
theorem isReversibleMeasure_exp_smul_toMatrix_sub_one [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {κ : Kernel S S} {π : Measure S}
    (hrev : κ.IsReversible π) (s : ℝ) :
    IsReversibleMeasure (NormedSpace.exp (s • rateOneGenerator κ)) (fun x ↦ π.real {x}) := by
  set Q := rateOneGenerator κ
  have hQ_rev : IsReversibleMeasure Q (fun x ↦ π.real {x}) := fun x y ↦ by
    have hxy : π.real {x} * (κ x).real {y} = π.real {y} * (κ y).real {x} := by
      simpa only [Measure.real_def, ENNReal.toReal_mul] using
        congrArg ENNReal.toReal (Kernel.isReversible_iff_singleton.mp hrev x y)
    simp only [Q, rateOneGenerator_apply, Matrix.one_apply]
    by_cases h : x = y
    · subst h; rfl
    · simp [h, Ne.symm h, hxy]
  intro x y
  open scoped Matrix.Norms.Operator in
  have hsum : HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹ * s ^ n) • (Q ^ n))
      (NormedSpace.exp (s • Q)) :=
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (s • Q)).congr_fun fun n ↦ by
      rw [smul_pow, smul_smul]
  have hxy_eval (a b : S) : HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹ * s ^ n) * (Q ^ n) a b)
      (NormedSpace.exp (s • Q) a b) :=
    (hsum.map (⟨⟨fun A : Matrix S S ℝ ↦ A a b, rfl⟩, fun _ _ ↦ rfl⟩ : Matrix S S ℝ →+ ℝ)
      (continuous_apply_apply a b)).congr_fun fun _ ↦ rfl
  exact ((hxy_eval x y).mul_left (π.real {x})).unique
    (((hxy_eval y x).mul_left (π.real {y})).congr_fun fun n ↦ by
      have h := hQ_rev.pow n x y
      linear_combination ((n.factorial : ℝ)⁻¹ * s ^ n) * h)

/-- Reversible density evolution: if $\kappa$ is $\pi$-reversible with $\pi(\{x\}) > 0$
everywhere and $h(x) = \mu(x) / \pi(\{x\})$, then
$(\mu \exp(s Q))(y) = \pi(\{y\})\,(\exp(s Q) h)(y)$. -/
theorem vecMul_exp_smul_eq_mul_mulVec [Fintype S] [DecidableEq S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {κ : Kernel S S} {π : Measure S}
    (hrev : κ.IsReversible π) (hπ_pos : ∀ x : S, 0 < π.real {x}) (μ : S → ℝ) (s : ℝ) (y : S) :
    (μ ᵥ* NormedSpace.exp (s • rateOneGenerator κ)) y =
      π.real {y} * (NormedSpace.exp (s • rateOneGenerator κ)).mulVec
        (fun x ↦ μ x / π.real {x}) y := by
  rw [Matrix.vecMul, Matrix.mulVec, dotProduct, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have h := isReversibleMeasure_exp_smul_toMatrix_sub_one hrev s x y
  have hxne : π.real {x} ≠ 0 := (hπ_pos x).ne'
  calc μ x * NormedSpace.exp (s • rateOneGenerator κ) x y
      = (μ x / π.real {x}) * (π.real {x} * NormedSpace.exp (s • rateOneGenerator κ) x y) := by
        field_simp [hxne]
    _ = (μ x / π.real {x}) * (π.real {y} * NormedSpace.exp (s • rateOneGenerator κ) y x) := by
        rw [h]
    _ = π.real {y} * (NormedSpace.exp (s • rateOneGenerator κ) y x * (μ x / π.real {x})) := by
        ring

private lemma hasDerivAt_stationaryVar_poissonSemigroup [Fintype S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] {κ : Kernel S S} [IsMarkovKernel κ] {π : Measure S}
    [IsProbabilityMeasure π] (hπ : κ.Invariant π) (g : S → ℝ) (t : ℝ) :
    HasDerivAt (fun r ↦ Kernel.stationaryVar π (poissonSemigroup κ r g))
      (-2 * κ.dirichletEnergy π (poissonSemigroup κ t g)) t := by
  let u : ℝ → S → ℝ := fun r ↦ poissonSemigroup κ r g
  have hu_deriv : ∀ x : S, HasDerivAt (fun r ↦ u r x) (markovDiffGenerator κ (u t) x) t :=
    fun x ↦ hasDerivAt_poissonSemigroup_comm κ (isBoundedMeasurable_of_discrete g) t x
  have hsum_sq : HasDerivAt (fun r ↦ ∑ x : S, π.real {x} * (u r x) ^ 2)
      (∑ x : S, π.real {x} * (2 * u t x * markovDiffGenerator κ (u t) x)) t := by
    have hd := HasDerivAt.sum fun x (_ : x ∈ Finset.univ) ↦
      (((hu_deriv x).pow 2).const_mul (π.real {x}))
    have hfn : (∑ x : S, fun r : ℝ ↦ π.real {x} * (u r x) ^ 2) =
        fun r ↦ ∑ x : S, π.real {x} * (u r x) ^ 2 := by ext r; simp
    exact (hfn ▸ hd).congr_deriv (Finset.sum_congr rfl fun x _ ↦ by ring)
  have hmean_deriv : HasDerivAt (fun r ↦ Kernel.stationaryMean π (u r)) 0 t := by
    have hd := HasDerivAt.sum fun x (_ : x ∈ Finset.univ) ↦ ((hu_deriv x).const_mul (π.real {x}))
    have hfn : (∑ x : S, fun r : ℝ ↦ π.real {x} * u r x) =
        fun r ↦ Kernel.stationaryMean π (u r) := by
      ext r; simp [Kernel.stationaryMean_def]
    have hzero : (∑ x : S, π.real {x} * markovDiffGenerator κ (u t) x) = 0 := by
      have hm := hπ.stationaryMean_markovStepOp (u t)
      simp_rw [Kernel.stationaryMean_def, markovDiffGenerator_apply, mul_sub,
        Finset.sum_sub_distrib] at hm ⊢
      linarith
    exact (hfn ▸ hd).congr_deriv hzero
  have hvar_eq : (fun r ↦ Kernel.stationaryVar π (u r)) =
      fun r ↦ (∑ x : S, π.real {x} * (u r x) ^ 2) - (Kernel.stationaryMean π (u r)) ^ 2 := by
    ext r; rw [Kernel.stationaryVar_eq_sub_sq_mean, Kernel.stationaryInner_self_eq_sum_sq]
  rw [hvar_eq]
  refine (hsum_sq.sub (hmean_deriv.pow 2)).congr_deriv ?_
  rw [Kernel.dirichletEnergy_def, Kernel.dirichletForm_def, Kernel.stationaryInner_def,
    Finset.mul_sum]
  simp only [mul_zero, sub_zero]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [markovDiffGenerator_apply]; ring

/-- **Continuous-time $L^2(\pi)$ Poincaré contraction**: for any finite-state Markov kernel
$\kappa$ with invariant probability measure $\pi$, any observable $g : S \to \mathbb{R}$, and any
$s \ge 0$,
$\mathrm{Var}_\pi(\mathcal{P}_s g) \le e^{-2\gamma(\kappa, \pi) s}\,\mathrm{Var}_\pi(g)$. -/
theorem stationaryVar_poissonSemigroup_le [Fintype S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] {κ : Kernel S S} [IsMarkovKernel κ] {π : Measure S}
    [IsProbabilityMeasure π] (hπ : κ.Invariant π) (g : S → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    Kernel.stationaryVar π (poissonSemigroup κ s g) ≤
      Real.exp (-2 * κ.spectralGap π * s) * Kernel.stationaryVar π g := by
  let γ := κ.spectralGap π
  let Φ : ℝ → ℝ := fun r ↦ Real.exp (2 * γ * r) * Kernel.stationaryVar π (poissonSemigroup κ r g)
  have hderiv : ∀ r : ℝ, HasDerivAt Φ
      (2 * Real.exp (2 * γ * r) *
        (γ * Kernel.stationaryVar π (poissonSemigroup κ r g) -
          κ.dirichletEnergy π (poissonSemigroup κ r g))) r := fun r ↦ by
    have hexp : HasDerivAt (fun t ↦ Real.exp (2 * γ * t)) (2 * γ * Real.exp (2 * γ * r)) r := by
      have hd : HasDerivAt (fun t : ℝ ↦ 2 * γ * t) (2 * γ) r := by
        simpa using (hasDerivAt_id r).const_mul (2 * γ)
      exact hd.exp.congr_deriv (by ring)
    exact (hexp.mul (hasDerivAt_stationaryVar_poissonSemigroup hπ g r)).congr_deriv (by ring)
  have hanti : Antitone Φ := antitone_of_deriv_nonpos
    (fun r ↦ (hderiv r).differentiableAt)
    (fun r ↦ by
      rw [(hderiv r).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg zero_le_two (Real.exp_nonneg _))
        (sub_nonpos.mpr (hπ.isPoincareConstant_spectralGap (poissonSemigroup κ r g))))
  have hΦ := hanti hs
  dsimp only [Φ] at hΦ
  rw [mul_zero, Real.exp_zero, one_mul,
    show poissonSemigroup κ 0 g = g from
      funext fun x ↦ poissonSemigroup_zero_time κ Measurable.of_discrete x] at hΦ
  calc Kernel.stationaryVar π (poissonSemigroup κ s g)
      = Real.exp (-2 * γ * s) * (Real.exp (2 * γ * s) *
          Kernel.stationaryVar π (poissonSemigroup κ s g)) := by
        rw [← mul_assoc, ← Real.exp_add, show -2 * γ * s + 2 * γ * s = 0 by ring, Real.exp_zero,
          one_mul]
    _ ≤ Real.exp (-2 * γ * s) * Kernel.stationaryVar π g :=
        mul_le_mul_of_nonneg_left hΦ (Real.exp_nonneg _)

/-- Total-variation spectral-gap contraction bound for a reversible finite-state CTMC:
for any initial probability vector $\nu$ and $t \ge 0$,
$d_{\mathrm{TV}}(\nu \exp(t Q), \pi) \le
\frac{1}{2} e^{-\gamma t} \sqrt{\mathrm{Var}_\pi(\nu / \pi)}$. -/
theorem tvDistVec_vecMul_exp_smul_le_of_spectralGap [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] {κ : Kernel S S} [IsMarkovKernel κ]
    {π : Measure S} [IsProbabilityMeasure π] (hrev : κ.IsReversible π)
    (hπ_pos : ∀ x : S, 0 < π.real {x}) {ν : S → ℝ} (hν : IsProbDist ν) {t : ℝ} (ht : 0 ≤ t) :
    tvDistVec (ν ᵥ* NormedSpace.exp (t • rateOneGenerator κ)) (fun x ↦ π.real {x}) ≤
      (1 / 2 : ℝ) * Real.exp (-(κ.spectralGap π) * t) *
        Real.sqrt (Kernel.stationaryVar π (fun x ↦ ν x / π.real {x})) := by
  let Q := rateOneGenerator κ
  let h : S → ℝ := fun x ↦ ν x / π.real {x}
  have hmean_t : Kernel.stationaryMean π (poissonSemigroup κ t h) = 1 := by
    rw [Kernel.stationaryMean_def]
    have hpt : ∀ y : S, π.real {y} * poissonSemigroup κ t h y =
        (ν ᵥ* NormedSpace.exp (t • Q)) y := fun y ↦ by
      rw [poissonSemigroup_eq_mulVec_exp κ t h, ← vecMul_exp_smul_eq_mul_mulVec hrev hπ_pos ν t y]
    simp_rw [hpt]
    exact (Matrix.isProbDist_vecMul_exp_smul (isMarkovGenerator_toMatrix_sub_one κ) ht
      hν).sum_eq_one
  have hcs : (∑ y : S, π.real {y} * |poissonSemigroup κ t h y - 1|) ^ 2 ≤
      Kernel.stationaryVar π (poissonSemigroup κ t h) := by
    rw [Kernel.stationaryVar_def, hmean_t]
    simpa [MeasureTheory.sum_measureReal_singleton] using
      Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
        (r := fun y : S ↦ π.real {y} * |poissonSemigroup κ t h y - 1|)
        (f := fun y : S ↦ π.real {y})
        (g := fun y : S ↦ π.real {y} * (poissonSemigroup κ t h y - 1) ^ 2)
        (fun _ _ ↦ measureReal_nonneg) (fun _ _ ↦ mul_nonneg measureReal_nonneg (sq_nonneg _))
        (fun y _ ↦ le_of_eq (by rw [mul_pow, sq_abs]; ring))
  have htv_eq : tvDistVec (ν ᵥ* NormedSpace.exp (t • Q)) (fun x ↦ π.real {x}) =
      (1 / 2 : ℝ) * ∑ y : S, π.real {y} * |poissonSemigroup κ t h y - 1| := by
    rw [tvDistVec_apply]
    congr 1
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [vecMul_exp_smul_eq_mul_mulVec hrev hπ_pos ν t y, ← poissonSemigroup_eq_mulVec_exp κ t h,
      ← mul_sub_one, abs_mul, abs_of_pos (hπ_pos y)]
  have hsq : (∑ y : S, π.real {y} * |poissonSemigroup κ t h y - 1|) ^ 2 ≤
      (Real.exp (-(κ.spectralGap π) * t) * Real.sqrt (Kernel.stationaryVar π h)) ^ 2 := by
    rw [mul_pow, ← Real.exp_natCast_mul, Real.sq_sqrt (Kernel.stationaryVar_nonneg π h),
      show (2 : ℕ) * (-(κ.spectralGap π) * t) = -2 * κ.spectralGap π * t by ring]
    exact hcs.trans (stationaryVar_poissonSemigroup_le hrev.invariant h ht)
  rw [htv_eq, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (le_of_sq_le_sq hsq (mul_nonneg (Real.exp_nonneg _) (Real.sqrt_nonneg _))) (by norm_num)

private lemma nonempty_of_isProbabilityMeasure {S : Type*} [MeasurableSpace S]
    (π : Measure S) [IsProbabilityMeasure π] : Nonempty S := by
  by_contra hempty
  have h1 := probReal_univ (μ := π)
  rw [Set.univ_eq_empty_iff.mpr (not_nonempty_iff.mp hempty), measureReal_empty] at h1
  norm_num at h1

/-- Worst-case continuous-time exponential mixing bound from positive spectral gap. -/
theorem ctmcMaxTvDist_le_exp_of_spectralGap_pos [Fintype S] [DecidableEq S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] {κ : Kernel S S} [IsMarkovKernel κ] {π : Measure S}
    [IsProbabilityMeasure π] (hrev : κ.IsReversible π) (hπ_pos : ∀ x : S, 0 < π.real {x})
    {t : ℝ} (ht : 0 ≤ t) :
    (rateOneGenerator κ).ctmcMaxTvDist (fun x ↦ π.real {x}) t ≤
      (1 / 2 : ℝ) * Real.exp (-(κ.spectralGap π) * t) *
        Real.sqrt (Finset.univ.sup'
          (Finset.univ_nonempty_iff.mpr (nonempty_of_isProbabilityMeasure π))
          (fun x : S ↦ (1 - π.real {x}) / π.real {x})) := by
  have : Nonempty S := nonempty_of_isProbabilityMeasure π
  rw [Matrix.ctmcMaxTvDist_eq_sup']
  refine Finset.sup'_le _ _ fun x _ ↦ ?_
  have hrow : NormedSpace.exp (t • rateOneGenerator κ) x =
      (Pi.single x (1 : ℝ) : S → ℝ) ᵥ* NormedSpace.exp (t • rateOneGenerator κ) := by
    ext y; simp [Matrix.vecMul, dotProduct, Pi.single_apply]
  rw [hrow]
  refine (tvDistVec_vecMul_exp_smul_le_of_spectralGap hrev hπ_pos (isProbDist_pi_single x) ht).trans
    ?_
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
  have hvar : Kernel.stationaryVar π (fun y ↦ (Pi.single x (1 : ℝ) : S → ℝ) y / π.real {y}) =
      (1 - π.real {x}) / π.real {x} := by
    rw [Kernel.stationaryVar_eq_sub_sq_mean, Kernel.stationaryInner_def, Kernel.stationaryMean_def]
    have hmean : (∑ y : S, π.real {y} * ((Pi.single x (1 : ℝ) : S → ℝ) y / π.real {y})) = 1 := by
      rw [Finset.sum_eq_single x (fun y _ hyx ↦ by simp [hyx])
        (fun hx ↦ False.elim (hx (Finset.mem_univ x)))]
      simp [mul_inv_cancel₀ (hπ_pos x).ne']
    have hsq : (∑ y : S, π.real {y} * ((Pi.single x (1 : ℝ) : S → ℝ) y / π.real {y}) *
        ((Pi.single x (1 : ℝ) : S → ℝ) y / π.real {y})) = (π.real {x})⁻¹ := by
      rw [Finset.sum_eq_single x (fun y _ hyx ↦ by simp [hyx])
        (fun hx ↦ False.elim (hx (Finset.mem_univ x)))]
      simp [mul_inv_cancel₀ (hπ_pos x).ne']
    rw [hmean, hsq]
    field_simp [(hπ_pos x).ne']
  exact hvar.le.trans (Finset.le_sup' (fun z : S ↦ (1 - π.real {z}) / π.real {z})
    (Finset.mem_univ x))

/-- Every reversible finite-state CTMC with strictly positive spectral gap mixes to $0$ in total
variation as $t \to \infty$. -/
theorem tendsto_ctmcMaxTvDist_zero_of_spectralGap_pos [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] {κ : Kernel S S} [IsMarkovKernel κ]
    {π : Measure S} [IsProbabilityMeasure π] (hrev : κ.IsReversible π)
    (hπ_pos : ∀ x : S, 0 < π.real {x}) (hγ : 0 < κ.spectralGap π) :
    Tendsto ((rateOneGenerator κ).ctmcMaxTvDist (fun x ↦ π.real {x})) atTop (𝓝 0) := by
  have : Nonempty S := nonempty_of_isProbabilityMeasure π
  set C := (1 / 2 : ℝ) *
    Real.sqrt (Finset.univ.sup' Finset.univ_nonempty (fun x : S ↦ (1 - π.real {x}) / π.real {x}))
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-(κ.spectralGap π) * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hγ) tendsto_id)
  have hlim : Tendsto (fun t : ℝ ↦ C * Real.exp (-(κ.spectralGap π) * t)) atTop (𝓝 0) := by
    simpa [mul_zero] using tendsto_const_nhds.mul hexp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun t ↦ Matrix.ctmcMaxTvDist_nonneg _ _ _) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  calc (rateOneGenerator κ).ctmcMaxTvDist (fun x ↦ π.real {x}) t
      ≤ (1 / 2 : ℝ) * Real.exp (-(κ.spectralGap π) * t) *
          Real.sqrt (Finset.univ.sup' Finset.univ_nonempty
            (fun x : S ↦ (1 - π.real {x}) / π.real {x})) :=
        ctmcMaxTvDist_le_exp_of_spectralGap_pos hrev hπ_pos ht
    _ = C * Real.exp (-(κ.spectralGap π) * t) := by ring

/-- For every $\varepsilon > 0$, a finite-state reversible CTMC with strictly positive spectral gap
attains total-variation distance $\le \varepsilon$ in finite time. -/
theorem exists_ctmcMaxTvDist_le_of_spectralGap_pos [Fintype S] [DecidableEq S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] {κ : Kernel S S} [IsMarkovKernel κ] {π : Measure S}
    [IsProbabilityMeasure π] (hrev : κ.IsReversible π) (hπ_pos : ∀ x : S, 0 < π.real {x})
    (hγ : 0 < κ.spectralGap π) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, 0 ≤ t ∧ (rateOneGenerator κ).ctmcMaxTvDist (fun x ↦ π.real {x}) t ≤ ε := by
  obtain ⟨T, hT⟩ := (Metric.tendsto_atTop.mp
    (tendsto_ctmcMaxTvDist_zero_of_spectralGap_pos hrev hπ_pos hγ)) ε hε
  refine ⟨max T 0, le_max_right T 0, ?_⟩
  simpa [Real.dist_eq, abs_of_nonneg
    (Matrix.ctmcMaxTvDist_nonneg (rateOneGenerator κ) (fun x ↦ π.real {x}) (max T 0))] using
    (hT (max T 0) (le_max_left T 0)).le

private lemma sum_compl_relVarentropy_trunc_le [Fintype S] [DecidableEq S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] (π : Measure S) {μ₀ : S → ℝ} (hμ₀ : IsProbDist μ₀)
    {ε : ℝ} (hε₀ : 0 < ε) :
    let μ₀_meas : Measure S := hμ₀.toPMF.toMeasure
    let L : S → ℝ := fun x ↦ Real.log (μ₀ x / π.real {x})
    let a : ℝ := (∑ x : S, μ₀ x * L x) +
      Real.sqrt (2 * InformationTheory.relVarentropy μ₀_meas π / ε)
    ∑ x ∈ (Finset.univ.filter fun x ↦ L x ≤ a)ᶜ, μ₀ x ≤ ε / 2 := by
  intro μ₀_meas L a
  have hμ₀_real : ∀ x : S, μ₀_meas.real {x} = μ₀ x := fun x ↦ by
    rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
      IsProbDist.toPMF_apply, ENNReal.toReal_ofReal (hμ₀.nonneg x)]
  let v : ℝ := InformationTheory.relVarentropy μ₀_meas π
  let H : ℝ := ∑ x : S, μ₀ x * L x
  let A : Finset S := Finset.univ.filter fun x ↦ L x ≤ a
  have hL_mean : μ₀_meas[L] = H := by
    rw [integral_fintype Integrable.of_finite]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [smul_eq_mul, hμ₀_real x]
  have hAc_sub : ((Aᶜ : Finset S) : Set S) ⊆ {x : S | a < L x} := fun x hx ↦ by
    simpa [A] using Finset.mem_coe.mp hx
  have hmeas_Ac : ENNReal.ofReal (∑ x ∈ Aᶜ, μ₀ x) = μ₀_meas ((Aᶜ : Finset S) : Set S) := by
    rw [← Finset.sum_congr rfl (fun x _ ↦ hμ₀_real x), sum_measureReal_singleton,
      Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top μ₀_meas _)]
  have hvar_eq : Var[L; μ₀_meas] = v := by
    dsimp only [v]; rw [InformationTheory.relVarentropy_def]
    exact variance_congr (ae_of_all _ fun x ↦ by simp [L, hμ₀_real x])
  by_cases hv : v = 0
  · have hevar0 : eVar[L; μ₀_meas] = 0 := by
      rw [← ofReal_variance (MemLp.of_discrete (μ := μ₀_meas) (f := L)), hvar_eq, hv,
        ENNReal.ofReal_zero]
    have hae : L =ᵐ[μ₀_meas] fun _ ↦ H := by
      rw [← hL_mean]; exact (evariance_eq_zero_iff Measurable.of_discrete.aemeasurable).mp hevar0
    have hnull : μ₀_meas {x : S | a < L x} = 0 := by
      refine measure_mono_null (fun x hx ↦ ?_) hae
      have hlt : H < L x := by simpa [a, H, v, hv] using hx
      exact hlt.ne'
    have hle : ENNReal.ofReal (∑ x ∈ Aᶜ, μ₀ x) ≤ ENNReal.ofReal (ε / 2) :=
      hmeas_Ac.symm ▸ (measure_mono hAc_sub).trans (hnull.le.trans bot_le)
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle
  · have hv_pos : 0 < v :=
      lt_of_le_of_ne (InformationTheory.relVarentropy_nonneg _ _) (Ne.symm hv)
    set c := Real.sqrt (2 * v / ε)
    have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
    have hcheb := meas_ge_le_variance_div_sq (MemLp.of_discrete (μ := μ₀_meas) (f := L)) hc_pos
    have hsub : {x : S | a < L x} ⊆ {x : S | c ≤ |L x - μ₀_meas[L]|} := fun x hx ↦ by
      rw [Set.mem_ofPred_eq, hL_mean]
      exact (show c < L x - H by dsimp [a, H, v, c] at hx ⊢; linarith).le.trans (le_abs_self _)
    have hdiv_eq : Var[L; μ₀_meas] / c ^ 2 = ε / 2 := by
      rw [hvar_eq, Real.sq_sqrt (by positivity)]; field_simp [hε₀.ne', hv_pos.ne']
    have hle : ENNReal.ofReal (∑ x ∈ Aᶜ, μ₀ x) ≤ ENNReal.ofReal (ε / 2) := by
      rw [hmeas_Ac, ← hdiv_eq]
      exact (measure_mono (hAc_sub.trans hsub)).trans hcheb
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle

private lemma stationaryMean_poissonSemigroup [Fintype S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] {κ : Kernel S S} [IsMarkovKernel κ] {π : Measure S}
    (hrev : κ.IsReversible π) (hπ_pos : ∀ x : S, 0 < π.real {x}) (s : ℝ) (u : S → ℝ) :
    Kernel.stationaryMean π (poissonSemigroup κ s u) = Kernel.stationaryMean π u := by
  classical
  rw [Kernel.stationaryMean_def, Kernel.stationaryMean_def]
  have hQ := isMarkovGenerator_toMatrix_sub_one κ
  have hpt : ∀ y : S, π.real {y} * poissonSemigroup κ s u y =
      ((fun x ↦ π.real {x} * u x) ᵥ* NormedSpace.exp (s • rateOneGenerator κ)) y := fun y ↦ by
    rw [poissonSemigroup_eq_mulVec_exp κ s u,
      vecMul_exp_smul_eq_mul_mulVec hrev hπ_pos (fun x ↦ π.real {x} * u x) s y]
    congr 2; ext x; rw [mul_div_cancel_left₀ _ (hπ_pos x).ne']
  simp_rw [hpt, Matrix.vecMul, dotProduct]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Finset.mul_sum, Matrix.sum_exp_smul_row_eq_one hQ.row_sum s, mul_one]

private lemma half_l1_poissonSemigroup_sub_mean_le [Fintype S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] {κ : Kernel S S} [IsMarkovKernel κ] {π : Measure S}
    [IsProbabilityMeasure π] (hrev : κ.IsReversible π) (hπ_pos : ∀ x : S, 0 < π.real {x})
    {s a ε : ℝ} (hs_nn : 0 ≤ s) (g : S → ℝ) (hvar_g : Kernel.stationaryVar π g ≤ Real.exp a)
    (hexp_le : Real.exp (a / 2 - κ.spectralGap π * s) ≤ ε) :
    (1 / 2 : ℝ) *
      ∑ y : S, π.real {y} * |poissonSemigroup κ s g y - Kernel.stationaryMean π g| ≤
      ε / 2 := by
  set m := Kernel.stationaryMean π g
  have hmean_Ps_g : Kernel.stationaryMean π (poissonSemigroup κ s g) = m :=
    stationaryMean_poissonSemigroup hrev hπ_pos s g
  have hcs : (∑ y : S, π.real {y} * |poissonSemigroup κ s g y - m|) ^ 2 ≤
      Kernel.stationaryVar π (poissonSemigroup κ s g) := by
    rw [Kernel.stationaryVar_def, hmean_Ps_g]
    simpa [MeasureTheory.sum_measureReal_singleton] using
      Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
        (r := fun y : S ↦ π.real {y} * |poissonSemigroup κ s g y - m|)
        (f := fun y : S ↦ π.real {y})
        (g := fun y : S ↦ π.real {y} * (poissonSemigroup κ s g y - m) ^ 2)
        (fun _ _ ↦ measureReal_nonneg) (fun _ _ ↦ mul_nonneg measureReal_nonneg (sq_nonneg _))
        (fun y _ ↦ le_of_eq (by rw [mul_pow, sq_abs]; ring))
  have hbound_sq : (∑ y : S, π.real {y} * |poissonSemigroup κ s g y - m|) ^ 2 ≤
      (Real.exp (a / 2 - κ.spectralGap π * s)) ^ 2 := by
    calc (∑ y : S, π.real {y} * |poissonSemigroup κ s g y - m|) ^ 2
        ≤ Kernel.stationaryVar π (poissonSemigroup κ s g) := hcs
      _ ≤ Real.exp (-2 * κ.spectralGap π * s) * Kernel.stationaryVar π g :=
          stationaryVar_poissonSemigroup_le hrev.invariant g hs_nn
      _ ≤ Real.exp (-2 * κ.spectralGap π * s) * Real.exp a :=
          mul_le_mul_of_nonneg_left hvar_g (Real.exp_nonneg _)
      _ = (Real.exp (a / 2 - κ.spectralGap π * s)) ^ 2 := by
          rw [← Real.exp_add, ← Real.exp_natCast_mul]; congr 1; ring
  linarith [le_of_sq_le_sq hbound_sq (Real.exp_nonneg _), hexp_le]

private lemma tvDistVec_vecMul_exp_smul_split_le [Fintype S] [DecidableEq S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] {κ : Kernel S S} [IsMarkovKernel κ] {π : Measure S}
    [IsProbabilityMeasure π] (hrev : κ.IsReversible π) (hπ_pos : ∀ x : S, 0 < π.real {x})
    (μ₀ g r : S → ℝ) {s m : ℝ} (hs_nn : 0 ≤ s)
    (hsplit : (fun x ↦ μ₀ x / π.real {x}) = g + r) (hr_nn : ∀ x, 0 ≤ r x)
    (hm_comp_nn : 0 ≤ 1 - m)
    (hmean_Ps_r : ∑ y : S, π.real {y} * poissonSemigroup κ s r y = 1 - m) :
    tvDistVec (μ₀ ᵥ* NormedSpace.exp (s • rateOneGenerator κ)) (fun x ↦ π.real {x}) ≤
      (1 / 2 : ℝ) * ∑ y : S, π.real {y} * |poissonSemigroup κ s g y - m| + (1 - m) := by
  rw [tvDistVec_apply]
  have hpt_abs : ∀ y : S,
      |(μ₀ ᵥ* NormedSpace.exp (s • rateOneGenerator κ)) y - π.real {y}| ≤
        π.real {y} * |poissonSemigroup κ s g y - m| +
          π.real {y} * poissonSemigroup κ s r y + π.real {y} * (1 - m) := fun y ↦ by
    rw [vecMul_exp_smul_eq_mul_mulVec hrev hπ_pos μ₀ s y,
      ← poissonSemigroup_eq_mulVec_exp κ s (fun x ↦ μ₀ x / π.real {x}),
      hsplit, poissonSemigroup_add_fun κ s (isBoundedMeasurable_of_discrete g)
        (isBoundedMeasurable_of_discrete r) y]
    have hPr_nn : 0 ≤ poissonSemigroup κ s r y := poissonSemigroup_nonneg κ hs_nn hr_nn y
    rw [show π.real {y} * (poissonSemigroup κ s g y + poissonSemigroup κ s r y) - π.real {y} =
        π.real {y} * (poissonSemigroup κ s g y - m) +
          (π.real {y} * poissonSemigroup κ s r y - π.real {y} * (1 - m)) by ring]
    calc _ ≤ |π.real {y} * (poissonSemigroup κ s g y - m)| +
            |π.real {y} * poissonSemigroup κ s r y - π.real {y} * (1 - m)| := abs_add_le _ _
      _ ≤ π.real {y} * |poissonSemigroup κ s g y - m| +
            (π.real {y} * poissonSemigroup κ s r y + π.real {y} * (1 - m)) := by
          rw [abs_mul, abs_of_pos (hπ_pos y)]
          gcongr
          exact (abs_sub _ _).trans_eq (by
            rw [abs_of_nonneg (mul_nonneg measureReal_nonneg hPr_nn),
              abs_of_nonneg (mul_nonneg measureReal_nonneg hm_comp_nn)])
      _ = _ := by ring
  have htot_sum :
      ∑ y : S, |(μ₀ ᵥ* NormedSpace.exp (s • rateOneGenerator κ)) y - π.real {y}| ≤
        (∑ y : S, π.real {y} * |poissonSemigroup κ s g y - m|) + 2 * (1 - m) := by
    calc _ ≤ ∑ y : S, (π.real {y} * |poissonSemigroup κ s g y - m| +
            π.real {y} * poissonSemigroup κ s r y + π.real {y} * (1 - m)) :=
          Finset.sum_le_sum fun y _ ↦ hpt_abs y
      _ = (∑ y : S, π.real {y} * |poissonSemigroup κ s g y - m|) +
            (∑ y : S, π.real {y} * poissonSemigroup κ s r y) +
            (∑ y : S, π.real {y}) * (1 - m) := by simp only [Finset.sum_add_distrib, Finset.sum_mul]
      _ = (∑ y : S, π.real {y} * |poissonSemigroup κ s g y - m|) + 2 * (1 - m) := by
          rw [hmean_Ps_r, MeasureTheory.sum_measureReal_singleton, Finset.coe_univ, probReal_univ]
          ring
  linarith

/-- **Salez's varentropy mixing-window bound**: if at time $t_0 \ge 0$ the law
$\mu_0 = \nu_0 \exp(t_0 Q)$ satisfies $d_{\mathrm{TV}}(\mu_0, \pi) \le 1 - \varepsilon$ with
$\varepsilon \in (0, 1)$, and $\gamma(\kappa, \pi) > 0$, then for any
$$s \ge \frac{1}{\gamma(\kappa, \pi)}
  \left(\frac{1}{2}\log\left(\frac{2}{\varepsilon}\right)
  + \log\left(\frac{1}{\varepsilon}\right)
  + \sqrt{\frac{2\,\mathrm{relVarentropy}(\mu_0, \pi)}{\varepsilon}}\right),$$
we have $d_{\mathrm{TV}}(\nu_0 \exp((t_0 + s) Q), \pi) \le \varepsilon$. -/
theorem tvDistVec_vecMul_exp_add_le_of_relVarentropy [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] {κ : Kernel S S} [IsMarkovKernel κ]
    {π : Measure S} [IsProbabilityMeasure π] (hrev : κ.IsReversible π)
    (hπ_pos : ∀ x : S, 0 < π.real {x}) {ν₀ : S → ℝ} (hν₀ : IsProbDist ν₀) {t₀ s ε : ℝ}
    (ht₀ : 0 ≤ t₀) (hε₀ : 0 < ε) (hε₁ : ε < 1) (hγ : 0 < κ.spectralGap π)
    (htv : tvDistVec (ν₀ ᵥ* NormedSpace.exp (t₀ • rateOneGenerator κ))
      (fun x ↦ π.real {x}) ≤ 1 - ε)
    (hs : (1 / κ.spectralGap π) *
        ((1 / 2 : ℝ) * Real.log (2 / ε) + Real.log (1 / ε) +
          Real.sqrt (2 * InformationTheory.relVarentropy
            ((Matrix.isProbDist_vecMul_exp_smul
              (isMarkovGenerator_toMatrix_sub_one κ) ht₀ hν₀).toPMF.toMeasure)
            π / ε)) ≤ s) :
    tvDistVec (ν₀ ᵥ* NormedSpace.exp ((t₀ + s) • rateOneGenerator κ))
      (fun x ↦ π.real {x}) ≤ ε := by
  classical
  let Q := rateOneGenerator κ
  let μ₀ : S → ℝ := ν₀ ᵥ* NormedSpace.exp (t₀ • Q)
  have hQ := isMarkovGenerator_toMatrix_sub_one κ
  have hμ₀ : IsProbDist μ₀ := Matrix.isProbDist_vecMul_exp_smul hQ ht₀ hν₀
  let μ₀_meas : Measure S := hμ₀.toPMF.toMeasure
  have hμ₀_real : ∀ x : S, μ₀_meas.real {x} = μ₀ x := fun x ↦ by
    rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
      IsProbDist.toPMF_apply, ENNReal.toReal_ofReal (hμ₀.nonneg x)]
  have hlog2_pos : 0 < Real.log (2 / ε) := Real.log_pos ((one_lt_div hε₀).2 (by linarith))
  have hlog1_pos : 0 < Real.log (1 / ε) := Real.log_pos ((one_lt_div hε₀).2 hε₁)
  have hs_nn : 0 ≤ s := le_trans (mul_nonneg (one_div_nonneg.2 hγ.le) (by positivity)) hs
  let v := InformationTheory.relVarentropy μ₀_meas π
  let L : S → ℝ := fun x ↦ Real.log (μ₀ x / π.real {x})
  let H : ℝ := ∑ x : S, μ₀ x * L x
  let a : ℝ := H + Real.sqrt (2 * v / ε)
  let A : Finset S := Finset.univ.filter fun x ↦ L x ≤ a
  have hkl : H ≤ Real.log (2 / ε) + Real.sqrt (2 * v / ε) := by
    have htv' : (1 / 2 : ℝ) * ∑ x : S, |μ₀_meas.real {x} - π.real {x}| ≤ 1 - ε := by
      simpa only [hμ₀_real, tvDistVec_apply] using htv
    simpa only [H, L, hμ₀_real] using
      InformationTheory.kl_le_log_add_sqrt_relVarentropy μ₀_meas π hπ_pos hε₀ hε₁ htv'
  have hAc_mass : ∑ x ∈ Aᶜ, μ₀ x ≤ ε / 2 := sum_compl_relVarentropy_trunc_le π hμ₀ hε₀
  let h₀ : S → ℝ := fun x ↦ μ₀ x / π.real {x}
  let g : S → ℝ := fun x ↦ if x ∈ A then h₀ x else 0
  let r : S → ℝ := fun x ↦ if x ∈ A then 0 else h₀ x
  have hg_nn : ∀ x, 0 ≤ g x := fun x ↦ by
    dsimp only [g, h₀]; split_ifs
    · exact div_nonneg (hμ₀.nonneg x) (hπ_pos x).le
    · exact le_rfl
  have hr_nn : ∀ x, 0 ≤ r x := fun x ↦ by
    dsimp only [r, h₀]; split_ifs
    · exact le_rfl
    · exact div_nonneg (hμ₀.nonneg x) (hπ_pos x).le
  have hg_le_exp : ∀ x, g x ≤ Real.exp a := fun x ↦ by
    dsimp only [g]; split_ifs with hx
    · rcases eq_or_lt_of_le (hμ₀.nonneg x) with h0 | hpos
      · simp [h₀, ← h0, Real.exp_nonneg]
      · exact (Real.exp_log (div_pos hpos (hπ_pos x))).symm.trans_le
          (Real.exp_le_exp.mpr (Finset.mem_filter.mp hx).2)
    · exact (Real.exp_pos a).le
  have hsum_g : ∑ x : S, π.real {x} * g x = ∑ x ∈ A, μ₀ x := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ A) (fun x ↦ π.real {x} * g x),
      show Finset.univ.filter (· ∈ A) = A from by ext x; simp]
    have h1 : ∑ x ∈ A, π.real {x} * g x = ∑ x ∈ A, μ₀ x :=
      Finset.sum_congr rfl fun x hx ↦ by
        simp [g, h₀, hx, mul_div_cancel₀ _ (hπ_pos x).ne']
    have h2 : ∑ x ∈ Finset.univ.filter (· ∉ A), π.real {x} * g x = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by simp [g, (Finset.mem_filter.mp hx).2]
    rw [h1, h2, add_zero]
  have hsum_r : ∑ x : S, π.real {x} * r x = ∑ x ∈ Aᶜ, μ₀ x := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ A) (fun x ↦ π.real {x} * r x),
      show Finset.univ.filter (· ∉ A) = Aᶜ from by ext x; simp]
    have h1 : ∑ x ∈ Finset.univ.filter (· ∈ A), π.real {x} * r x = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by simp [r, (Finset.mem_filter.mp hx).2]
    have h2 : ∑ x ∈ Aᶜ, π.real {x} * r x = ∑ x ∈ Aᶜ, μ₀ x :=
      Finset.sum_congr rfl fun x hx ↦ by
        have hnx : x ∉ A := Finset.mem_compl.mp hx
        simp [r, h₀, hnx, mul_div_cancel₀ _ (hπ_pos x).ne']
    rw [h1, h2, zero_add]
  let m : ℝ := Kernel.stationaryMean π g
  have hm_eq : m = ∑ x ∈ A, μ₀ x := by dsimp only [m]; rw [Kernel.stationaryMean_def]; exact hsum_g
  have hm_comp : 1 - m = ∑ x ∈ Aᶜ, μ₀ x := by
    have htot := (Finset.sum_add_sum_compl A μ₀).trans hμ₀.sum_eq_one; linarith
  have hm_comp_nn : 0 ≤ 1 - m := hm_comp ▸ Finset.sum_nonneg fun x _ ↦ hμ₀.nonneg x
  have hvar_g : Kernel.stationaryVar π g ≤ Real.exp a := by
    calc Kernel.stationaryVar π g
        ≤ Kernel.stationaryInner π g g := by
          rw [Kernel.stationaryVar_eq_sub_sq_mean]; linarith [sq_nonneg (Kernel.stationaryMean π g)]
      _ = ∑ x : S, π.real {x} * g x * g x := Kernel.stationaryInner_def π g g
      _ ≤ ∑ x : S, π.real {x} * g x * Real.exp a :=
          Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hg_le_exp x)
            (mul_nonneg measureReal_nonneg (hg_nn x))
      _ = (∑ x : S, π.real {x} * g x) * Real.exp a := (Finset.sum_mul ..).symm
      _ ≤ 1 * Real.exp a := mul_le_mul_of_nonneg_right (by
          rw [hsum_g, ← hμ₀.sum_eq_one]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
            fun _ _ _ ↦ hμ₀.nonneg _) (Real.exp_nonneg _)
      _ = Real.exp a := one_mul _
  have hmean_Ps_r : ∑ y : S, π.real {y} * poissonSemigroup κ s r y = 1 - m := by
    rw [← Kernel.stationaryMean_def, stationaryMean_poissonSemigroup hrev hπ_pos s r,
      Kernel.stationaryMean_def, hsum_r, hm_comp]
  have hexp_le : Real.exp (a / 2 - κ.spectralGap π * s) ≤ ε := by
    have ha_le : a / 2 ≤ (1 / 2 : ℝ) * Real.log (2 / ε) + Real.sqrt (2 * v / ε) := by
      dsimp only [a]; linarith
    have hγs : (1 / 2 : ℝ) * Real.log (2 / ε) + Real.log (1 / ε) +
        Real.sqrt (2 * v / ε) ≤ κ.spectralGap π * s := by
      have h1 := mul_le_mul_of_nonneg_left hs hγ.le
      rwa [← mul_assoc, mul_one_div_cancel hγ.ne', one_mul] at h1
    have hlog_eps : a / 2 - κ.spectralGap π * s ≤ Real.log ε := by
      rw [show Real.log (1 / ε) = -Real.log ε by rw [one_div, Real.log_inv]] at hγs; linarith
    exact (Real.exp_le_exp.mpr hlog_eps).trans_eq (Real.exp_log hε₀)
  have hL1_g : (1 / 2 : ℝ) * ∑ y : S, π.real {y} * |poissonSemigroup κ s g y - m| ≤ ε / 2 :=
    half_l1_poissonSemigroup_sub_mean_le hrev hπ_pos hs_nn g hvar_g hexp_le
  have hsplit_h₀ : h₀ = g + r := by
    ext x; dsimp only [h₀, g, r]; rw [Pi.add_apply]; split_ifs <;> ring
  have hstep_sum : (ν₀ ᵥ* NormedSpace.exp ((t₀ + s) • Q)) = μ₀ ᵥ* NormedSpace.exp (s • Q) := by
    rw [Matrix.exp_add_smul, ← Matrix.vecMul_vecMul]
  have htv_split := tvDistVec_vecMul_exp_smul_split_le hrev hπ_pos μ₀ g r hs_nn hsplit_h₀ hr_nn
    hm_comp_nn hmean_Ps_r
  rw [show rateOneGenerator κ = Q from rfl, hstep_sum]
  linarith [hm_comp, hAc_mass, hL1_g, htv_split]

/-- **Transitive mixing-time window bound from relative varentropy**:
if `Q = rateOneGenerator κ` is transitive in the sense that worst-case TV distance is realized by
starting from $x_0 \in S$ at every time $t \ge 0$, $\gamma(\kappa, \pi) > 0$, and $0 < \varepsilon
< 1$, then for $t_1 = t_{\mathrm{mix}}(1 - \varepsilon)$,
$$t_{\mathrm{mix}}(\varepsilon) - t_1 \le \frac{1}{\gamma(\kappa, \pi)}
  \left(\frac{1}{2}\log\left(\frac{2}{\varepsilon}\right)
  + \log\left(\frac{1}{\varepsilon}\right)
  + \sqrt{\frac{2\,\mathrm{relVarentropy}(e^{t_1 Q}_{x_0}, \pi)}{\varepsilon}}\right).$$ -/
theorem ctmcMixingTime_sub_le_of_relVarentropy [Fintype S] [DecidableEq S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] {κ : Kernel S S} [IsMarkovKernel κ] {π : Measure S}
    [IsProbabilityMeasure π] (hrev : κ.IsReversible π) (hπ_pos : ∀ x : S, 0 < π.real {x})
    (hγ : 0 < κ.spectralGap π) (x₀ : S)
    (htrans : ∀ t : ℝ, 0 ≤ t →
      (rateOneGenerator κ).ctmcMaxTvDist (fun x ↦ π.real {x}) t =
        tvDistVec (Pi.single x₀ (1 : ℝ) ᵥ* NormedSpace.exp (t • rateOneGenerator κ))
          (fun x ↦ π.real {x}))
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    let Q := rateOneGenerator κ
    let πVec : S → ℝ := fun x ↦ π.real {x}
    let t₁ := Q.ctmcMixingTime πVec (1 - ε)
    Q.ctmcMixingTime πVec ε - t₁ ≤
      (1 / κ.spectralGap π) *
        ((1 / 2 : ℝ) * Real.log (2 / ε) + Real.log (1 / ε) +
          Real.sqrt (2 * InformationTheory.relVarentropy (ctmcRowMeasure Q x₀ t₁) π / ε)) := by
  intro Q πVec t₁
  have hQ := isMarkovGenerator_toMatrix_sub_one κ
  have ht₁_nn : 0 ≤ t₁ := Matrix.ctmcMixingTime_nonneg Q πVec (1 - ε)
  have hmix_1ε : ∃ s : ℝ, 0 ≤ s ∧ Q.ctmcMaxTvDist πVec s ≤ 1 - ε :=
    exists_ctmcMaxTvDist_le_of_spectralGap_pos hrev hπ_pos hγ (sub_pos.mpr hε₁)
  have htv_t₁ : tvDistVec (Pi.single x₀ (1 : ℝ) ᵥ* NormedSpace.exp (t₁ • Q)) πVec ≤ 1 - ε := by
    rw [← htrans t₁ ht₁_nn]
    exact Matrix.ctmcMaxTvDist_ctmcMixingTime_le hmix_1ε
  have hmeas_eq :
      (Matrix.isProbDist_vecMul_exp_smul hQ ht₁_nn (isProbDist_pi_single x₀)).toPMF.toMeasure =
        ctmcRowMeasure Q x₀ t₁ := by
    apply Measure.ext_iff_singleton.mpr
    intro y
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y), IsProbDist.toPMF_apply,
      ctmcRowMeasure_apply_singleton]
    congr 1
    simp [Matrix.vecMul, dotProduct, Pi.single_apply, Q]
  set s := (1 / κ.spectralGap π) *
    ((1 / 2 : ℝ) * Real.log (2 / ε) + Real.log (1 / ε) +
      Real.sqrt (2 * InformationTheory.relVarentropy (ctmcRowMeasure Q x₀ t₁) π / ε))
  have hs_nn : 0 ≤ s := by
    have hlog2 : 0 < Real.log (2 / ε) := Real.log_pos ((one_lt_div hε₀).2 (by linarith))
    have hlog1 : 0 < Real.log (1 / ε) := Real.log_pos ((one_lt_div hε₀).2 hε₁)
    dsimp only [s]; positivity
  have htv_add : tvDistVec (Pi.single x₀ (1 : ℝ) ᵥ* NormedSpace.exp ((t₁ + s) • Q)) πVec ≤ ε :=
    tvDistVec_vecMul_exp_add_le_of_relVarentropy hrev hπ_pos (isProbDist_pi_single x₀) ht₁_nn
      hε₀ hε₁ hγ htv_t₁ (by rw [hmeas_eq])
  have hmax_add : Q.ctmcMaxTvDist πVec (t₁ + s) ≤ ε := by
    rwa [htrans (t₁ + s) (add_nonneg ht₁_nn hs_nn)]
  have hmix_le : Q.ctmcMixingTime πVec ε ≤ t₁ + s :=
    Matrix.ctmcMixingTime_le_of_ctmcMaxTvDist_le (add_nonneg ht₁_nn hs_nn) hmax_add
  linarith

end ContinuousTimeSpectralAndSalez

/-! ### 3. Continuous-time cutoff and Salez's varentropy cutoff criterion -/

section ContinuousTimeCutoff

/-- **Continuous-time cutoff phenomenon**: a sequence of discrepancy profiles
$d_n : \mathbb{R} \to \mathbb{R}$ exhibits cutoff at scale $t_n \to \infty$ if
$d_n((1 + \varepsilon) t_n) \to 0$ for every $\varepsilon > 0$ and
$d_n((1 - \varepsilon) t_n) \to 1$ for every $\varepsilon \in (0, 1)$. -/
def HasContCutoff (d : ℕ → ℝ → ℝ) (t : ℕ → ℝ) : Prop :=
  Tendsto t atTop atTop ∧
    (∀ ε, 0 < ε → Tendsto (fun n ↦ d n ((1 + ε) * t n)) atTop (𝓝 0)) ∧
    (∀ ε, 0 < ε → ε < 1 → Tendsto (fun n ↦ d n ((1 - ε) * t n)) atTop (𝓝 1))

/-- Definitional unfolding of `ProbabilityTheory.HasContCutoff`. -/
lemma hasContCutoff_def (d : ℕ → ℝ → ℝ) (t : ℕ → ℝ) :
    HasContCutoff d t =
      (Tendsto t atTop atTop ∧
        (∀ ε, 0 < ε → Tendsto (fun n ↦ d n ((1 + ε) * t n)) atTop (𝓝 0)) ∧
        (∀ ε, 0 < ε → ε < 1 → Tendsto (fun n ↦ d n ((1 - ε) * t n)) atTop (𝓝 1))) := rfl

/-- Characterization equivalence for `ProbabilityTheory.HasContCutoff`. -/
@[simp, grind =]
lemma hasContCutoff_iff {d : ℕ → ℝ → ℝ} {t : ℕ → ℝ} :
    HasContCutoff d t ↔
      Tendsto t atTop atTop ∧
        (∀ ε, 0 < ε → Tendsto (fun n ↦ d n ((1 + ε) * t n)) atTop (𝓝 0)) ∧
        (∀ ε, 0 < ε → ε < 1 → Tendsto (fun n ↦ d n ((1 - ε) * t n)) atTop (𝓝 1)) := Iff.rfl

/-- Under `HasContCutoff d t`, the cutoff scale diverges: $t_n \to \infty$. -/
lemma HasContCutoff.tendsto_atTop {d : ℕ → ℝ → ℝ} {t : ℕ → ℝ} (h : HasContCutoff d t) :
    Tendsto t atTop atTop := h.1

/-- Under `HasContCutoff d t`, $d_n((1 + \varepsilon) t_n) \to 0$ for $\varepsilon > 0$. -/
lemma HasContCutoff.tendsto_upper {d : ℕ → ℝ → ℝ} {t : ℕ → ℝ} (h : HasContCutoff d t)
    {ε : ℝ} (hε : 0 < ε) : Tendsto (fun n ↦ d n ((1 + ε) * t n)) atTop (𝓝 0) := h.2.1 ε hε

/-- Under `HasContCutoff d t`, $d_n((1 - \varepsilon) t_n) \to 1$ for $\varepsilon \in (0, 1)$. -/
lemma HasContCutoff.tendsto_lower {d : ℕ → ℝ → ℝ} {t : ℕ → ℝ} (h : HasContCutoff d t)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    Tendsto (fun n ↦ d n ((1 - ε) * t n)) atTop (𝓝 1) := h.2.2 ε hε₀ hε₁

/-- **Window-ratio continuous-time cutoff criterion**: if each profile $d_n$ takes values in
$[0, 1]$ on $[0, \infty)$, $t_{\mathrm{mix}}(n, \varepsilon) \ge 0$ characterizes
$d_n(t) \le \varepsilon \iff t_{\mathrm{mix}}(n, \varepsilon) \le t$ for $t \ge 0$,
$t_{\mathrm{mix}}(n, 1/4) \to \infty$, and
$(t_{\mathrm{mix}}(n, \varepsilon) - t_{\mathrm{mix}}(n, 1 - \varepsilon)) /
t_{\mathrm{mix}}(n, 1/4) \to 0$ for every $\varepsilon \in (0, 1/4]$, then
`HasContCutoff d (fun n ↦ t_mix n (1 / 4))`. -/
theorem hasContCutoff_of_window_ratio_tendsto_zero {d : ℕ → ℝ → ℝ} {t_mix : ℕ → ℝ → ℝ}
    (hd_bounds : ∀ n, ∀ t ≥ 0, 0 ≤ d n t ∧ d n t ≤ 1)
    (ht_nn : ∀ n ε, 0 ≤ t_mix n ε)
    (hiff : ∀ n ε t, 0 < ε → ε < 1 → 0 ≤ t → (d n t ≤ ε ↔ t_mix n ε ≤ t))
    (ht_top : Tendsto (fun n ↦ t_mix n (1 / 4)) atTop atTop)
    (hwin : ∀ ε, 0 < ε → ε ≤ 1 / 4 →
      Tendsto (fun n ↦ (t_mix n ε - t_mix n (1 - ε)) / t_mix n (1 / 4)) atTop (𝓝 0)) :
    HasContCutoff d (fun n ↦ t_mix n (1 / 4)) := by
  have hmono_eps : ∀ n ε₁ ε₂, 0 < ε₁ → ε₁ ≤ ε₂ → ε₂ < 1 → t_mix n ε₂ ≤ t_mix n ε₁ := by
    intro n ε₁ ε₂ h1 h12 h2
    have hle : d n (t_mix n ε₁) ≤ ε₁ := (hiff n ε₁ (t_mix n ε₁) h1 (h12.trans_lt h2)
      (ht_nn n ε₁)).mpr le_rfl
    exact (hiff n ε₂ (t_mix n ε₁) (h1.trans_le h12) h2 (ht_nn n ε₁)).mp (hle.trans h12)
  refine ⟨ht_top, fun η hη ↦ Metric.tendsto_atTop.mpr fun δ hδ ↦ ?_,
    fun η hη₀ hη₁ ↦ Metric.tendsto_atTop.mpr fun δ hδ ↦ ?_⟩
  · set ε := min (δ / 2) (1 / 4 : ℝ)
    have hε₀ : 0 < ε := lt_min (half_pos hδ) (by norm_num)
    have hε_le : ε ≤ 1 / 4 := min_le_right _ _
    have hε₁ : ε < 1 := hε_le.trans_lt (by norm_num)
    have hε_lt : ε < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((ht_top.eventually (eventually_gt_atTop 0)).and
        ((hwin ε hε₀ hε_le).eventually (Iio_mem_nhds hη)))
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨htn, hwn⟩ := hN n hn
    have hlo_le : t_mix n (1 - ε) ≤ t_mix n (1 / 4) :=
      hmono_eps n (1 / 4) (1 - ε) (by norm_num) (by linarith) (by linarith)
    have hup_ratio : (t_mix n ε - t_mix n (1 / 4)) / t_mix n (1 / 4) < η :=
      (div_le_div_of_nonneg_right (by linarith) htn.le).trans_lt hwn
    have ht_le : t_mix n ε ≤ (1 + η) * t_mix n (1 / 4) := by
      have h1 := (div_lt_iff₀ htn).mp hup_ratio; linarith
    have harg_nn : 0 ≤ (1 + η) * t_mix n (1 / 4) := mul_nonneg (by linarith) htn.le
    have hd_le : d n ((1 + η) * t_mix n (1 / 4)) ≤ ε :=
      (hiff n ε ((1 + η) * t_mix n (1 / 4)) hε₀ hε₁ harg_nn).mpr ht_le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hd_bounds n _ harg_nn).1]
    exact hd_le.trans_lt hε_lt
  · set ε := min (δ / 2) (1 / 4 : ℝ)
    have hε₀ : 0 < ε := lt_min (half_pos hδ) (by norm_num)
    have hε_le : ε ≤ 1 / 4 := min_le_right _ _
    have hε_lt : ε < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((ht_top.eventually (eventually_gt_atTop 0)).and
        ((hwin ε hε₀ hε_le).eventually (Iio_mem_nhds hη₀)))
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨htn, hwn⟩ := hN n hn
    have hup_ge : t_mix n (1 / 4) ≤ t_mix n ε :=
      hmono_eps n ε (1 / 4) hε₀ hε_le (by norm_num)
    have hlo_ratio : (t_mix n (1 / 4) - t_mix n (1 - ε)) / t_mix n (1 / 4) < η :=
      (div_le_div_of_nonneg_right (by linarith) htn.le).trans_lt hwn
    have ht_lt : (1 - η) * t_mix n (1 / 4) < t_mix n (1 - ε) := by
      have h1 := (div_lt_iff₀ htn).mp hlo_ratio; linarith
    have harg_nn : 0 ≤ (1 - η) * t_mix n (1 / 4) := mul_nonneg (sub_nonneg.mpr hη₁.le) htn.le
    have hd_gt : 1 - ε < d n ((1 - η) * t_mix n (1 / 4)) := by
      by_contra hle
      have h1 := (hiff n (1 - ε) ((1 - η) * t_mix n (1 / 4)) (by linarith) (by linarith)
        harg_nn).mp (not_lt.mp hle)
      linarith
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith [(hd_bounds n _ harg_nn).2]⟩

/-- **Salez's varentropy cutoff criterion**: for a family of finite-state reversible CTMCs
with generators $Q_n = \mathrm{rateOneGenerator}(\kappa_n)$, strictly positive stationary
measures $\pi_n$, spectral gaps $\gamma_n > 0$ (with $t_{\mathrm{rel},n} = 1 / \gamma_n$),
transitive TV profiles realized at $x_0(n)$, and uniform relative varentropy bounds $V_n$ at
$t_{\mathrm{mix}, n}(1 - \varepsilon)$, if
$$\frac{t_{\mathrm{mix}, n}(1/4)}{t_{\mathrm{rel}, n}\,(1 + \sqrt{V_n})} \longrightarrow \infty,$$
then the family exhibits continuous-time cutoff at $t_{\mathrm{mix}, n}(1/4)$
(note that $t_{\mathrm{mix}, n}(1/4) \to \infty$ follows automatically from
$\gamma_n \le 2$, i.e. $t_{\mathrm{rel},n} \ge 1/2$). -/
theorem hasContCutoff_of_mixingTime_div_relaxationTime_varentropy
    {S : ℕ → Type*} [∀ n, Fintype (S n)] [∀ n, DecidableEq (S n)]
    [∀ n, MeasurableSpace (S n)] [∀ n, DiscreteMeasurableSpace (S n)]
    (κ : ∀ n, Kernel (S n) (S n)) [∀ n, IsMarkovKernel (κ n)]
    (π : ∀ n, Measure (S n)) [∀ n, IsProbabilityMeasure (π n)]
    (hrev : ∀ n, (κ n).IsReversible (π n))
    (hπ_pos : ∀ n (x : S n), 0 < (π n).real {x})
    (hγ : ∀ n, 0 < (κ n).spectralGap (π n))
    (x₀ : ∀ n, S n)
    (htrans : ∀ n (t : ℝ), 0 ≤ t →
      (rateOneGenerator (κ n)).ctmcMaxTvDist (fun x ↦ (π n).real {x}) t =
        tvDistVec (Pi.single (x₀ n) (1 : ℝ) ᵥ* NormedSpace.exp (t • rateOneGenerator (κ n)))
          (fun x ↦ (π n).real {x}))
    (V : ℕ → ℝ)
    (hV : ∀ n (ε : ℝ), 0 < ε → ε ≤ 1 / 4 →
      InformationTheory.relVarentropy
        (ctmcRowMeasure (rateOneGenerator (κ n)) (x₀ n)
          ((rateOneGenerator (κ n)).ctmcMixingTime (fun x ↦ (π n).real {x}) (1 - ε)))
        (π n) ≤ V n)
    (hratio : Tendsto (fun n ↦
      (rateOneGenerator (κ n)).ctmcMixingTime (fun x ↦ (π n).real {x}) (1 / 4) /
        ((1 / (κ n).spectralGap (π n)) * (1 + Real.sqrt (V n)))) atTop atTop) :
    HasContCutoff
      (fun n t ↦ (rateOneGenerator (κ n)).ctmcMaxTvDist (fun x ↦ (π n).real {x}) t)
      (fun n ↦ (rateOneGenerator (κ n)).ctmcMixingTime (fun x ↦ (π n).real {x}) (1 / 4)) := by
  let Q := fun n ↦ rateOneGenerator (κ n)
  let πVec := fun n (x : S n) ↦ (π n).real {x}
  let d := fun n (t : ℝ) ↦ (Q n).ctmcMaxTvDist (πVec n) t
  let t_mix := fun n (ε : ℝ) ↦ (Q n).ctmcMixingTime (πVec n) ε
  let W := fun n ↦ (1 / (κ n).spectralGap (π n)) * (1 + Real.sqrt (V n))
  have hπ_dist : ∀ n, IsProbDist (πVec n) := fun n ↦
    ⟨fun _ ↦ measureReal_nonneg, by
      simp [πVec, MeasureTheory.sum_measureReal_singleton]⟩
  have hW_ge : ∀ n, (1 / 2 : ℝ) ≤ W n := fun n ↦ by
    have htrel : (1 / 2 : ℝ) ≤ 1 / (κ n).spectralGap (π n) :=
      one_div_le_one_div_of_le (hγ n) (hrev n).invariant.spectralGap_le_two
    have hsqrt : 1 ≤ 1 + Real.sqrt (V n) := by linarith [Real.sqrt_nonneg (V n)]
    calc (1 / 2 : ℝ) = (1 / 2) * 1 := (mul_one _).symm
      _ ≤ (1 / (κ n).spectralGap (π n)) * (1 + Real.sqrt (V n)) :=
          mul_le_mul htrel hsqrt zero_le_one (one_div_nonneg.2 (hγ n).le)
  have ht_top : Tendsto (fun n ↦ t_mix n (1 / 4)) atTop atTop := by
    refine tendsto_atTop_mono (fun n ↦ ?_) (hratio.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))
    have hW_pos : 0 < W n := lt_of_lt_of_le (by norm_num) (hW_ge n)
    calc (1 / 2 : ℝ) * (t_mix n (1 / 4) / W n)
        ≤ W n * (t_mix n (1 / 4) / W n) :=
          mul_le_mul_of_nonneg_right (hW_ge n)
            (div_nonneg (Matrix.ctmcMixingTime_nonneg _ _ _) hW_pos.le)
      _ = t_mix n (1 / 4) := mul_div_cancel₀ _ hW_pos.ne'
  refine hasContCutoff_of_window_ratio_tendsto_zero (t_mix := t_mix)
    (fun n t ht ↦ ⟨Matrix.ctmcMaxTvDist_nonneg _ _ _, Matrix.ctmcMaxTvDist_le_one
      (isMarkovGenerator_toMatrix_sub_one (κ n)) (hπ_dist n) ht⟩)
    (fun n ε ↦ Matrix.ctmcMixingTime_nonneg _ _ _)
    (fun n ε t hε₀ _ ht ↦ (Matrix.ctmcMixingTime_le_iff
      (isMarkovGenerator_toMatrix_sub_one (κ n))
      (vecMul_toMatrix_sub_one_eq_zero (hrev n).invariant)
      (exists_ctmcMaxTvDist_le_of_spectralGap_pos (hrev n) (hπ_pos n) (hγ n) hε₀) ht).symm)
    ht_top fun ε hε₀ hε_le ↦ ?_
  have hε₁ : ε < 1 := hε_le.trans_lt (by norm_num)
  let C : ℝ := max ((1 / 2 : ℝ) * Real.log (2 / ε) + Real.log (1 / ε)) (Real.sqrt (2 / ε))
  have hbound : ∀ᶠ n in atTop,
      (t_mix n ε - t_mix n (1 - ε)) / t_mix n (1 / 4) ≤ C / (t_mix n (1 / 4) / W n) := by
    filter_upwards [ht_top.eventually (eventually_gt_atTop 0)] with n htn
    have hwin_n := ctmcMixingTime_sub_le_of_relVarentropy (hrev n) (hπ_pos n) (hγ n) (x₀ n)
      (htrans n) hε₀ hε₁
    have hvn : InformationTheory.relVarentropy
        (ctmcRowMeasure (Q n) (x₀ n) (t_mix n (1 - ε))) (π n) ≤ V n := hV n ε hε₀ hε_le
    have hsqrt_le : Real.sqrt (2 * InformationTheory.relVarentropy
        (ctmcRowMeasure (Q n) (x₀ n) (t_mix n (1 - ε))) (π n) / ε) ≤
        Real.sqrt (2 / ε) * Real.sqrt (V n) := by
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt (by
        calc 2 * InformationTheory.relVarentropy
              (ctmcRowMeasure (Q n) (x₀ n) (t_mix n (1 - ε))) (π n) / ε
            = (2 / ε) * InformationTheory.relVarentropy
              (ctmcRowMeasure (Q n) (x₀ n) (t_mix n (1 - ε))) (π n) := by ring
          _ ≤ (2 / ε) * V n := mul_le_mul_of_nonneg_left hvn (by positivity))
    have hinner : (1 / 2 : ℝ) * Real.log (2 / ε) + Real.log (1 / ε) +
        Real.sqrt (2 * InformationTheory.relVarentropy
          (ctmcRowMeasure (Q n) (x₀ n) (t_mix n (1 - ε))) (π n) / ε) ≤
        C * (1 + Real.sqrt (V n)) := by
      calc _ ≤ C + C * Real.sqrt (V n) :=
            add_le_add (le_max_left _ _)
              (hsqrt_le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)))
        _ = C * (1 + Real.sqrt (V n)) := by ring
    have hnum_le : t_mix n ε - t_mix n (1 - ε) ≤ C * W n := by
      refine hwin_n.trans ?_
      calc (1 / (κ n).spectralGap (π n)) * _
          ≤ (1 / (κ n).spectralGap (π n)) * (C * (1 + Real.sqrt (V n))) :=
            mul_le_mul_of_nonneg_left hinner (one_div_nonneg.2 (hγ n).le)
        _ = C * W n := by dsimp only [W]; ring
    have hW_pos : 0 < W n := lt_of_lt_of_le (by norm_num) (hW_ge n)
    calc (t_mix n ε - t_mix n (1 - ε)) / t_mix n (1 / 4)
        ≤ (C * W n) / t_mix n (1 / 4) := div_le_div_of_nonneg_right hnum_le htn.le
      _ = C / (t_mix n (1 / 4) / W n) := by field_simp [htn.ne', hW_pos.ne']
  have hzero_nn : ∀ᶠ n in atTop, 0 ≤ (t_mix n ε - t_mix n (1 - ε)) / t_mix n (1 / 4) := by
    filter_upwards [ht_top.eventually (eventually_gt_atTop 0)] with n htn
    have h1 : d n (t_mix n ε) ≤ ε := (Matrix.ctmcMixingTime_le_iff
      (isMarkovGenerator_toMatrix_sub_one (κ n))
      (vecMul_toMatrix_sub_one_eq_zero (hrev n).invariant)
      (exists_ctmcMaxTvDist_le_of_spectralGap_pos (hrev n) (hπ_pos n) (hγ n) hε₀)
      (Matrix.ctmcMixingTime_nonneg _ _ _)).mp le_rfl
    have hle : t_mix n (1 - ε) ≤ t_mix n ε :=
      Matrix.ctmcMixingTime_le_of_ctmcMaxTvDist_le (Matrix.ctmcMixingTime_nonneg _ _ _)
        (h1.trans (by linarith))
    exact div_nonneg (sub_nonneg.mpr hle) htn.le
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_nhds.div_atTop hratio) hzero_nn hbound

end ContinuousTimeCutoff

/-! ### 4. Non-vacuity and non-tautology witnesses -/

section Witnesses

/-- Positive witness for `HasContCutoff`: the step profile $d_n(t) = \mathbf{1}_{t < n}$
exhibits continuous-time cutoff at $t_n = n$. -/
theorem hasContCutoff_stepProfile :
    HasContCutoff (fun n (t : ℝ) ↦ if t < (n : ℝ) then (1 : ℝ) else 0) (fun n ↦ (n : ℝ)) := by
  refine ⟨tendsto_natCast_atTop_atTop, fun ε hε ↦ tendsto_const_nhds.congr' ?_,
    fun ε hε₀ hε₁ ↦ tendsto_const_nhds.congr' ?_⟩
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hge : (n : ℝ) ≤ (1 + ε) * (n : ℝ) := by nlinarith
    simp [not_lt.mpr hge]
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hlt : (1 - ε) * (n : ℝ) < (n : ℝ) := by nlinarith
    simp [hlt]

/-- Non-vacuity witness: there exists a family of profiles admitting `HasContCutoff`. -/
theorem exists_hasContCutoff :
    ∃ (d : ℕ → ℝ → ℝ) (t : ℕ → ℝ), HasContCutoff d t :=
  ⟨fun n t ↦ if t < (n : ℝ) then 1 else 0, fun n ↦ (n : ℝ), hasContCutoff_stepProfile⟩

/-- Negative witness for `HasContCutoff`: the exponential profile $d_n(t) = \exp(-t / (n + 1))$
exhibits no continuous-time cutoff at any scale $t_n$. -/
theorem not_exists_hasContCutoff_expDecay :
    ¬ ∃ t : ℕ → ℝ, HasContCutoff (fun n (s : ℝ) ↦ Real.exp (-s / ((n : ℝ) + 1))) t := by
  rintro ⟨t, hc⟩
  have hup := hc.tendsto_upper (by norm_num : (0 : ℝ) < 1 / 2)
  have hlo := (hc.tendsto_lower (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)).pow 3
  have hpow_eq : (fun n ↦ (Real.exp (-((1 - 1 / 2) * t n) / ((n : ℝ) + 1))) ^ 3) =
      fun n ↦ Real.exp (-((1 + 1 / 2) * t n) / ((n : ℝ) + 1)) := by
    ext n; rw [← Real.exp_natCast_mul]; congr 1; ring
  rw [hpow_eq, one_pow] at hlo
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique hup hlo
  norm_num at h01

/-- Non-tautology witness: there exists a family of profiles admitting no `HasContCutoff`. -/
theorem exists_not_hasContCutoff :
    ∃ d : ℕ → ℝ → ℝ, ¬ ∃ t : ℕ → ℝ, HasContCutoff d t :=
  ⟨fun n s ↦ Real.exp (-s / ((n : ℝ) + 1)), not_exists_hasContCutoff_expDecay⟩

/-- Non-vacuity witness for unbounded local Poincaré: on $\mathbb{R}$, the unbounded observable
`id : ℝ → ℝ` (not `IsBoundedMeasurable`) has vanishing `eCarreDuChamp` under `Kernel.id`, hence
belongs to $L^2(\delta_x)$ and satisfies the zero-curvature local Poincaré inequality at any
$t \ge 0$. -/
theorem memLp_and_variance_le_dirac_id_real (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    MemLp (id : ℝ → ℝ) 2 (Measure.dirac x) ∧
      Var[(id : ℝ → ℝ); Measure.dirac x] ≤
        2 * t * (∫⁻ y, eCarreDuChamp Kernel.id (id : ℝ → ℝ) y ∂(Measure.dirac x)).toReal := by
  have hΓ : ∀ y : ℝ, eCarreDuChamp Kernel.id (id : ℝ → ℝ) y = 0 := fun y ↦ by
    rw [eCarreDuChamp_apply, Kernel.id_apply,
      lintegral_dirac' (f := fun z : ℝ ↦ ENNReal.ofReal ((id z - id y) ^ 2)) y
        (((measurable_id.sub measurable_const).pow_const 2).ennreal_ofReal)]
    simp
  have hfin : ∫⁻ y, eCarreDuChamp Kernel.id (id : ℝ → ℝ) y ∂(Measure.dirac x) < ⊤ := by
    rw [lintegral_congr hΓ]; simp
  refine memLp_and_variance_le_two_mul_of_nonneg_iter_bound Kernel.id (Measure.dirac x) (x := x) ht
    ?_ measurable_id ?_ hfin
  · intro g hg y
    have hL : markovDiffGenerator Kernel.id g = 0 :=
      funext fun z ↦ markovDiffGenerator_id g z hg.measurable
    have hΓ0 : markovCarreDuChamp Kernel.id g g = 0 := by
      ext z
      rw [markovCarreDuChamp_apply, hL,
        markovDiffGenerator_id (g * g) z (hg.measurable.mul hg.measurable)]
      simp
    rw [markovCarreDuChampIter_apply, hΓ0, hL, markovDiffGenerator_zero,
      markovCarreDuChamp_zero_left, markovCarreDuChamp_zero_right]
    simp
  · intro g hg
    rw [integral_dirac' (f := g) x hg.measurable.stronglyMeasurable]
    have hpow : ∀ n : ℕ, ((Kernel.id : Kernel ℝ ℝ) ^ n) = Kernel.id := fun n ↦ by
      induction n with
      | zero => rfl
      | succ k ih => rw [Kernel.pow_add, pow_one, ih, Kernel.id_comp]
    simp_rw [poissonSemigroup_apply, hpow, Kernel.id_apply,
      integral_dirac' (f := g) x hg.measurable.stronglyMeasurable, tsum_mul_right,
      (NormedSpace.expSeries_div_hasSum_exp t).tsum_eq, ← Real.exp_eq_exp_ℝ,
      ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

end Witnesses

end ProbabilityTheory
