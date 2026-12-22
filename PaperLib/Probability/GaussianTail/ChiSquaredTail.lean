module

public import PaperLib.Probability.GaussianTail.LatticeCoverage
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.ChiSquared.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Moments.Basic
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# Chi-Squared Lower, Two-Sided, and Ghosh $\Psi$-Tail Inequalities

This module complements the Laurent–Massart upper tail bound in
`PaperLib.Probability.GaussianTail.LatticeCoverage` with the matching lower tail bound,
general finite-dimensional real inner product space `HasLaw` transport for `stdGaussian E`,
the two-sided one-dimensional $\chi^2_1$ tail inequality, and Ghosh's (2021) $\Psi$-tail
inequality for $\chi^2_k$:

1. **Laurent–Massart lower tail inequality**: via the elementary logarithmic inequality
   $t - t^2 \le \frac{1}{2} \log(1 + 2t)$ for $t \ge 0$, we establish
   $\mathbb{P}\!\left(\sum_{i=1}^d Z_i^2 \le d - 2\sqrt{dx}\right) \le e^{-x}$ for every $d > 0$
   and $x \ge 0$ on `Fin d → ℝ` and on `EuclideanSpace ℝ (Fin d)`.
2. **Coordinate-free `HasLaw` transport on `stdGaussian E`**: for any finite-dimensional real
   inner product space $E$ with $d = \mathrm{finrank}_\mathbb{R} E$ and any random vector
   $U \sim \mathcal{N}(0, I_E)$, we transport both the lower tail (for $d > 0$) and the upper
   tail (for all $d \in \mathbb{N}$) via `(stdOrthonormalBasis ℝ E).repr`.
3. **Two-sided $\chi^2_1$ tail inequality**: for $Z \sim \mathcal{N}(0, 1)$ and $t \ge 0$,
   $\mathbb{P}(|Z^2 - 1| \ge 2(\sqrt{t} + t)) \le 2 e^{-t}$ (together with the strict-inequality
   version and `HasLaw` companion).
4. **Ghosh (2021) $\chi^2_k$ $\Psi$-tail inequality**: defining
   $\Psi(x) = x - 1 - \log x$ (`ProbabilityTheory.chiSquaredPsi`), we establish its API
   (`chiSquaredPsi_def`, `chiSquaredPsi_one`, `chiSquaredPsi_nonneg`,
   `strictMonoOn_chiSquaredPsi`), prove
   $\mathbb{P}(Y \ge k x) \le \exp(-\frac{k}{2} \Psi(x))$ for $Y \sim \chi^2_k$, $k > 0$,
   $x \ge 1$ (and its strict `Set.Ioi` companion), and specialize to `‖U‖ ^ 2` for
   `HasLaw U (stdGaussian E) P`.
5. **Sharpness and non-vacuity witnesses**: we refute the $d = 0$ lower tail at $x = 1$ (showing
   `0 < d` is sharp) and provide explicit $d = 1$ non-vacuity witnesses for the lower tail,
   two-sided $\chi^2_1$ tail, and Ghosh $\Psi$-tail bounds.

## Main declarations

- `ProbabilityTheory.half_mul_log_one_add_two_mul_ge`: elementary inequality
  $t - t^2 \le \frac{1}{2} \log(1 + 2t)$ for $t \ge 0$.
- `ProbabilityTheory.measureReal_sum_sq_le_laurent_massart`,
  `ProbabilityTheory.measureReal_euclideanSpace_norm_sq_le_laurent_massart`: Laurent–Massart
  $\chi^2_d$ lower tail bounds on `Fin d → ℝ` and `EuclideanSpace ℝ (Fin d)`.
- `ProbabilityTheory.HasLaw.measureReal_norm_sq_le_laurent_massart`,
  `ProbabilityTheory.HasLaw.measureReal_norm_sq_ge_laurent_massart`: coordinate-free lower and
  upper Laurent–Massart tail bounds for `HasLaw U (stdGaussian E) P`.
- `ProbabilityTheory.measureReal_abs_sq_sub_one_ge_laurent_massart`,
  `ProbabilityTheory.measureReal_abs_sq_sub_one_gt_laurent_massart`,
  `ProbabilityTheory.HasLaw.measureReal_abs_sq_sub_one_gt_laurent_massart`: two-sided $\chi^2_1$
  tail bounds.
- `ProbabilityTheory.chiSquaredPsi`, `ProbabilityTheory.chiSquaredPsi_def`,
  `ProbabilityTheory.chiSquaredPsi_one`, `ProbabilityTheory.chiSquaredPsi_nonneg`,
  `ProbabilityTheory.strictMonoOn_chiSquaredPsi`: Ghosh's $\Psi(x) = x - 1 - \log x$ rate function
  and its basic properties.
- `ProbabilityTheory.chiSquaredMeasure_Ici_mul_le`,
  `ProbabilityTheory.chiSquaredMeasure_Ioi_mul_le`,
  `ProbabilityTheory.HasLaw.measureReal_norm_sq_ge_psi_stdGaussian`: Ghosh's $\chi^2_k$
  $\Psi$-tail inequalities.
- `ProbabilityTheory.not_measureReal_sum_sq_le_laurent_massart_zero`,
  `ProbabilityTheory.laurent_massart_lower_dim_one_witness`,
  `ProbabilityTheory.laurent_massart_two_sided_dim_one_witness`,
  `ProbabilityTheory.chiSquaredMeasure_psi_dim_one_witness`: $d = 0$ sharpness refutation and
  explicit $d = 1$ non-vacuity witnesses.

## References

* Hirofumi Ota, Masaaki Imaizumi, *Finite-Sample Inference for Sparsely Permuted Linear
  Regression*, arXiv:2601.14872 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal

namespace ProbabilityTheory

/-! ### 1. Laurent–Massart Chi-Squared Lower Tail Inequality -/

section LaurentMassartLower

/-- Elementary logarithmic inequality underlying the Laurent–Massart lower tail bound: for every
$t \ge 0$, $t - t^2 \le \frac{1}{2} \log(1 + 2t)$. -/
theorem half_mul_log_one_add_two_mul_ge {t : ℝ} (ht : 0 ≤ t) :
    t - t ^ 2 ≤ (1 / 2 : ℝ) * Real.log (1 + 2 * t) := by
  let g : ℝ → ℝ := fun u ↦ (1 / 2 : ℝ) * Real.log (1 + 2 * u) - u + u ^ 2
  have hg0 : g 0 = 0 := by simp [g]
  have hderiv : ∀ u ∈ Ici (0 : ℝ),
      HasDerivAt g (4 * u ^ 2 / (1 + 2 * u)) u := by
    intro u hu
    have h12u : 0 < 1 + 2 * u := by linarith [Set.mem_Ici.mp hu]
    have hd_arg : HasDerivAt (fun v : ℝ ↦ 1 + 2 * v) 2 u := by
      simpa using ((hasDerivAt_id u).const_mul 2).const_add (1 : ℝ)
    have hd_log : HasDerivAt (fun v : ℝ ↦ (1 / 2 : ℝ) * Real.log (1 + 2 * v))
        ((1 / 2 : ℝ) * (2 / (1 + 2 * u))) u :=
      (hd_arg.log h12u.ne').const_mul (1 / 2)
    have hd_sq : HasDerivAt (fun v : ℝ ↦ v ^ 2) (2 * u) u := by
      simpa using hasDerivAt_pow 2 u
    refine ((hd_log.sub (hasDerivAt_id u)).add hd_sq).congr_deriv ?_
    field_simp [h12u.ne']
    ring
  have hmono : MonotoneOn g (Icc 0 t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) ?_ ?_ ?_
    · exact fun u hu ↦ (hderiv u hu.1).continuousAt.continuousWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      exact (hderiv u hu.1.le).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      rw [(hderiv u hu.1.le).deriv]
      have h12u : 0 < 1 + 2 * u := by linarith [hu.1]
      positivity
  have hgt : 0 ≤ g t := by
    rw [← hg0]
    exact hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  dsimp only [g] at hgt
  linarith

/-- **Laurent–Massart lower tail inequality for $\chi^2_d$** on `Fin d → ℝ`: for $d > 0$ i.i.d.
standard normal coordinates and every $x \ge 0$,
$\mathbb{P}(\sum_{i=1}^d Z_i^2 \le d - 2\sqrt{dx}) \le e^{-x}$. -/
theorem measureReal_sum_sq_le_laurent_massart (d : ℕ) (hd : 0 < d) {x : ℝ} (hx : 0 ≤ x) :
    (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).real
        {v : Fin d → ℝ | ∑ i : Fin d, v i ^ 2 ≤ (d : ℝ) - 2 * Real.sqrt ((d : ℝ) * x)} ≤
      Real.exp (-x) := by
  let μ : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp only [neg_zero, Real.exp_zero]
    exact measureReal_le_one
  · have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    set t : ℝ := Real.sqrt (x / (d : ℝ))
    have ht_pos : 0 < t := Real.sqrt_pos.mpr (div_pos hx_pos hd_pos)
    have h12t_pos : 0 < 1 + 2 * t := by positivity
    set u : ℝ := -((d : ℝ) - 2 * Real.sqrt ((d : ℝ) * x))
    have hneg_eq : (fun v : Fin d → ℝ ↦ -∑ i : Fin d, v i ^ 2) =
        fun v : Fin d → ℝ ↦ ∑ i : Fin d, (-1 : ℝ) * v i ^ 2 := by
      funext v
      simp [Finset.sum_neg_distrib]
    have hint :
        Integrable (fun v : Fin d → ℝ ↦ Real.exp (t * (-∑ i : Fin d, v i ^ 2))) μ := by
      have hmem := (TauCeti.Probability.mem_integrableExpSet_sum_mul_sq_pi_gaussianReal_iff
        (fun _ : Fin d ↦ (-1 : ℝ)) t).mpr (fun _ ↦ by linarith)
      simp only [integrableExpSet, Set.mem_ofPred_eq] at hmem
      have hfun : (fun v : Fin d → ℝ ↦ Real.exp (t * (-∑ i : Fin d, v i ^ 2))) =
          fun v : Fin d → ℝ ↦ Real.exp (t * ∑ i : Fin d, (-1 : ℝ) * v i ^ 2) := by
        funext v
        rw [congrFun hneg_eq v]
      rw [hfun]
      exact hmem
    have hmgf_eq : mgf (fun v : Fin d → ℝ ↦ -∑ i : Fin d, v i ^ 2) μ t =
        Real.exp (-(d : ℝ) / 2 * Real.log (1 + 2 * t)) := by
      have hm := TauCeti.Probability.mgf_sum_mul_sq_pi_gaussianReal
        (w := fun _ : Fin d ↦ (-1 : ℝ)) (t := t) (fun _ ↦ by linarith)
      rw [← hneg_eq] at hm
      simp only [mul_neg_one, sub_neg_eq_add, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin] at hm
      rw [hm, ← Real.rpow_natCast, ← Real.rpow_mul h12t_pos.le,
        Real.rpow_def_of_pos h12t_pos]
      congr 1
      ring
    have hset : {v : Fin d → ℝ | ∑ i : Fin d, v i ^ 2 ≤ (d : ℝ) - 2 * Real.sqrt ((d : ℝ) * x)} =
        {v : Fin d → ℝ | u ≤ -∑ i : Fin d, v i ^ 2} := by
      ext v
      simp only [Set.mem_ofPred_eq, u, neg_le_neg_iff]
    have hmarkov : μ.real {v : Fin d → ℝ | u ≤ -∑ i : Fin d, v i ^ 2} ≤
        Real.exp (-t * u) * mgf (fun v : Fin d → ℝ ↦ -∑ i : Fin d, v i ^ 2) μ t :=
      measure_ge_le_exp_mul_mgf u ht_pos.le hint
    rw [hset]
    rw [hmgf_eq, ← Real.exp_add] at hmarkov
    refine hmarkov.trans (Real.exp_le_exp.mpr ?_)
    have hlog := half_mul_log_one_add_two_mul_ge ht_pos.le
    have hdlog : -(d : ℝ) / 2 * Real.log (1 + 2 * t) ≤ -(d : ℝ) * (t - t ^ 2) := by
      have h := mul_le_mul_of_nonneg_left hlog hd_pos.le
      linarith
    have htsq : (d : ℝ) * t ^ 2 = x := by
      dsimp only [t]
      rw [Real.sq_sqrt (div_nonneg hx_pos.le hd_pos.le)]
      field_simp [hd_pos.ne']
    have htmul : t * Real.sqrt ((d : ℝ) * x) = x := by
      dsimp only [t]
      rw [← Real.sqrt_mul (div_nonneg hx_pos.le hd_pos.le)]
      have hprod : x / (d : ℝ) * ((d : ℝ) * x) = x ^ 2 := by
        field_simp [hd_pos.ne']
      rw [hprod, Real.sqrt_sq hx_pos.le]
    dsimp only [u]
    linarith

/-- **Laurent–Massart lower tail inequality** on `EuclideanSpace ℝ (Fin d)` equipped with the
standard isotropic Gaussian law `Measure.map (WithLp.equiv 2 _).symm (Measure.pi _)`. -/
theorem measureReal_euclideanSpace_norm_sq_le_laurent_massart (d : ℕ) (hd : 0 < d) {x : ℝ}
    (hx : 0 ≤ x) :
    ((Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).map
        (WithLp.equiv 2 (Fin d → ℝ)).symm).real
        {v : EuclideanSpace ℝ (Fin d) |
          ‖v‖ ^ 2 ≤ (d : ℝ) - 2 * Real.sqrt ((d : ℝ) * x)} ≤
      Real.exp (-x) := by
  let e := (WithLp.equiv 2 (Fin d → ℝ)).symm
  have he_meas : Measurable e := WithLp.measurable_toLp 2 (Fin d → ℝ)
  have hset_meas : MeasurableSet {v : EuclideanSpace ℝ (Fin d) |
      ‖v‖ ^ 2 ≤ (d : ℝ) - 2 * Real.sqrt ((d : ℝ) * x)} :=
    measurableSet_le (continuous_norm.pow 2).measurable measurable_const
  rw [Measure.real, Measure.map_apply he_meas hset_meas]
  have hpre : e ⁻¹' {v : EuclideanSpace ℝ (Fin d) |
        ‖v‖ ^ 2 ≤ (d : ℝ) - 2 * Real.sqrt ((d : ℝ) * x)} =
      {v : Fin d → ℝ |
        ∑ i : Fin d, v i ^ 2 ≤ (d : ℝ) - 2 * Real.sqrt ((d : ℝ) * x)} := by
    ext v
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, e]
    rw [EuclideanSpace.norm_sq_eq]
    have hnorm : ∀ i : Fin d,
        ‖((WithLp.equiv 2 (Fin d → ℝ)).symm v) i‖ ^ 2 = v i ^ 2 := fun i ↦ by
      rw [Real.norm_eq_abs, sq_abs]
      rfl
    simp_rw [hnorm]
  rw [hpre]
  exact measureReal_sum_sq_le_laurent_massart d hd hx

end LaurentMassartLower

/-! ### 2. Coordinate-Free `HasLaw` Transport on `stdGaussian E` -/

section StdGaussianTransport

variable {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {U : Ω → E}

private lemma measureReal_stdGaussian_norm_sq_eq_pi {s : Set ℝ} (hs : MeasurableSet s) :
    (stdGaussian E).real {v : E | ‖v‖ ^ 2 ∈ s} =
      ((Measure.pi fun _ : Fin (Module.finrank ℝ E) ↦ gaussianReal 0 1).map
        (WithLp.equiv 2 (Fin (Module.finrank ℝ E) → ℝ)).symm).real
        {v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) | ‖v‖ ^ 2 ∈ s} := by
  let b := stdOrthonormalBasis ℝ E
  let d := Module.finrank ℝ E
  have hmap : (stdGaussian E).map b.repr = stdGaussian (EuclideanSpace ℝ (Fin d)) :=
    stdGaussian_map b.repr
  have hpi : (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).map
      (WithLp.equiv 2 (Fin d → ℝ)).symm = stdGaussian (EuclideanSpace ℝ (Fin d)) :=
    map_pi_eq_stdGaussian
  have hmeas_norm : Measurable fun v : EuclideanSpace ℝ (Fin d) ↦ ‖v‖ ^ 2 :=
    (continuous_norm.pow 2).measurable
  have hset_meas : MeasurableSet {v : EuclideanSpace ℝ (Fin d) | ‖v‖ ^ 2 ∈ s} :=
    hs.preimage hmeas_norm
  have hpre : b.repr ⁻¹' {v : EuclideanSpace ℝ (Fin d) | ‖v‖ ^ 2 ∈ s} =
      {v : E | ‖v‖ ^ 2 ∈ s} := by
    ext v
    change ‖b.repr v‖ ^ 2 ∈ s ↔ ‖v‖ ^ 2 ∈ s
    rw [b.repr.norm_map]
  rw [hpi, ← hmap, Measure.real, Measure.real,
    Measure.map_apply b.repr.continuous.measurable hset_meas, hpre]

/-- **Coordinate-free Laurent–Massart lower tail inequality** for any random vector
`HasLaw U (stdGaussian E) P` in a positive-dimensional finite-dimensional real inner product
space $E$: for every $x \ge 0$,
$\mathbb{P}(\|U\|^2 \le d - 2\sqrt{dx}) \le e^{-x}$ where $d = \mathrm{finrank}_\mathbb{R} E$. -/
theorem HasLaw.measureReal_norm_sq_le_laurent_massart (hU : HasLaw U (stdGaussian E) P)
    (hd : 0 < Module.finrank ℝ E) {x : ℝ} (hx : 0 ≤ x) :
    P.real {ω | ‖U ω‖ ^ 2 ≤ (Module.finrank ℝ E : ℝ) -
        2 * Real.sqrt ((Module.finrank ℝ E : ℝ) * x)} ≤
      Real.exp (-x) := by
  let c : ℝ := (Module.finrank ℝ E : ℝ) - 2 * Real.sqrt ((Module.finrank ℝ E : ℝ) * x)
  have hset_meas : MeasurableSet {v : E | ‖v‖ ^ 2 ≤ c} :=
    measurableSet_le (continuous_norm.pow 2).measurable measurable_const
  have hlaw : P.real {ω | ‖U ω‖ ^ 2 ≤ c} = (stdGaussian E).real {v : E | ‖v‖ ^ 2 ≤ c} := by
    rw [Measure.real, Measure.real, ← hU.map_eq,
      Measure.map_apply_of_aemeasurable hU.aemeasurable hset_meas]
    rfl
  rw [hlaw]
  have htr := measureReal_stdGaussian_norm_sq_eq_pi (E := E) (s := Iic c) measurableSet_Iic
  simpa only [Set.mem_Iic] using htr.le.trans
    (measureReal_euclideanSpace_norm_sq_le_laurent_massart (Module.finrank ℝ E) hd hx)

/-- **Coordinate-free Laurent–Massart upper tail inequality** for any random vector
`HasLaw U (stdGaussian E) P` in any finite-dimensional real inner product space $E$ (including
dimension zero): for every $x \ge 0$, $\mathbb{P}(\|U\|^2 \ge d + 2\sqrt{dx} + 2x) \le e^{-x}$
where $d = \mathrm{finrank}_\mathbb{R} E$. -/
theorem HasLaw.measureReal_norm_sq_ge_laurent_massart (hU : HasLaw U (stdGaussian E) P)
    {x : ℝ} (hx : 0 ≤ x) :
    P.real {ω | (Module.finrank ℝ E : ℝ) +
        2 * Real.sqrt ((Module.finrank ℝ E : ℝ) * x) + 2 * x ≤ ‖U ω‖ ^ 2} ≤
      Real.exp (-x) := by
  let c : ℝ :=
    (Module.finrank ℝ E : ℝ) + 2 * Real.sqrt ((Module.finrank ℝ E : ℝ) * x) + 2 * x
  have hset_meas : MeasurableSet {v : E | c ≤ ‖v‖ ^ 2} :=
    measurableSet_le measurable_const (continuous_norm.pow 2).measurable
  have hlaw : P.real {ω | c ≤ ‖U ω‖ ^ 2} = (stdGaussian E).real {v : E | c ≤ ‖v‖ ^ 2} := by
    rw [Measure.real, Measure.real, ← hU.map_eq,
      Measure.map_apply_of_aemeasurable hU.aemeasurable hset_meas]
    rfl
  rw [hlaw]
  have htr := measureReal_stdGaussian_norm_sq_eq_pi (E := E) (s := Ici c) measurableSet_Ici
  simpa only [Set.mem_Ici] using htr.le.trans
    (measureReal_euclideanSpace_norm_sq_ge_laurent_massart (Module.finrank ℝ E) hx)

end StdGaussianTransport

/-! ### 3. Two-Sided $\chi^2_1$ Laurent–Massart Tail Inequality -/

section TwoSidedChiSquaredOne

private lemma measureReal_gaussianReal_eq_pi_fin_one {s : Set ℝ} (hs : MeasurableSet s) :
    (gaussianReal 0 1).real s =
      (Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1).real {v : Fin 1 → ℝ | v 0 ∈ s} := by
  have heval := measurePreserving_eval (fun _ : Fin 1 ↦ gaussianReal (0 : ℝ) 1) 0
  calc
    (gaussianReal 0 1).real s
        = ((Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1).map (Function.eval 0)).real s := by
          rw [heval.map_eq]
    _ = (Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1).real {v : Fin 1 → ℝ | v 0 ∈ s} := by
          rw [Measure.real, Measure.real, Measure.map_apply (measurable_pi_apply 0) hs]
          rfl

/-- **Two-sided $\chi^2_1$ Laurent–Massart non-strict tail inequality**: for
$Z \sim \mathcal{N}(0, 1)$ and every $t \ge 0$,
$\mathbb{P}(|Z^2 - 1| \ge 2(\sqrt{t} + t)) \le 2 e^{-t}$. -/
theorem measureReal_abs_sq_sub_one_ge_laurent_massart {t : ℝ} (ht : 0 ≤ t) :
    (gaussianReal 0 1).real {z : ℝ | 2 * (Real.sqrt t + t) ≤ |z ^ 2 - 1|} ≤
      2 * Real.exp (-t) := by
  let A : Set ℝ := {z : ℝ | 1 + 2 * Real.sqrt t + 2 * t ≤ z ^ 2}
  let B : Set ℝ := {z : ℝ | z ^ 2 ≤ 1 - 2 * Real.sqrt t}
  have hsub : {z : ℝ | 2 * (Real.sqrt t + t) ≤ |z ^ 2 - 1|} ⊆ A ∪ B := by
    intro z hz
    simp only [Set.mem_ofPred_eq, Set.mem_union, A, B] at hz ⊢
    rcases le_abs.mp hz with hpos | hneg
    · left; linarith
    · right; linarith
  have hA_meas : MeasurableSet A :=
    measurableSet_le measurable_const (measurable_id.pow_const 2)
  have hB_meas : MeasurableSet B :=
    measurableSet_le (measurable_id.pow_const 2) measurable_const
  have hA_le : (gaussianReal 0 1).real A ≤ Real.exp (-t) := by
    rw [measureReal_gaussianReal_eq_pi_fin_one hA_meas]
    have hlm := measureReal_sum_sq_ge_laurent_massart 1 ht
    simpa only [A, Set.mem_ofPred_eq, Fin.sum_univ_one, Nat.cast_one, one_mul] using hlm
  have hB_le : (gaussianReal 0 1).real B ≤ Real.exp (-t) := by
    rw [measureReal_gaussianReal_eq_pi_fin_one hB_meas]
    have hlm := measureReal_sum_sq_le_laurent_massart 1 one_pos ht
    simpa only [B, Set.mem_ofPred_eq, Fin.sum_univ_one, Nat.cast_one, one_mul] using hlm
  calc
    (gaussianReal 0 1).real {z : ℝ | 2 * (Real.sqrt t + t) ≤ |z ^ 2 - 1|}
        ≤ (gaussianReal 0 1).real (A ∪ B) := measureReal_mono hsub
    _ ≤ (gaussianReal 0 1).real A + (gaussianReal 0 1).real B := measureReal_union_le A B
    _ ≤ Real.exp (-t) + Real.exp (-t) := add_le_add hA_le hB_le
    _ = 2 * Real.exp (-t) := by ring

/-- **Two-sided $\chi^2_1$ Laurent–Massart strict tail inequality**: for $Z \sim \mathcal{N}(0, 1)$
and every $t \ge 0$, $\mathbb{P}(|Z^2 - 1| > 2(\sqrt{t} + t)) \le 2 e^{-t}$. -/
theorem measureReal_abs_sq_sub_one_gt_laurent_massart {t : ℝ} (ht : 0 ≤ t) :
    (gaussianReal 0 1).real {z : ℝ | 2 * (Real.sqrt t + t) < |z ^ 2 - 1|} ≤
      2 * Real.exp (-t) := by
  have hsub : {z : ℝ | 2 * (Real.sqrt t + t) < |z ^ 2 - 1|} ⊆
      {z : ℝ | 2 * (Real.sqrt t + t) ≤ |z ^ 2 - 1|} := by
    intro z hz
    simp only [Set.mem_ofPred_eq] at hz ⊢
    exact le_of_lt hz
  exact (measureReal_mono hsub).trans (measureReal_abs_sq_sub_one_ge_laurent_massart ht)

/-- **`HasLaw` two-sided $\chi^2_1$ Laurent–Massart tail inequality**: for any standard normal
random variable `HasLaw Z (gaussianReal 0 1) P` and every $t \ge 0$,
$\mathbb{P}(|Z^2 - 1| > 2(\sqrt{t} + t)) \le 2 e^{-t}$. -/
theorem HasLaw.measureReal_abs_sq_sub_one_gt_laurent_massart {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | 2 * (Real.sqrt t + t) < |Z ω ^ 2 - 1|} ≤ 2 * Real.exp (-t) := by
  have hmeas : MeasurableSet {z : ℝ | 2 * (Real.sqrt t + t) < |z ^ 2 - 1|} :=
    measurableSet_lt measurable_const (by fun_prop)
  have hlaw : P.real {ω | 2 * (Real.sqrt t + t) < |Z ω ^ 2 - 1|} =
      (gaussianReal 0 1).real {z : ℝ | 2 * (Real.sqrt t + t) < |z ^ 2 - 1|} := by
    rw [Measure.real, Measure.real, ← hZ.map_eq,
      Measure.map_apply_of_aemeasurable hZ.aemeasurable hmeas]
    rfl
  rw [hlaw]
  exact ProbabilityTheory.measureReal_abs_sq_sub_one_gt_laurent_massart ht

end TwoSidedChiSquaredOne

/-! ### 4. Ghosh (2021) $\chi^2_k$ $\Psi$-Tail Inequality -/

section GhoshPsiTail

/-- Ghosh's (2021) chi-squared Cramér–Chernoff rate function $\Psi(x) = x - 1 - \log x$. -/
def chiSquaredPsi (x : ℝ) : ℝ := x - 1 - Real.log x

/-- Unfolding lemma for `ProbabilityTheory.chiSquaredPsi`. -/
theorem chiSquaredPsi_def (x : ℝ) : chiSquaredPsi x = x - 1 - Real.log x := by rfl

@[simp, grind =]
theorem chiSquaredPsi_one : chiSquaredPsi 1 = 0 := by
  rw [chiSquaredPsi_def, sub_self, Real.log_one, sub_zero]

/-- For every $x > 0$, $\Psi(x) = x - 1 - \log x \ge 0$. -/
theorem chiSquaredPsi_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ chiSquaredPsi x := by
  rw [chiSquaredPsi_def]
  linarith [Real.log_le_sub_one_of_pos hx]

/-- On $[1, \infty)$, $\Psi(x) = x - 1 - \log x$ is strictly increasing. -/
theorem strictMonoOn_chiSquaredPsi : StrictMonoOn chiSquaredPsi (Ici 1) := by
  have hfun : chiSquaredPsi = fun u : ℝ ↦ u - 1 - Real.log u := funext chiSquaredPsi_def
  rw [hfun]
  refine strictMonoOn_of_deriv_pos (convex_Ici (1 : ℝ)) ?_ ?_
  · intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one (Set.mem_Ici.mp hx)
    have hd : HasDerivAt (fun u : ℝ ↦ u - 1 - Real.log u) (1 - x⁻¹) x :=
      ((hasDerivAt_id x).sub_const 1).sub (Real.hasDerivAt_log hx_pos.ne')
    exact hd.continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hx_pos : 0 < x := zero_lt_one.trans hx
    have hd : HasDerivAt (fun u : ℝ ↦ u - 1 - Real.log u) (1 - x⁻¹) x :=
      ((hasDerivAt_id x).sub_const 1).sub (Real.hasDerivAt_log hx_pos.ne')
    rw [hd.deriv]
    have hinv : x⁻¹ < 1 := inv_lt_one_of_one_lt₀ hx
    linarith

/-- **Ghosh's (2021) $\chi^2_k$ closed $\Psi$-tail inequality**: for every $k > 0$ and $x \ge 1$,
$(\chi^2_k)([kx, \infty)) \le \exp(-\frac{k}{2} \Psi(x))$. -/
theorem chiSquaredMeasure_Ici_mul_le {k : ℝ} (hk : 0 < k) {x : ℝ} (hx : 1 ≤ x) :
    (TauCeti.Probability.chiSquaredMeasure k).real (Ici (k * x)) ≤
      Real.exp (-(k / 2) * chiSquaredPsi x) := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure k) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hk.le
  rcases eq_or_lt_of_le hx with rfl | hx_gt
  · simp only [chiSquaredPsi_one, mul_zero, Real.exp_zero]
    exact measureReal_le_one
  · have hx_pos : 0 < x := zero_lt_one.trans hx_gt
    set t : ℝ := (1 - x⁻¹) / 2
    have ht_nn : 0 ≤ t := by
      dsimp only [t]
      have hinv : x⁻¹ < 1 := inv_lt_one_of_one_lt₀ hx_gt
      linarith
    have ht_lt : t < 2⁻¹ := by
      dsimp only [t]
      have hinv_pos : 0 < x⁻¹ := inv_pos.mpr hx_pos
      linarith
    have hint : Integrable (fun y : ℝ ↦ Real.exp (t * y))
        (TauCeti.Probability.chiSquaredMeasure k) := by
      have hmem : t ∈ integrableExpSet id (TauCeti.Probability.chiSquaredMeasure k) := by
        rw [TauCeti.Probability.integrableExpSet_id_chiSquaredMeasure hk, Set.mem_Iio, one_div]
        exact ht_lt
      simpa only [integrableExpSet, Set.mem_ofPred_eq, id_eq] using hmem
    have hch := measure_ge_le_exp_mul_mgf (X := id)
      (μ := TauCeti.Probability.chiSquaredMeasure k) (k * x) ht_nn hint
    rw [TauCeti.Probability.mgf_id_chiSquaredMeasure hk.le ht_lt] at hch
    have h12t : 1 - 2 * t = x⁻¹ := by
      dsimp only [t]
      ring
    have hrpow : (1 - 2 * t) ^ (-(k / 2)) = Real.exp ((k / 2) * Real.log x) := by
      rw [h12t, Real.rpow_def_of_pos (inv_pos.mpr hx_pos), Real.log_inv]
      congr 1
      ring
    have hexp : Real.exp (-t * (k * x)) * (1 - 2 * t) ^ (-(k / 2)) =
        Real.exp (-(k / 2) * chiSquaredPsi x) := by
      rw [hrpow, ← Real.exp_add, chiSquaredPsi_def]
      congr 1
      dsimp only [t]
      field_simp [hx_pos.ne']
      ring
    simpa only [Set.Ici, id_eq, hexp] using hch

/-- **Ghosh's (2021) $\chi^2_k$ strict $\Psi$-tail inequality**: for every $k > 0$ and $x \ge 1$,
$(\chi^2_k)((kx, \infty)) \le \exp(-\frac{k}{2} \Psi(x))$. -/
theorem chiSquaredMeasure_Ioi_mul_le {k : ℝ} (hk : 0 < k) {x : ℝ} (hx : 1 ≤ x) :
    (TauCeti.Probability.chiSquaredMeasure k).real (Ioi (k * x)) ≤
      Real.exp (-(k / 2) * chiSquaredPsi x) := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure k) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hk.le
  exact (measureReal_mono Ioi_subset_Ici_self).trans (chiSquaredMeasure_Ici_mul_le hk hx)

/-- **Ghosh's (2021) $\Psi$-tail inequality for `stdGaussian E`**: for any random vector
`HasLaw U (stdGaussian E) P` in a positive-dimensional finite-dimensional real inner product
space $E$ and every $x \ge 1$,
$\mathbb{P}(\|U\|^2 \ge d x) \le \exp(-\frac{d}{2} \Psi(x))$ where
$d = \mathrm{finrank}_\mathbb{R} E$. -/
theorem HasLaw.measureReal_norm_sq_ge_psi_stdGaussian {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {U : Ω → E} (hU : HasLaw U (stdGaussian E) P)
    (hd : 0 < Module.finrank ℝ E) {x : ℝ} (hx : 1 ≤ x) :
    P.real {ω | (Module.finrank ℝ E : ℝ) * x ≤ ‖U ω‖ ^ 2} ≤
      Real.exp (-((Module.finrank ℝ E : ℝ) / 2) * chiSquaredPsi x) := by
  have hlaw : HasLaw (fun ω ↦ ‖U ω‖ ^ 2)
      (TauCeti.Probability.chiSquaredMeasure (Module.finrank ℝ E)) P :=
    hU.norm_sq_stdGaussian
  have hmeas : MeasurableSet (Ici ((Module.finrank ℝ E : ℝ) * x)) := measurableSet_Ici
  have heq : P.real {ω | (Module.finrank ℝ E : ℝ) * x ≤ ‖U ω‖ ^ 2} =
      (TauCeti.Probability.chiSquaredMeasure (Module.finrank ℝ E)).real
        (Ici ((Module.finrank ℝ E : ℝ) * x)) := by
    rw [Measure.real, Measure.real, ← hlaw.map_eq,
      Measure.map_apply_of_aemeasurable hlaw.aemeasurable hmeas]
    rfl
  rw [heq]
  exact chiSquaredMeasure_Ici_mul_le (Nat.cast_pos.mpr hd) hx

end GhoshPsiTail

/-! ### 5. Sharpness and Non-Vacuity Witnesses -/

section Witnesses

/-- **Sharpness of `0 < d` in the Laurent–Massart lower tail**: at $d = 0$ and $x = 1$, the empty
sum equals $0 = 0 - 2\sqrt{0 \cdot 1}$ with probability $1 > e^{-1}$, refuting the $d = 0$ bound. -/
theorem not_measureReal_sum_sq_le_laurent_massart_zero :
    ¬ ((Measure.pi fun _ : Fin 0 ↦ gaussianReal 0 1).real
        {v : Fin 0 → ℝ |
          ∑ i : Fin 0, v i ^ 2 ≤ ((0 : ℕ) : ℝ) - 2 * Real.sqrt (((0 : ℕ) : ℝ) * 1)} ≤
      Real.exp (-1)) := by
  have hset : {v : Fin 0 → ℝ |
        ∑ i : Fin 0, v i ^ 2 ≤ ((0 : ℕ) : ℝ) - 2 * Real.sqrt (((0 : ℕ) : ℝ) * 1)} = Set.univ := by
    ext v
    simp
  rw [hset, probReal_univ, not_le]
  exact Real.exp_lt_one_iff.mpr (by norm_num)

/-- Explicit $d = 1$ non-vacuity witness on `EuclideanSpace ℝ (Fin 1)` at $x = 1/16$:
$\mathbb{P}(\|Z\|^2 \le 1/2) \le e^{-1/16} < 1$. -/
theorem laurent_massart_lower_dim_one_witness :
    (stdGaussian (EuclideanSpace ℝ (Fin 1))).real
        {v : EuclideanSpace ℝ (Fin 1) | ‖v‖ ^ 2 ≤ (1 / 2 : ℝ)} ≤
      Real.exp (-(1 / 16 : ℝ)) ∧
    Real.exp (-(1 / 16 : ℝ)) < 1 := by
  have hU : HasLaw (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (stdGaussian (EuclideanSpace ℝ (Fin 1))) (stdGaussian (EuclideanSpace ℝ (Fin 1))) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have h := hU.measureReal_norm_sq_le_laurent_massart
    (by simp : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 1))) (x := 1 / 16) (by norm_num)
  have hval : ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℕ) : ℝ) -
      2 * Real.sqrt (((Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℕ) : ℝ) * (1 / 16)) =
      1 / 2 := by
    simp only [finrank_euclideanSpace_fin, Nat.cast_one, one_mul]
    rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    norm_num
  refine ⟨?_, Real.exp_lt_one_iff.mpr (by norm_num)⟩
  simpa only [id_eq] using hval ▸ h

/-- Explicit $d = 1$ non-vacuity witness for
`ProbabilityTheory.measureReal_abs_sq_sub_one_gt_laurent_massart` at $t = 1$:
$\mathbb{P}(4 < |Z^2 - 1|) \le 2 e^{-1} < 1$. -/
theorem laurent_massart_two_sided_dim_one_witness :
    (gaussianReal 0 1).real {z : ℝ | (4 : ℝ) < |z ^ 2 - 1|} ≤ 2 * Real.exp (-1) ∧
      2 * Real.exp (-1) < 1 := by
  have h := measureReal_abs_sq_sub_one_gt_laurent_massart (t := 1) zero_le_one
  have hval : (2 : ℝ) * (Real.sqrt 1 + 1) = 4 := by norm_num
  have hexp : 2 < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  refine ⟨by rwa [hval] at h, ?_⟩
  rw [Real.exp_neg, ← div_eq_mul_inv]
  exact (div_lt_one (Real.exp_pos 1)).mpr hexp

/-- Explicit $k = 1$ non-vacuity witness for `ProbabilityTheory.chiSquaredMeasure_Ici_mul_le`
at $x = 2$: $0 < \Psi(2)$ and $(\chi^2_1)([2, \infty)) \le \exp(-\frac{1}{2}\Psi(2)) < 1$. -/
theorem chiSquaredMeasure_psi_dim_one_witness :
    0 < chiSquaredPsi 2 ∧
      (TauCeti.Probability.chiSquaredMeasure 1).real (Ici 2) ≤
        Real.exp (-(1 / 2 : ℝ) * chiSquaredPsi 2) ∧
      Real.exp (-(1 / 2 : ℝ) * chiSquaredPsi 2) < 1 := by
  have hpsi_pos : 0 < chiSquaredPsi 2 :=
    chiSquaredPsi_one ▸ strictMonoOn_chiSquaredPsi (le_rfl : (1 : ℝ) ∈ Ici 1)
      (by norm_num : (2 : ℝ) ∈ Ici 1) one_lt_two
  have h := chiSquaredMeasure_Ici_mul_le (k := 1) one_pos (x := 2) (by norm_num)
  exact ⟨hpsi_pos, by simpa only [one_mul] using h, Real.exp_lt_one_iff.mpr (by linarith)⟩

end Witnesses

end ProbabilityTheory

end
