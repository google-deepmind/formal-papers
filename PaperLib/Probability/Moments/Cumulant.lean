module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Rademacher.Basic

import TauCeti.Probability.Moments.Basic

/-!
# Classical Cumulants, Semi-Invariance, and Cumulant–Moment Formulas

This module formalizes classical cumulants $\kappa_n(X; \mu) = K_{X,\mu}^{(n)}(0)$ of real-valued
random variables via iterated derivatives of the cumulant-generating function
`ProbabilityTheory.cgf`, establishes smoothness and moment differentiation on the open interior of
`ProbabilityTheory.integrableExpSet`, proves homogeneity, translation semi-invariance, and
additivity over independent summands without auxiliary measurability hypotheses, derives the
logarithmic Leibniz recursion and explicit cumulant–moment formulas through fourth order, and
evaluates the cumulants of Gaussian and Rademacher laws.

## Main declarations

- `ProbabilityTheory.cumulant`: the $n$-th classical cumulant $\kappa_n(X; \mu)$ of a real random
  variable $X$ with respect to a measure $\mu$, defined as `iteratedDeriv n (cgf X μ) 0`, together
  with measure-zero, order-zero, almost-everywhere, pushforward, and identical-distribution
  congruence lemmas (`ProbabilityTheory.cumulant_def`, `ProbabilityTheory.cumulant_zero_measure`,
  `ProbabilityTheory.cumulant_zero_right`, `ProbabilityTheory.cumulant_congr_ae`,
  `ProbabilityTheory.cumulant_id_map`, `ProbabilityTheory.cumulant_congr_identDistrib`).
- `ProbabilityTheory.zero_mem_integrableExpSet`, `ProbabilityTheory.contDiffAt_mgf_of_mem_interior`,
  `ProbabilityTheory.contDiffOn_mgf_interior`, `ProbabilityTheory.contDiffAt_cgf_of_mem_interior`,
  `ProbabilityTheory.contDiffOn_cgf_interior`,
  `ProbabilityTheory.integrable_pow_of_zero_mem_interior_integrableExpSet`,
  `ProbabilityTheory.iteratedDeriv_mgf_zero_eq_moment`: interior domain membership at $0$, smooth
  ($C^\infty$) regularity of `mgf` and `cgf` on $\mathrm{int}(\mathcal{D}_{X,\mu})$, polynomial
  integrability, and identification of $M_{X,\mu}^{(n)}(0)$ with `moment X n μ`.
- `ProbabilityTheory.cumulant_const_one`, `ProbabilityTheory.cumulant_const_of_two_le`,
  `ProbabilityTheory.cumulant_zero_fun`,
  `ProbabilityTheory.zero_mem_interior_integrableExpSet_const_mul`,
  `ProbabilityTheory.cumulant_const_mul`, `ProbabilityTheory.cumulant_neg`,
  `ProbabilityTheory.integrableExpSet_add_const`,
  `ProbabilityTheory.zero_mem_interior_integrableExpSet_add_const`,
  `ProbabilityTheory.cumulant_add_const_one`, `ProbabilityTheory.cumulant_add_const_of_two_le`,
  `ProbabilityTheory.cumulant_sub_const_of_two_le`: constant cumulants, degree-$n$ homogeneity,
  and shift semi-invariance in orders $n \ge 2$.
- `ProbabilityTheory.IndepFun.zero_mem_interior_integrableExpSet_add`,
  `ProbabilityTheory.IndepFun.cumulant_add`, `ProbabilityTheory.IndepFun.cumulant_fun_add`,
  `ProbabilityTheory.iIndepFun.zero_mem_interior_integrableExpSet_sum`,
  `ProbabilityTheory.iIndepFun.cumulant_sum`, `ProbabilityTheory.iIndepFun.cumulant_fun_sum`:
  interior domain persistence and cumulant additivity for binary and finite independent sums under
  solely $0 \in \mathrm{int}(\mathcal{D}_{X_i,\mu})$.
- `ProbabilityTheory.deriv_mgf_eq_mgf_mul_deriv_cgf`,
  `ProbabilityTheory.moment_succ_eq_sum_moment_mul_cumulant`,
  `ProbabilityTheory.cumulant_one_eq_moment`, `ProbabilityTheory.cumulant_one_eq_integral`,
  `ProbabilityTheory.cumulant_two_eq_centralMoment`, `ProbabilityTheory.cumulant_two_eq_variance`,
  `ProbabilityTheory.cumulant_two_eq_moment`, `ProbabilityTheory.cumulant_three_eq_centralMoment`,
  `ProbabilityTheory.cumulant_three_eq_moment`,
  `ProbabilityTheory.cumulant_four_eq_centralMoment`: logarithmic derivative identity, Leibniz
  moment–cumulant recursion, and explicit formulas for $\kappa_1, \kappa_2, \kappa_3, \kappa_4$.
- `ProbabilityTheory.cumulant_gaussianReal_one`, `ProbabilityTheory.cumulant_gaussianReal_two`,
  `ProbabilityTheory.cumulant_gaussianReal_of_three_le`,
  `ProbabilityTheory.cumulant_id_gaussianReal_one`,
  `ProbabilityTheory.cumulant_id_gaussianReal_two`,
  `ProbabilityTheory.cumulant_id_gaussianReal_of_three_le`,
  `ProbabilityTheory.zero_mem_interior_integrableExpSet_rademacherMeasure`,
  `ProbabilityTheory.cumulant_id_rademacherMeasure_one`,
  `ProbabilityTheory.cumulant_id_rademacherMeasure_two`,
  `ProbabilityTheory.cumulant_id_rademacherMeasure_three`,
  `ProbabilityTheory.cumulant_id_rademacherMeasure_four`,
  `ProbabilityTheory.cumulant_id_rademacherMeasure_four_ne_zero`: Gaussian cumulant vanishing in
  orders $n \ge 3$ and non-Gaussian Rademacher separation at fourth order ($\kappa_4 = -2 \ne 0$).

## References

* Marcus Michelen, Julian Sahasrabudhe, *Anti-concentration of random variables from zero-free
  regions*, arXiv:2102.07699 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Real TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### Classical cumulants and congruence API -/

section BasicAPI

variable {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}

/-- The $n$-th classical cumulant $\kappa_n(X; \mu) = K_{X,\mu}^{(n)}(0)$ of a real-valued random
variable $X : \Omega \to \mathbb{R}$ with respect to $\mu$, defined as the $n$-th iterated
derivative at $0$ of the cumulant-generating function `cgf X μ`. -/
noncomputable def cumulant (X : Ω → ℝ) (n : ℕ) (μ : Measure Ω) : ℝ :=
  iteratedDeriv n (cgf X μ) 0

/-- Definitional unfolding of `ProbabilityTheory.cumulant` as the $n$-th iterated derivative of
`cgf X μ` at $0$. -/
theorem cumulant_def (X : Ω → ℝ) (n : ℕ) (μ : Measure Ω) :
    cumulant X n μ = iteratedDeriv n (cgf X μ) 0 := rfl

/-- With respect to the zero measure, every classical cumulant $\kappa_n(X; 0)$ vanishes. -/
@[simp, grind =]
theorem cumulant_zero_measure (X : Ω → ℝ) (n : ℕ) :
    cumulant X n (0 : Measure Ω) = 0 := by
  simp [cumulant]

/-- Under a zero or probability measure $\mu$, the zeroth cumulant $\kappa_0(X; \mu)$ vanishes. -/
@[simp, grind =]
theorem cumulant_zero_right (X : Ω → ℝ) (μ : Measure Ω) [IsZeroOrProbabilityMeasure μ] :
    cumulant X 0 μ = 0 := by
  simp [cumulant]

/-- Almost-everywhere equal random variables have identical cumulants of every order. -/
theorem cumulant_congr_ae {X Y : Ω → ℝ} {μ : Measure Ω} (hXY : X =ᵐ[μ] Y) (n : ℕ) :
    cumulant X n μ = cumulant Y n μ := by
  have hcgf : cgf X μ = cgf Y μ := by
    ext t
    simp only [cgf, mgf_congr hXY]
  rw [cumulant_def, cumulant_def, hcgf]

/-- The cumulants of an almost-everywhere measurable random variable $X$ coincide with those of
`id` under the pushforward measure $\mu.\mathrm{map}\,X$. -/
theorem cumulant_id_map {X : Ω → ℝ} {μ : Measure Ω} (hX : AEMeasurable X μ) (n : ℕ) :
    cumulant id n (μ.map X) = cumulant X n μ := by
  have hcgf : cgf id (μ.map X) = cgf X μ := by
    ext t
    rw [cgf, cgf, ← mgf_id_map hX]
  rw [cumulant_def, cumulant_def, hcgf]

/-- Identically distributed real random variables have equal cumulants of all orders. -/
theorem cumulant_congr_identDistrib {X : Ω → ℝ} {Y : Ω' → ℝ} {μ : Measure Ω} {ν : Measure Ω'}
    (hXY : IdentDistrib X Y μ ν) (n : ℕ) :
    cumulant X n μ = cumulant Y n ν := by
  rw [← cumulant_id_map hXY.aemeasurable_fst, ← cumulant_id_map hXY.aemeasurable_snd, hXY.map_eq]

end BasicAPI

/-! ### Exponential-integrability interior and smooth differentiation -/

section SmoothInterior

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : Ω → ℝ} {t : ℝ}

/-- On any finite measure space, $0$ belongs to the exponential-integrability domain
`integrableExpSet X μ`. -/
@[simp]
theorem zero_mem_integrableExpSet [IsFiniteMeasure μ] :
    (0 : ℝ) ∈ integrableExpSet X μ := by
  simp [integrableExpSet]

/-- At any interior point $t \in \mathrm{int}(\mathcal{D}_{X,\mu})$, the moment-generating
function `mgf X μ` is smooth ($C^k$ for every $k$). -/
theorem contDiffAt_mgf_of_mem_interior {k : WithTop ℕ∞}
    (ht : t ∈ interior (integrableExpSet X μ)) :
    ContDiffAt ℝ k (mgf X μ) t :=
  (analyticAt_mgf ht).contDiffAt

/-- The moment-generating function `mgf X μ` is smooth on the open interior of
`integrableExpSet X μ`. -/
theorem contDiffOn_mgf_interior {k : WithTop ℕ∞} :
    ContDiffOn ℝ k (mgf X μ) (interior (integrableExpSet X μ)) :=
  analyticOnNhd_mgf.contDiffOn isOpen_interior.uniqueDiffOn

/-- At any interior point $t \in \mathrm{int}(\mathcal{D}_{X,\mu})$, the cumulant-generating
function `cgf X μ` is smooth ($C^k$ for every $k$). -/
theorem contDiffAt_cgf_of_mem_interior {k : WithTop ℕ∞}
    (ht : t ∈ interior (integrableExpSet X μ)) :
    ContDiffAt ℝ k (cgf X μ) t :=
  (analyticAt_cgf ht).contDiffAt

/-- The cumulant-generating function `cgf X μ` is smooth on the open interior of
`integrableExpSet X μ`. -/
theorem contDiffOn_cgf_interior {k : WithTop ℕ∞} :
    ContDiffOn ℝ k (cgf X μ) (interior (integrableExpSet X μ)) :=
  analyticOnNhd_cgf.contDiffOn isOpen_interior.uniqueDiffOn

/-- When $0$ lies in the interior of `integrableExpSet X μ`, every natural power $X^n$ is Bochner
integrable with respect to $\mu$. -/
theorem integrable_pow_of_zero_mem_interior_integrableExpSet
    (hX : 0 ∈ interior (integrableExpSet X μ)) (n : ℕ) :
    Integrable (fun ω ↦ X ω ^ n) μ :=
  integrable_pow_of_mem_interior_integrableExpSet hX n

/-- When $0$ lies in the interior of `integrableExpSet X μ`, the $n$-th derivative of `mgf X μ`
at $0$ equals the $n$-th raw moment `moment X n μ`. -/
theorem iteratedDeriv_mgf_zero_eq_moment
    (hX : 0 ∈ interior (integrableExpSet X μ)) (n : ℕ) :
    iteratedDeriv n (mgf X μ) 0 = moment X n μ := by
  rw [iteratedDeriv_mgf_zero hX n, moment_def]

end SmoothInterior

/-! ### Homogeneity, shift semi-invariance, and additivity under independence -/

section Invariance

private lemma iteratedDeriv_comp_const_mul_of_analyticOnNhd {U : Set ℝ} (hU : IsOpen U) {f : ℝ → ℝ}
    (hf : AnalyticOnNhd ℝ f U) (a : ℝ) (n : ℕ) {t : ℝ} (ht : a * t ∈ U) :
    iteratedDeriv n (fun s ↦ f (a * s)) t = a ^ n * iteratedDeriv n f (a * t) := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    have hev : iteratedDeriv n (fun s ↦ f (a * s)) =ᶠ[𝓝 t]
        fun s ↦ a ^ n * iteratedDeriv n f (a * s) := by
      have hmem : ∀ᶠ s in 𝓝 t, a * s ∈ U :=
        (continuous_const_mul a).continuousAt.eventually (hU.mem_nhds ht)
      filter_upwards [hmem] with s hs using ih hs
    have hdiff : DifferentiableAt ℝ (iteratedDeriv n f) (a * t) := by
      rw [iteratedDeriv_eq_iterate]
      exact (hf.iterated_deriv n (a * t) ht).differentiableAt
    rw [iteratedDeriv_succ, hev.deriv_eq, deriv_const_mul_field,
      ← Function.comp_def (iteratedDeriv n f) (fun s ↦ a * s),
      deriv_comp t hdiff (differentiableAt_id.const_mul a),
      deriv_const_mul_field, deriv_id'', mul_one, ← iteratedDeriv_succ]
    ring

section ZeroOrProb

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- Under a zero or probability measure, every cumulant of the identically zero random variable
vanishes. -/
@[simp, grind =]
theorem cumulant_zero_fun [IsZeroOrProbabilityMeasure μ] (n : ℕ) :
    cumulant (0 : Ω → ℝ) n μ = 0 := by
  rcases eq_zero_or_isProbabilityMeasure μ with rfl | hprob
  · simp
  · have hcgf : cgf (0 : Ω → ℝ) μ = 0 := by
      ext t
      simp
    rw [cumulant_def, hcgf]
    simp

end ZeroOrProb

section DomainAndBinaryIndep

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X Y : Ω → ℝ}

/-- Adding a deterministic constant $c$ does not alter `integrableExpSet X μ`. -/
@[simp]
theorem integrableExpSet_add_const (c : ℝ) :
    integrableExpSet (fun ω ↦ X ω + c) μ = integrableExpSet X μ := by
  ext t
  simp only [integrableExpSet, Set.mem_ofPred_eq]
  simp_rw [mul_add, exp_add]
  exact integrable_mul_const_iff (isUnit_iff_ne_zero.mpr (exp_pos (t * c)).ne') _

/-- If $0$ lies in the interior of `integrableExpSet X μ`, then $0$ also lies in the interior of
`integrableExpSet (fun ω ↦ X ω + c) μ` for every $c \in \mathbb{R}$. -/
theorem zero_mem_interior_integrableExpSet_add_const
    (hX : 0 ∈ interior (integrableExpSet X μ)) (c : ℝ) :
    0 ∈ interior (integrableExpSet (fun ω ↦ X ω + c) μ) := by
  rwa [integrableExpSet_add_const]

/-- If $0$ lies in the interior of `integrableExpSet X μ`, then $0$ also lies in the interior of
`integrableExpSet (fun ω ↦ a * X ω) μ` for every scalar $a \in \mathbb{R}$. -/
theorem zero_mem_interior_integrableExpSet_const_mul
    (hX : 0 ∈ interior (integrableExpSet X μ)) (a : ℝ) :
    0 ∈ interior (integrableExpSet (fun ω ↦ a * X ω) μ) := by
  have hpre : integrableExpSet (fun ω ↦ a * X ω) μ = (fun t ↦ a * t) ⁻¹' integrableExpSet X μ := by
    ext t
    simp only [integrableExpSet, Set.mem_ofPred_eq, Set.mem_preimage]
    simp_rw [← mul_assoc, mul_comm t a]
  rw [hpre]
  exact mem_interior_iff_mem_nhds.mpr <|
    (continuous_const_mul a).continuousAt.preimage_mem_nhds
      (by simpa using mem_interior_iff_mem_nhds.mp hX)

/-- If $X$ and $Y$ are independent and $0$ belongs to the interiors of both
`integrableExpSet X μ` and `integrableExpSet Y μ`, then $0$ belongs to the interior of
`integrableExpSet (X + Y) μ`. -/
theorem IndepFun.zero_mem_interior_integrableExpSet_add (h_indep : X ⟂ᵢ[μ] Y)
    (hX : 0 ∈ interior (integrableExpSet X μ)) (hY : 0 ∈ interior (integrableExpSet Y μ)) :
    0 ∈ interior (integrableExpSet (X + Y) μ) := by
  refine interior_maximal ?_ (isOpen_interior.inter isOpen_interior) ⟨hX, hY⟩
  rintro t ⟨htX, htY⟩
  exact h_indep.integrable_exp_mul_add (interior_subset htX) (interior_subset htY)

/-- **Additivity of cumulants for independent random variables**: if $X$ and $Y$ are independent
under any measure $\mu$ with $0 \in \mathrm{int}(\mathcal{D}_{X,\mu})$ and
$0 \in \mathrm{int}(\mathcal{D}_{Y,\mu})$, then
$\kappa_n(X + Y; \mu) = \kappa_n(X; \mu) + \kappa_n(Y; \mu)$ for all $n \in \mathbb{N}$. -/
theorem IndepFun.cumulant_add (h_indep : X ⟂ᵢ[μ] Y)
    (hX : 0 ∈ interior (integrableExpSet X μ)) (hY : 0 ∈ interior (integrableExpSet Y μ))
    (n : ℕ) :
    cumulant (X + Y) n μ = cumulant X n μ + cumulant Y n μ := by
  have hev : cgf (X + Y) μ =ᶠ[𝓝 0] fun t ↦ cgf X μ t + cgf Y μ t := by
    filter_upwards [isOpen_interior.eventually_mem hX, isOpen_interior.eventually_mem hY]
      with t htX htY
    exact h_indep.cgf_add (interior_subset htX) (interior_subset htY)
  rw [cumulant_def, cumulant_def, cumulant_def, hev.iteratedDeriv_eq n,
    iteratedDeriv_fun_add (contDiffAt_cgf_of_mem_interior hX) (contDiffAt_cgf_of_mem_interior hY)]

/-- Pointwise-sum form of `ProbabilityTheory.IndepFun.cumulant_add`. -/
theorem IndepFun.cumulant_fun_add (h_indep : X ⟂ᵢ[μ] Y)
    (hX : 0 ∈ interior (integrableExpSet X μ)) (hY : 0 ∈ interior (integrableExpSet Y μ))
    (n : ℕ) :
    cumulant (fun ω ↦ X ω + Y ω) n μ = cumulant X n μ + cumulant Y n μ :=
  h_indep.cumulant_add hX hY n

end DomainAndBinaryIndep

section ProbInvariance

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → ℝ}

/-- On a probability space, the first cumulant of a constant random variable $c$ equals $c$. -/
@[simp]
theorem cumulant_const_one (c : ℝ) :
    cumulant (fun _ : Ω ↦ c) 1 μ = c := by
  have hcgf : cgf (fun _ : Ω ↦ c) μ = fun t ↦ c * t := by
    ext t
    rw [cgf_const, mul_comm]
  rw [cumulant_def, hcgf, iteratedDeriv_const_mul_field, iteratedDeriv_fun_id_zero]
  simp

/-- On a probability space, all cumulants of order $n \ge 2$ of a constant random variable
vanish. -/
theorem cumulant_const_of_two_le (c : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    cumulant (fun _ : Ω ↦ c) n μ = 0 := by
  have hcgf : cgf (fun _ : Ω ↦ c) μ = fun t ↦ c * t := by
    ext t
    rw [cgf_const, mul_comm]
  have hn1 : n ≠ 1 := by omega
  rw [cumulant_def, hcgf, iteratedDeriv_const_mul_field, iteratedDeriv_fun_id_zero,
    ite_eq_right hn1, mul_zero]

/-- **Degree-$n$ homogeneity of cumulants**: on a probability space, if $0$ lies in the interior
of `integrableExpSet X μ`, then $\kappa_n(a X; \mu) = a^n \kappa_n(X; \mu)$ for every
$a \in \mathbb{R}$ and every $n \in \mathbb{N}$ (including $n = 0$, where both sides vanish). -/
theorem cumulant_const_mul (hX : 0 ∈ interior (integrableExpSet X μ)) (a : ℝ) (n : ℕ) :
    cumulant (fun ω ↦ a * X ω) n μ = a ^ n * cumulant X n μ := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hcgf : cgf (fun ω ↦ a * X ω) μ = fun t ↦ cgf X μ (a * t) := by
      ext t
      rw [cgf, cgf, mgf_const_mul]
    rw [cumulant_def, cumulant_def, hcgf,
      iteratedDeriv_comp_const_mul_of_analyticOnNhd isOpen_interior analyticOnNhd_cgf a n
        (by simpa using hX),
      mul_zero]

/-- Reflection parity of cumulants: $\kappa_n(-X; \mu) = (-1)^n \kappa_n(X; \mu)$ whenever
$0 \in \mathrm{int}(\mathcal{D}_{X,\mu})$. -/
theorem cumulant_neg (hX : 0 ∈ interior (integrableExpSet X μ)) (n : ℕ) :
    cumulant (-X) n μ = (-1 : ℝ) ^ n * cumulant X n μ := by
  have hneg : (-X) = fun ω ↦ (-1 : ℝ) * X ω := by ext ω; simp
  rw [hneg, cumulant_const_mul hX (-1) n]

/-- **First-cumulant shift equivariance**: on a probability space, if $0$ lies in the interior of
`integrableExpSet X μ`, then $\kappa_1(X + c; \mu) = \kappa_1(X; \mu) + c$. -/
theorem cumulant_add_const_one (hX : 0 ∈ interior (integrableExpSet X μ)) (c : ℝ) :
    cumulant (fun ω ↦ X ω + c) 1 μ = cumulant X 1 μ + c := by
  have hev : cgf (fun ω ↦ X ω + c) μ =ᶠ[𝓝 0] fun t ↦ cgf X μ t + c * t := by
    filter_upwards [isOpen_interior.eventually_mem hX] with t ht
    rw [cgf, mgf_add_const, log_mul (mgf_pos (interior_subset ht)).ne' (exp_pos _).ne',
      log_exp, cgf, mul_comm t c]
  rw [cumulant_def, cumulant_def, hev.iteratedDeriv_eq 1,
    iteratedDeriv_fun_add (contDiffAt_cgf_of_mem_interior hX) (by fun_prop),
    iteratedDeriv_const_mul_field, iteratedDeriv_fun_id_zero]
  simp

/-- **Translation semi-invariance of cumulants**: on a probability space, if $0$ lies in the
interior of `integrableExpSet X μ`, then $\kappa_n(X + c; \mu) = \kappa_n(X; \mu)$ for all
$c \in \mathbb{R}$ and all orders $n \ge 2$. -/
theorem cumulant_add_const_of_two_le (hX : 0 ∈ interior (integrableExpSet X μ)) (c : ℝ)
    {n : ℕ} (hn : 2 ≤ n) :
    cumulant (fun ω ↦ X ω + c) n μ = cumulant X n μ := by
  have hev : cgf (fun ω ↦ X ω + c) μ =ᶠ[𝓝 0] fun t ↦ cgf X μ t + c * t := by
    filter_upwards [isOpen_interior.eventually_mem hX] with t ht
    rw [cgf, mgf_add_const, log_mul (mgf_pos (interior_subset ht)).ne' (exp_pos _).ne',
      log_exp, cgf, mul_comm t c]
  have hn1 : n ≠ 1 := by omega
  rw [cumulant_def, cumulant_def, hev.iteratedDeriv_eq n,
    iteratedDeriv_fun_add (contDiffAt_cgf_of_mem_interior hX) (by fun_prop),
    iteratedDeriv_const_mul_field, iteratedDeriv_fun_id_zero, ite_eq_right hn1, mul_zero, add_zero]

/-- Subtracting a deterministic constant leaves all cumulants of order $n \ge 2$ invariant. -/
theorem cumulant_sub_const_of_two_le (hX : 0 ∈ interior (integrableExpSet X μ)) (c : ℝ)
    {n : ℕ} (hn : 2 ≤ n) :
    cumulant (fun ω ↦ X ω - c) n μ = cumulant X n μ := by
  simpa only [sub_eq_add_neg] using cumulant_add_const_of_two_le hX (-c) hn

omit [IsProbabilityMeasure μ] in
/-- For a mutually independent family $(X_i)_{i \in \iota}$ on a probability space and a finite
index set $s$, if $0 \in \mathrm{int}(\mathcal{D}_{X_i,\mu})$ for every $i \in s$, then
$0 \in \mathrm{int}(\mathcal{D}_{\sum_{i \in s} X_i,\mu})$ without any extra measurability
assumption outside $s$. -/
theorem iIndepFun.zero_mem_interior_integrableExpSet_sum {X : ι → Ω → ℝ} {s : Finset ι}
    (h_indep : iIndepFun X μ) (hX : ∀ i ∈ s, 0 ∈ interior (integrableExpSet (X i) μ)) :
    0 ∈ interior (integrableExpSet (∑ i ∈ s, X i) μ) := by
  have hopen : IsOpen (⋂ i ∈ s, interior (integrableExpSet (X i) μ)) :=
    s.finite_toSet.isOpen_biInter fun _ _ ↦ isOpen_interior
  refine interior_maximal (fun t ht ↦ ?_) hopen (Set.mem_iInter₂.mpr hX)
  simp only [Set.mem_iInter] at ht
  simp only [integrableExpSet, Set.mem_ofPred_eq, Finset.sum_apply]
  exact h_indep.integrable_exp_mul_fun_sum fun i hi ↦ interior_subset (ht i hi)

/-- **Additivity of cumulants for finite mutually independent sums**: if $(X_i)_{i \in \iota}$ is
mutually independent under a probability measure $\mu$ and
$0 \in \mathrm{int}(\mathcal{D}_{X_i,\mu})$ for all $i \in s$, then
$\kappa_n(\sum_{i \in s} X_i; \mu) = \sum_{i \in s} \kappa_n(X_i; \mu)$ for every
$n \in \mathbb{N}$. -/
theorem iIndepFun.cumulant_sum {X : ι → Ω → ℝ} {s : Finset ι}
    (h_indep : iIndepFun X μ) (hX : ∀ i ∈ s, 0 ∈ interior (integrableExpSet (X i) μ)) (n : ℕ) :
    cumulant (∑ i ∈ s, X i) n μ = ∑ i ∈ s, cumulant (X i) n μ := by
  have h_meas : ∀ i ∈ s, AEMeasurable (X i) μ :=
    fun i hi ↦ aemeasurable_of_mem_interior_integrableExpSet (hX i hi)
  have hopen : IsOpen (⋂ i ∈ s, interior (integrableExpSet (X i) μ)) :=
    s.finite_toSet.isOpen_biInter fun _ _ ↦ isOpen_interior
  have hnhds : (⋂ i ∈ s, interior (integrableExpSet (X i) μ)) ∈ 𝓝 (0 : ℝ) :=
    hopen.mem_nhds (Set.mem_iInter₂.mpr hX)
  have hev : cgf (∑ i ∈ s, X i) μ =ᶠ[𝓝 0] fun t ↦ ∑ i ∈ s, cgf (X i) μ t := by
    filter_upwards [hnhds] with t ht
    simp only [Set.mem_iInter] at ht
    have hmgf : mgf (∑ i ∈ s, X i) μ t = ∏ i ∈ s, mgf (X i) μ t := by
      have hfn : (∑ i ∈ s, X i) = fun ω ↦ ∑ i ∈ s, X i ω := by ext ω; simp
      rw [hfn]
      exact h_indep.mgf_sum_of_aemeasurable h_meas
    rw [cgf, hmgf, log_prod fun i hi ↦ (mgf_pos (interior_subset (ht i hi))).ne']
    rfl
  rw [cumulant_def, hev.iteratedDeriv_eq n,
    iteratedDeriv_fun_sum fun i hi ↦ contDiffAt_cgf_of_mem_interior (hX i hi)]
  rfl

/-- Pointwise-sum form of `ProbabilityTheory.iIndepFun.cumulant_sum`. -/
theorem iIndepFun.cumulant_fun_sum {X : ι → Ω → ℝ} {s : Finset ι}
    (h_indep : iIndepFun X μ) (hX : ∀ i ∈ s, 0 ∈ interior (integrableExpSet (X i) μ)) (n : ℕ) :
    cumulant (fun ω ↦ ∑ i ∈ s, X i ω) n μ = ∑ i ∈ s, cumulant (X i) n μ := by
  have hfn : (fun ω ↦ ∑ i ∈ s, X i ω) = ∑ i ∈ s, X i := by ext ω; simp
  rw [hfn]
  exact h_indep.cumulant_sum hX n

end ProbInvariance

end Invariance

/-! ### Logarithmic derivative recursion and low-order cumulant–moment formulas -/

section CumulantOrders

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → ℝ} {t : ℝ}

/-- On the open interior of `integrableExpSet X μ`, the derivative of the moment-generating
function satisfies $M_{X,\mu}'(t) = M_{X,\mu}(t)\,K_{X,\mu}'(t)$. -/
theorem deriv_mgf_eq_mgf_mul_deriv_cgf (ht : t ∈ interior (integrableExpSet X μ)) :
    deriv (mgf X μ) t = mgf X μ t * deriv (cgf X μ) t := by
  have hpos : mgf X μ t ≠ 0 := (mgf_pos (interior_subset ht)).ne'
  rw [deriv_cgf ht, ← deriv_mgf ht, mul_div_cancel₀ _ hpos]

/-- **Logarithmic Leibniz moment–cumulant recursion**: on a probability space, if $0$ belongs to
the interior of `integrableExpSet X μ`, then for every $n \in \mathbb{N}$,
$m_{n+1}(X; \mu) = \sum_{k=0}^n \binom{n}{k} m_{n-k}(X; \mu)\,\kappa_{k+1}(X; \mu).$ -/
theorem moment_succ_eq_sum_moment_mul_cumulant
    (hX : 0 ∈ interior (integrableExpSet X μ)) (n : ℕ) :
    moment X (n + 1) μ =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * moment X (n - k) μ * cumulant X (k + 1) μ := by
  have hd : deriv (mgf X μ) =ᶠ[𝓝 0] fun s ↦ mgf X μ s * deriv (cgf X μ) s := by
    filter_upwards [isOpen_interior.eventually_mem hX] with s hs
      using deriv_mgf_eq_mgf_mul_deriv_cgf hs
  have h1 : iteratedDeriv (n + 1) (mgf X μ) 0 =
      iteratedDeriv n (fun s ↦ mgf X μ s * deriv (cgf X μ) s) 0 := by
    rw [iteratedDeriv_succ']
    exact hd.iteratedDeriv_eq n
  have hM : ContDiffAt ℝ n (mgf X μ) 0 := contDiffAt_mgf_of_mem_interior hX
  have hK' : ContDiffAt ℝ n (deriv (cgf X μ)) 0 :=
    ((analyticOnNhd_cgf (X := X) (μ := μ)).iterated_deriv 1 0 hX).contDiffAt
  rw [← iteratedDeriv_mgf_zero_eq_moment hX (n + 1), h1, iteratedDeriv_fun_mul hM hK',
    ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsub : n + 1 - 1 - k = n - k := rfl
  rw [hsub, Nat.sub_sub_self hkn, Nat.choose_symm hkn,
    iteratedDeriv_mgf_zero_eq_moment hX (n - k), ← iteratedDeriv_succ', cumulant_def]

/-- The first cumulant $\kappa_1(X; \mu)$ equals the first raw moment $m_1(X; \mu)$ whenever
$0 \in \mathrm{int}(\mathcal{D}_{X,\mu})$. -/
theorem cumulant_one_eq_moment (hX : 0 ∈ interior (integrableExpSet X μ)) :
    cumulant X 1 μ = moment X 1 μ := by
  have hrec := moment_succ_eq_sum_moment_mul_cumulant hX 0
  have hm0 : moment X 0 μ = 1 := by simp [moment_def]
  simpa [hm0] using hrec.symm

/-- The first cumulant $\kappa_1(X; \mu)$ equals the expectation $\int_\Omega X\,d\mu$ whenever
$0 \in \mathrm{int}(\mathcal{D}_{X,\mu})$. -/
theorem cumulant_one_eq_integral (hX : 0 ∈ interior (integrableExpSet X μ)) :
    cumulant X 1 μ = μ[X] := by
  rw [cumulant_one_eq_moment hX, moment_one]

/-- The second cumulant $\kappa_2(X; \mu)$ equals the raw-moment difference
$m_2(X; \mu) - m_1(X; \mu)^2$ whenever $0 \in \mathrm{int}(\mathcal{D}_{X,\mu})$. -/
theorem cumulant_two_eq_moment (hX : 0 ∈ interior (integrableExpSet X μ)) :
    cumulant X 2 μ = moment X 2 μ - moment X 1 μ ^ 2 := by
  have hrec := moment_succ_eq_sum_moment_mul_cumulant hX 1
  have hm0 : moment X 0 μ = 1 := by simp [moment_def]
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hrec
  simp only [Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, one_mul, Nat.choose_self,
    tsub_self, hm0, cumulant_one_eq_moment hX] at hrec
  linarith

/-- The second cumulant $\kappa_2(X; \mu)$ equals the variance $\mathrm{Var}_\mu(X)$ whenever
$0 \in \mathrm{int}(\mathcal{D}_{X,\mu})$. -/
theorem cumulant_two_eq_variance (hX : 0 ∈ interior (integrableExpSet X μ)) :
    cumulant X 2 μ = variance X μ := by
  rw [cumulant_two_eq_moment hX, variance_eq_sub (memLp_of_mem_interior_integrableExpSet hX 2),
    moment_def, moment_one]

/-- The second cumulant $\kappa_2(X; \mu)$ equals the second central moment $\mu_2(X; \mu)$
whenever $0 \in \mathrm{int}(\mathcal{D}_{X,\mu})$. -/
theorem cumulant_two_eq_centralMoment (hX : 0 ∈ interior (integrableExpSet X μ)) :
    cumulant X 2 μ = centralMoment X 2 μ := by
  rw [cumulant_two_eq_variance hX,
    centralMoment_two_eq_variance (aemeasurable_of_mem_interior_integrableExpSet hX)]

/-- **Third cumulant in central moments**: $\kappa_3(X; \mu) = \mu_3(X; \mu)$ whenever
$0 \in \mathrm{int}(\mathcal{D}_{X,\mu})$. -/
theorem cumulant_three_eq_centralMoment (hX : 0 ∈ interior (integrableExpSet X μ)) :
    cumulant X 3 μ = centralMoment X 3 μ := by
  let Y : Ω → ℝ := fun ω ↦ X ω - μ[X]
  have hY : 0 ∈ interior (integrableExpSet Y μ) := by
    simpa only [Y, sub_eq_add_neg] using zero_mem_interior_integrableExpSet_add_const hX (-μ[X])
  have hm0Y : moment Y 0 μ = 1 := by simp [moment_def]
  have hm1Y : moment Y 1 μ = 0 := by
    have h1 : moment Y 1 μ = centralMoment X 1 μ := by
      simp [moment_def, centralMoment, Y, Pi.sub_apply]
    simpa using h1
  have hk1Y : cumulant Y 1 μ = 0 := by rw [cumulant_one_eq_moment hY, hm1Y]
  have hm3Y : moment Y 3 μ = centralMoment X 3 μ := by
    simp [moment_def, centralMoment, Y, Pi.sub_apply, Pi.pow_apply]
  have hk3Y : cumulant Y 3 μ = cumulant X 3 μ :=
    cumulant_sub_const_of_two_le hX (μ[X]) (by decide)
  have hrec := moment_succ_eq_sum_moment_mul_cumulant hY 2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hrec
  simp only [Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, one_mul, Nat.choose_one_right,
    Nat.cast_ofNat, show 2 - 1 = 1 from rfl, Nat.choose_self, tsub_self, hm0Y, hm1Y, hk1Y, hm3Y,
    hk3Y, mul_zero, zero_mul, zero_add] at hrec
  exact hrec.symm

/-- **Third cumulant in raw moments**:
$\kappa_3(X; \mu) = m_3(X; \mu) - 3 m_2(X; \mu) m_1(X; \mu) + 2 m_1(X; \mu)^3$ whenever
$0 \in \mathrm{int}(\mathcal{D}_{X,\mu})$. -/
theorem cumulant_three_eq_moment (hX : 0 ∈ interior (integrableExpSet X μ)) :
    cumulant X 3 μ =
      moment X 3 μ - 3 * moment X 2 μ * moment X 1 μ + 2 * moment X 1 μ ^ 3 := by
  rw [cumulant_three_eq_centralMoment hX]
  have h1 : Integrable X μ := integrable_of_mem_interior_integrableExpSet hX
  have h2 : Integrable (fun ω ↦ X ω ^ 2) μ := integrable_pow_of_mem_interior_integrableExpSet hX 2
  have h3 : Integrable (fun ω ↦ X ω ^ 3) μ := integrable_pow_of_mem_interior_integrableExpSet hX 3
  set m := μ[X]
  have hpt : ∫ ω, ((X - fun _ ↦ m) ^ 3 : Ω → ℝ) ω ∂μ =
      ∫ ω, ((X ω ^ 3 - 3 * m * X ω ^ 2) + (3 * m ^ 2 * X ω - m ^ 3)) ∂μ := by
    congr 1 with ω
    simp only [Pi.pow_apply, Pi.sub_apply]
    ring
  have hintL : Integrable (fun ω ↦ X ω ^ 3 - 3 * m * X ω ^ 2) μ := h3.sub (h2.const_mul _)
  have hintR : Integrable (fun ω ↦ 3 * m ^ 2 * X ω - m ^ 3) μ :=
    (h1.const_mul _).sub (integrable_const _)
  rw [centralMoment, hpt, integral_add hintL hintR,
    integral_sub h3 (h2.const_mul _), integral_sub (h1.const_mul _) (integrable_const _),
    integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]
  have hm1 : moment X 1 μ = m := moment_one X μ
  have hm2 : moment X 2 μ = ∫ ω, X ω ^ 2 ∂μ := rfl
  have hm3 : moment X 3 μ = ∫ ω, X ω ^ 3 ∂μ := rfl
  rw [hm1, hm2, hm3]
  ring

/-- **Fourth cumulant in central moments**:
$\kappa_4(X; \mu) = \mu_4(X; \mu) - 3 \mu_2(X; \mu)^2$ whenever
$0 \in \mathrm{int}(\mathcal{D}_{X,\mu})$. -/
theorem cumulant_four_eq_centralMoment (hX : 0 ∈ interior (integrableExpSet X μ)) :
    cumulant X 4 μ = centralMoment X 4 μ - 3 * centralMoment X 2 μ ^ 2 := by
  let Y : Ω → ℝ := fun ω ↦ X ω - μ[X]
  have hY : 0 ∈ interior (integrableExpSet Y μ) := by
    simpa only [Y, sub_eq_add_neg] using zero_mem_interior_integrableExpSet_add_const hX (-μ[X])
  have hm0Y : moment Y 0 μ = 1 := by simp [moment_def]
  have hm1Y : moment Y 1 μ = 0 := by
    have h1 : moment Y 1 μ = centralMoment X 1 μ := by
      simp [moment_def, centralMoment, Y, Pi.sub_apply]
    simpa using h1
  have hk1Y : cumulant Y 1 μ = 0 := by rw [cumulant_one_eq_moment hY, hm1Y]
  have hm2Y : moment Y 2 μ = centralMoment X 2 μ := by
    simp [moment_def, centralMoment, Y, Pi.sub_apply, Pi.pow_apply]
  have hm4Y : moment Y 4 μ = centralMoment X 4 μ := by
    simp [moment_def, centralMoment, Y, Pi.sub_apply, Pi.pow_apply]
  have hk2Y : cumulant Y 2 μ = centralMoment X 2 μ := by
    rw [cumulant_sub_const_of_two_le hX (μ[X]) (by decide), cumulant_two_eq_centralMoment hX]
  have hk4Y : cumulant Y 4 μ = cumulant X 4 μ :=
    cumulant_sub_const_of_two_le hX (μ[X]) (by decide)
  have hrec := moment_succ_eq_sum_moment_mul_cumulant hY 3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one] at hrec
  have hc31 : (Nat.choose 3 1 : ℝ) = 3 := by norm_num
  have hc32 : (Nat.choose 3 2 : ℝ) = 3 := by norm_num
  simp only [Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, one_mul, hc31, hc32,
    Nat.choose_self, tsub_self, show 3 - 1 = 2 from rfl, show 3 - 2 = 1 from rfl,
    hm0Y, hm1Y, hk1Y, hm2Y, hm4Y, hk2Y, hk4Y, mul_zero, zero_mul, zero_add] at hrec
  linarith

end CumulantOrders

/-! ### Gaussian cumulant vanishing and Rademacher fourth-cumulant separation -/

section GaussianAndRademacher

section Gaussian

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : Ω → ℝ} {m : ℝ} {v : ℝ≥0}

private lemma cumulant_eq_of_hasLaw_gaussianReal (hX : HasLaw X (gaussianReal m v) μ) (n : ℕ) :
    cumulant X n μ = if n = 1 then m else if n = 2 then (v : ℝ) else 0 := by
  have hcgf : cgf X μ = fun t ↦ m * t + ((v : ℝ) / 2) * t ^ 2 := by
    ext t
    rw [cgf_gaussianReal hX t]
    ring
  rw [cumulant_def, hcgf, iteratedDeriv_fun_add (by fun_prop) (by fun_prop),
    iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
    iteratedDeriv_fun_id_zero, iteratedDeriv_fun_pow_zero]
  rcases eq_or_ne n 1 with rfl | hn1
  · norm_num
  · rcases eq_or_ne n 2 with rfl | hn2
    · norm_num
    · simp [hn1, hn2]

/-- The first cumulant of a real Gaussian random variable $X \sim \mathcal{N}(m, v)$ equals $m$. -/
theorem cumulant_gaussianReal_one (hX : HasLaw X (gaussianReal m v) μ) :
    cumulant X 1 μ = m := by
  simp [cumulant_eq_of_hasLaw_gaussianReal hX 1]

/-- The second cumulant of a real Gaussian random variable $X \sim \mathcal{N}(m, v)$ equals $v$. -/
theorem cumulant_gaussianReal_two (hX : HasLaw X (gaussianReal m v) μ) :
    cumulant X 2 μ = v := by
  simp [cumulant_eq_of_hasLaw_gaussianReal hX 2]

/-- Every cumulant of order $n \ge 3$ of a real Gaussian random variable
$X \sim \mathcal{N}(m, v)$ vanishes identically. -/
theorem cumulant_gaussianReal_of_three_le (hX : HasLaw X (gaussianReal m v) μ)
    {n : ℕ} (hn : 3 ≤ n) :
    cumulant X n μ = 0 := by
  have hn1 : n ≠ 1 := by omega
  have hn2 : n ≠ 2 := by omega
  simp [cumulant_eq_of_hasLaw_gaussianReal hX n, hn1, hn2]

/-- First cumulant of `id` under `gaussianReal m v`. -/
@[simp]
theorem cumulant_id_gaussianReal_one (m : ℝ) (v : ℝ≥0) :
    cumulant id 1 (gaussianReal m v) = m :=
  cumulant_gaussianReal_one HasLaw.id

/-- Second cumulant of `id` under `gaussianReal m v`. -/
@[simp]
theorem cumulant_id_gaussianReal_two (m : ℝ) (v : ℝ≥0) :
    cumulant id 2 (gaussianReal m v) = v :=
  cumulant_gaussianReal_two HasLaw.id

/-- Vanishing of higher cumulants ($n \ge 3$) of `id` under `gaussianReal m v`. -/
theorem cumulant_id_gaussianReal_of_three_le (m : ℝ) (v : ℝ≥0) {n : ℕ} (hn : 3 ≤ n) :
    cumulant id n (gaussianReal m v) = 0 :=
  cumulant_gaussianReal_of_three_le HasLaw.id hn

end Gaussian

section Rademacher

/-- The origin lies in the interior of the exponential-integrability domain of `id` under the
symmetric Rademacher measure $\rho = \frac{1}{2}(\delta_{-1} + \delta_1)$. -/
theorem zero_mem_interior_integrableExpSet_rademacherMeasure :
    (0 : ℝ) ∈ interior (integrableExpSet id rademacherMeasure) := by
  simp

/-- The first cumulant of the symmetric Rademacher measure vanishes:
$\kappa_1(\mathrm{id}; \rho) = 0$. -/
@[simp]
theorem cumulant_id_rademacherMeasure_one :
    cumulant id 1 rademacherMeasure = 0 := by
  rw [cumulant_one_eq_integral zero_mem_interior_integrableExpSet_rademacherMeasure]
  exact integral_id_rademacherMeasure

/-- The second cumulant of the symmetric Rademacher measure equals $1$:
$\kappa_2(\mathrm{id}; \rho) = 1$. -/
@[simp]
theorem cumulant_id_rademacherMeasure_two :
    cumulant id 2 rademacherMeasure = 1 := by
  rw [cumulant_two_eq_variance zero_mem_interior_integrableExpSet_rademacherMeasure,
    variance_id_rademacherMeasure]

/-- The third cumulant of the symmetric Rademacher measure vanishes:
$\kappa_3(\mathrm{id}; \rho) = 0$. -/
@[simp]
theorem cumulant_id_rademacherMeasure_three :
    cumulant id 3 rademacherMeasure = 0 := by
  rw [cumulant_three_eq_moment zero_mem_interior_integrableExpSet_rademacherMeasure]
  have hm1 : moment id 1 rademacherMeasure = 0 := by
    rw [moment_one]
    exact integral_id_rademacherMeasure
  have hm3 : moment id 3 rademacherMeasure = 0 := by
    rw [moment_def]
    change ∫ x : ℝ, x ^ 3 ∂rademacherMeasure = 0
    rw [integral_rademacherMeasure]
    norm_num
  rw [hm1, hm3]
  norm_num

/-- The fourth cumulant of the symmetric Rademacher measure equals $-2$:
$\kappa_4(\mathrm{id}; \rho) = -2$. -/
@[simp]
theorem cumulant_id_rademacherMeasure_four :
    cumulant id 4 rademacherMeasure = -2 := by
  rw [cumulant_four_eq_centralMoment zero_mem_interior_integrableExpSet_rademacherMeasure,
    ← cumulant_two_eq_centralMoment zero_mem_interior_integrableExpSet_rademacherMeasure,
    cumulant_id_rademacherMeasure_two]
  have hc4 : centralMoment id 4 rademacherMeasure = 1 := by
    simp only [centralMoment, id_eq, integral_id_rademacherMeasure, Pi.pow_apply, Pi.sub_apply,
      sub_zero]
    rw [integral_rademacherMeasure]
    norm_num
  rw [hc4]
  norm_num

/-- Non-Gaussian separation witness: the symmetric Rademacher law on $\mathbb{R}$ is a compactly
supported probability measure whose fourth cumulant is strictly nonzero. -/
theorem cumulant_id_rademacherMeasure_four_ne_zero :
    cumulant id 4 rademacherMeasure ≠ 0 := by
  rw [cumulant_id_rademacherMeasure_four]
  norm_num

end Rademacher

end GaussianAndRademacher

end ProbabilityTheory
