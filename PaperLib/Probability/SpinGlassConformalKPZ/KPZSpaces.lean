module

public import PaperLib.Analysis.SpecialFunctions.Airy
public import PaperLib.Probability.BrownianMotion.Bridge
public import PaperLib.Probability.FunctionalLimit.Donsker
public import PaperLib.Probability.RandomMatrixUniversality.DysonAiryEdge
public import PaperLib.Probability.RandomMatrixUniversality.EdgeUniversality
public import PaperLib.Probability.SpinGlassConformalKPZ.TASEPCornerGrowth
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.Topology.Semicontinuity.Basic
public import TauCeti.Analysis.PDE.HeatKernel.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# KPZ Hypograph Space, Integral-Kernel Fredholm Determinants, and Brownian-Scattering Kernels

Foundations (under standard Lean axioms) for the hydrodynamic Burgers limit of TASEP, Johansson's
exponential LPP
scaling, Hastings–McLeod Painlevé II regularity of the Tracy–Widom GUE law, the upper-semicontinuous
hypograph space $\mathrm{UC}$, and Matetski–Quastel–Remenik Brownian-scattering extended kernels.

## Main declarations
- **Fredholm & Painlevé II**: `fredholmTerm`, `fredholmDet`,
  `fredholmDet_airyKernel_eq_tracyWidomGUECdf`, `IsTwoSidedHastingsMcLeodSolution`,
  `tracyWidomPainleveCdf`, `continuous_tracyWidomPainleveCdf_of_integrableOn`,
  `IsTwoSidedHastingsMcLeodSolution.continuous_tracyWidomPainleveCdf`.
- **Kruzhkov & Johansson**: `kruzhkovEntropyFlux`, `IsKruzhkovEntropySolution`,
  `isKruzhkovEntropySolution_const`, `tasepRarefactionDensity`,
  `burgers_pde_tasepRarefactionDensity_of_abs_lt`, `tasepEmpiricalPairing`, `johanssonMean`,
  `johanssonScale`, `johanssonNormalizedLPP`, `tendsto_tasepCurrentThreshold_atTop`.
- **$\mathrm{UC}$ space & $1:2:3$ scaling**: `withBotToEReal`, `hypographUC`, `MemUC`, `UCHeight`,
  `narrowWedgeUC`, `narrowWedgeHeight`, `flatUC`, `flatHeight`, `kpzSpatialScale`, `kpzHeightScale`,
  `kpzHeightScale_inv_cancel`, `kpzSpaceTimeScale`, `TendstoInHypograph`, `IsUCHypographTopology`,
  `ucSpatialShift`, `ucHeightShift`, `ucAffineShift`, `ucHeightAffineShift`.
- **Brownian, $\mathrm{Airy}_2$, & scattering**: `IsTwoSidedBrownian`, `extendedAiryKernel`,
  `IsStationaryAiry2`, `kpzAiryEvolutionKernel`, `kpzBrownianHypographHitKernel`,
  `kpzBrownianScatteringExtKernel`, `kpzFredholmDomainMeasure`, `kpzRescaledInitialHeight`,
  `kpzRescaledHeight`, `TendstoUniformlyInHypographOn`, `IsKPZFixedPointProcess`,
  `HasKPZBrownianStationarity`, `HasKPZCompactTimeScalingLimit`, `IsKPZFixedPointUniversal`.
-/

@[expose] public section

universe u

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Scalar Integral-Kernel Fredholm Determinant & Hastings–McLeod Painlevé II -/

section FredholmAndPainleve

section
variable {α : Type*} [MeasurableSpace α]

/-- The $n$-th integral minor $\int_{\alpha^n} \det(K(x_i, x_j))_{i, j = 1}^n \, d\mu^{\otimes n}$
in the scalar Fredholm determinant expansion. -/
noncomputable def fredholmTerm (μ : Measure α) (K : α → α → ℝ) (n : ℕ) : ℝ :=
  ∫ x : Fin n → α, (Matrix.of fun i j : Fin n ↦ K (x i) (x j)).det ∂Measure.pi (fun _ : Fin n ↦ μ)
lemma fredholmTerm_def (μ : Measure α) (K : α → α → ℝ) (n : ℕ) : fredholmTerm μ K n =
    ∫ x : Fin n → α, (Matrix.of fun i j : Fin n ↦ K (x i) (x j)).det
      ∂Measure.pi (fun _ : Fin n ↦ μ) := rfl
@[simp] theorem fredholmTerm_zero (μ : Measure α) (K : α → α → ℝ) : fredholmTerm μ K 0 = 1 := by
  rw [fredholmTerm_def]
  simp only [Matrix.det_isEmpty, integral_const, smul_eq_mul, mul_one, Measure.real_def]
  change ((Measure.pi fun _ : Fin 0 ↦ μ) Set.univ).toReal = 1; simp
theorem fredholmTerm_zero_kernel (μ : Measure α) {n : ℕ} (hn : 1 ≤ n) :
    fredholmTerm μ (fun _ _ ↦ (0 : ℝ)) n = 0 := by
  rw [fredholmTerm_def]; have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [show (fun _ : Fin n → α ↦ (Matrix.of fun _ _ : Fin n ↦ (0 : ℝ)).det) = fun _ ↦ 0 from
    funext fun _ ↦ Matrix.det_zero, integral_zero]

/-- Scalar integral-kernel Fredholm determinant
$\det(I - K)_{L^2(\mu)} = \sum_{n=0}^\infty \frac{(-1)^n}{n!} \int_{\alpha^n} \det(K(x_i, x_j)) \,
d\mu^{\otimes n}$. -/
noncomputable def fredholmDet (μ : Measure α) (K : α → α → ℝ) : ℝ :=
  ∑' n : ℕ, (-1 : ℝ) ^ n / (n.factorial : ℝ) * fredholmTerm μ K n
lemma fredholmDet_def (μ : Measure α) (K : α → α → ℝ) :
    fredholmDet μ K = ∑' n : ℕ, (-1 : ℝ) ^ n / (n.factorial : ℝ) * fredholmTerm μ K n := rfl
@[simp] theorem fredholmDet_zero (μ : Measure α) :
    fredholmDet μ (fun _ _ ↦ (0 : ℝ)) = 1 := by
  rw [fredholmDet_def, tsum_eq_single 0]
  · simp
  · intro n hn; rw [fredholmTerm_zero_kernel μ (Nat.pos_of_ne_zero hn), mul_zero]

end

/-- Exact bridge identifying the scalar Fredholm determinant of the real Airy kernel on
$(s, \infty)$ with `tracyWidomGUECdf s` from `EdgeUniversality`. -/
theorem fredholmDet_airyKernel_eq_tracyWidomGUECdf (s : ℝ) :
    fredholmDet (volume.restrict (Ioi s))
      (fun u v : ℝ ↦ (airyKernel (u : ℂ) (v : ℂ)).re) = tracyWidomGUECdf s := by
  rw [fredholmDet_def, tracyWidomGUECdf_def]; congr 1; ext n; congr 1
  rw [fredholmTerm_def, airyFredholmTerm_def, ← Measure.restrict_pi_pi
    (μ := fun _ : Fin n ↦ (volume : Measure ℝ)) (fun _ : Fin n ↦ Ioi s)]
  rfl

/-- Predicate characterizing the Hastings–McLeod solution $q : \mathbb{R} \to (0, \infty)$ of
Painlevé II ($q''(x) = x q(x) + 2 q(x)^3$) with right-tail Airy asymptotics
$q(x) / \mathrm{Ai}(x) \to 1$ ($q(x) \to 0$) as $x \to +\infty$ and left-tail asymptotics
$q(x) - \sqrt{-x / 2} \to 0$ as $x \to -\infty$. -/
def IsTwoSidedHastingsMcLeodSolution (q : ℝ → ℝ) : Prop :=
  Differentiable ℝ q ∧ Differentiable ℝ (deriv q) ∧
  (∀ x : ℝ, deriv (deriv q) x = x * q x + 2 * q x ^ 3) ∧ (∀ x : ℝ, 0 < q x) ∧
  Tendsto (fun x : ℝ ↦ q x / Real.airyAi x) atTop (nhds 1) ∧
  Tendsto q atTop (nhds 0) ∧ Tendsto (fun x : ℝ ↦ q x - Real.sqrt (-x / 2)) atBot (nhds 0)
@[simp] lemma isTwoSidedHastingsMcLeodSolution_iff (q : ℝ → ℝ) :
    IsTwoSidedHastingsMcLeodSolution q ↔
    Differentiable ℝ q ∧ Differentiable ℝ (deriv q) ∧
    (∀ x : ℝ, deriv (deriv q) x = x * q x + 2 * q x ^ 3) ∧ (∀ x : ℝ, 0 < q x) ∧
    Tendsto (fun x : ℝ ↦ q x / Real.airyAi x) atTop (nhds 1) ∧
    Tendsto q atTop (nhds 0) ∧ Tendsto (fun x : ℝ ↦ q x - Real.sqrt (-x / 2)) atBot (nhds 0) :=
  Iff.rfl

/-- No constant function satisfies `IsTwoSidedHastingsMcLeodSolution`. -/
lemma not_isTwoSidedHastingsMcLeodSolution_const (c : ℝ) :
    ¬ IsTwoSidedHastingsMcLeodSolution (fun _ ↦ c) := by
  rintro ⟨_, _, hode, hpos, _⟩; have h0 := hode 0; have hc : 0 < c := hpos 0
  rw [deriv_const', deriv_const] at h0; simp only [zero_mul, zero_add] at h0
  linarith [show 0 < 2 * c ^ 3 by positivity]

/-- Tracy–Widom Painlevé II representation
$F_2^{\mathrm{PII}}(q; s) = \exp\bigl(-\int_s^\infty (x - s) q(x)^2 \, dx\bigr)$. -/
noncomputable def tracyWidomPainleveCdf (q : ℝ → ℝ) (s : ℝ) : ℝ :=
  Real.exp (-∫ x in Ioi s, (x - s) * q x ^ 2)
lemma tracyWidomPainleveCdf_def (q : ℝ → ℝ) (s : ℝ) :
    tracyWidomPainleveCdf q s = Real.exp (-∫ x in Ioi s, (x - s) * q x ^ 2) := rfl
lemma tracyWidomPainleveCdf_pos (q : ℝ → ℝ) (s : ℝ) : 0 < tracyWidomPainleveCdf q s :=
  Real.exp_pos _

section
variable {q : ℝ → ℝ}

private lemma IsTwoSidedHastingsMcLeodSolution.deriv_strictMonoOn_Ici
    (hq : IsTwoSidedHastingsMcLeodSolution q) :
    StrictMonoOn (deriv q) (Ici 0) :=
  strictMonoOn_of_deriv_pos (convex_Ici 0) hq.2.1.continuous.continuousOn fun x hx ↦ by
    rw [interior_Ici] at hx; rw [hq.2.2.1 x]; have : 0 < x := hx; have := hq.2.2.2.1 x; positivity

private lemma IsTwoSidedHastingsMcLeodSolution.deriv_neg_of_nonneg
    (hq : IsTwoSidedHastingsMcLeodSolution q)
    {x : ℝ} (hx : 0 ≤ x) : deriv q x < 0 := by
  by_contra hge; push Not at hge
  have hmono : MonotoneOn q (Ici x) := monotoneOn_of_deriv_nonneg (convex_Ici x)
    hq.1.continuous.continuousOn hq.1.differentiableOn fun y hy ↦ by
      rw [interior_Ici] at hy
      exact hge.trans (hq.deriv_strictMonoOn_Ici.monotoneOn hx (hx.trans hy.le) hy.le)
  obtain ⟨y, hy1, hy2⟩ := ((hq.2.2.2.2.2.1.eventually (Iio_mem_nhds (hq.2.2.2.1 x))).and
    (eventually_ge_atTop x)).exists
  exact not_lt_of_ge (hmono le_rfl hy2 hy2) hy1

private lemma IsTwoSidedHastingsMcLeodSolution.tendsto_deriv_atTop
    (hq : IsTwoSidedHastingsMcLeodSolution q) :
    Tendsto (deriv q) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  suffices h : ∃ N : ℝ, 0 ≤ N ∧ -ε < deriv q N by
    obtain ⟨N, hN0, hN⟩ := h; refine ⟨N, fun x hx ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_neg (hq.deriv_neg_of_nonneg (hN0.trans hx))]
    linarith [hN.trans_le (hq.deriv_strictMonoOn_Ici.monotoneOn hN0 (hN0.trans hx) hx)]
  by_contra hall; push Not at hall
  let M : ℝ := q 0 / ε + 1; have hM : 0 < M := by have := hq.2.2.2.1 0; positivity
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope q (deriv q) hM
    hq.1.continuous.continuousOn fun y _ ↦ (hq.1 y).hasDerivAt
  rw [sub_zero] at hslope
  have hqM : q M - q 0 ≤ -ε * M := by nlinarith [(eq_div_iff hM.ne').mp hslope, hall c hc.1.le]
  have hεM : ε * M = q 0 + ε := by dsimp only [M]; field_simp [hε.ne']
  linarith [hq.2.2.2.1 M]

private lemma IsTwoSidedHastingsMcLeodSolution.exp_decay
    (hq : IsTwoSidedHastingsMcLeodSolution q) {x : ℝ}
    (hx : 1 ≤ x) : q x ≤ q 1 * Real.exp (1 - x) := by
  have hanti : ∀ (f f' : ℝ → ℝ), (∀ t, HasDerivAt f (f' t) t) → (∀ t > 1, f' t ≤ 0) →
      AntitoneOn f (Ici 1) := fun f f' hd hle ↦ antitoneOn_of_deriv_nonpos (convex_Ici 1)
    (fun t _ ↦ (hd t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hd t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
      rw [interior_Ici] at ht; rw [(hd t).deriv]; exact hle t ht
  have hEa : AntitoneOn (fun t ↦ deriv q t ^ 2 - q t ^ 2) (Ici 1) :=
    hanti _ (fun t ↦ 2 * deriv q t * (deriv (deriv q) t - q t)) (fun t ↦
      (((hasDerivAt_pow 2 (deriv q t)).comp t (hq.2.1 t).hasDerivAt).sub
        ((hasDerivAt_pow 2 (q t)).comp t (hq.1 t).hasDerivAt)).congr_deriv (by ring)) fun t ht ↦ by
      rw [hq.2.2.1 t]; have hqt := hq.2.2.2.1 t
      have hdt := hq.deriv_neg_of_nonneg (by linarith : 0 ≤ t)
      have hpos : 0 ≤ t * q t + 2 * q t ^ 3 - q t := by nlinarith [sq_nonneg (q t)]
      nlinarith
  have hEl : Tendsto (fun t ↦ deriv q t ^ 2 - q t ^ 2) atTop (nhds 0) := by
    simpa using (hq.tendsto_deriv_atTop.pow 2).sub (hq.2.2.2.2.2.1.pow 2)
  have hga : AntitoneOn (fun s ↦ Real.exp s * q s) (Ici 1) :=
    hanti _ (fun t ↦ Real.exp t * (q t + deriv q t)) (fun t ↦
      ((Real.hasDerivAt_exp t).mul (hq.1 t).hasDerivAt).congr_deriv (by ring)) fun t ht ↦ by
      have hEt : 0 ≤ deriv q t ^ 2 - q t ^ 2 := by
        by_contra hlt; push Not at hlt
        obtain ⟨y, hy1, hy2⟩ :=
          ((hEl.eventually (Ioi_mem_nhds hlt)).and (eventually_ge_atTop t)).exists
        exact not_lt_of_ge (hEa ht.le (ht.le.trans hy2) hy2) hy1
      have hqt := hq.2.2.2.1 t; have hdt := hq.deriv_neg_of_nonneg (by linarith : 0 ≤ t)
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg t) (by nlinarith)
  rw [Real.exp_sub, mul_div_assoc', le_div_iff₀ (Real.exp_pos x)]; linarith [hga le_rfl hx hx]

/-- Right-tail weighted square integrability $\int_a^\infty (1 + |x|) q(x)^2 \, dx < \infty$ for
every Hastings–McLeod solution $q$ and every $a \in \mathbb{R}$. -/
theorem IsTwoSidedHastingsMcLeodSolution.integrableOn_one_add_abs_mul_sq
    (hq : IsTwoSidedHastingsMcLeodSolution q)
    (a : ℝ) : IntegrableOn (fun x : ℝ ↦ (1 + |x|) * q x ^ 2) (Ioi a) := by
  have hcont : Continuous fun x : ℝ ↦ (1 + |x|) * q x ^ 2 := by have := hq.1.continuous; fun_prop
  have htail : IntegrableOn (fun x : ℝ ↦ (1 + |x|) * q x ^ 2) (Ioi (1 : ℝ)) := by
    have hdom : IntegrableOn (fun x : ℝ ↦ (2 * q 1 ^ 2 * Real.exp 2) * Real.exp (-x)) (Ioi 1) :=
      ((integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 1).congr_fun
        (fun x _ ↦ by ring_nf) measurableSet_Ioi).const_mul _
    refine hdom.mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hqx := hq.exp_decay hx.le
    have hsq : q x ^ 2 ≤ q 1 ^ 2 * Real.exp (2 - 2 * x) := by
      have h1 := mul_le_mul hqx hqx (hq.2.2.2.1 x).le (by positivity [hq.2.2.2.1 1])
      rw [← sq, mul_mul_mul_comm, ← sq, ← Real.exp_add] at h1
      simpa only [show (1 - x) + (1 - x) = 2 - 2 * x by ring] using h1
    have hlin : 1 + |x| ≤ 2 * Real.exp x := by
      rw [abs_of_pos (by linarith [show 1 < x from hx])]
      linarith [Real.add_one_le_exp x, Real.exp_pos x]
    rw [Real.norm_of_nonneg (by positivity)]
    have hmul := mul_le_mul hlin hsq (sq_nonneg _) (by positivity)
    have hex : Real.exp x * Real.exp (2 - 2 * x) = Real.exp 2 * Real.exp (-x) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    linarith [show (2 * Real.exp x) * (q 1 ^ 2 * Real.exp (2 - 2 * x)) =
      (2 * q 1 ^ 2 * Real.exp 2) * Real.exp (-x) by linear_combination 2 * q 1 ^ 2 * hex]
  by_cases ha : a ≤ 1
  · rw [(Ioc_union_Ioi_eq_Ioi ha).symm]; exact hcont.integrableOn_Ioc.union htail
  · exact htail.mono_set (Ioi_subset_Ioi (le_of_not_ge ha))

/-- For any continuous `q` with `(1 + |x|) * q x ^ 2` integrable on every right half-line `(a, ∞)`,
the Painlevé II integral transform `tracyWidomPainleveCdf q` is globally continuous on `ℝ`. -/
theorem continuous_tracyWidomPainleveCdf_of_integrableOn (hq_cont : Continuous q)
    (hint : ∀ a : ℝ, IntegrableOn (fun x : ℝ ↦ (1 + |x|) * q x ^ 2) (Ioi a)) :
    Continuous (tracyWidomPainleveCdf q) := by
  refine continuous_iff_continuousAt.mpr fun s₀ ↦ ?_
  let a : ℝ := s₀ - 1
  have h1 : IntegrableOn (fun x : ℝ ↦ q x ^ 2) (Ioi a) := (hint a).mono' (by fun_prop)
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; nlinarith [abs_nonneg x, sq_nonneg (q x)])
  have h2 : IntegrableOn (fun x : ℝ ↦ x * q x ^ 2) (Ioi a) := (hint a).mono' (by fun_prop)
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (q x))]
      nlinarith [abs_nonneg x, sq_nonneg (q x)])
  have hc1 : Continuous fun s : ℝ ↦ ∫ x in a..s, x * q x ^ 2 :=
    intervalIntegral.continuous_primitive
      (fun b c ↦ (by fun_prop : Continuous fun x ↦ x * q x ^ 2).intervalIntegrable b c) a
  have hc2 : Continuous fun s : ℝ ↦ ∫ x in a..s, q x ^ 2 :=
    intervalIntegral.continuous_primitive
      (fun b c ↦ (by fun_prop : Continuous fun x ↦ q x ^ 2).intervalIntegrable b c) a
  refine (show Continuous fun s : ℝ ↦ Real.exp (-(((∫ x in Ioi a, x * q x ^ 2) -
      ∫ x in a..s, x * q x ^ 2) - s * ((∫ x in Ioi a, q x ^ 2) - ∫ x in a..s, q x ^ 2))) by
    fun_prop).continuousAt.congr ?_
  filter_upwards [Ici_mem_nhds (show a < s₀ by dsimp only [a]; linarith)] with s hs
  rw [tracyWidomPainleveCdf_def]; congr 2
  have h1s := h1.mono_set (Ioi_subset_Ioi hs); have h2s := h2.mono_set (Ioi_subset_Ioi hs)
  rw [show (fun x : ℝ ↦ (x - s) * q x ^ 2) = fun x ↦ x * q x ^ 2 - s * q x ^ 2 from
    funext fun x ↦ by ring, integral_sub h2s (h1s.const_mul s), integral_const_mul]
  have hu1 := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (h1.mono_set Ioc_subset_Ioi_self) h1s
  have hu2 := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (h2.mono_set Ioc_subset_Ioi_self) h2s
  rw [Ioc_union_Ioi_eq_Ioi hs] at hu1 hu2
  rw [intervalIntegral.integral_of_le hs, intervalIntegral.integral_of_le hs, hu1, hu2]; ring

/-- Global continuity of the Tracy–Widom Painlevé II CDF for any Hastings–McLeod solution. -/
theorem IsTwoSidedHastingsMcLeodSolution.continuous_tracyWidomPainleveCdf
    (hq : IsTwoSidedHastingsMcLeodSolution q) : Continuous (tracyWidomPainleveCdf q) :=
  continuous_tracyWidomPainleveCdf_of_integrableOn hq.1.continuous
    hq.integrableOn_one_add_abs_mul_sq

end

end FredholmAndPainleve

/-! ### 2. Kruzhkov Burgers Entropy Solutions & Johansson Scaling -/

section KruzhkovAndJohansson

/-- Kruzhkov scalar conservation entropy flux $q_k(r) = \mathrm{sgn}(r - k)(j(r) - j(k))$ for the
TASEP inviscid Burgers flux $j(r) = r(1 - r)$ (`tasepFlux`). -/
noncomputable def kruzhkovEntropyFlux (k r : ℝ) : ℝ :=
  if k ≤ r then tasepFlux r - tasepFlux k else tasepFlux k - tasepFlux r
lemma kruzhkovEntropyFlux_def (k r : ℝ) : kruzhkovEntropyFlux k r =
    if k ≤ r then tasepFlux r - tasepFlux k else tasepFlux k - tasepFlux r := rfl
@[simp] lemma kruzhkovEntropyFlux_self (k : ℝ) : kruzhkovEntropyFlux k k = 0 := by
  simp [kruzhkovEntropyFlux_def]
lemma kruzhkovEntropyFlux_symm (k r : ℝ) : kruzhkovEntropyFlux k r = kruzhkovEntropyFlux r k := by
  rw [kruzhkovEntropyFlux_def, kruzhkovEntropyFlux_def]
  rcases lt_trichotomy k r with h | rfl | h
  · simp [h.le, not_le.mpr h]
  · simp
  · simp [h.le, not_le.mpr h]

/-- Predicate asserting that $\rho : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ is a Kruzhkov
entropy weak solution on $[0, \infty) \times \mathbb{R}$ of $\partial_t \rho +
\partial_u(\rho(1 - \rho)) = 0$ with initial density $\rho_0 : \mathbb{R} \to [0, 1]$. -/
def IsKruzhkovEntropySolution (ρ₀ : ℝ → ℝ) (ρ : ℝ → ℝ → ℝ) : Prop :=
  Measurable ρ₀ ∧ (∀ u : ℝ, ρ₀ u ∈ Icc 0 1) ∧ Measurable (Function.uncurry ρ) ∧
    (∀ t u : ℝ, 0 ≤ t → ρ t u ∈ Icc 0 1) ∧ (∀ u : ℝ, ρ 0 u = ρ₀ u) ∧
    ∀ k ∈ Icc (0 : ℝ) 1, ∀ φ : ℝ × ℝ → ℝ,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ → (∀ p : ℝ × ℝ, 0 ≤ φ p) →
        0 ≤ (∫ u : ℝ, ∫ t in Ioi (0 : ℝ), |ρ t u - k| * deriv (fun s ↦ φ (s, u)) t) +
          (∫ t in Ioi (0 : ℝ), ∫ u : ℝ,
            kruzhkovEntropyFlux k (ρ t u) * deriv (fun v ↦ φ (t, v)) u) +
          ∫ u : ℝ, |ρ₀ u - k| * φ (0, u)
@[simp] lemma isKruzhkovEntropySolution_iff (ρ₀ : ℝ → ℝ) (ρ : ℝ → ℝ → ℝ) :
    IsKruzhkovEntropySolution ρ₀ ρ ↔
      Measurable ρ₀ ∧ (∀ u : ℝ, ρ₀ u ∈ Icc 0 1) ∧ Measurable (Function.uncurry ρ) ∧
        (∀ t u : ℝ, 0 ≤ t → ρ t u ∈ Icc 0 1) ∧ (∀ u : ℝ, ρ 0 u = ρ₀ u) ∧
        ∀ k ∈ Icc (0 : ℝ) 1, ∀ φ : ℝ × ℝ → ℝ,
          ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ → (∀ p : ℝ × ℝ, 0 ≤ φ p) →
            0 ≤ (∫ u : ℝ, ∫ t in Ioi (0 : ℝ), |ρ t u - k| * deriv (fun s ↦ φ (s, u)) t) +
              (∫ t in Ioi (0 : ℝ), ∫ u : ℝ,
                kruzhkovEntropyFlux k (ρ t u) * deriv (fun v ↦ φ (t, v)) u) +
              ∫ u : ℝ, |ρ₀ u - k| * φ (0, u) := Iff.rfl

/-- Every stationary constant density $\rho(t, u) \equiv r \in [0, 1]$ is a Kruzhkov entropy weak
solution of $\partial_t \rho + \partial_u(\rho(1 - \rho)) = 0$. -/
theorem isKruzhkovEntropySolution_const {r : ℝ} (hr : r ∈ Icc 0 1) :
    IsKruzhkovEntropySolution (fun _ ↦ r) (fun _ _ ↦ r) := by
  refine ⟨measurable_const, fun _ ↦ hr, measurable_const, fun _ _ _ ↦ hr, fun _ ↦ rfl,
    fun k _ φ hφ_diff hφ_supp _ ↦ ?_⟩
  have hdt : ∀ u : ℝ, (∫ t in Ioi (0 : ℝ), deriv (fun s ↦ φ (s, u)) t) = -φ (0, u) := fun u ↦
    (hφ_supp.comp_isClosedEmbedding ⟨isEmbedding_prodMkLeft u, by
      rw [show Set.range (fun s : ℝ ↦ (s, u)) = univ ×ˢ {u} by ext ⟨a, b⟩; simp [eq_comm]]
      exact isClosed_univ.prod isClosed_singleton⟩).integral_Ioi_deriv_eq
      ((hφ_diff.of_le (by simp)).comp (contDiff_id.prodMk contDiff_const)) 0
  have hdu : ∀ t : ℝ, (∫ u : ℝ, deriv (fun v ↦ φ (t, v)) u) = 0 := fun t ↦ by
    have hg : ContDiff ℝ 1 (fun v ↦ φ (t, v)) :=
      (hφ_diff.of_le (by simp)).comp (contDiff_const.prodMk contDiff_id)
    have hsupp : HasCompactSupport (fun v ↦ φ (t, v)) :=
      hφ_supp.comp_isClosedEmbedding ⟨isEmbedding_prodMkRight t, by
        rw [show Set.range (Prod.mk t : ℝ → ℝ × ℝ) = {t} ×ˢ univ by ext ⟨a, b⟩; simp [eq_comm]]
        exact isClosed_singleton.prod isClosed_univ⟩
    exact integral_eq_zero_of_hasDerivAt_of_integrable
      (fun v ↦ (hg.differentiable one_ne_zero v).hasDerivAt)
      ((hg.continuous_deriv le_rfl).integrable_of_hasCompactSupport hsupp.deriv)
      (hg.continuous.integrable_of_hasCompactSupport hsupp)
  have ht_term : (∫ u : ℝ, ∫ t in Ioi (0 : ℝ), |r - k| * deriv (fun s ↦ φ (s, u)) t) =
      -(∫ u : ℝ, |r - k| * φ (0, u)) := by
    rw [show (fun u : ℝ ↦ ∫ t in Ioi (0 : ℝ), |r - k| * deriv (fun s ↦ φ (s, u)) t) =
        fun u : ℝ ↦ -(|r - k| * φ (0, u)) from
      funext fun u ↦ by rw [integral_const_mul, hdt u, mul_neg], integral_neg]
  have hu_term : (∫ t in Ioi (0 : ℝ), ∫ u : ℝ,
      kruzhkovEntropyFlux k r * deriv (fun v ↦ φ (t, v)) u) = 0 := by
    rw [show (fun t : ℝ ↦ ∫ u : ℝ, kruzhkovEntropyFlux k r * deriv (fun v ↦ φ (t, v)) u) =
        fun _ : ℝ ↦ 0 from funext fun t ↦ by rw [integral_const_mul, hdu t, mul_zero],
      integral_zero]
  linarith

/-- Out-of-range constant density $\rho \equiv 2 \notin [0, 1]$ fails `IsKruzhkovEntropySolution`.
-/
lemma not_isKruzhkovEntropySolution_const_two :
    ¬ IsKruzhkovEntropySolution (fun _ ↦ 2) (fun _ _ ↦ 2) := by
  rintro ⟨_, hmem, _⟩; have h0 := (hmem 0).2; norm_num at h0

/-- Rarefaction-fan hydrodynamic density $\rho(t, u) = \min(1, \max(0, \frac{1 - u / t}{2}))$
for $t > 0$ (and step initial data $\mathbf{1}_{u \le 0}$ for $t \le 0$). -/
noncomputable def tasepRarefactionDensity (t u : ℝ) : ℝ :=
  if 0 < t then min 1 (max 0 ((1 - u / t) / 2)) else if u ≤ 0 then 1 else 0
lemma tasepRarefactionDensity_def (t u : ℝ) : tasepRarefactionDensity t u =
    if 0 < t then min 1 (max 0 ((1 - u / t) / 2)) else if u ≤ 0 then 1 else 0 := rfl
@[simp] lemma tasepRarefactionDensity_zero (u : ℝ) :
    tasepRarefactionDensity 0 u = if u ≤ 0 then 1 else 0 := by simp [tasepRarefactionDensity_def]
@[simp] lemma tasepRarefactionDensity_of_pos {t : ℝ} (ht : 0 < t) (u : ℝ) :
    tasepRarefactionDensity t u = min 1 (max 0 ((1 - u / t) / 2)) := by
  simp [tasepRarefactionDensity_def, ht]
lemma tasepRarefactionDensity_mem_Icc (t u : ℝ) : tasepRarefactionDensity t u ∈ Icc 0 1 := by
  rw [tasepRarefactionDensity_def]; split_ifs <;> refine ⟨?_, ?_⟩ <;> norm_num

/-- Inside the open rarefaction fan $|u| < t$ ($t > 0$), `tasepRarefactionDensity` classically
solves the inviscid Burgers equation $\partial_t \rho + (1 - 2\rho)\,\partial_u \rho = 0$. -/
theorem burgers_pde_tasepRarefactionDensity_of_abs_lt {t u : ℝ} (ht : 0 < t) (hu : |u| < t) :
    deriv (fun s ↦ tasepRarefactionDensity s u) t +
      (1 - 2 * tasepRarefactionDensity t u) *
        deriv (fun v ↦ tasepRarefactionDensity t v) u = 0 := by
  have hcl : ∀ s v : ℝ, |v| < s → tasepRarefactionDensity s v = (1 - v / s) / 2 := fun s v hvs ↦ by
    have hs0 : 0 < s := (abs_nonneg v).trans_lt hvs; have hbd := abs_lt.mp hvs
    have h0 : 0 ≤ (1 - v / s) / 2 := by have := (div_lt_one hs0).mpr hbd.2; linarith
    have h1 : (1 - v / s) / 2 ≤ 1 := by
      have : -1 < v / s := (lt_div_iff₀ hs0).mpr (by linarith [hbd.1]); linarith
    rw [tasepRarefactionDensity_of_pos hs0, max_eq_right h0, min_eq_right h1]
  have heq_t : (fun s ↦ tasepRarefactionDensity s u) =ᶠ[nhds t] fun s ↦ (1 - u / s) / 2 := by
    filter_upwards [Ioi_mem_nhds hu] with s hs using hcl s u hs
  have heq_u : (fun v ↦ tasepRarefactionDensity t v) =ᶠ[nhds u] fun v ↦ (1 - v / t) / 2 := by
    have hub := abs_lt.mp hu
    filter_upwards [Ioo_mem_nhds hub.1 hub.2] with v hv using hcl t v (abs_lt.mpr hv)
  have hdt : HasDerivAt (fun s : ℝ ↦ (1 - u / s) / 2) ((0 - -u / t ^ 2) / 2) t :=
    ((hasDerivAt_const t (1 : ℝ)).sub (by
      simpa [div_eq_mul_inv, neg_div, mul_comm, sq] using (hasDerivAt_inv ht.ne').const_mul u
      : HasDerivAt (fun s : ℝ ↦ u / s) (-u / t ^ 2) t)).div_const 2
  have hdu : HasDerivAt (fun v : ℝ ↦ (1 - v / t) / 2) ((0 - 1 / t) / 2) u :=
    ((hasDerivAt_const u (1 : ℝ)).sub (by
      simpa [one_div] using (hasDerivAt_id u).div_const t
      : HasDerivAt (fun v : ℝ ↦ v / t) (1 / t) u)).div_const 2
  rw [heq_t.deriv_eq, hdt.deriv, heq_u.deriv_eq, hdu.deriv, heq_u.eq_of_nhds]
  field_simp [ht.ne']; ring

/-- Microscopic rescaled TASEP empirical pairing
$\varepsilon \sum_{x \in \mathbb{Z}} \varphi(\varepsilon x)\,\eta(x)$ at mesh $\varepsilon > 0$. -/
noncomputable def tasepEmpiricalPairing (ε : ℝ) (φ : ℝ → ℝ) (η : ℤ → ℕ) : ℝ :=
  ε * ∑' x : ℤ, φ (ε * (x : ℝ)) * (η x : ℝ)
lemma tasepEmpiricalPairing_def (ε : ℝ) (φ : ℝ → ℝ) (η : ℤ → ℕ) :
    tasepEmpiricalPairing ε φ η = ε * ∑' x : ℤ, φ (ε * (x : ℝ)) * (η x : ℝ) := rfl

/-- Compactly supported test functions produce finitely supported summands in
`tasepEmpiricalPairing` for every nonzero mesh $\varepsilon \ne 0$. -/
theorem summable_tasepEmpiricalPairing_of_hasCompactSupport {ε : ℝ} (hε : ε ≠ 0) {φ : ℝ → ℝ}
    (hφ : HasCompactSupport φ) (η : ℤ → ℕ) :
    Summable (fun x : ℤ ↦ φ (ε * (x : ℝ)) * (η x : ℝ)) := by
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).mp
    hφ.isCompact.isBounded
  have hpos : 0 < |ε| := abs_pos.mpr hε; let M : ℤ := ⌈max R 0 / |ε|⌉ + 1
  refine summable_of_ne_finset_zero (s := Finset.Icc (-M) M) fun x hx ↦ ?_
  have hgt : R < |ε * (x : ℝ)| := by
    have hnot : ¬ (-M ≤ x ∧ x ≤ M) := by simpa [Finset.mem_Icc] using hx
    have habs : (M : ℝ) < |(x : ℝ)| := by
      rcases not_and_or.mp hnot with h1 | h2
      · have hlt : (x : ℝ) < -(M : ℝ) := by exact_mod_cast not_le.mp h1
        have hM0 : (0 : ℝ) ≤ M := by
          exact_mod_cast Int.add_nonneg (Int.ceil_nonneg (by positivity)) zero_le_one
        rw [abs_of_neg (by linarith)]; linarith
      · exact (by exact_mod_cast not_le.mp h2 : (M : ℝ) < x).trans_le (le_abs_self _)
    have hM_bd : max R 0 / |ε| < (M : ℝ) := by
      dsimp only [M]; push_cast; linarith [Int.le_ceil (max R 0 / |ε|)]
    rw [abs_mul]; exact (le_max_left R 0).trans_lt ((div_lt_iff₀' hpos).mp (hM_bd.trans habs))
  have hzero : φ (ε * (x : ℝ)) = 0 := by
    by_contra hne; have hmem := hR (subset_tsupport φ hne)
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hmem; linarith
  simp [hzero]

/-- Johansson directional hydrodynamic mean $\mu(\gamma) = (1 + \sqrt{\gamma})^2$. -/
noncomputable def johanssonMean (γ : ℝ) : ℝ := (1 + Real.sqrt γ) ^ 2
lemma johanssonMean_def (γ : ℝ) : johanssonMean γ = (1 + Real.sqrt γ) ^ 2 := rfl
@[simp] lemma johanssonMean_one : johanssonMean 1 = 4 := by rw [johanssonMean_def]; norm_num
/-- Johansson $N^{1/3}$ fluctuation scale $\sigma(\gamma) = \gamma^{-1/6}(1 +
\sqrt{\gamma})^{4/3}$. -/
noncomputable def johanssonScale (γ : ℝ) : ℝ :=
  γ ^ (-(1 / 6 : ℝ)) * (1 + Real.sqrt γ) ^ ((4 : ℝ) / 3)
lemma johanssonScale_def (γ : ℝ) :
    johanssonScale γ = γ ^ (-(1 / 6 : ℝ)) * (1 + Real.sqrt γ) ^ ((4 : ℝ) / 3) := rfl
lemma johanssonScale_pos {γ : ℝ} (hγ : 0 < γ) : 0 < johanssonScale γ := by
  rw [johanssonScale_def]; positivity
@[simp] lemma johanssonScale_one : johanssonScale 1 = (2 : ℝ) ^ ((4 : ℝ) / 3) := by
  rw [johanssonScale_def]; norm_num
/-- Centered and $N^{1/3}$-rescaled directed last-passage time
$(L(\lfloor \gamma N \rfloor, N) - \mu(\gamma) N) / (\sigma(\gamma) N^{1/3})$. -/
noncomputable def johanssonNormalizedLPP (W : ℕ → ℕ → ℝ) (γ : ℝ) (N : ℕ) : ℝ :=
  (directedLastPassageTime W ⌊γ * (N : ℝ)⌋₊ N - johanssonMean γ * (N : ℝ)) /
    (johanssonScale γ * (N : ℝ) ^ ((1 : ℝ) / 3))
lemma johanssonNormalizedLPP_def (W : ℕ → ℕ → ℝ) (γ : ℝ) (N : ℕ) :
    johanssonNormalizedLPP W γ N =
      (directedLastPassageTime W ⌊γ * (N : ℝ)⌋₊ N - johanssonMean γ * (N : ℝ)) /
        (johanssonScale γ * (N : ℝ) ^ ((1 : ℝ) / 3)) := rfl
lemma johanssonNormalizedLPP_one (W : ℕ → ℕ → ℝ) (N : ℕ) : johanssonNormalizedLPP W 1 N =
    (directedLastPassageTime W N N - 4 * (N : ℝ)) /
      ((2 : ℝ) ^ ((4 : ℝ) / 3) * (N : ℝ) ^ ((1 : ℝ) / 3)) := by simp [johanssonNormalizedLPP_def]

/-- Asymptotic convergence $s_t = (t - 4 N_t) / (2^{4/3} N_t^{1/3}) \to s$ for
$N_t = \lceil \frac{1}{4} t - s \, 2^{-4/3} t^{1/3} \rceil_+$ as $t \to \infty$. -/
theorem tendsto_tasepCurrentThreshold_atTop (s : ℝ) :
    Tendsto (fun t : ℝ ↦
      (t - 4 * (⌈t / 4 - s * 2 ^ (-(4 / 3 : ℝ)) * t ^ (1 / 3 : ℝ)⌉₊ : ℝ)) /
        (2 ^ (4 / 3 : ℝ) *
          (⌈t / 4 - s * 2 ^ (-(4 / 3 : ℝ)) * t ^ (1 / 3 : ℝ)⌉₊ : ℝ) ^ (1 / 3 : ℝ)))
      atTop (nhds s) := by
  let c : ℝ := s * 2 ^ (-(4 / 3 : ℝ)); let u : ℝ → ℝ := fun t ↦ t / 4 - c * t ^ (1 / 3 : ℝ)
  have hu_div : Tendsto (fun t : ℝ ↦ u t / t) atTop (nhds (1 / 4)) := by
    have h1 := (tendsto_const_nhds (x := (1 / 4 : ℝ))).sub
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 3)).const_mul c)
    rw [mul_zero, sub_zero] at h1; refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hrp : t ^ (1 / 3 : ℝ) / t = t ^ (-(2 / 3 : ℝ)) := by
      rw [← Real.rpow_sub_one ht.ne']; norm_num
    dsimp only [u]; rw [sub_div, mul_div_assoc, hrp]; field_simp [ht.ne']
  have hpos : ∀ᶠ t : ℝ in atTop, 0 < u t := by
    filter_upwards [hu_div.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
      eventually_gt_atTop (0 : ℝ)] with t ht1 ht0 using (div_pos_iff_of_pos_right ht0).mp ht1
  have hN_div : Tendsto (fun t : ℝ ↦ (⌈u t⌉₊ : ℝ) / t) atTop (nhds (1 / 4)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hu_div
      (by simpa only [add_zero] using hu_div.add tendsto_inv_atTop_zero)
      (by filter_upwards [hpos, eventually_gt_atTop (0 : ℝ)] with t _ ht0 using
            div_le_div_of_nonneg_right (Nat.le_ceil _) ht0.le)
      (by filter_upwards [hpos, eventually_gt_atTop (0 : ℝ)] with t hu0 ht0
          simpa [add_div, one_div] using
            div_le_div_of_nonneg_right (Nat.ceil_lt_add_one hu0.le).le ht0.le)
  have hden : Tendsto (fun t : ℝ ↦ 2 ^ (4 / 3 : ℝ) * ((⌈u t⌉₊ : ℝ) / t) ^ (1 / 3 : ℝ))
      atTop (nhds (2 ^ (2 / 3 : ℝ))) := by
    have hmul := ((Real.continuousAt_rpow_const (1 / 4) (1 / 3) (Or.inl (by norm_num))).tendsto.comp
      hN_div).const_mul (2 ^ (4 / 3 : ℝ))
    rwa [show 2 ^ (4 / 3 : ℝ) * (1 / 4 : ℝ) ^ (1 / 3 : ℝ) = 2 ^ (2 / 3 : ℝ) by
      rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) by norm_num, ← Real.rpow_mul (by positivity),
        ← Real.rpow_add (by positivity)]; norm_num] at hmul
  have hnum : Tendsto (fun t : ℝ ↦ (t - 4 * (⌈u t⌉₊ : ℝ)) / t ^ (1 / 3 : ℝ))
      atTop (nhds (s * 2 ^ (2 / 3 : ℝ))) := by
    rw [show s * 2 ^ (2 / 3 : ℝ) = 4 * c by
      have : (2 : ℝ) ^ (2 / 3 : ℝ) = 2 ^ (2 : ℝ) * 2 ^ (-(4 / 3 : ℝ)) := by
        rw [← Real.rpow_add (by positivity)]; norm_num
      dsimp only [c]; rw [this]; norm_num; ring]
    have hlow : Tendsto (fun t : ℝ ↦ 4 * c - 4 / t ^ (1 / 3 : ℝ)) atTop (nhds (4 * c)) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := 4 * c)).sub
        (tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [hpos, eventually_gt_atTop (0 : ℝ)] with t hu0 ht0
      have hlt : (⌈u t⌉₊ : ℝ) ≤ u t + 1 := (Nat.ceil_lt_add_one hu0.le).le
      have htp : 0 < t ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos ht0 _
      rw [show 4 * c - 4 / t ^ (1 / 3 : ℝ) = (4 * c * t ^ (1 / 3 : ℝ) - 4) / t ^ (1 / 3 : ℝ) by
        field_simp [htp.ne']]
      exact div_le_div_of_nonneg_right (by dsimp only [u] at hlt; linarith) htp.le
    · filter_upwards [hpos, eventually_gt_atTop (0 : ℝ)] with t _ ht0
      have hge : u t ≤ (⌈u t⌉₊ : ℝ) := Nat.le_ceil _
      have htp : 0 < t ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos ht0 _
      exact (div_le_div_of_nonneg_right (by dsimp only [u] at hge; linarith :
        t - 4 * (⌈u t⌉₊ : ℝ) ≤ 4 * c * t ^ (1 / 3 : ℝ)) htp.le).trans_eq (by field_simp [htp.ne'])
  have hquot := hnum.div hden (by positivity)
  rw [mul_div_cancel_right₀ s (by positivity)] at hquot; refine hquot.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht0
  have htp : 0 < t ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos ht0 _
  dsimp only [Pi.div_apply, u, c]; rw [Real.div_rpow (Nat.cast_nonneg _) ht0.le]
  field_simp [htp.ne']

end KruzhkovAndJohansson

/-! ### 3. The `UC` Hypograph Space (`UCHeight`) & `1:2:3` KPZ Scaling -/

section UCHypographSpace

/-- Order-preserving embedding of `WithBot ℝ` into `EReal` sending `⊥ ↦ ⊥` and `r ↦ (r : EReal)`. -/
noncomputable def withBotToEReal : WithBot ℝ → EReal
  | ⊥ => ⊥
  | (r : ℝ) => (r : EReal)
@[simp] lemma withBotToEReal_bot : withBotToEReal ⊥ = ⊥ := rfl
@[simp] lemma withBotToEReal_coe (r : ℝ) : withBotToEReal (r : WithBot ℝ) = (r : EReal) := rfl
lemma strictMono_withBotToEReal : StrictMono withBotToEReal := fun a b hab ↦ by
  cases a <;> cases b
  · exact (lt_irrefl _ hab).elim
  · exact EReal.bot_lt_coe _
  · exact (not_lt_bot hab).elim
  · exact EReal.coe_lt_coe_iff.mpr (WithBot.coe_lt_coe.mp hab)
@[simp] lemma withBotToEReal_le_iff {a b : WithBot ℝ} :
    withBotToEReal a ≤ withBotToEReal b ↔ a ≤ b := strictMono_withBotToEReal.le_iff_le

/-- Hypograph $\mathrm{hypo}(\mathfrak{h}) = \{(x, y) \in \mathbb{R}^2 : y \le \mathfrak{h}(x)\}$.
-/
def hypographUC (h : ℝ → WithBot ℝ) : Set (ℝ × ℝ) := {p : ℝ × ℝ | (p.2 : WithBot ℝ) ≤ h p.1}
@[simp] lemma mem_hypographUC_iff (h : ℝ → WithBot ℝ) (p : ℝ × ℝ) :
    p ∈ hypographUC h ↔ (p.2 : WithBot ℝ) ≤ h p.1 := Iff.rfl

/-- Matetski–Quastel–Remenik KPZ state-space predicate $\mathrm{UC}$: upper-semicontinuous
extended height functions $\mathfrak{h} : \mathbb{R} \to [-\infty, \infty)$ that are not
identically $-\infty$ and satisfy $\mathfrak{h}(x) \le C(1 + |x|)$ for some $C > 0$. -/
def MemUC (h : ℝ → WithBot ℝ) : Prop :=
  UpperSemicontinuous h ∧ (∃ x : ℝ, h x ≠ ⊥) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, h x ≤ ((C * (1 + |x|) : ℝ) : WithBot ℝ)
@[simp] lemma memUC_iff (h : ℝ → WithBot ℝ) :
    MemUC h ↔ UpperSemicontinuous h ∧ (∃ x : ℝ, h x ≠ ⊥) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, h x ≤ ((C * (1 + |x|) : ℝ) : WithBot ℝ) := Iff.rfl
lemma memUC_const (c : ℝ) : MemUC (fun _ : ℝ ↦ (c : WithBot ℝ)) :=
  ⟨upperSemicontinuous_const, ⟨0, WithBot.coe_ne_bot⟩, |c| + 1, by positivity, fun x ↦
    WithBot.coe_le_coe.mpr (by nlinarith [le_abs_self c, abs_nonneg c, abs_nonneg x])⟩
lemma not_memUC_bot : ¬ MemUC (fun _ : ℝ ↦ (⊥ : WithBot ℝ)) := fun ⟨_, ⟨_, hx⟩, _⟩ ↦ hx rfl
/-- The quadratic height function $x \mapsto x^2$ fails the linear growth bound of `MemUC`. -/
lemma not_memUC_sq : ¬ MemUC (fun x : ℝ ↦ ((x ^ 2 : ℝ) : WithBot ℝ)) := by
  rintro ⟨_, _, C, hC, hbd⟩
  have h := WithBot.coe_le_coe.mp (hbd (2 * C + 1))
  rw [abs_of_pos (by linarith)] at h; nlinarith

/-- Canonical subtype carrier $\mathrm{UC} = \{h : \mathbb{R} \to \mathrm{WithBot}\,\mathbb{R}
\mid \mathrm{MemUC}(h)\}$ of KPZ height functions. -/
abbrev UCHeight : Type := {h : ℝ → WithBot ℝ // MemUC h}
/-- Narrow-wedge initial height function $\mathfrak{d}_0(0) = 0$ and $\mathfrak{d}_0(x) = -\infty$
for $x \ne 0$. -/
noncomputable def narrowWedgeUC (x : ℝ) : WithBot ℝ :=
  if x = 0 then ((0 : ℝ) : WithBot ℝ) else ⊥
lemma narrowWedgeUC_def (x : ℝ) :
    narrowWedgeUC x = if x = 0 then ((0 : ℝ) : WithBot ℝ) else ⊥ := rfl
@[simp] lemma narrowWedgeUC_zero : narrowWedgeUC 0 = ((0 : ℝ) : WithBot ℝ) := by
  simp [narrowWedgeUC_def]
@[simp] lemma narrowWedgeUC_of_ne {x : ℝ} (hx : x ≠ 0) : narrowWedgeUC x = ⊥ := by
  simp [narrowWedgeUC_def, hx]
theorem memUC_narrowWedgeUC : MemUC narrowWedgeUC := by
  refine ⟨fun x b hb ↦ ?_, ⟨0, by simp⟩, 1, zero_lt_one, fun x ↦ ?_⟩
  · by_cases hx : x = 0
    · subst hx; simp only [narrowWedgeUC_zero] at hb
      refine Eventually.of_forall fun y ↦ ?_
      change narrowWedgeUC y < b; rw [narrowWedgeUC_def]; split_ifs; exacts [hb, bot_le.trans_lt hb]
    · refine eventually_of_mem (isOpen_compl_singleton.mem_nhds hx) fun y hy ↦ ?_
      change narrowWedgeUC y < b; rw [narrowWedgeUC_of_ne hy]
      cases b with | bot => simp [hx] at hb | coe r => exact WithBot.bot_lt_coe r
  · rw [narrowWedgeUC_def]; split_ifs
    · exact WithBot.coe_le_coe.mpr (by positivity)
    · exact bot_le
/-- Canonical narrow-wedge element $\mathfrak{d}_0 \in \mathrm{UC}$. -/
noncomputable def narrowWedgeHeight : UCHeight := ⟨narrowWedgeUC, memUC_narrowWedgeUC⟩
@[simp] lemma narrowWedgeHeight_val : narrowWedgeHeight.val = narrowWedgeUC := rfl
/-- Flat zero initial height function $\mathfrak{h}_0^{\mathrm{flat}}(x) \equiv 0$. -/
def flatUC (_ : ℝ) : WithBot ℝ := ((0 : ℝ) : WithBot ℝ)
@[simp] lemma flatUC_apply (x : ℝ) : flatUC x = ((0 : ℝ) : WithBot ℝ) := rfl
theorem memUC_flatUC : MemUC flatUC := memUC_const 0
/-- Canonical flat element $0 \in \mathrm{UC}$. -/
def flatHeight : UCHeight := ⟨flatUC, memUC_flatUC⟩
@[simp] lemma flatHeight_val : flatHeight.val = flatUC := rfl
theorem narrowWedgeHeight_ne_flatHeight : narrowWedgeHeight ≠ flatHeight := fun h ↦ by
  have h1 := congrFun (congrArg Subtype.val h) 1; simp at h1
instance instNontrivialUCHeight : Nontrivial UCHeight :=
  ⟨narrowWedgeHeight, flatHeight, narrowWedgeHeight_ne_flatHeight⟩

/-- Spatial $1 : 2$ KPZ scaling operator $(\mathcal{S}_\alpha h)(x) = \alpha^{-1} h(\alpha^2 x)$.
-/
noncomputable def kpzSpatialScale (α : ℝ) (h : ℝ → WithBot ℝ) (x : ℝ) : WithBot ℝ :=
  (h (α ^ 2 * x)).map (fun y : ℝ ↦ α⁻¹ * y)
lemma kpzSpatialScale_def (α : ℝ) (h : ℝ → WithBot ℝ) (x : ℝ) :
    kpzSpatialScale α h x = (h (α ^ 2 * x)).map (fun y : ℝ ↦ α⁻¹ * y) := rfl
/-- For every $\alpha > 0$, `kpzSpatialScale α` preserves `MemUC`. -/
theorem MemUC.kpzSpatialScale {h : ℝ → WithBot ℝ} (hh : MemUC h) {α : ℝ} (hα : 0 < α) :
    MemUC (ProbabilityTheory.kpzSpatialScale α h) := by
  rcases hh with ⟨husc, ⟨x₀, hx₀⟩, C, hC, hCbd⟩
  refine ⟨fun x b hb ↦ ?_, ⟨x₀ / α ^ 2, ?_⟩, α⁻¹ * C * max 1 (α ^ 2), by positivity, fun x ↦ ?_⟩
  · cases b with
    | bot => cases hval : h (α ^ 2 * x) <;> simp [kpzSpatialScale_def, hval] at hb
    | coe r =>
      have hb' : h (α ^ 2 * x) < ((α * r : ℝ) : WithBot ℝ) := by
        cases hval : h (α ^ 2 * x) with
        | bot => exact WithBot.bot_lt_coe _
        | coe y =>
          simp only [kpzSpatialScale_def, hval, WithBot.map_coe, WithBot.coe_lt_coe] at hb ⊢
          exact (inv_mul_lt_iff₀ hα).mp hb
      filter_upwards [(continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds
        (husc (α ^ 2 * x) _ hb')] with z hz
      have hz' : h (α ^ 2 * z) < ((α * r : ℝ) : WithBot ℝ) := hz
      cases hval : h (α ^ 2 * z) with
      | bot => simp [kpzSpatialScale_def, hval]
      | coe y =>
        rw [hval, WithBot.coe_lt_coe] at hz'
        simp only [kpzSpatialScale_def, hval, WithBot.map_coe, WithBot.coe_lt_coe]
        exact (inv_mul_lt_iff₀ hα).mpr hz'
  · have hmul : α ^ 2 * (x₀ / α ^ 2) = x₀ := mul_div_cancel₀ x₀ (by positivity)
    cases hval : h x₀ with
    | bot => exact (hx₀ hval).elim
    | coe y =>
      simp only [kpzSpatialScale_def, hmul, hval, WithBot.map_coe]; exact WithBot.coe_ne_bot
  · have hCx := hCbd (α ^ 2 * x)
    cases hval : h (α ^ 2 * x) with
    | bot => simp [kpzSpatialScale_def, hval]
    | coe y =>
      rw [hval, WithBot.coe_le_coe, abs_mul, abs_of_pos (sq_pos_of_pos hα)] at hCx
      simp only [kpzSpatialScale_def, hval, WithBot.map_coe, WithBot.coe_le_coe]
      have h3 : 1 + α ^ 2 * |x| ≤ max 1 (α ^ 2) * (1 + |x|) := by
        nlinarith [le_max_left 1 (α ^ 2), le_max_right 1 (α ^ 2), abs_nonneg x]
      have h4 := mul_le_mul_of_nonneg_left
        (hCx.trans (mul_le_mul_of_nonneg_left h3 hC.le)) (inv_nonneg.mpr hα.le)
      linarith

@[simp] lemma kpzSpatialScale_one (h : ℝ → WithBot ℝ) : kpzSpatialScale 1 h = h := by
  ext x; cases hx : h x <;> simp [kpzSpatialScale_def, hx]
theorem kpzSpatialScale_mul (α β : ℝ) (h : ℝ → WithBot ℝ) :
    kpzSpatialScale α (kpzSpatialScale β h) = kpzSpatialScale (α * β) h := by
  ext x; have hsq : β ^ 2 * (α ^ 2 * x) = (α * β) ^ 2 * x := by ring
  cases hx : h ((α * β) ^ 2 * x) with
  | bot => simp [kpzSpatialScale_def, hsq, hx]
  | coe y => simp only [kpzSpatialScale_def, hsq, hx, WithBot.map_coe]; congr 1; ring
@[simp] theorem kpzSpatialScale_narrowWedgeUC {α : ℝ} (hα : 0 < α) :
    kpzSpatialScale α narrowWedgeUC = narrowWedgeUC := by
  ext x; by_cases hx : x = 0
  · subst hx; simp [kpzSpatialScale_def]
  · simp [kpzSpatialScale_def, hx, mul_ne_zero (pow_ne_zero 2 hα.ne') hx]

/-- Bundled KPZ scaling operator $\mathcal{S}_\alpha : \mathrm{UC} \to \mathrm{UC}$ ($\alpha > 0$).
-/
noncomputable def kpzHeightScale (α : ℝ) (hα : 0 < α) (h : UCHeight) : UCHeight :=
  ⟨kpzSpatialScale α h.val, h.property.kpzSpatialScale hα⟩
@[simp] lemma kpzHeightScale_val (α : ℝ) (hα : 0 < α) (h : UCHeight) :
    (kpzHeightScale α hα h).val = kpzSpatialScale α h.val := rfl
theorem kpzHeightScale_mul {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (h : UCHeight) :
    kpzHeightScale α hα (kpzHeightScale β hβ h) = kpzHeightScale (α * β) (mul_pos hα hβ) h := by
  ext1; simp [kpzSpatialScale_mul]
@[simp] theorem kpzHeightScale_inv_cancel {α : ℝ} (hα : 0 < α) (h : UCHeight) :
    kpzHeightScale α hα (kpzHeightScale α⁻¹ (inv_pos.mpr hα) h) = h := by
  ext1; simp [kpzSpatialScale_mul, mul_inv_cancel₀ hα.ne']
@[simp] theorem kpzHeightScale_narrowWedgeHeight {α : ℝ} (hα : 0 < α) :
    kpzHeightScale α hα narrowWedgeHeight = narrowWedgeHeight :=
  Subtype.ext (kpzSpatialScale_narrowWedgeUC hα)

/-- Full $1 : 2 : 3$ KPZ spacetime scaling operator $(\mathcal{S}_\alpha^{\mathrm{KPZ}} H)(t, x)
= \alpha^{-1} H(\alpha^3 t, \alpha^2 x)$. -/
noncomputable def kpzSpaceTimeScale (α : ℝ) (H : ℝ → ℝ → WithBot ℝ) (t x : ℝ) : WithBot ℝ :=
  kpzSpatialScale α (H (α ^ 3 * t)) x
lemma kpzSpaceTimeScale_def (α : ℝ) (H : ℝ → ℝ → WithBot ℝ) (t x : ℝ) :
    kpzSpaceTimeScale α H t x = (H (α ^ 3 * t) (α ^ 2 * x)).map (fun y : ℝ ↦ α⁻¹ * y) := rfl
theorem kpzSpaceTimeScale_mul (α β : ℝ) (H : ℝ → ℝ → WithBot ℝ) :
    kpzSpaceTimeScale α (kpzSpaceTimeScale β H) = kpzSpaceTimeScale (α * β) H := by
  ext t x; have ht : β ^ 3 * (α ^ 3 * t) = (α * β) ^ 3 * t := by ring
  have hx : β ^ 2 * (α ^ 2 * x) = (α * β) ^ 2 * x := by ring
  cases hH : H ((α * β) ^ 3 * t) ((α * β) ^ 2 * x) with
  | bot => simp [kpzSpaceTimeScale_def, ht, hx, hH]
  | coe y => simp only [kpzSpaceTimeScale_def, ht, hx, hH, WithBot.map_coe]; congr 1; ring

/-- Local Hausdorff / Fell hypograph convergence of extended height functions on $\mathbb{R}$. -/
def TendstoInHypograph (u : ℕ → ℝ → WithBot ℝ) (h : ℝ → WithBot ℝ) : Prop :=
  (∀ a b : ℝ, a < b → limsup (fun n : ℕ ↦ ⨆ x : Icc a b, withBotToEReal (u n x)) atTop ≤
      ⨆ x : Icc a b, withBotToEReal (h x)) ∧
  (∀ a b : ℝ, a < b → (⨆ x : Ioo a b, withBotToEReal (h x)) ≤
      liminf (fun n : ℕ ↦ ⨆ x : Ioo a b, withBotToEReal (u n x)) atTop)
@[simp] lemma tendstoInHypograph_iff (u : ℕ → ℝ → WithBot ℝ) (h : ℝ → WithBot ℝ) :
    TendstoInHypograph u h ↔
      (∀ a b : ℝ, a < b → limsup (fun n : ℕ ↦ ⨆ x : Icc a b, withBotToEReal (u n x)) atTop ≤
          ⨆ x : Icc a b, withBotToEReal (h x)) ∧
      (∀ a b : ℝ, a < b → (⨆ x : Ioo a b, withBotToEReal (h x)) ≤
          liminf (fun n : ℕ ↦ ⨆ x : Ioo a b, withBotToEReal (u n x)) atTop) := Iff.rfl

private lemma TendstoInHypograph.le_of_upperSemicontinuous {u : ℕ → ℝ → WithBot ℝ}
    {h₁ h₂ : ℝ → WithBot ℝ} (ht₁ : TendstoInHypograph u h₁) (ht₂ : TendstoInHypograph u h₂)
    (husc₁ : UpperSemicontinuous h₁) (x : ℝ) : h₂ x ≤ h₁ x := by
  by_contra hlt; push Not at hlt
  obtain ⟨r₁, r₂, hr₁, hr₁₂, hr₂⟩ : ∃ r₁ r₂ : ℝ,
      h₁ x < (r₁ : WithBot ℝ) ∧ r₁ < r₂ ∧ (r₂ : WithBot ℝ) < h₂ x := by
    cases hx₂ : h₂ x with
    | bot => exact (not_lt_bot (hx₂ ▸ hlt)).elim
    | coe y₂ => cases hx₁ : h₁ x with
      | bot => exact ⟨y₂ - 2, y₂ - 1, WithBot.bot_lt_coe _, by linarith,
          WithBot.coe_lt_coe.mpr (by linarith)⟩
      | coe y₁ =>
        rw [hx₁, hx₂, WithBot.coe_lt_coe] at hlt
        exact ⟨(2 * y₁ + y₂) / 3, (y₁ + 2 * y₂) / 3, WithBot.coe_lt_coe.mpr (by linarith),
          by linarith, WithBot.coe_lt_coe.mpr (by linarith)⟩
  obtain ⟨δ, hδ0, hδ⟩ := Metric.eventually_nhds_iff.mp (husc₁ x (r₁ : WithBot ℝ) hr₁)
  let a : ℝ := x - δ / 2; let b : ℝ := x + δ / 2
  have hab : a < b := by dsimp only [a, b]; linarith
  have hsup₁ : (⨆ y : Icc a b, withBotToEReal (h₁ y)) ≤ (r₁ : EReal) :=
    iSup_le fun ⟨y, hy⟩ ↦ (strictMono_withBotToEReal (hδ (by
      rw [Real.dist_eq, abs_lt]; dsimp only [a, b] at hy
      constructor <;> linarith [hy.1, hy.2]))).le
  have hsup₂ : (r₂ : EReal) < ⨆ y : Ioo a b, withBotToEReal (h₂ y) :=
    (strictMono_withBotToEReal hr₂).trans_le (le_iSup (fun y : Ioo a b ↦ withBotToEReal (h₂ y))
      ⟨x, by dsimp only [a, b]; constructor <;> linarith⟩)
  exact not_lt_of_ge (EReal.coe_le_coe_iff.mpr hr₁₂.le) (hsup₂.trans_le ((ht₂.2 a b hab).trans
    ((liminf_le_liminf (Eventually.of_forall fun n ↦ iSup_le fun ⟨y, hy⟩ ↦
      le_iSup (fun z : Icc a b ↦ withBotToEReal (u n z)) ⟨y, Ioo_subset_Icc_self hy⟩)).trans
    (le_trans liminf_le_limsup ((ht₁.1 a b hab).trans hsup₁)))))

/-- Hypograph limits in $\mathrm{UC}$ are unique. -/
theorem TendstoInHypograph.eq_of_memUC {u : ℕ → ℝ → WithBot ℝ} {h₁ h₂ : ℝ → WithBot ℝ}
    (ht₁ : TendstoInHypograph u h₁) (ht₂ : TendstoInHypograph u h₂)
    (hh₁ : MemUC h₁) (hh₂ : MemUC h₂) : h₁ = h₂ :=
  funext fun x ↦ le_antisymm (ht₂.le_of_upperSemicontinuous ht₁ hh₂.1 x)
    (ht₁.le_of_upperSemicontinuous ht₂ hh₁.1 x)

/-- Predicate asserting that $\tau$ is the second-countable metrizable hypograph topology on
`UCHeight`, whose convergent sequences are characterized by `TendstoInHypograph`. -/
def IsUCHypographTopology (τ : TopologicalSpace UCHeight) : Prop :=
  @TopologicalSpace.MetrizableSpace UCHeight τ ∧ @SecondCountableTopology UCHeight τ ∧
    ∀ (fn : ℕ → UCHeight) (h : UCHeight),
      @Tendsto ℕ UCHeight fn atTop (@nhds UCHeight τ h) ↔
        TendstoInHypograph (fun n ↦ (fn n : ℝ → WithBot ℝ)) (h : ℝ → WithBot ℝ)
@[simp] lemma isUCHypographTopology_iff (τ : TopologicalSpace UCHeight) :
    IsUCHypographTopology τ ↔
      @TopologicalSpace.MetrizableSpace UCHeight τ ∧ @SecondCountableTopology UCHeight τ ∧
        ∀ (fn : ℕ → UCHeight) (h : UCHeight),
          @Tendsto ℕ UCHeight fn atTop (@nhds UCHeight τ h) ↔
            TendstoInHypograph (fun n ↦ (fn n : ℝ → WithBot ℝ)) (h : ℝ → WithBot ℝ) := Iff.rfl

/-- Uniqueness of the second-countable metrizable hypograph topology on `UCHeight`. -/
theorem IsUCHypographTopology.eq {τ₁ τ₂ : TopologicalSpace UCHeight}
    (h₁ : IsUCHypographTopology τ₁) (h₂ : IsUCHypographTopology τ₂) : τ₁ = τ₂ := by
  have hseq : ∀ (τ : TopologicalSpace UCHeight), @TopologicalSpace.MetrizableSpace UCHeight τ →
      @SequentialSpace UCHeight τ := fun _ _ ↦ inferInstance
  refine TopologicalSpace.ext_isClosed fun s ↦ ?_
  have hsc : @IsSeqClosed UCHeight τ₁ s ↔ @IsSeqClosed UCHeight τ₂ s := by
    simp only [IsSeqClosed, h₁.2.2, h₂.2.2]
  exact ⟨fun hs ↦ @IsSeqClosed.isClosed _ τ₂ (hseq τ₂ h₂.1) s
      (hsc.mp (@IsClosed.isSeqClosed _ τ₁ s hs)),
    fun hs ↦ @IsSeqClosed.isClosed _ τ₁ (hseq τ₁ h₁.1) s
      (hsc.mpr (@IsClosed.isSeqClosed _ τ₂ s hs))⟩

/-- Spatial translation $(\tau_c h)(x) = h(x + c)$ on extended height functions. -/
def ucSpatialShift (c : ℝ) (h : ℝ → WithBot ℝ) (x : ℝ) : WithBot ℝ := h (x + c)
lemma ucSpatialShift_def (c : ℝ) (h : ℝ → WithBot ℝ) (x : ℝ) :
    ucSpatialShift c h x = h (x + c) := rfl
/-- Lifted spatial translation on `UCHeight`. -/
def ucHeightShift (c : ℝ) (h : UCHeight) : UCHeight :=
  ⟨ucSpatialShift c h.val, by
    obtain ⟨husc, ⟨x₀, hx₀⟩, C, hC, hCbd⟩ := (memUC_iff _).mp h.property
    refine (memUC_iff _).mpr ⟨husc.comp (continuous_id.add continuous_const),
      ⟨x₀ - c, by simp [ucSpatialShift_def, hx₀]⟩, C * (1 + |c|), by positivity, fun x ↦ ?_⟩
    refine (hCbd (x + c)).trans (WithBot.coe_le_coe.mpr ?_)
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
      (by nlinarith [abs_add_le x c, abs_nonneg x, abs_nonneg c]) hC.le⟩
@[simp] lemma ucHeightShift_val (c : ℝ) (h : UCHeight) :
    (ucHeightShift c h).val = ucSpatialShift c h.val := rfl

/-- Affine drift-and-height shift $h(x) + (\rho x + c)$ on extended height functions. -/
def ucAffineShift (ρ c : ℝ) (h : ℝ → WithBot ℝ) (x : ℝ) : WithBot ℝ :=
  WithBot.map (fun y ↦ y + (ρ * x + c)) (h x)
lemma ucAffineShift_def (ρ c : ℝ) (h : ℝ → WithBot ℝ) (x : ℝ) :
    ucAffineShift ρ c h x = WithBot.map (fun y ↦ y + (ρ * x + c)) (h x) := rfl
/-- Lifted affine drift-and-height shift on `UCHeight`. -/
def ucHeightAffineShift (ρ c : ℝ) (h : UCHeight) : UCHeight :=
  ⟨ucAffineShift ρ c h.val, by
    obtain ⟨husc, ⟨x₀, hx₀⟩, C, hC, hCbd⟩ := (memUC_iff h.val).mp h.property
    refine (memUC_iff _).mpr ⟨fun x b hb ↦ ?_, ⟨x₀, by cases h0 : h.val x₀ with
      | bot => exact (hx₀ h0).elim
      | coe y => simp only [ucAffineShift_def, h0, WithBot.map_coe]; exact WithBot.coe_ne_bot⟩,
      C + |ρ| + |c|, by positivity, fun x ↦ ?_⟩
    · induction b using WithBot.recBotCoe with
      | bot => exact (not_lt_bot hb).elim
      | coe r =>
        obtain ⟨m, hm1, hm2⟩ : ∃ m : ℝ, h.val x < (m : WithBot ℝ) ∧ m + (ρ * x + c) < r := by
          cases hxh : h.val x with
          | bot => exact ⟨r - (ρ * x + c) - 1, WithBot.bot_lt_coe _, by linarith⟩
          | coe y =>
            have hlt : y + (ρ * x + c) < r := WithBot.coe_lt_coe.mp
              (by simpa only [ucAffineShift_def, hxh, WithBot.map_coe] using hb)
            exact ⟨(y + (r - (ρ * x + c))) / 2, WithBot.coe_lt_coe.mpr (by linarith), by linarith⟩
        filter_upwards [husc x m hm1, (by fun_prop : ContinuousAt (fun z : ℝ ↦ m + (ρ * z + c))
          x).eventually (Iio_mem_nhds hm2)] with z hz1 hz2
        cases hzh : h.val z with
        | bot => simp [ucAffineShift_def, hzh]
        | coe y =>
          rw [gt_iff_lt, hzh, WithBot.coe_lt_coe] at hz1
          simp only [gt_iff_lt, ucAffineShift_def, hzh, WithBot.map_coe, WithBot.coe_lt_coe]
          linarith [show m + (ρ * z + c) < r from hz2]
    · cases hxh : h.val x with
      | bot => simp [ucAffineShift_def, hxh]
      | coe y =>
        have hy : y ≤ C * (1 + |x|) := WithBot.coe_le_coe.mp (hxh ▸ hCbd x)
        simp only [ucAffineShift_def, hxh, WithBot.map_coe, WithBot.coe_le_coe]
        have h2 : ρ * x ≤ |ρ| * |x| := by simpa [abs_mul] using le_abs_self (ρ * x)
        nlinarith [le_abs_self c, abs_nonneg ρ, abs_nonneg c, abs_nonneg x]⟩
@[simp] lemma ucHeightAffineShift_val (ρ c : ℝ) (h : UCHeight) :
    (ucHeightAffineShift ρ c h).val = ucAffineShift ρ c h.val := rfl

end UCHypographSpace

/-! ### 4. Two-Sided Brownian Motion, Stationary $\mathrm{Airy}_2$, & Brownian-Scattering Kernels -/

section BrownianAiryAndScattering

/-- Predicate characterizing a two-sided standard Brownian motion $B : \mathbb{R} \to \Omega \to
\mathbb{R}$ glued from two independent standard Brownian motions $B^+, B^-$ on $[0, \infty)$. -/
def IsTwoSidedBrownian {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (B : ℝ → Ω → ℝ) : Prop :=
  ∃ (Bpos Bneg : ℝ≥0 → Ω → ℝ), IsBrownianReal Bpos μ ∧ IsBrownianReal Bneg μ ∧
    IndepFun (fun ω t ↦ Bpos t ω) (fun ω t ↦ Bneg t ω) μ ∧
    ∀ (t : ℝ) (ω : Ω), B t ω = if 0 ≤ t then Bpos t.toNNReal ω else Bneg (-t).toNNReal ω
@[simp] lemma isTwoSidedBrownian_iff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (B : ℝ → Ω → ℝ) : IsTwoSidedBrownian μ B ↔
      ∃ (Bpos Bneg : ℝ≥0 → Ω → ℝ), IsBrownianReal Bpos μ ∧ IsBrownianReal Bneg μ ∧
        IndepFun (fun ω t ↦ Bpos t ω) (fun ω t ↦ Bneg t ω) μ ∧
        ∀ (t : ℝ) (ω : Ω), B t ω = if 0 ≤ t then Bpos t.toNNReal ω else Bneg (-t).toNNReal ω :=
  Iff.rfl

/-- Unconditional existence witness for `IsTwoSidedBrownian` on `stdWienerInfinitePi.prod
stdWienerInfinitePi`. -/
theorem exists_isTwoSidedBrownian :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : @Measure Ω mΩ) (B : ℝ → Ω → ℝ),
      @IsTwoSidedBrownian Ω mΩ μ B := by
  let Ω₀ := ℕ → C(unitInterval, ℝ); let P₀ : Measure Ω₀ := stdWienerInfinitePi
  let P : Measure (Ω₀ × Ω₀) := P₀.prod P₀
  have hmp1 : MeasurePreserving Prod.fst P P₀ := MeasureTheory.measurePreserving_fst
  have hmp2 : MeasurePreserving Prod.snd P P₀ := MeasureTheory.measurePreserving_snd
  have hm_glued : Measurable (fun ω : Ω₀ ↦ fun t : ℝ≥0 ↦ gluedWienerProcess t ω) :=
    Measurable.of_eval fun t ↦ by
      let K : ℕ := ⌊(t : ℝ)⌋₊
      have ht : t ∈ Icc (K : ℝ≥0) ((K : ℝ≥0) + 1) :=
        ⟨NNReal.coe_le_coe.mp (Nat.floor_le t.coe_nonneg),
          NNReal.coe_le_coe.mp (by push_cast; exact (Nat.lt_floor_add_one (t : ℝ)).le)⟩
      rw [show gluedWienerProcess t = _ from funext (gluedWienerProcess_eq_on_Icc K ht)]
      have hev (k : ℕ) (u : unitInterval) : Measurable (fun ω : Ω₀ ↦ ω k u) :=
        (continuous_eval_const u).measurable.comp (measurable_pi_apply k)
      exact (Finset.measurable_sum _ fun k _ ↦ (hev k 1).sub (hev k 0)).add
        ((hev K _).sub (hev K 0))
  have hind : IndepFun (Prod.fst : Ω₀ × Ω₀ → Ω₀) (Prod.snd : Ω₀ × Ω₀ → Ω₀) P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable, hmp1.map_eq, hmp2.map_eq]; exact Measure.map_id
  exact ⟨Ω₀ × Ω₀, inferInstance, P,
    fun t ω ↦ if 0 ≤ t then gluedWienerProcess t.toNNReal ω.1
      else gluedWienerProcess (-t).toNNReal ω.2,
    fun t ω ↦ gluedWienerProcess t ω.1, fun t ω ↦ gluedWienerProcess t ω.2,
    ⟨⟨fun I ↦ (isPreBrownianReal_gluedWienerProcess.hasLaw I).comp hmp1.hasLaw⟩,
      hmp1.quasiMeasurePreserving.ae isBrownianReal_gluedWienerProcess.cont⟩,
    ⟨⟨fun I ↦ (isPreBrownianReal_gluedWienerProcess.hasLaw I).comp hmp2.hasLaw⟩,
      hmp2.quasiMeasurePreserving.ae isBrownianReal_gluedWienerProcess.cont⟩,
    hind.comp hm_glued hm_glued, fun _ _ ↦ rfl⟩
/-- No deterministic constant process satisfies `IsTwoSidedBrownian`. -/
lemma not_isTwoSidedBrownian_const {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (c : ℝ) :
    ¬ IsTwoSidedBrownian μ (fun _ _ ↦ c) := by
  rintro ⟨Bpos, _, hpos, _, _, heq⟩
  have h1 : Bpos 1 = fun _ : Ω ↦ c := funext fun ω ↦ by
    have h := heq 1 ω; simp only [zero_le_one, ↓reduceIte, Real.toNNReal_one] at h; exact h.symm
  have hlaw : HasLaw (fun _ : Ω ↦ c) (gaussianReal 0 1) μ := h1 ▸ hpos.hasLaw_eval 1
  have _ := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have huniv : μ Set.univ = 1 := by simpa [Set.preimage] using hlaw.measure_eq MeasurableSet.univ
  have hsing : μ Set.univ = gaussianReal 0 1 {c} := by
    simpa [Set.preimage] using hlaw.measure_eq (measurableSet_singleton c)
  rw [huniv, measure_singleton] at hsing; exact one_ne_zero hsing

/-- Extended Airy kernel $K_{\mathrm{Airy}}^{\mathrm{ext}}(t_1, u; t_2, v)$. -/
noncomputable def extendedAiryKernel (t₁ u t₂ v : ℝ) : ℝ :=
  if t₂ ≤ t₁ then
    ∫ w in Ioi (0 : ℝ), Real.exp (w * (t₂ - t₁)) * Real.airyAi (u + w) * Real.airyAi (v + w)
  else -∫ w in Iic (0 : ℝ), Real.exp (w * (t₂ - t₁)) * Real.airyAi (u + w) * Real.airyAi (v + w)
lemma extendedAiryKernel_def (t₁ u t₂ v : ℝ) : extendedAiryKernel t₁ u t₂ v = if t₂ ≤ t₁ then
      ∫ w in Ioi (0 : ℝ), Real.exp (w * (t₂ - t₁)) * Real.airyAi (u + w) * Real.airyAi (v + w)
    else -∫ w in Iic (0 : ℝ),
      Real.exp (w * (t₂ - t₁)) * Real.airyAi (u + w) * Real.airyAi (v + w) := rfl
lemma extendedAiryKernel_diag (t u v : ℝ) :
    extendedAiryKernel t u t v = ∫ w in Ioi (0 : ℝ), Real.airyAi (u + w) * Real.airyAi (v + w) := by
  simp [extendedAiryKernel_def]

/-- Truncated multi-point $L^2(\{1, \dots, m\} \times \mathbb{R})$ domain measure encoding $\chi_a$.
-/
noncomputable def kpzFredholmDomainMeasure {m : ℕ} (a : Fin m → ℝ) : Measure (Fin m × ℝ) :=
  Measure.sum (fun j : Fin m ↦ (volume.restrict (Ioi (a j))).map (fun u : ℝ ↦ (j, u)))
lemma kpzFredholmDomainMeasure_def {m : ℕ} (a : Fin m → ℝ) : kpzFredholmDomainMeasure a =
    Measure.sum (fun j : Fin m ↦ (volume.restrict (Ioi (a j))).map (fun u : ℝ ↦ (j, u))) := rfl
instance sigmaFinite_kpzFredholmDomainMeasure {m : ℕ} (a : Fin m → ℝ) :
    SigmaFinite (kpzFredholmDomainMeasure a) := by
  let S : ℕ → Set (Fin m × ℝ) := fun n ↦ Set.univ ×ˢ Icc (-(n : ℝ)) (n : ℝ)
  refine ⟨⟨{ set := S, set_mem := fun _ ↦ trivial, finite := fun n ↦ ?_, spanning := ?_ }⟩⟩
  · rw [kpzFredholmDomainMeasure_def, Measure.sum_apply _
      (MeasurableSet.univ.prod measurableSet_Icc), tsum_fintype]
    refine ENNReal.sum_lt_top.mpr fun j _ ↦ ?_
    have hm : Measurable (fun u : ℝ ↦ (j, u)) := measurable_prodMk_left
    rw [Measure.map_apply hm (MeasurableSet.univ.prod measurableSet_Icc),
      Measure.restrict_apply (hm (MeasurableSet.univ.prod measurableSet_Icc))]
    refine (measure_mono inter_subset_left).trans_lt ?_
    rw [show (fun u : ℝ ↦ (j, u)) ⁻¹' S n = Icc (-(n : ℝ)) (n : ℝ) by ext u; simp [S],
      Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  · ext ⟨j, u⟩; simp only [mem_iUnion, mem_prod, mem_univ, true_and, mem_Icc, iff_true, S]
    obtain ⟨n, hn⟩ := exists_nat_ge |u|
    exact ⟨n, by linarith [neg_abs_le u], by linarith [le_abs_self u]⟩
/-- Single-point (`m = 1`) reduction of `kpzFredholmDomainMeasure` to $L^2(a_0, \infty)$. -/
theorem fredholmDet_kpzFredholmDomainMeasure_fin_one (a : Fin 1 → ℝ)
    (K : (Fin 1 × ℝ) → (Fin 1 × ℝ) → ℝ) : fredholmDet (kpzFredholmDomainMeasure a) K =
      fredholmDet (volume.restrict (Ioi (a 0))) (fun u v ↦ K (0, u) (0, v)) := by
  let μ₀ : Measure ℝ := volume.restrict (Ioi (a 0))
  let e : (Fin 1 × ℝ) ≃ᵐ ℝ := ⟨Equiv.uniqueProd ℝ (Fin 1), measurable_snd, measurable_prodMk_left⟩
  have hmap : Measure.map e (kpzFredholmDomainMeasure a) = μ₀ := by
    rw [kpzFredholmDomainMeasure_def, Measure.sum_fintype, Finset.univ_unique, Finset.sum_singleton]
    have hd : (default : Fin 1) = 0 := rfl
    rw [hd, Measure.map_map e.measurable measurable_prodMk_left]; exact Measure.map_id
  rw [fredholmDet_def, fredholmDet_def]; congr 1; ext n; congr 1
  rw [fredholmTerm_def, fredholmTerm_def]
  let ep : (Fin n → Fin 1 × ℝ) ≃ᵐ (Fin n → ℝ) := MeasurableEquiv.piCongrRight fun _ ↦ e
  have hmpp : MeasurePreserving ep (Measure.pi fun _ ↦ kpzFredholmDomainMeasure a)
      (Measure.pi fun _ ↦ μ₀) := MeasureTheory.measurePreserving_pi _ _ fun _ ↦ ⟨e.measurable, hmap⟩
  rw [← hmpp.map_eq, ep.measurableEmbedding.integral_map]; congr 1; ext x; congr 1; ext i j
  simp only [Matrix.of_apply]; rcases hx_i : x i with ⟨fi, ui⟩; rcases hx_j : x j with ⟨fj, uj⟩
  rw [Fin.eq_zero fi, Fin.eq_zero fj, show ep x i = ui by change (x i).2 = ui; rw [hx_i],
    show ep x j = uj by change (x j).2 = uj; rw [hx_j]]

/-- Predicate characterizing the stationary $\mathrm{Airy}_2$ process $\mathcal{A}_2 : \Omega \to
\mathbb{R} \to \mathbb{R}$. -/
def IsStationaryAiry2 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (𝒜₂ : Ω → ℝ → ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ (∀ᵐ ω ∂μ, Continuous (𝒜₂ ω)) ∧ (∀ x : ℝ, Measurable (fun ω ↦ 𝒜₂ ω x)) ∧
  (∀ (m : ℕ) (x : Fin m → ℝ) (c : ℝ),
    IdentDistrib (fun ω i ↦ 𝒜₂ ω (x i + c)) (fun ω i ↦ 𝒜₂ ω (x i)) μ μ) ∧
  (∀ x y : ℝ, x ≠ y → μ {ω | 𝒜₂ ω x = 𝒜₂ ω y} = 0) ∧
  (∀ x s : ℝ, μ.real {ω | 𝒜₂ ω x ≤ s} = tracyWidomGUECdf s) ∧
  (∀ (m : ℕ) (x : Fin m → ℝ), StrictMono x → ∀ a : Fin m → ℝ,
    μ.real {ω | ∀ i, 𝒜₂ ω (x i) ≤ a i} = fredholmDet (kpzFredholmDomainMeasure a)
      (fun p q ↦ extendedAiryKernel (x p.1) p.2 (x q.1) q.2))
@[simp] lemma isStationaryAiry2_iff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (𝒜₂ : Ω → ℝ → ℝ) : IsStationaryAiry2 μ 𝒜₂ ↔
      IsProbabilityMeasure μ ∧ (∀ᵐ ω ∂μ, Continuous (𝒜₂ ω)) ∧
      (∀ x : ℝ, Measurable (fun ω ↦ 𝒜₂ ω x)) ∧
      (∀ (m : ℕ) (x : Fin m → ℝ) (c : ℝ),
        IdentDistrib (fun ω i ↦ 𝒜₂ ω (x i + c)) (fun ω i ↦ 𝒜₂ ω (x i)) μ μ) ∧
      (∀ x y : ℝ, x ≠ y → μ {ω | 𝒜₂ ω x = 𝒜₂ ω y} = 0) ∧
      (∀ x s : ℝ, μ.real {ω | 𝒜₂ ω x ≤ s} = tracyWidomGUECdf s) ∧
      (∀ (m : ℕ) (x : Fin m → ℝ), StrictMono x → ∀ a : Fin m → ℝ,
        μ.real {ω | ∀ i, 𝒜₂ ω (x i) ≤ a i} = fredholmDet (kpzFredholmDomainMeasure a)
          (fun p q ↦ extendedAiryKernel (x p.1) p.2 (x q.1) q.2)) := Iff.rfl
lemma IsStationaryAiry2.identDistrib_shift {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {𝒜₂ : Ω → ℝ → ℝ} (h𝒜 : IsStationaryAiry2 μ 𝒜₂) (m : ℕ) (x : Fin m → ℝ) (c : ℝ) :
    IdentDistrib (fun ω i ↦ 𝒜₂ ω (x i + c)) (fun ω i ↦ 𝒜₂ ω (x i)) μ μ := h𝒜.2.2.2.1 m x c
lemma IsStationaryAiry2.measureReal_le_eq_tracyWidomGUECdf {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {𝒜₂ : Ω → ℝ → ℝ} (h𝒜 : IsStationaryAiry2 μ 𝒜₂) (x s : ℝ) :
    μ.real {ω | 𝒜₂ ω x ≤ s} = tracyWidomGUECdf s := h𝒜.2.2.2.2.2.1 x s
/-- No deterministic constant process satisfies `IsStationaryAiry2`. -/
lemma not_isStationaryAiry2_const {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (c : ℝ) :
    ¬ IsStationaryAiry2 μ (fun _ _ ↦ c) := by
  rintro ⟨hprob, _, _, _, hinc, _⟩
  have _ : IsProbabilityMeasure μ := hprob; have h0 := hinc 0 1 (by norm_num); simp at h0

/-- Conjugated Airy evolution group kernel $\exp(x \partial^2 + \frac{t}{3}\partial^3)(u, z)$. -/
noncomputable def kpzAiryEvolutionKernel (t x u z : ℝ) : ℝ :=
  t ^ (-(1 / 3 : ℝ)) * Real.exp (x * (u - z) / t + 2 * x ^ 3 / (3 * t ^ 2)) *
    Real.airyAi (t ^ (-(1 / 3 : ℝ)) * (u - z + x ^ 2 / t))
lemma kpzAiryEvolutionKernel_def (t x u z : ℝ) : kpzAiryEvolutionKernel t x u z =
    t ^ (-(1 / 3 : ℝ)) * Real.exp (x * (u - z) / t + 2 * x ^ 3 / (3 * t ^ 2)) *
      Real.airyAi (t ^ (-(1 / 3 : ℝ)) * (u - z + x ^ 2 / t)) := rfl
/-- Parabolic gauge conjugation of `kpzAiryEvolutionKernel` at $t = 1$ matching the Airy integrand
of `extendedAiryKernel`. -/
theorem kpzAiryEvolutionKernel_gauge_mul_eq (x₁ x₂ ξ₁ ξ₂ w : ℝ) :
    Real.exp ((x₁ * ξ₁ - x₁ ^ 3 / 3) - (x₂ * ξ₂ - x₂ ^ 3 / 3)) *
      (kpzAiryEvolutionKernel 1 (-x₁) (ξ₁ - x₁ ^ 2) (-w) *
        kpzAiryEvolutionKernel 1 x₂ (ξ₂ - x₂ ^ 2) (-w)) =
      Real.exp (w * (x₂ - x₁)) * Real.airyAi (ξ₁ + w) * Real.airyAi (ξ₂ + w) := by
  simp only [kpzAiryEvolutionKernel_def, Real.one_rpow, one_pow, mul_one, one_mul, div_one]
  rw [show ξ₁ - x₁ ^ 2 - -w + (-x₁) ^ 2 = ξ₁ + w by ring,
    show ξ₂ - x₂ ^ 2 - -w + x₂ ^ 2 = ξ₂ + w by ring]
  have hmul : Real.exp ((x₁ * ξ₁ - x₁ ^ 3 / 3) - (x₂ * ξ₂ - x₂ ^ 3 / 3)) *
      Real.exp (-x₁ * (ξ₁ - x₁ ^ 2 - -w) + 2 * (-x₁) ^ 3 / 3) *
      Real.exp (x₂ * (ξ₂ - x₂ ^ 2 - -w) + 2 * x₂ ^ 3 / 3) = Real.exp (w * (x₂ - x₁)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  linear_combination (Real.airyAi (ξ₁ + w) * Real.airyAi (ξ₂ + w)) * hmul
theorem integral_kpzAiryEvolutionKernel_narrowWedge_eq (u v : ℝ) :
    (∫ w in Ioi (0 : ℝ), kpzAiryEvolutionKernel 1 0 u (-w) * kpzAiryEvolutionKernel 1 0 v (-w)) =
      extendedAiryKernel 0 u 0 v := by
  rw [extendedAiryKernel_diag]; congr 1; ext w; simp [kpzAiryEvolutionKernel_def, sub_neg_eq_add]

/-- Canonical standard Brownian bridge on $[0, 1]$ constructed from `brownianBridge 1
gluedWienerProcess` on `stdWienerInfinitePi`. -/
noncomputable def kpzCanonicalBridge (u : ℝ) (ω : ℕ → C(unitInterval, ℝ)) : ℝ :=
  brownianBridge (1 : ℝ≥0) gluedWienerProcess u.toNNReal ω
lemma kpzCanonicalBridge_def (u : ℝ) (ω : ℕ → C(unitInterval, ℝ)) :
    kpzCanonicalBridge u ω = brownianBridge (1 : ℝ≥0) gluedWienerProcess u.toNNReal ω := rfl
@[simp] lemma kpzCanonicalBridge_zero (ω : ℕ → C(unitInterval, ℝ)) :
    kpzCanonicalBridge 0 ω = 0 := by
  rw [kpzCanonicalBridge_def, Real.toNNReal_zero, brownianBridge_of_lt zero_lt_one]
  simp [gluedWienerProcess_zero]
@[simp] lemma kpzCanonicalBridge_one (ω : ℕ → C(unitInterval, ℝ)) :
    kpzCanonicalBridge 1 ω = 0 := by
  rw [kpzCanonicalBridge_def, Real.toNNReal_one, brownianBridge_self]
theorem ae_continuous_kpzCanonicalBridge :
    ∀ᵐ ω ∂stdWienerInfinitePi, Continuous (fun u : ℝ ↦ kpzCanonicalBridge u ω) := by
  filter_upwards [ae_continuous_brownianBridge isBrownianReal_gluedWienerProcess 1] with ω hcont
  rw [show (fun u : ℝ ↦ kpzCanonicalBridge u ω) =
    (fun t : ℝ≥0 ↦ brownianBridge (1 : ℝ≥0) gluedWienerProcess t ω) ∘ Real.toNNReal from
    funext fun u ↦ kpzCanonicalBridge_def u ω]
  exact hcont.comp continuous_real_toNNReal
/-- Diffusivity-$2$ Brownian bridge trajectory on $[d_1, d_2]$ from $(d_1, z_1)$ to $(d_2, z_2)$.
-/
noncomputable def kpzBrownianBridgePath (d₁ d₂ z₁ z₂ : ℝ) (b : ℝ → ℝ) (y : ℝ) : ℝ :=
  z₁ + (y - d₁) / (d₂ - d₁) * (z₂ - z₁) + Real.sqrt (2 * (d₂ - d₁)) * b ((y - d₁) / (d₂ - d₁))
lemma kpzBrownianBridgePath_def (d₁ d₂ z₁ z₂ : ℝ) (b : ℝ → ℝ) (y : ℝ) :
    kpzBrownianBridgePath d₁ d₂ z₁ z₂ b y = z₁ + (y - d₁) / (d₂ - d₁) * (z₂ - z₁) +
      Real.sqrt (2 * (d₂ - d₁)) * b ((y - d₁) / (d₂ - d₁)) := rfl
/-- Matetski–Quastel–Remenik diffusivity-$2$ Brownian hypograph hitting kernel
$P_{d_1, d_2}^{\mathrm{hit}(\mathfrak{h}_0)}(z_1, z_2)$ on $[d_1, d_2]$. -/
noncomputable def kpzBrownianHypographHitKernel (h₀ : UCHeight) (d₁ d₂ z₁ z₂ : ℝ) : ℝ :=
  if d₁ < d₂ then TauCeti.heatKernel (d₂ - d₁) (z₂ - z₁) *
    stdWienerInfinitePi.real {ω | ∃ y ∈ Icc d₁ d₂,
      (kpzBrownianBridgePath d₁ d₂ z₁ z₂ (fun u ↦ kpzCanonicalBridge u ω) y : WithBot ℝ) ≤ h₀.val y}
  else 0
lemma kpzBrownianHypographHitKernel_def (h₀ : UCHeight) (d₁ d₂ z₁ z₂ : ℝ) :
    kpzBrownianHypographHitKernel h₀ d₁ d₂ z₁ z₂ =
      if d₁ < d₂ then TauCeti.heatKernel (d₂ - d₁) (z₂ - z₁) *
        stdWienerInfinitePi.real {ω | ∃ y ∈ Icc d₁ d₂,
          (kpzBrownianBridgePath d₁ d₂ z₁ z₂ (fun u ↦ kpzCanonicalBridge u ω) y : WithBot ℝ) ≤
            h₀.val y} else 0 := rfl
/-- For `narrowWedgeHeight` on $[d_1, d_2]$ with $d_1 < 0 < d_2$, `kpzBrownianHypographHitKernel`
reduces to the diffusivity-$2$ Brownian bridge hitting $(-\infty, 0]$ at the origin. -/
theorem kpzBrownianHypographHitKernel_narrowWedgeHeight {d₁ d₂ : ℝ} (hd₁ : d₁ < 0)
    (hd₂ : 0 < d₂) (z₁ z₂ : ℝ) :
    kpzBrownianHypographHitKernel narrowWedgeHeight d₁ d₂ z₁ z₂ =
      TauCeti.heatKernel (d₂ - d₁) (z₂ - z₁) * stdWienerInfinitePi.real
        {ω | kpzBrownianBridgePath d₁ d₂ z₁ z₂ (fun u ↦ kpzCanonicalBridge u ω) 0 ≤ 0} := by
  simp only [kpzBrownianHypographHitKernel_def, hd₁.trans hd₂, ↓reduceIte]
  congr 2; ext ω; simp only [mem_ofPred]
  refine ⟨fun ⟨y, _, hy⟩ ↦ ?_, fun h0 ↦ ⟨0, ⟨hd₁.le, hd₂.le⟩, ?_⟩⟩
  · by_cases hy0 : y = 0
    · subst hy0; rw [narrowWedgeHeight_val, narrowWedgeUC_zero] at hy
      exact WithBot.coe_le_coe.mp hy
    · rw [narrowWedgeHeight_val, narrowWedgeUC_of_ne hy0] at hy
      exact (WithBot.not_coe_le_bot _ hy).elim
  · rw [narrowWedgeHeight_val, narrowWedgeUC_zero]; exact WithBot.coe_le_coe.mpr h0
/-- Truncated $[-L, L]$ Brownian-scattering Airy integral
$\mathcal{S}_{t, -L - x_1} P_{-L, L}^{\mathrm{hit}(\mathfrak{h}_0)}
\mathcal{S}_{t, x_2 - L}^*(u, v)$. -/
noncomputable def kpzBrownianScatteringTruncated (h₀ : UCHeight) (t L x₁ x₂ u v : ℝ) : ℝ :=
  ∫ z₁ : ℝ, ∫ z₂ : ℝ, kpzAiryEvolutionKernel t (-L - x₁) u z₁ *
    kpzBrownianHypographHitKernel h₀ (-L) L z₁ z₂ * kpzAiryEvolutionKernel t (x₂ - L) v z₂
lemma kpzBrownianScatteringTruncated_def (h₀ : UCHeight) (t L x₁ x₂ u v : ℝ) :
    kpzBrownianScatteringTruncated h₀ t L x₁ x₂ u v =
      ∫ z₁ : ℝ, ∫ z₂ : ℝ, kpzAiryEvolutionKernel t (-L - x₁) u z₁ *
        kpzBrownianHypographHitKernel h₀ (-L) L z₁ z₂ * kpzAiryEvolutionKernel t (x₂ - L) v z₂ :=
  rfl
/-- Matetski–Quastel–Remenik Brownian-scattering extended Airy kernel
$\mathbf{K}_{t, \mathrm{ext}}^{\mathrm{hyp}(\mathfrak{h}_0)}$ on $\{1, \dots, m\} \times
\mathbb{R}$. -/
noncomputable def kpzBrownianScatteringExtKernel (h₀ : UCHeight) (t : ℝ) {m : ℕ}
    (x : Fin m → ℝ) (p q : Fin m × ℝ) : ℝ :=
  limUnder atTop (fun L : ℝ ↦ kpzBrownianScatteringTruncated h₀ t L (x p.1) (x q.1) p.2 q.2) -
    if x p.1 < x q.1 then TauCeti.heatKernel (x q.1 - x p.1) (q.2 - p.2) else 0
lemma kpzBrownianScatteringExtKernel_def (h₀ : UCHeight) (t : ℝ) {m : ℕ}
    (x : Fin m → ℝ) (p q : Fin m × ℝ) : kpzBrownianScatteringExtKernel h₀ t x p q =
      limUnder atTop (fun L : ℝ ↦ kpzBrownianScatteringTruncated h₀ t L (x p.1) (x q.1) p.2 q.2) -
        if x p.1 < x q.1 then TauCeti.heatKernel (x q.1 - x p.1) (q.2 - p.2) else 0 := rfl

/-- Diffusively rescaled initial TASEP height profile
$\mathfrak{h}_0^\varepsilon(x) = \varepsilon^{1/2} h_0(\lfloor 2\varepsilon^{-1} x \rfloor)$. -/
noncomputable def kpzRescaledInitialHeight (ε : ℝ) (h₀ : ℤ → ℤ) (x : ℝ) : WithBot ℝ :=
  ↑(ε ^ (1 / 2 : ℝ) * (h₀ ⌊2 * ε⁻¹ * x⌋ : ℝ))
lemma kpzRescaledInitialHeight_def (ε : ℝ) (h₀ : ℤ → ℤ) (x : ℝ) :
    kpzRescaledInitialHeight ε h₀ x = ↑(ε ^ (1 / 2 : ℝ) * (h₀ ⌊2 * ε⁻¹ * x⌋ : ℝ)) := rfl
/-- $1 : 2 : 3$ KPZ-rescaled TASEP height profile at scale $\varepsilon > 0$. -/
noncomputable def kpzRescaledHeight (ε : ℝ) (h : ℝ → ℤ → ℤ) (t x : ℝ) : WithBot ℝ :=
  ↑(ε ^ (1 / 2 : ℝ) *
    ((h (2 * ε ^ (-(3 / 2 : ℝ)) * t) ⌊2 * ε⁻¹ * x⌋ : ℝ) + ε ^ (-(3 / 2 : ℝ)) * t))
lemma kpzRescaledHeight_def (ε : ℝ) (h : ℝ → ℤ → ℤ) (t x : ℝ) : kpzRescaledHeight ε h t x =
    ↑(ε ^ (1 / 2 : ℝ) *
      ((h (2 * ε ^ (-(3 / 2 : ℝ)) * t) ⌊2 * ε⁻¹ * x⌋ : ℝ) + ε ^ (-(3 / 2 : ℝ)) * t)) := rfl
@[simp] theorem kpzRescaledHeight_zero (ε : ℝ) (h : ℝ → ℤ → ℤ) :
    kpzRescaledHeight ε h 0 = kpzRescaledInitialHeight ε (h 0) := by
  ext x; simp [kpzRescaledHeight_def, kpzRescaledInitialHeight_def]

/-- Step-initial TASEP height profiles `tasepHeightProfile tasepStepInitial` converge in hypograph
along mesh $\varepsilon_n = (n + 1)^{-1} \downarrow 0$ to `narrowWedgeUC`. -/
theorem tendstoInHypograph_kpzRescaledInitialHeight_stepInitial :
    TendstoInHypograph
      (fun n : ℕ ↦ kpzRescaledInitialHeight ((n + 1 : ℝ)⁻¹) (tasepHeightProfile tasepStepInitial))
      narrowWedgeUC := by
  let f : ℕ → ℝ → WithBot ℝ :=
    fun n ↦ kpzRescaledInitialHeight ((n + 1 : ℝ)⁻¹) (tasepHeightProfile tasepStepInitial)
  have h0e : withBotToEReal (narrowWedgeUC 0) = 0 := by
    rw [narrowWedgeUC_zero, withBotToEReal_coe]; rfl
  change TendstoInHypograph f narrowWedgeUC
  rw [tendstoInHypograph_iff]; refine ⟨fun a b _ ↦ ?_, fun a b _ ↦ ?_⟩
  · by_cases h0 : (0 : ℝ) ∈ Icc a b
    · refine (limsup_le_of_le (by isBoundedDefault)
        (Eventually.of_forall fun n ↦ iSup_le fun x ↦ ?_)).trans ((le_of_eq h0e.symm).trans
          (le_iSup (fun x : Icc a b ↦ withBotToEReal (narrowWedgeUC x)) ⟨0, h0⟩))
      simp only [f, kpzRescaledInitialHeight_def, tasepHeightProfile_tasepStepInitial,
        withBotToEReal_coe, Int.cast_neg, Int.cast_abs, EReal.coe_nonpos]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (neg_nonpos.mpr (abs_nonneg _))
    · have hsup : (⨆ x : Icc a b, withBotToEReal (narrowWedgeUC x)) = ⊥ := iSup_eq_bot.mpr
        fun ⟨x, hx⟩ ↦ by simp [narrowWedgeUC_of_ne (fun h ↦ h0 (h ▸ hx))]
      obtain ⟨δ, hδ0, hδ⟩ : ∃ δ > 0, ∀ x ∈ Icc a b, δ ≤ |x| := by
        rcases not_and_or.mp h0 with ha | hb
        · exact ⟨a, not_le.mp ha, fun x hx ↦ hx.1.trans (le_abs_self x)⟩
        · exact ⟨-b, by linarith [not_le.mp hb], fun x hx ↦ by
            rw [abs_of_neg (hx.2.trans_lt (not_le.mp hb))]; linarith [hx.2]⟩
      have hbd_all : ∀ M : ℝ, ∀ᶠ n : ℕ in atTop,
          (⨆ x : Icc a b, withBotToEReal (f n x)) ≤ (M : EReal) := fun M ↦ by
        obtain ⟨N, hN⟩ := exists_nat_gt (((max (-M) 0 + 1) / δ) ^ 2)
        filter_upwards [eventually_ge_atTop N] with n hn; refine iSup_le fun ⟨x, hx⟩ ↦ ?_
        simp only [f, kpzRescaledInitialHeight_def, tasepHeightProfile_tasepStepInitial,
          withBotToEReal_coe, Int.cast_neg, Int.cast_abs, inv_inv, EReal.coe_le_coe_iff]
        have hn1 : (0 : ℝ) < (n + 1 : ℝ) := by positivity
        have hfl : 2 * (n + 1 : ℝ) * δ - 1 ≤ |(⌊2 * (n + 1 : ℝ) * x⌋ : ℝ)| := by
          rcases le_or_gt 0 x with hx0 | hx0
          · have hge := mul_le_mul_of_nonneg_left
              (by simpa [abs_of_nonneg hx0] using hδ x hx) (by positivity : (0 : ℝ) ≤ 2 * (n + 1))
            exact (show 2 * (n + 1 : ℝ) * δ - 1 ≤ (⌊2 * (n + 1 : ℝ) * x⌋ : ℝ) by
              linarith [Int.sub_one_lt_floor (2 * (n + 1 : ℝ) * x)]).trans (le_abs_self _)
          · have := hδ x hx; rw [abs_of_neg hx0] at this
            exact (show 2 * (n + 1 : ℝ) * δ - 1 ≤ -(⌊2 * (n + 1 : ℝ) * x⌋ : ℝ) by
              nlinarith [Int.floor_le (2 * (n + 1 : ℝ) * x)]).trans (neg_le_abs _)
        rw [Real.inv_rpow hn1.le, ← Real.sqrt_eq_rpow]
        have hrt_pos : 0 < Real.sqrt (n + 1) := Real.sqrt_pos.mpr hn1
        have hrt_gt : (max (-M) 0 + 1) / δ < Real.sqrt (n + 1) := by
          rw [← Real.sqrt_sq (by positivity : 0 ≤ (max (-M) 0 + 1) / δ)]
          exact Real.sqrt_lt_sqrt (sq_nonneg _) (hN.trans (by exact_mod_cast Nat.lt_succ_of_le hn))
        have hmul := mul_le_mul_of_nonneg_left hfl (inv_nonneg.mpr hrt_pos.le)
        have hident : (Real.sqrt (n + 1))⁻¹ * (2 * (n + 1 : ℝ) * δ) = 2 * Real.sqrt (n + 1) * δ :=
          by nth_rw 2 [← Real.sq_sqrt hn1.le]; field_simp [hrt_pos.ne']
        have hinv_le : (Real.sqrt (n + 1))⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by linarith))
        have hbd := (div_lt_iff₀ hδ0).mp hrt_gt; linarith [le_max_left (-M) 0, le_max_right (-M) 0]
      have ht : Tendsto (fun n : ℕ ↦ ⨆ x : Icc a b, withBotToEReal (f n x)) atTop (nhds ⊥) := by
        rw [tendsto_order]; refine ⟨fun _ hz ↦ (not_lt_bot hz).elim, fun z hz ↦ ?_⟩
        induction z using EReal.rec with
        | bot => exact (lt_irrefl ⊥ hz).elim
        | top => filter_upwards [hbd_all 0] with n hn using hn.trans_lt (EReal.coe_lt_top 0)
        | coe M => filter_upwards [hbd_all (M - 1)] with n hn using
            hn.trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith))
      rw [hsup, ht.limsup_eq]
  · by_cases h0 : (0 : ℝ) ∈ Ioo a b
    · have hsup : (⨆ x : Ioo a b, withBotToEReal (narrowWedgeUC x)) ≤ 0 := iSup_le fun ⟨x, _⟩ ↦ by
        by_cases hx : x = 0
        · rw [congr_arg narrowWedgeUC hx, h0e]
        · simp [narrowWedgeUC_of_ne hx]
      refine hsup.trans (le_liminf_of_le (by isBoundedDefault) (Eventually.of_forall fun n ↦ ?_))
      have hval0 : withBotToEReal (f n 0) = 0 := by
        rw [show f n 0 = ((0 : ℝ) : WithBot ℝ) by simp [f, kpzRescaledInitialHeight_def],
          withBotToEReal_coe]; rfl
      exact (le_of_eq hval0.symm).trans (le_iSup (fun x : Ioo a b ↦ withBotToEReal (f n x)) ⟨0, h0⟩)
    · rw [iSup_eq_bot.mpr fun ⟨x, hx⟩ ↦ by simp [narrowWedgeUC_of_ne (fun h ↦ h0 (h ▸ hx))]]
      exact bot_le

/-- Uniform convergence on compact time interval $[0, T]$ in the $\mathrm{UC}$ hypograph topology
characterized sequentially via `TendstoInHypograph`. -/
def TendstoUniformlyInHypographOn (G : ℕ → ℝ → ℝ → WithBot ℝ) (H : ℝ → ℝ → WithBot ℝ)
    (T : ℝ) : Prop :=
  ∀ (s : ℕ → ℝ) (t : ℝ), (∀ n, s n ∈ Icc 0 T) → Tendsto s atTop (nhds t) →
    TendstoInHypograph (fun n ↦ G n (s n)) (H t)
@[simp] lemma tendstoUniformlyInHypographOn_iff (G : ℕ → ℝ → ℝ → WithBot ℝ)
    (H : ℝ → ℝ → WithBot ℝ) (T : ℝ) : TendstoUniformlyInHypographOn G H T ↔
      ∀ (s : ℕ → ℝ) (t : ℝ), (∀ n, s n ∈ Icc 0 T) → Tendsto s atTop (nhds t) →
        TendstoInHypograph (fun n ↦ G n (s n)) (H t) := Iff.rfl
theorem TendstoUniformlyInHypographOn.tendstoInHypograph_eval {G : ℕ → ℝ → ℝ → WithBot ℝ}
    {H : ℝ → ℝ → WithBot ℝ} {T t : ℝ} (h : TendstoUniformlyInHypographOn G H T)
    (ht : t ∈ Icc 0 T) : TendstoInHypograph (fun n ↦ G n t) (H t) :=
  h (fun _ ↦ t) t (fun _ ↦ ht) tendsto_const_nhds

/-- Predicate asserting that `frakH` is a time-homogeneous Borel Markov process on `(UCHeight, τ)`
with continuous trajectories on $(0, \infty)$ whose multi-point transition probabilities equal the
Fredholm determinant of `kpzBrownianScatteringExtKernel`. -/
def IsKPZFixedPointProcess (τ : TopologicalSpace UCHeight) {Ω : Type u} [MeasurableSpace Ω]
    (μ : Measure Ω) (frakH : UCHeight → ℝ → Ω → UCHeight) : Prop :=
  IsProbabilityMeasure μ ∧ (∀ h₀ ω, frakH h₀ 0 ω = h₀) ∧
    (∀ h₀ ω, @ContinuousOn ℝ UCHeight _ τ (fun t ↦ frakH h₀ t ω) (Ioi 0)) ∧
    (∀ h₀ t, 0 ≤ t → @Measurable Ω UCHeight _ (@borel UCHeight τ) (frakH h₀ t)) ∧
    (∀ (t : ℝ), 0 < t → ∀ E : Set UCHeight, @MeasurableSet UCHeight (@borel UCHeight τ) E →
      @Measurable UCHeight ℝ (@borel UCHeight τ) _ (fun h ↦ μ.real {ω | frakH h t ω ∈ E})) ∧
    (∀ (h₀ : UCHeight) (k : ℕ) (s : Fin k → ℝ) (u t : ℝ),
      (∀ i, 0 ≤ s i ∧ s i ≤ u) → 0 ≤ u → 0 < t →
      ∀ (A : Set (Fin k → UCHeight)),
        @MeasurableSet (Fin k → UCHeight)
          (@MeasurableSpace.pi (Fin k) (fun _ ↦ UCHeight) (fun _ ↦ @borel UCHeight τ)) A →
      ∀ E : Set UCHeight, @MeasurableSet UCHeight (@borel UCHeight τ) E →
        μ.real {ω | (fun i ↦ frakH h₀ (s i) ω) ∈ A ∧ frakH h₀ (u + t) ω ∈ E} =
          ∫ ω' in {ω | (fun i ↦ frakH h₀ (s i) ω) ∈ A},
            μ.real {ω | frakH (frakH h₀ u ω') t ω ∈ E} ∂μ) ∧
    (∀ (h₀ : UCHeight) (s t : ℝ), 0 ≤ s → 0 < t → ∀ (m : ℕ) (x a : Fin m → ℝ),
      μ.real {ω | ∀ i, (frakH h₀ (s + t) ω).val (x i) ≤ (a i : ℝ)} =
        ∫ ω', μ.real {ω | ∀ i, (frakH (frakH h₀ s ω') t ω).val (x i) ≤ (a i : ℝ)} ∂μ) ∧
    ∀ (h₀ : UCHeight) (t : ℝ), 0 < t → ∀ (m : ℕ) (x : Fin m → ℝ), StrictMono x →
      (∀ p q : Fin m × ℝ, ∃ c : ℝ,
        Tendsto (fun L : ℝ ↦ kpzBrownianScatteringTruncated h₀ t L (x p.1) (x q.1) p.2 q.2)
          atTop (nhds c)) ∧
      ∀ a : Fin m → ℝ, μ.real {ω | ∀ i, (frakH h₀ t ω).val (x i) ≤ (a i : ℝ)} =
        fredholmDet (kpzFredholmDomainMeasure a) (kpzBrownianScatteringExtKernel h₀ t x)

/-- Distributional stationarity of two-sided diffusivity-$2$ Brownian motion with drift $\rho$
under the KPZ fixed point modulo origin height shift, with `IndepFun` between $B_0$ and `frakH`. -/
def HasKPZBrownianStationarity (τ : TopologicalSpace UCHeight) {Ω : Type u}
    [MeasurableSpace Ω] (μ : Measure Ω) (frakH : UCHeight → ℝ → Ω → UCHeight) : Prop :=
  ∀ ρ : ℝ, ∃ (B : ℝ → Ω → ℝ) (B₀ : Ω → UCHeight) (H_B : ℝ → ℝ → Ω → ℝ),
    IsTwoSidedBrownian μ B ∧ @Measurable Ω UCHeight _ (@borel UCHeight τ) B₀ ∧
    @IndepFun Ω UCHeight (UCHeight → ℝ → UCHeight) _ (@borel UCHeight τ)
      (@MeasurableSpace.pi UCHeight (fun _ ↦ ℝ → UCHeight)
        (fun _ ↦ @MeasurableSpace.pi ℝ (fun _ ↦ UCHeight) (fun _ ↦ @borel UCHeight τ)))
      B₀ (fun ω h₀ t ↦ frakH h₀ t ω) μ ∧
    (∀ᵐ ω ∂μ, ∀ x, (B₀ ω).val x = ↑(Real.sqrt 2 * B x ω + ρ * x)) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ᵐ ω ∂μ, ∀ x, (frakH (B₀ ω) t ω).val x = ↑(H_B t x ω)) ∧
    ∀ (t : ℝ), 0 ≤ t → ∀ (k : ℕ) (x : Fin k → ℝ),
      IdentDistrib (fun ω i ↦ H_B t (x i) ω - H_B t 0 ω)
        (fun ω i ↦ Real.sqrt 2 * B (x i) ω + ρ * x i) μ μ

/-- $1 : 2 : 3$ KPZ scaling limit of right-finite TASEP height profiles `kpzRescaledHeight` on
compact time intervals $[0, T]$ in $(\mathrm{UC}, \tau)$ (`TendstoUniformlyInHypographOn`). -/
def HasKPZCompactTimeScalingLimit (τ : TopologicalSpace UCHeight) {Ω : Type u}
    [MeasurableSpace Ω] (μ : Measure Ω) (frakH : UCHeight → ℝ → Ω → UCHeight) : Prop :=
  ∀ (ε : ℕ → ℝ) (h₀ : ℕ → ℤ → ℤ) (h_init : UCHeight),
    (∀ n, 0 < ε n) → Tendsto ε atTop (nhds 0) →
    TendstoInHypograph (fun n ↦ kpzRescaledInitialHeight (ε n) (h₀ n)) h_init.val →
    (∃ C : ℝ, 0 < C ∧ ∀ n x,
      kpzRescaledInitialHeight (ε n) (h₀ n) x ≤ ((C * (1 + |x|) : ℝ) : WithBot ℝ)) →
    ∀ (Ω_n : ℕ → Type u) (mΩ_n : ∀ n, MeasurableSpace (Ω_n n))
      (μ_n : ∀ n, @Measure (Ω_n n) (mΩ_n n)) (η : ∀ n, ℝ → Ω_n n → ℤ → ℕ),
      (∀ n, @IsTASEPProcess (Ω_n n) (mΩ_n n) (μ_n n) (η n)) →
      (∀ n ω, IsRightFiniteConfig (η n 0 ω)) →
      (∀ n, ∀ t : ℝ, 0 ≤ t → ∀ᵐ ω ∂(μ_n n), IsRightFiniteConfig (η n t ω)) →
      (∀ n ω x, tasepHeightProfile (η n 0 ω) x = h₀ n x) →
      (∀ {T : ℝ}, 0 < T →
        ∃ (Ω_c : Type u) (mΩ_c : MeasurableSpace Ω_c) (μ_c : @Measure Ω_c mΩ_c)
          (η_c : ℕ → ℝ → Ω_c → ℤ → ℕ) (H_c : ℝ → Ω_c → UCHeight),
          @IsProbabilityMeasure Ω_c mΩ_c μ_c ∧
          (∀ n, ∀ᵐ ω ∂μ_c, ∀ u : ℝ, 0 ≤ u → IsRightFiniteConfig (η_c n u ω)) ∧
          (∀ (n k : ℕ) (s : Fin k → ℝ) (y : Fin k → ℤ), (∀ i, 0 ≤ s i) →
            @IdentDistrib Ω_c (Ω_n n) (Fin k → ℕ) mΩ_c (mΩ_n n) _
              (fun ω i ↦ η_c n (s i) ω (y i)) (fun ω i ↦ η n (s i) ω (y i)) μ_c (μ_n n)) ∧
          (∀ (k : ℕ) (s : Fin k → ℝ), (∀ i, s i ∈ Icc 0 T) →
            @IdentDistrib Ω_c Ω (Fin k → UCHeight) mΩ_c _
              (@MeasurableSpace.pi (Fin k) (fun _ ↦ UCHeight) (fun _ ↦ @borel UCHeight τ))
              (fun ω i ↦ H_c (s i) ω) (fun ω i ↦ frakH h_init (s i) ω) μ_c μ) ∧
          ∀ᵐ ω ∂μ_c, TendstoUniformlyInHypographOn
            (fun n s ↦ kpzRescaledHeight (ε n) (fun u y ↦ tasepHeightProfile (η_c n u ω) y) s)
            (fun s ↦ (H_c s ω).val) T) ∧
      ∀ (t : ℝ), 0 < t → ∀ (m : ℕ) (x a : Fin m → ℝ),
        (∀ i, ContinuousAt (fun b : ℝ ↦
          μ.real {ω | (frakH h_init t ω).val (x i) ≤ (b : ℝ)}) (a i)) →
        Tendsto (fun n : ℕ ↦ (@Measure.real (Ω_n n) (mΩ_n n) (μ_n n)) {ω | ∀ i,
          kpzRescaledHeight (ε n) (fun s y ↦ tasepHeightProfile (η n s ω) y)
            t (x i) ≤ (a i : ℝ)})
          atTop (nhds (μ.real {ω | ∀ i, (frakH h_init t ω).val (x i) ≤ (a i : ℝ)}))

/-- Full Matetski–Quastel–Remenik KPZ fixed-point universality specification on `UCHeight`. -/
def IsKPZFixedPointUniversal (τ : TopologicalSpace UCHeight) {Ω : Type u} [MeasurableSpace Ω]
    (μ : Measure Ω) (frakH : UCHeight → ℝ → Ω → UCHeight) : Prop :=
  IsUCHypographTopology τ ∧ IsKPZFixedPointProcess τ μ frakH ∧
    (∀ (Ω' : Type u) (mΩ' : MeasurableSpace Ω') (μ' : @Measure Ω' mΩ')
      (frakH' : UCHeight → ℝ → Ω' → UCHeight),
      @IsKPZFixedPointProcess τ Ω' mΩ' μ' frakH' →
      (∀ (h₀ : UCHeight) (t : ℝ), 0 ≤ t →
        @Measure.map Ω UCHeight _ (@borel UCHeight τ) (frakH h₀ t) μ =
          @Measure.map Ω' UCHeight mΩ' (@borel UCHeight τ) (frakH' h₀ t) μ') ∧
      ∀ (h₀ : UCHeight) (k : ℕ) (t : Fin k → ℝ), (∀ i, 0 ≤ t i) →
        @IdentDistrib Ω Ω' (Fin k → UCHeight) _ mΩ'
          (@MeasurableSpace.pi (Fin k) (fun _ ↦ UCHeight) (fun _ ↦ @borel UCHeight τ))
          (fun ω i ↦ frakH h₀ (t i) ω) (fun ω' i ↦ frakH' h₀ (t i) ω') μ μ') ∧
    (∀ (α : ℝ) (hα : 0 < α) (h₀ : UCHeight) (k : ℕ) (t : Fin k → ℝ), (∀ i, 0 ≤ t i) →
      @IdentDistrib Ω Ω (Fin k → UCHeight) _ _
        (@MeasurableSpace.pi (Fin k) (fun _ ↦ UCHeight) (fun _ ↦ @borel UCHeight τ))
        (fun ω i ↦ kpzHeightScale α hα
          (frakH (kpzHeightScale α⁻¹ (inv_pos.mpr hα) h₀) (α ^ 3 * t i) ω))
        (fun ω i ↦ frakH h₀ (t i) ω) μ μ ∧
      ∀ y : Fin k → ℝ,
        IdentDistrib
          (fun ω i ↦ withBotToEReal
            ((kpzHeightScale α hα
              (frakH (kpzHeightScale α⁻¹ (inv_pos.mpr hα) h₀) (α ^ 3 * t i) ω)).val (y i)))
          (fun ω i ↦ withBotToEReal ((frakH h₀ (t i) ω).val (y i))) μ μ) ∧
    HasKPZBrownianStationarity τ μ frakH ∧ HasKPZCompactTimeScalingLimit τ μ frakH ∧
    ∃ 𝒜₂ : Ω → ℝ → ℝ, IsStationaryAiry2 μ 𝒜₂ ∧
      ∀ ω y, (frakH narrowWedgeHeight 1 ω).val y = ↑(𝒜₂ ω y - y ^ 2)

section
variable {τ : TopologicalSpace UCHeight} {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
  {frakH : UCHeight → ℝ → Ω → UCHeight}

lemma IsKPZFixedPointProcess.isProbabilityMeasure (h : IsKPZFixedPointProcess τ μ frakH) :
    IsProbabilityMeasure μ := h.1
lemma IsKPZFixedPointProcess.eval_zero (h : IsKPZFixedPointProcess τ μ frakH) (h₀ : UCHeight)
    (ω : Ω) : frakH h₀ 0 ω = h₀ := h.2.1 h₀ ω
lemma IsKPZFixedPointProcess.measurable_eval (h : IsKPZFixedPointProcess τ μ frakH)
    (h₀ : UCHeight) {t : ℝ} (ht : 0 ≤ t) :
    @Measurable Ω UCHeight _ (@borel UCHeight τ) (frakH h₀ t) :=
  h.2.2.2.1 h₀ t ht
lemma IsKPZFixedPointProcess.measurable_transitionProb (h : IsKPZFixedPointProcess τ μ frakH)
    {t : ℝ} (ht : 0 < t) {E : Set UCHeight}
    (hE : @MeasurableSet UCHeight (@borel UCHeight τ) E) :
    @Measurable UCHeight ℝ (@borel UCHeight τ) _ (fun h' ↦ μ.real {ω | frakH h' t ω ∈ E}) :=
  h.2.2.2.2.1 t ht E hE
lemma IsKPZFixedPointProcess.markov_property (h : IsKPZFixedPointProcess τ μ frakH)
    (h₀ : UCHeight) (k : ℕ) (s : Fin k → ℝ) (u t : ℝ)
    (hs : ∀ i, 0 ≤ s i ∧ s i ≤ u) (hu : 0 ≤ u) (ht : 0 < t)
    {A : Set (Fin k → UCHeight)}
    (hA : @MeasurableSet (Fin k → UCHeight)
      (@MeasurableSpace.pi (Fin k) (fun _ ↦ UCHeight) (fun _ ↦ @borel UCHeight τ)) A)
    {E : Set UCHeight} (hE : @MeasurableSet UCHeight (@borel UCHeight τ) E) :
    μ.real {ω | (fun i ↦ frakH h₀ (s i) ω) ∈ A ∧ frakH h₀ (u + t) ω ∈ E} =
      ∫ ω' in {ω | (fun i ↦ frakH h₀ (s i) ω) ∈ A},
        μ.real {ω | frakH (frakH h₀ u ω') t ω ∈ E} ∂μ :=
  h.2.2.2.2.2.1 h₀ k s u t hs hu ht A hA E hE
lemma IsKPZFixedPointProcess.chapmanKolmogorov (h : IsKPZFixedPointProcess τ μ frakH)
    (h₀ : UCHeight) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) {E : Set UCHeight}
    (hE : @MeasurableSet UCHeight (@borel UCHeight τ) E) :
    μ.real {ω | frakH h₀ (s + t) ω ∈ E} =
      ∫ ω', μ.real {ω | frakH (frakH h₀ s ω') t ω ∈ E} ∂μ := by
  simpa only [mem_univ, true_and, ofPred_true, Measure.restrict_univ] using
    h.markov_property h₀ 0 Fin.elim0 s t (fun i ↦ i.elim0) hs ht
      (@MeasurableSet.univ _ (@MeasurableSpace.pi (Fin 0) (fun _ ↦ UCHeight)
        (fun _ ↦ @borel UCHeight τ))) hE
lemma IsKPZFixedPointProcess.measureReal_le_eq_fredholmDet (h : IsKPZFixedPointProcess τ μ frakH)
    (h₀ : UCHeight) {t : ℝ} (ht : 0 < t) {m : ℕ} {x : Fin m → ℝ} (hx : StrictMono x)
    (a : Fin m → ℝ) : μ.real {ω | ∀ i, (frakH h₀ t ω).val (x i) ≤ (a i : ℝ)} =
      fredholmDet (kpzFredholmDomainMeasure a) (kpzBrownianScatteringExtKernel h₀ t x) :=
  (h.2.2.2.2.2.2.2 h₀ t ht m x hx).2 a
lemma IsKPZFixedPointUniversal.isUCHypographTopology (h : IsKPZFixedPointUniversal τ μ frakH) :
    IsUCHypographTopology τ := h.1
lemma IsKPZFixedPointUniversal.isKPZFixedPointProcess (h : IsKPZFixedPointUniversal τ μ frakH) :
    IsKPZFixedPointProcess τ μ frakH := h.2.1
lemma IsKPZFixedPointUniversal.hasKPZBrownianStationarity
    (h : IsKPZFixedPointUniversal τ μ frakH) : HasKPZBrownianStationarity τ μ frakH := h.2.2.2.2.1
lemma IsKPZFixedPointUniversal.hasKPZCompactTimeScalingLimit
    (h : IsKPZFixedPointUniversal τ μ frakH) : HasKPZCompactTimeScalingLimit τ μ frakH :=
  h.2.2.2.2.2.1
lemma IsKPZFixedPointUniversal.identDistrib_scale_eval (h : IsKPZFixedPointUniversal τ μ frakH)
    (α : ℝ) (hα : 0 < α) (h₀ : UCHeight) (k : ℕ) (t y : Fin k → ℝ) (ht : ∀ i, 0 ≤ t i) :
    IdentDistrib
      (fun ω i ↦ withBotToEReal
        ((kpzHeightScale α hα
          (frakH (kpzHeightScale α⁻¹ (inv_pos.mpr hα) h₀) (α ^ 3 * t i) ω)).val (y i)))
      (fun ω i ↦ withBotToEReal ((frakH h₀ (t i) ω).val (y i))) μ μ :=
  (h.2.2.2.1 α hα h₀ k t ht).2 y
lemma IsKPZFixedPointUniversal.exists_stationaryAiry2 (h : IsKPZFixedPointUniversal τ μ frakH) :
    ∃ 𝒜₂ : Ω → ℝ → ℝ, IsStationaryAiry2 μ 𝒜₂ ∧
      ∀ ω y, (frakH narrowWedgeHeight 1 ω).val y = ↑(𝒜₂ ω y - y ^ 2) := h.2.2.2.2.2.2

end

/-- A height-ignoring constant evolution fails `IsKPZFixedPointProcess` on any nonempty space. -/
lemma not_isKPZFixedPointProcess_const (τ : TopologicalSpace UCHeight) {Ω : Type u} [Nonempty Ω]
    [MeasurableSpace Ω] (μ : Measure Ω) :
    ¬ IsKPZFixedPointProcess τ μ (fun _ _ _ ↦ narrowWedgeHeight) := fun h ↦
  narrowWedgeHeight_ne_flatHeight (h.eval_zero flatHeight (Classical.arbitrary Ω))

end BrownianAiryAndScattering

end ProbabilityTheory
