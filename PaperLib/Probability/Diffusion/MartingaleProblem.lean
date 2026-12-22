module

public import PaperLib.Probability.Diffusion.Generator
public import Mathlib.Topology.Order.Cadlag
public import TauCeti.Probability.BrownianMotion.Filtered

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Probability.BrownianMotion.Martingale
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Basic
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Linear
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Multivariate
import TauCeti.Probability.Independence.CondExp
import TauCeti.Probability.Martingale.Basic
import TauCeti.Probability.Process.Progressive
import TauCeti.Probability.Process.TimeAverage

/-!
# The Stroock–Varadhan Martingale Problem, Dynkin's Formula, and Brownian Realizations

This module formalizes the Stroock–Varadhan martingale problem on filtered measure spaces,
Dynkin's pathwise, conditional, and expectation formulas, harmonic/subharmonic/superharmonic
martingale comparison principles, quadratic carré du champ compensators, state-space intertwining
functoriality, and constant-coefficient and pure Brownian realizations with separating non-examples.

## Main declarations

* `ProbabilityTheory.dynkinProcess`, `ProbabilityTheory.IsMartingaleProblemSolution`,
  `ProbabilityTheory.intervalIntegrable_zero_coe_iff_integrableOn_Icc`,
  `ProbabilityTheory.isMartingaleProblemSolution_iff_integrableOn_Icc`.
* `ProbabilityTheory.dynkinProcess_sub`, `ProbabilityTheory.dynkinProcess_sq_eq`,
  `ProbabilityTheory.dynkinProcess_sq_eq_of_eq_zero`,
  `ProbabilityTheory.IsMartingaleProblemSolution.condExp_dynkinProcess_sub`,
  `ProbabilityTheory.IsMartingaleProblemSolution.integrable_intervalIntegral`,
  `ProbabilityTheory.IsMartingaleProblemSolution.integral_comp_sub_eq`,
  `ProbabilityTheory.IsMartingaleProblemSolution.martingale_comp_of_eq_zero`,
  `ProbabilityTheory.IsMartingaleProblemSolution.submartingale_comp_of_nonneg`,
  `ProbabilityTheory.IsMartingaleProblemSolution.supermartingale_comp_of_nonpos`,
  `ProbabilityTheory.IsMartingaleProblemSolution.martingale_dynkinProcess_sq`,
  `ProbabilityTheory.IsMartingaleProblemSolution.martingale_sq_sub_carreDuChamp`,
  `ProbabilityTheory.IsMartingaleProblemSolution.map`.
* `ProbabilityTheory.IsContDiffOneBounded`, `ProbabilityTheory.IsContDiffTwoBounded`,
  `ProbabilityTheory.isContDiffOneBounded_sin`, `ProbabilityTheory.isContDiffTwoBounded_sin`,
  `ProbabilityTheory.isContDiffTwoBounded_cos`, `ProbabilityTheory.not_isContDiffOneBounded_id`,
  `ProbabilityTheory.not_isContDiffTwoBounded_id`,
  `ProbabilityTheory.isMartingaleProblemSolution_affine_preBrownian`,
  `ProbabilityTheory.isMartingaleProblemSolution_preBrownian`,
  `ProbabilityTheory.isMartingaleProblemSolution_preBrownian_of_isRightContinuous`,
  `ProbabilityTheory.isMartingaleProblemSolution_preBrownian_of_continuous`,
  `ProbabilityTheory.isMartingaleProblemSolution_preBrownian_quadratic`,
  `ProbabilityTheory.not_isMartingaleProblemSolution_drift_laplacian`,
  `ProbabilityTheory.not_isMartingaleProblemSolution_preBrownian_drift_laplacian`,
  `ProbabilityTheory.exists_isMartingaleProblemSolution_gaussianReal`.
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory Filter Set Real
open scoped ENNReal NNReal Topology

section DynkinMartingaleProblem

/-- Equivalence between `IntervalIntegrable` on `0..(t : ℝ)` and Lebesgue `IntegrableOn` on
`Set.Icc 0 (t : ℝ)` for a real-valued function and horizon `t : ℝ≥0`. -/
lemma intervalIntegrable_zero_coe_iff_integrableOn_Icc (g : ℝ → ℝ) (t : ℝ≥0) :
    IntervalIntegrable g volume 0 (t : ℝ) ↔ IntegrableOn g (Icc 0 (t : ℝ)) volume :=
  intervalIntegrable_iff_integrableOn_Icc_of_le t.coe_nonneg

/-- For an operator $L : (E \to \mathbb{R}) \to E \to \mathbb{R}$, a process
$X : \mathbb{R}_{\ge 0} \to \Omega \to E$, and an observable $f : E \to \mathbb{R}$, the Dynkin
compensated process is $M_t^f(\omega) = f(X_t(\omega)) - f(X_0(\omega)) -
\int_0^t (L f)(X_s(\omega))\,\mathrm{d}s$. -/
noncomputable def dynkinProcess {E Ω : Type*} (L : (E → ℝ) → E → ℝ) (X : ℝ≥0 → Ω → E)
    (f : E → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  f (X t ω) - f (X 0 ω) - ∫ s in (0 : ℝ)..(t : ℝ), L f (X s.toNNReal ω)

/-- Definitional function equality for `ProbabilityTheory.dynkinProcess`. -/
lemma dynkinProcess_def {E Ω : Type*} (L : (E → ℝ) → E → ℝ) (X : ℝ≥0 → Ω → E) (f : E → ℝ) :
    dynkinProcess L X f = fun t ω ↦
      f (X t ω) - f (X 0 ω) - ∫ s in (0 : ℝ)..(t : ℝ), L f (X s.toNNReal ω) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.dynkinProcess`. -/
@[simp, grind =]
lemma dynkinProcess_apply {E Ω : Type*} (L : (E → ℝ) → E → ℝ) (X : ℝ≥0 → Ω → E)
    (f : E → ℝ) (t : ℝ≥0) (ω : Ω) : dynkinProcess L X f t ω =
      f (X t ω) - f (X 0 ω) - ∫ s in (0 : ℝ)..(t : ℝ), L f (X s.toNNReal ω) := rfl

/-- At time $t = 0$, the Dynkin compensated process vanishes identically. -/
lemma dynkinProcess_zero {E Ω : Type*} (L : (E → ℝ) → E → ℝ) (X : ℝ≥0 → Ω → E)
    (f : E → ℝ) (ω : Ω) : dynkinProcess L X f 0 ω = 0 := by simp [dynkinProcess_apply]

/-- When $L f = 0$, the Dynkin compensated process reduces to the increment
$f(X_t(\omega)) - f(X_0(\omega))$. -/
lemma dynkinProcess_of_eq_zero {E Ω : Type*} {L : (E → ℝ) → E → ℝ} (X : ℝ≥0 → Ω → E)
    {f : E → ℝ} (hf : L f = 0) (t : ℝ≥0) (ω : Ω) :
    dynkinProcess L X f t ω = f (X t ω) - f (X 0 ω) := by simp [dynkinProcess_apply, hf]

/-- A process $X : \mathbb{R}_{\ge 0} \to \Omega \to E$ solves the Stroock–Varadhan martingale
problem for $(L, \mathcal{D})$ relative to $\mathcal{F}$ under $P$ if for every $f \in \mathcal{D}$,
for each $t \ge 0$ and $P$-almost every $\omega$ the trajectory $s \mapsto (L f)(X_s(\omega))$ is
interval-integrable on $[0, t]$, and $M^f$ is an $\mathcal{F}$-martingale under $P$. -/
def IsMartingaleProblemSolution {E Ω : Type*} {mΩ : MeasurableSpace Ω}
    (L : (E → ℝ) → E → ℝ) (𝒟 : Set (E → ℝ)) (ℱ : Filtration ℝ≥0 mΩ)
    (X : ℝ≥0 → Ω → E) (P : Measure Ω) : Prop :=
  ∀ ⦃f : E → ℝ⦄, f ∈ 𝒟 →
    (∀ t : ℝ≥0, ∀ᵐ ω ∂P, IntervalIntegrable (fun s : ℝ ↦ L f (X s.toNNReal ω)) volume 0 (t : ℝ)) ∧
      Martingale (dynkinProcess L X f) ℱ P

/-- Logical characterization of `ProbabilityTheory.IsMartingaleProblemSolution` via pathwise
interval-integrability and the martingale property of `ProbabilityTheory.dynkinProcess`. -/
@[simp, grind =]
lemma isMartingaleProblemSolution_iff {E Ω : Type*} {mΩ : MeasurableSpace Ω}
    {L : (E → ℝ) → E → ℝ} {𝒟 : Set (E → ℝ)} {ℱ : Filtration ℝ≥0 mΩ}
    {X : ℝ≥0 → Ω → E} {P : Measure Ω} : IsMartingaleProblemSolution L 𝒟 ℱ X P ↔
    ∀ ⦃f : E → ℝ⦄, f ∈ 𝒟 →
      (∀ t : ℝ≥0, ∀ᵐ ω ∂P, IntervalIntegrable (fun s : ℝ ↦ L f (X s.toNNReal ω)) volume 0 (t : ℝ)) ∧
        Martingale (dynkinProcess L X f) ℱ P := Iff.rfl

/-- Reformulation of `ProbabilityTheory.IsMartingaleProblemSolution` via Lebesgue `IntegrableOn`
on `Set.Icc 0 (t : ℝ)`. -/
lemma isMartingaleProblemSolution_iff_integrableOn_Icc {E Ω : Type*} {mΩ : MeasurableSpace Ω}
    {L : (E → ℝ) → E → ℝ} {𝒟 : Set (E → ℝ)} {ℱ : Filtration ℝ≥0 mΩ}
    {X : ℝ≥0 → Ω → E} {P : Measure Ω} : IsMartingaleProblemSolution L 𝒟 ℱ X P ↔
    ∀ ⦃f : E → ℝ⦄, f ∈ 𝒟 →
      (∀ t : ℝ≥0, ∀ᵐ ω ∂P,
        IntegrableOn (fun s : ℝ ↦ L f (X s.toNNReal ω)) (Icc 0 (t : ℝ)) volume) ∧
        Martingale (dynkinProcess L X f) ℱ P := by
  simp_rw [isMartingaleProblemSolution_iff, intervalIntegrable_zero_coe_iff_integrableOn_Icc]

namespace IsMartingaleProblemSolution

variable {E Ω : Type*} {mΩ : MeasurableSpace Ω} {L L₁ L₂ : (E → ℝ) → E → ℝ}
  {𝒟 𝒟₁ 𝒟₂ : Set (E → ℝ)} {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → E} {P : Measure Ω}

/-- Extracts almost-sure interval integrability of $s \mapsto (L f)(X_s(\omega))$ on $[0, t]$ from
a martingale-problem solution. -/
lemma intervalIntegrable (hX : IsMartingaleProblemSolution L 𝒟 ℱ X P) {f : E → ℝ} (hf : f ∈ 𝒟)
    (t : ℝ≥0) : ∀ᵐ ω ∂P, IntervalIntegrable (fun s : ℝ ↦ L f (X s.toNNReal ω)) volume 0 (t : ℝ) :=
  (hX hf).1 t

/-- Extracts almost-sure `IntegrableOn` of $s \mapsto (L f)(X_s(\omega))$ on $[0, t]$ from a
martingale-problem solution. -/
lemma integrableOn_Icc (hX : IsMartingaleProblemSolution L 𝒟 ℱ X P) {f : E → ℝ} (hf : f ∈ 𝒟)
    (t : ℝ≥0) : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ L f (X s.toNNReal ω)) (Icc 0 (t : ℝ)) volume :=
  (hX.intervalIntegrable hf t).mono fun _ hω ↦
    (intervalIntegrable_zero_coe_iff_integrableOn_Icc _ t).mp hω

/-- Extracts the $\mathcal{F}$-martingale property of the Dynkin compensated process $M^f$ from a
martingale-problem solution. -/
lemma martingale_dynkinProcess (hX : IsMartingaleProblemSolution L 𝒟 ℱ X P) {f : E → ℝ}
    (hf : f ∈ 𝒟) : Martingale (dynkinProcess L X f) ℱ P := (hX hf).2

/-- Antitonicity of `ProbabilityTheory.IsMartingaleProblemSolution` under shrinking the test domain
$\mathcal{D}_1 \subseteq \mathcal{D}_2$. -/
lemma mono (hX : IsMartingaleProblemSolution L 𝒟₂ ℱ X P) (h𝒟 : 𝒟₁ ⊆ 𝒟₂) :
    IsMartingaleProblemSolution L 𝒟₁ ℱ X P := fun _ hf ↦ hX (h𝒟 hf)

/-- Congruence of `ProbabilityTheory.IsMartingaleProblemSolution` under replacing the operator by
one agreeing on all observables in $\mathcal{D}$. -/
lemma congr_op (hX : IsMartingaleProblemSolution L₁ 𝒟 ℱ X P) (hL : ∀ f ∈ 𝒟, L₁ f = L₂ f) :
    IsMartingaleProblemSolution L₂ 𝒟 ℱ X P := fun f hf ↦ by
  have heq : dynkinProcess L₁ X f = dynkinProcess L₂ X f :=
    funext₂ fun _ _ ↦ by simp [dynkinProcess_apply, hL f hf]
  rw [← hL f hf, ← heq]; exact hX hf

end IsMartingaleProblemSolution

/-- Every process vacuously solves the martingale problem on the empty observable domain. -/
lemma isMartingaleProblemSolution_empty {E Ω : Type*} {mΩ : MeasurableSpace Ω}
    (L : (E → ℝ) → E → ℝ) (ℱ : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → E) (P : Measure Ω) :
    IsMartingaleProblemSolution L ∅ ℱ X P := fun _ hf ↦ False.elim hf

end DynkinMartingaleProblem

section DynkinConsequences

/-- Pathwise increment identity for the Dynkin compensated process: when
$u \mapsto (L f)(X_u(\omega))$ is interval-integrable on $[0, s]$ and $[s, t]$,
$M_t^f(\omega) - M_s^f(\omega) = f(X_t(\omega)) - f(X_s(\omega)) -
\int_s^t (L f)(X_u(\omega))\,\mathrm{d}u$. -/
theorem dynkinProcess_sub {E Ω : Type*} (L : (E → ℝ) → E → ℝ) (X : ℝ≥0 → Ω → E)
    (f : E → ℝ) {s t : ℝ≥0} {ω : Ω}
    (hs : IntervalIntegrable (fun u : ℝ ↦ L f (X u.toNNReal ω)) volume 0 (s : ℝ))
    (hst : IntervalIntegrable (fun u : ℝ ↦ L f (X u.toNNReal ω)) volume (s : ℝ) (t : ℝ)) :
    dynkinProcess L X f t ω - dynkinProcess L X f s ω =
      f (X t ω) - f (X s ω) - ∫ u in (s : ℝ)..(t : ℝ), L f (X u.toNNReal ω) := by
  rw [dynkinProcess_apply, dynkinProcess_apply,
    ← intervalIntegral.integral_add_adjacent_intervals hs hst]; ring

namespace IsMartingaleProblemSolution

variable {E Ω : Type*} {mΩ : MeasurableSpace Ω} {L : (E → ℝ) → E → ℝ}
  {𝒟 : Set (E → ℝ)} {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → E} {P : Measure Ω}

/-- Almost-sure Dynkin increment identity for a martingale-problem solution at times $s \le t$. -/
lemma ae_dynkinProcess_sub (hX : IsMartingaleProblemSolution L 𝒟 ℱ X P)
    {f : E → ℝ} (hf : f ∈ 𝒟) {s t : ℝ≥0} (hst : s ≤ t) :
    ∀ᵐ ω ∂P, dynkinProcess L X f t ω - dynkinProcess L X f s ω =
      f (X t ω) - f (X s ω) - ∫ u in (s : ℝ)..(t : ℝ), L f (X u.toNNReal ω) := by
  filter_upwards [hX.integrableOn_Icc hf t] with ω hω
  have hst_coe : (s : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr hst
  exact dynkinProcess_sub L X f
    ((intervalIntegrable_zero_coe_iff_integrableOn_Icc _ s).mpr
      (hω.mono_set (Icc_subset_Icc_right hst_coe)))
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hst_coe).mpr
      (hω.mono_set (Icc_subset_Icc_left s.coe_nonneg)))

/-- Conditional Dynkin identity on a filtered finite measure space: for $f \in \mathcal{D}$ and
$s \le t$, $P[M_t^f - M_s^f \mid \mathcal{F}_s] = 0$ almost everywhere. -/
theorem condExp_dynkinProcess_sub [IsFiniteMeasure P]
    (hX : IsMartingaleProblemSolution L 𝒟 ℱ X P) {f : E → ℝ} (hf : f ∈ 𝒟)
    {s t : ℝ≥0} (hst : s ≤ t) : P[dynkinProcess L X f t - dynkinProcess L X f s | ℱ s] =ᵐ[P] 0 := by
  have hM := hX.martingale_dynkinProcess hf
  have hself := condExp_of_stronglyMeasurable (ℱ.le s) (hM.stronglyMeasurable s) (hM.integrable s)
  filter_upwards [condExp_sub (m := ℱ s) (hM.integrable t) (hM.integrable s),
    hM.condExp_ae_eq hst] with ω h₁ h₂
  rw [h₁, hself, Pi.sub_apply, h₂, sub_self, Pi.zero_apply]

/-- Unconditional vanishing expectation $\int M_t^f\,\mathrm{d}P = 0$ of the Dynkin compensated
process on a filtered finite measure space. -/
lemma integral_dynkinProcess_eq_zero [IsFiniteMeasure P]
    (hX : IsMartingaleProblemSolution L 𝒟 ℱ X P) {f : E → ℝ} (hf : f ∈ 𝒟) (t : ℝ≥0) :
    ∫ ω, dynkinProcess L X f t ω ∂P = 0 := by
  have heq := (hX.martingale_dynkinProcess hf).setIntegral_eq (zero_le (a := t)) MeasurableSet.univ
  simp only [Measure.restrict_univ, dynkinProcess_zero, integral_zero] at heq; exact heq.symm

/-- Integrability of $\omega \mapsto \int_0^t (L f)(X_s(\omega))\,\mathrm{d}s$ whenever
$f \circ X_t$ and $f \circ X_0$ are $P$-integrable. -/
theorem integrable_intervalIntegral (hX : IsMartingaleProblemSolution L 𝒟 ℱ X P)
    {f : E → ℝ} (hf : f ∈ 𝒟) {t : ℝ≥0}
    (hft : Integrable (fun ω ↦ f (X t ω)) P) (hf0 : Integrable (fun ω ↦ f (X 0 ω)) P) :
    Integrable (fun ω ↦ ∫ s in (0 : ℝ)..(t : ℝ), L f (X s.toNNReal ω)) P := by
  rw [show (fun ω ↦ ∫ s in (0 : ℝ)..(t : ℝ), L f (X s.toNNReal ω)) =
    fun ω ↦ (f (X t ω) - f (X 0 ω)) - dynkinProcess L X f t ω from
    funext fun ω ↦ by rw [dynkinProcess_apply]; ring]
  exact (hft.sub hf0).sub ((hX.martingale_dynkinProcess hf).integrable t)

/-- Unconditional Dynkin expectation formula: on a filtered finite measure space, if
$f \in \mathcal{D}$ and $f \circ X_t, f \circ X_0 \in L^1(P)$, then
$\int f(X_t)\,\mathrm{d}P - \int f(X_0)\,\mathrm{d}P =
\int \bigl(\int_0^t (L f)(X_s(\omega))\,\mathrm{d}s\bigr)\,\mathrm{d}P(\omega)$. -/
theorem integral_comp_sub_eq [IsFiniteMeasure P]
    (hX : IsMartingaleProblemSolution L 𝒟 ℱ X P) {f : E → ℝ} (hf : f ∈ 𝒟) {t : ℝ≥0}
    (hft : Integrable (fun ω ↦ f (X t ω)) P) (hf0 : Integrable (fun ω ↦ f (X 0 ω)) P) :
    (∫ ω, f (X t ω) ∂P) - (∫ ω, f (X 0 ω) ∂P) =
      ∫ ω, (∫ s in (0 : ℝ)..(t : ℝ), L f (X s.toNNReal ω)) ∂P := by
  have hint_I := hX.integrable_intervalIntegral hf hft hf0
  have hM0 := hX.integral_dynkinProcess_eq_zero hf t
  have hdiff : Integrable (fun ω ↦ f (X t ω) - f (X 0 ω)) P := hft.sub hf0
  have hsub : ∫ ω, dynkinProcess L X f t ω ∂P =
      ((∫ ω, f (X t ω) ∂P) - (∫ ω, f (X 0 ω) ∂P)) -
        ∫ ω, (∫ s in (0 : ℝ)..(t : ℝ), L f (X s.toNNReal ω)) ∂P :=
    (integral_sub hdiff hint_I).trans (congrArg (· - _) (integral_sub hft hf0))
  linarith

/-- Harmonic martingale principle: if $f \in \mathcal{D}$ satisfies $L f = 0$, $f \circ X$ is
strongly $\mathcal{F}$-adapted, and $f \circ X_0 \in L^1(P)$, then $f \circ X$ is an
$\mathcal{F}$-martingale under $P$. -/
theorem martingale_comp_of_eq_zero [IsFiniteMeasure P]
    (hX : IsMartingaleProblemSolution L 𝒟 ℱ X P) {f : E → ℝ} (hf : f ∈ 𝒟)
    (hadp : StronglyAdapted ℱ (fun t ω ↦ f (X t ω)))
    (hf0 : Integrable (fun ω ↦ f (X 0 ω)) P) (hLf : L f = 0) :
    Martingale (fun t ω ↦ f (X t ω)) ℱ P := by
  refine ((hX.martingale_dynkinProcess hf).add
    (martingale_const_fun ℱ P (hadp 0) hf0)).congr hadp fun t ↦ ae_of_all _ fun ω ↦ ?_
  change dynkinProcess L X f t ω + f (X 0 ω) = f (X t ω)
  rw [dynkinProcess_of_eq_zero X hLf, sub_add_cancel]

/-- Subharmonic submartingale principle: if $f \in \mathcal{D}$ satisfies $0 \le L f$ pointwise,
$f \circ X$ is strongly $\mathcal{F}$-adapted, and $f \circ X_t \in L^1(P)$ for every $t \ge 0$,
then $f \circ X$ is an $\mathcal{F}$-submartingale under $P$. -/
theorem submartingale_comp_of_nonneg [IsFiniteMeasure P]
    (hX : IsMartingaleProblemSolution L 𝒟 ℱ X P) {f : E → ℝ} (hf : f ∈ 𝒟)
    (hadp : StronglyAdapted ℱ (fun t ω ↦ f (X t ω)))
    (hint : ∀ t : ℝ≥0, Integrable (fun ω ↦ f (X t ω)) P) (hLf : ∀ x, 0 ≤ L f x) :
    Submartingale (fun t ω ↦ f (X t ω)) ℱ P := by
  refine submartingale_of_condExp_sub_nonneg hadp hint fun s t hst ↦ ?_
  have hM := hX.martingale_dynkinProcess hf
  have hmono : dynkinProcess L X f t - dynkinProcess L X f s ≤ᵐ[P]
      (fun ω ↦ f (X t ω)) - (fun ω ↦ f (X s ω)) := by
    filter_upwards [hX.ae_dynkinProcess_sub hf hst] with ω hω; simp only [Pi.sub_apply]
    linarith [intervalIntegral.integral_nonneg (μ := volume) (NNReal.coe_le_coe.mpr hst)
      fun u (_ : u ∈ _) ↦ hLf (X u.toNNReal ω)]
  filter_upwards [hX.condExp_dynkinProcess_sub hf hst,
    condExp_mono (m := ℱ s) ((hM.integrable t).sub (hM.integrable s))
      ((hint t).sub (hint s)) hmono] with ω h0 hle
  rw [Pi.zero_apply] at h0 ⊢; linarith

/-- Superharmonic supermartingale principle: if $f \in \mathcal{D}$ satisfies $L f \le 0$ pointwise,
$f \circ X$ is strongly $\mathcal{F}$-adapted, and $f \circ X_t \in L^1(P)$ for every $t \ge 0$,
then $f \circ X$ is an $\mathcal{F}$-supermartingale under $P$. -/
theorem supermartingale_comp_of_nonpos [IsFiniteMeasure P]
    (hX : IsMartingaleProblemSolution L 𝒟 ℱ X P) {f : E → ℝ} (hf : f ∈ 𝒟)
    (hadp : StronglyAdapted ℱ (fun t ω ↦ f (X t ω)))
    (hint : ∀ t : ℝ≥0, Integrable (fun ω ↦ f (X t ω)) P) (hLf : ∀ x, L f x ≤ 0) :
    Supermartingale (fun t ω ↦ f (X t ω)) ℱ P := by
  let Lneg : (E → ℝ) → E → ℝ := fun g x ↦ -L (-g) x
  have hsol_neg : IsMartingaleProblemSolution Lneg {g | -g ∈ 𝒟} ℱ X P := fun g hg ↦
    ⟨fun t ↦ by filter_upwards [hX.intervalIntegrable hg t] with _ hω; exact hω.neg, by
      rw [show dynkinProcess Lneg X g = -dynkinProcess L X (-g) from funext₂ fun t ω ↦ by
        simp only [dynkinProcess_apply, Lneg, Pi.neg_apply, intervalIntegral.integral_neg]; ring]
      exact (hX.martingale_dynkinProcess hg).neg⟩
  simpa [Pi.neg_def] using (hsol_neg.submartingale_comp_of_nonneg (f := -f) (by simp [hf]) hadp.neg
    (fun t ↦ (hint t).neg) (fun x ↦ by simp only [Lneg, neg_neg, neg_nonneg]; exact hLf x)).neg

end IsMartingaleProblemSolution

/-- Quadratic Dynkin compensator formula: for any observable $f : E \to \mathbb{R}$,
$M_t^{f^2}(\omega) = f(X_t(\omega))^2 - f(X_0(\omega))^2 -
2 \int_0^t \bigl(f(X_s(\omega))\,(L f)(X_s(\omega)) +
\Gamma_L(f, f)(X_s(\omega))\bigr)\,\mathrm{d}s$. -/
theorem dynkinProcess_sq_eq {E Ω : Type*} (L : (E → ℝ) → E → ℝ) (X : ℝ≥0 → Ω → E)
    (f : E → ℝ) (t : ℝ≥0) (ω : Ω) :
    dynkinProcess L X (f ^ 2) t ω = f (X t ω) ^ 2 - f (X 0 ω) ^ 2 - 2 * ∫ s in (0 : ℝ)..(t : ℝ),
      (f (X s.toNNReal ω) * L f (X s.toNNReal ω) +
        bilinearCarreDuChamp L f f (X s.toNNReal ω)) := by
  rw [dynkinProcess_apply, Pi.pow_apply, Pi.pow_apply, ← intervalIntegral.integral_const_mul]
  exact congrArg (f (X t ω) ^ 2 - f (X 0 ω) ^ 2 - ·)
    (intervalIntegral.integral_congr fun s _ ↦ by rw [bilinearCarreDuChamp_self_eq]; ring)

/-- Specialization of `ProbabilityTheory.dynkinProcess_sq_eq` when $L f = 0$: the quadratic
compensator reduces to $-2 \int_0^t \Gamma_L(f, f)(X_s(\omega))\,\mathrm{d}s$. -/
lemma dynkinProcess_sq_eq_of_eq_zero {E Ω : Type*} {L : (E → ℝ) → E → ℝ} (X : ℝ≥0 → Ω → E)
    {f : E → ℝ} (hLf : L f = 0) (t : ℝ≥0) (ω : Ω) :
    dynkinProcess L X (f ^ 2) t ω = f (X t ω) ^ 2 - f (X 0 ω) ^ 2 -
      2 * ∫ s in (0 : ℝ)..(t : ℝ), bilinearCarreDuChamp L f f (X s.toNNReal ω) := by
  rw [dynkinProcess_sq_eq]; simp [hLf]

/-- Martingale property of the quadratic Dynkin compensated process $M^{f^2}$ when
$f^2 \in \mathcal{D}$. -/
theorem IsMartingaleProblemSolution.martingale_dynkinProcess_sq
    {E Ω : Type*} {mΩ : MeasurableSpace Ω} {L : (E → ℝ) → E → ℝ}
    {𝒟 : Set (E → ℝ)} {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → E} {P : Measure Ω}
    (hX : IsMartingaleProblemSolution L 𝒟 ℱ X P) {f : E → ℝ} (hf2 : f ^ 2 ∈ 𝒟) :
    Martingale (dynkinProcess L X (f ^ 2)) ℱ P := hX.martingale_dynkinProcess hf2

/-- Martingale property of the explicitly compensated square process
$f(X_t)^2 - f(X_0)^2 - 2\int_0^t (f(X_s)(L f)(X_s) + \Gamma_L(f, f)(X_s))\,\mathrm{d}s$ for
$f^2 \in \mathcal{D}$. -/
theorem IsMartingaleProblemSolution.martingale_sq_sub_carreDuChamp
    {E Ω : Type*} {mΩ : MeasurableSpace Ω} {L : (E → ℝ) → E → ℝ}
    {𝒟 : Set (E → ℝ)} {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → E} {P : Measure Ω}
    (hX : IsMartingaleProblemSolution L 𝒟 ℱ X P) {f : E → ℝ} (hf2 : f ^ 2 ∈ 𝒟) :
    Martingale (fun t ω ↦ f (X t ω) ^ 2 - f (X 0 ω) ^ 2 - 2 * ∫ s in (0 : ℝ)..(t : ℝ),
      (f (X s.toNNReal ω) * L f (X s.toNNReal ω) +
        bilinearCarreDuChamp L f f (X s.toNNReal ω))) ℱ P := by
  rw [show (fun t ω ↦ f (X t ω) ^ 2 - f (X 0 ω) ^ 2 - 2 * ∫ s in (0 : ℝ)..(t : ℝ),
      (f (X s.toNNReal ω) * L f (X s.toNNReal ω) +
        bilinearCarreDuChamp L f f (X s.toNNReal ω))) = dynkinProcess L X (f ^ 2) from
    funext₂ fun t ω ↦ (dynkinProcess_sq_eq L X f t ω).symm]
  exact hX.martingale_dynkinProcess hf2

/-- State-space intertwining functoriality for the Stroock–Varadhan martingale problem: if
$\Phi : E_1 \to E_2$ satisfies $g \circ \Phi \in \mathcal{D}_1$ and
$L_1(g \circ \Phi) = (L_2 g) \circ \Phi$ for every $g \in \mathcal{D}_2$, then pushing a
solution $X$ of $(L_1, \mathcal{D}_1)$ forward along $\Phi$ yields a solution $\Phi \circ X$ of
$(L_2, \mathcal{D}_2)$. -/
theorem IsMartingaleProblemSolution.map {E₁ E₂ Ω : Type*} {mΩ : MeasurableSpace Ω}
    {L₁ : (E₁ → ℝ) → E₁ → ℝ} {L₂ : (E₂ → ℝ) → E₂ → ℝ}
    {𝒟₁ : Set (E₁ → ℝ)} {𝒟₂ : Set (E₂ → ℝ)} {ℱ : Filtration ℝ≥0 mΩ}
    {X : ℝ≥0 → Ω → E₁} {P : Measure Ω}
    (hX : IsMartingaleProblemSolution L₁ 𝒟₁ ℱ X P) (Φ : E₁ → E₂)
    (hdom : ∀ ⦃g : E₂ → ℝ⦄, g ∈ 𝒟₂ → g ∘ Φ ∈ 𝒟₁)
    (hinter : ∀ ⦃g : E₂ → ℝ⦄, g ∈ 𝒟₂ → L₁ (g ∘ Φ) = L₂ g ∘ Φ) :
    IsMartingaleProblemSolution L₂ 𝒟₂ ℱ (fun t ω ↦ Φ (X t ω)) P := fun g hg ↦ by
  have hpt : ∀ s ω, L₂ g (Φ (X s ω)) = L₁ (g ∘ Φ) (X s ω) :=
    fun s ω ↦ (congrFun (hinter hg) (X s ω)).symm
  refine ⟨fun t ↦ ?_, ?_⟩
  · filter_upwards [hX.intervalIntegrable (hdom hg) t] with ω hω
    rwa [show (fun s : ℝ ↦ L₂ g (Φ (X s.toNNReal ω))) =
      fun s : ℝ ↦ L₁ (g ∘ Φ) (X s.toNNReal ω) from funext fun s ↦ hpt s.toNNReal ω]
  · rw [show dynkinProcess L₂ (fun t ω ↦ Φ (X t ω)) g = dynkinProcess L₁ X (g ∘ Φ) from
      funext₂ fun t ω ↦ by simp [dynkinProcess_apply, Function.comp_apply, hpt]]
    exact hX.martingale_dynkinProcess (hdom hg)

end DynkinConsequences

section BoundedSmoothDomains

/-- A function $f : \mathbb{R} \to \mathbb{R}$ belongs to $C^1_b(\mathbb{R})$ if
$f \in C^1(\mathbb{R})$ and both $f$ and $f'$ are uniformly bounded on $\mathbb{R}$. -/
def IsContDiffOneBounded (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 f ∧ (∃ C, ∀ x, |f x| ≤ C) ∧ (∃ C, ∀ x, |deriv f x| ≤ C)

/-- Logical characterization of `ProbabilityTheory.IsContDiffOneBounded` as $C^1(\mathbb{R})$
regularity with uniform bounds on $f$ and $f'$. -/
@[simp, grind =]
lemma isContDiffOneBounded_iff {f : ℝ → ℝ} : IsContDiffOneBounded f ↔
    ContDiff ℝ 1 f ∧ (∃ C, ∀ x, |f x| ≤ C) ∧ (∃ C, ∀ x, |deriv f x| ≤ C) := Iff.rfl

/-- A function $f : \mathbb{R} \to \mathbb{R}$ belongs to $C^2_b(\mathbb{R})$ if
$f \in C^2(\mathbb{R})$ and $f$, $f'$, and $f''$ are uniformly bounded on $\mathbb{R}$. -/
def IsContDiffTwoBounded (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 f ∧ (∃ C, ∀ x, |f x| ≤ C) ∧ (∃ C, ∀ x, |deriv f x| ≤ C) ∧
    (∃ C, ∀ x, |deriv (deriv f) x| ≤ C)

/-- Logical characterization of `ProbabilityTheory.IsContDiffTwoBounded` as $C^2(\mathbb{R})$
regularity with uniform bounds on $f$, $f'$, and $f''$. -/
@[simp, grind =]
lemma isContDiffTwoBounded_iff {f : ℝ → ℝ} : IsContDiffTwoBounded f ↔
    ContDiff ℝ 2 f ∧ (∃ C, ∀ x, |f x| ≤ C) ∧ (∃ C, ∀ x, |deriv f x| ≤ C) ∧
      (∃ C, ∀ x, |deriv (deriv f) x| ≤ C) := Iff.rfl

/-- Every function in $C^1_b(\mathbb{R})$ belongs to $C^1(\mathbb{R})$. -/
lemma IsContDiffOneBounded.contDiff {f : ℝ → ℝ} (hf : IsContDiffOneBounded f) : ContDiff ℝ 1 f :=
  hf.1

/-- Every function in $C^1_b(\mathbb{R})$ is continuous. -/
lemma IsContDiffOneBounded.continuous {f : ℝ → ℝ} (hf : IsContDiffOneBounded f) : Continuous f :=
  hf.1.continuous

/-- Every function in $C^1_b(\mathbb{R})$ has a continuous first derivative. -/
lemma IsContDiffOneBounded.continuous_deriv {f : ℝ → ℝ} (hf : IsContDiffOneBounded f) :
    Continuous (deriv f) := hf.1.continuous_deriv le_rfl

/-- Every function in $C^2_b(\mathbb{R})$ belongs to $C^2(\mathbb{R})$. -/
lemma IsContDiffTwoBounded.contDiff {f : ℝ → ℝ} (hf : IsContDiffTwoBounded f) : ContDiff ℝ 2 f :=
  hf.1

/-- Every function in $C^2_b(\mathbb{R})$ belongs to $C^1_b(\mathbb{R})$. -/
lemma IsContDiffTwoBounded.isContDiffOneBounded {f : ℝ → ℝ} (hf : IsContDiffTwoBounded f) :
    IsContDiffOneBounded f := ⟨hf.1.of_le one_le_two, hf.2.1, hf.2.2.1⟩

/-- The first derivative of a function in $C^2_b(\mathbb{R})$ belongs to $C^1_b(\mathbb{R})$. -/
lemma IsContDiffTwoBounded.isContDiffOneBounded_deriv {f : ℝ → ℝ} (hf : IsContDiffTwoBounded f) :
    IsContDiffOneBounded (deriv f) :=
  ⟨by simpa using (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) f from hf.1)).2.2,
    hf.2.2.1, hf.2.2.2⟩

/-- Every function in $C^2_b(\mathbb{R})$ is continuous. -/
lemma IsContDiffTwoBounded.continuous {f : ℝ → ℝ} (hf : IsContDiffTwoBounded f) : Continuous f :=
  hf.1.continuous

/-- Every function in $C^2_b(\mathbb{R})$ has a continuous first derivative. -/
lemma IsContDiffTwoBounded.continuous_deriv {f : ℝ → ℝ} (hf : IsContDiffTwoBounded f) :
    Continuous (deriv f) := hf.isContDiffOneBounded_deriv.continuous

/-- Every function in $C^2_b(\mathbb{R})$ has a continuous second derivative. -/
lemma IsContDiffTwoBounded.continuous_deriv_deriv {f : ℝ → ℝ} (hf : IsContDiffTwoBounded f) :
    Continuous (deriv (deriv f)) := hf.isContDiffOneBounded_deriv.continuous_deriv

/-- Every constant function belongs to $C^1_b(\mathbb{R})$. -/
lemma isContDiffOneBounded_const (c : ℝ) : IsContDiffOneBounded (fun _ ↦ c) :=
  ⟨contDiff_const, ⟨|c|, fun _ ↦ le_rfl⟩, ⟨0, fun _ ↦ by simp⟩⟩

/-- The zero function belongs to $C^1_b(\mathbb{R})$. -/
lemma isContDiffOneBounded_zero : IsContDiffOneBounded 0 := isContDiffOneBounded_const 0

/-- Every constant function belongs to $C^2_b(\mathbb{R})$. -/
lemma isContDiffTwoBounded_const (c : ℝ) : IsContDiffTwoBounded (fun _ ↦ c) :=
  ⟨contDiff_const, ⟨|c|, fun _ ↦ le_rfl⟩, ⟨0, fun _ ↦ by simp⟩, ⟨0, fun _ ↦ by
    simp [show deriv (fun _ : ℝ ↦ c) = fun _ ↦ 0 from funext fun _ ↦ deriv_const _ c]⟩⟩

/-- The zero function belongs to $C^2_b(\mathbb{R})$. -/
lemma isContDiffTwoBounded_zero : IsContDiffTwoBounded 0 := isContDiffTwoBounded_const 0

/-- Additivity closure of $C^1_b(\mathbb{R})$. -/
lemma IsContDiffOneBounded.add {f g : ℝ → ℝ}
    (hf : IsContDiffOneBounded f) (hg : IsContDiffOneBounded g) :
    IsContDiffOneBounded (f + g) := by
  obtain ⟨hf1, ⟨Cf, hCf⟩, ⟨Cdf, hCdf⟩⟩ := hf; obtain ⟨hg1, ⟨Cg, hCg⟩, ⟨Cdg, hCdg⟩⟩ := hg
  refine ⟨hf1.add hg1, ⟨Cf + Cg, fun x ↦ (abs_add_le _ _).trans (add_le_add (hCf x) (hCg x))⟩,
    ⟨Cdf + Cdg, fun x ↦ ?_⟩⟩
  rw [deriv_add (hf1.differentiable one_ne_zero x) (hg1.differentiable one_ne_zero x)]
  exact (abs_add_le _ _).trans (add_le_add (hCdf x) (hCdg x))

/-- Scalar multiplication closure of $C^1_b(\mathbb{R})$. -/
lemma IsContDiffOneBounded.smul (c : ℝ) {f : ℝ → ℝ} (hf : IsContDiffOneBounded f) :
    IsContDiffOneBounded (c • f) := by
  obtain ⟨hf1, ⟨Cf, hCf⟩, ⟨Cdf, hCdf⟩⟩ := hf
  refine ⟨hf1.const_smul c, ⟨|c| * Cf, fun x ↦ ?_⟩, ⟨|c| * Cdf, fun x ↦ ?_⟩⟩
  · rw [Pi.smul_apply, smul_eq_mul, abs_mul]; exact mul_le_mul_of_nonneg_left (hCf x) (abs_nonneg c)
  · rw [show deriv (c • f) x = c * deriv f x by
      simpa [smul_eq_mul] using deriv_const_smul c (hf1.differentiable one_ne_zero x), abs_mul]
    exact mul_le_mul_of_nonneg_left (hCdf x) (abs_nonneg c)

/-- Negation closure of $C^1_b(\mathbb{R})$. -/
lemma IsContDiffOneBounded.neg {f : ℝ → ℝ} (hf : IsContDiffOneBounded f) :
    IsContDiffOneBounded (-f) := by simpa [neg_one_smul] using hf.smul (-1)

/-- Subtraction closure of $C^1_b(\mathbb{R})$. -/
lemma IsContDiffOneBounded.sub {f g : ℝ → ℝ} (hf : IsContDiffOneBounded f)
    (hg : IsContDiffOneBounded g) : IsContDiffOneBounded (f - g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

/-- Additivity closure of $C^2_b(\mathbb{R})$. -/
lemma IsContDiffTwoBounded.add {f g : ℝ → ℝ}
    (hf : IsContDiffTwoBounded f) (hg : IsContDiffTwoBounded g) :
    IsContDiffTwoBounded (f + g) := by
  have h1 := hf.isContDiffOneBounded.add hg.isContDiffOneBounded
  refine ⟨hf.1.add hg.1, h1.2.1, h1.2.2, ?_⟩
  rw [show deriv (f + g) = deriv f + deriv g from funext fun x ↦
    deriv_add (hf.isContDiffOneBounded.contDiff.differentiable one_ne_zero x)
      (hg.isContDiffOneBounded.contDiff.differentiable one_ne_zero x)]
  exact (hf.isContDiffOneBounded_deriv.add hg.isContDiffOneBounded_deriv).2.2

/-- Scalar multiplication closure of $C^2_b(\mathbb{R})$. -/
lemma IsContDiffTwoBounded.smul (c : ℝ) {f : ℝ → ℝ} (hf : IsContDiffTwoBounded f) :
    IsContDiffTwoBounded (c • f) := by
  have h1 := hf.isContDiffOneBounded.smul c
  refine ⟨hf.1.const_smul c, h1.2.1, h1.2.2, ?_⟩
  rw [show deriv (c • f) = c • deriv f from funext fun x ↦
    deriv_const_smul c (hf.isContDiffOneBounded.contDiff.differentiable one_ne_zero x)]
  exact (hf.isContDiffOneBounded_deriv.smul c).2.2

/-- Negation closure of $C^2_b(\mathbb{R})$. -/
lemma IsContDiffTwoBounded.neg {f : ℝ → ℝ} (hf : IsContDiffTwoBounded f) :
    IsContDiffTwoBounded (-f) := by simpa [neg_one_smul] using hf.smul (-1)

/-- Subtraction closure of $C^2_b(\mathbb{R})$. -/
lemma IsContDiffTwoBounded.sub {f g : ℝ → ℝ} (hf : IsContDiffTwoBounded f)
    (hg : IsContDiffTwoBounded g) : IsContDiffTwoBounded (f - g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

/-- Non-vacuity witness: `Real.sin` belongs to $C^2_b(\mathbb{R})$. -/
theorem isContDiffTwoBounded_sin : IsContDiffTwoBounded Real.sin := by
  refine ⟨Real.contDiff_sin, ⟨1, abs_sin_le_one⟩, ⟨1, fun x ↦ ?_⟩, ⟨1, fun x ↦ ?_⟩⟩
  · rw [Real.deriv_sin]; exact abs_cos_le_one x
  · rw [Real.deriv_sin, Real.deriv_cos, abs_neg]; exact abs_sin_le_one x

/-- Non-vacuity witness: `Real.sin` belongs to $C^1_b(\mathbb{R})$. -/
theorem isContDiffOneBounded_sin : IsContDiffOneBounded Real.sin :=
  isContDiffTwoBounded_sin.isContDiffOneBounded

/-- Non-vacuity witness: `Real.cos` belongs to $C^2_b(\mathbb{R})$. -/
theorem isContDiffTwoBounded_cos : IsContDiffTwoBounded Real.cos := by
  have hdc : deriv Real.cos = -Real.sin := funext fun _ ↦ Real.deriv_cos
  refine ⟨Real.contDiff_cos, ⟨1, abs_cos_le_one⟩, ⟨1, fun x ↦ ?_⟩, ⟨1, fun x ↦ ?_⟩⟩
  · rw [hdc, Pi.neg_apply, abs_neg]; exact abs_sin_le_one x
  · rw [hdc, deriv.neg, Real.deriv_sin, abs_neg]; exact abs_cos_le_one x

/-- Non-tautology witness: `id` does not belong to $C^1_b(\mathbb{R})$. -/
theorem not_isContDiffOneBounded_id : ¬ IsContDiffOneBounded id := by
  rintro ⟨_, ⟨C, hC⟩, _⟩; have h1 := hC (max C 0 + 1)
  rw [id_eq, abs_of_nonneg (by positivity)] at h1; linarith [le_max_left C 0]

/-- Non-tautology witness: `id` does not belong to $C^2_b(\mathbb{R})$. -/
theorem not_isContDiffTwoBounded_id : ¬ IsContDiffTwoBounded id :=
  fun h ↦ not_isContDiffOneBounded_id h.isContDiffOneBounded

end BoundedSmoothDomains

section BrownianMartingaleProblem

private lemma intervalIntegrable_of_isStronglyProgressive_bdd
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {g : ℝ≥0 → Ω → ℝ} {K : ℝ} (hg : IsStronglyProgressive ℱ g) (hbdd : ∀ u ω, |g u ω| ≤ K)
    (a b : ℝ≥0) (ω : Ω) :
    IntervalIntegrable (fun s : ℝ ↦ g s.toNNReal ω) volume (a : ℝ) (b : ℝ) := by
  let T : ℝ≥0 := max a b; let : MeasurableSpace Ω := ℱ T
  have hm1 : Measurable (fun s : ℝ ↦
      ((⟨min s.toNNReal T, mem_Iic.mpr (min_le_right _ _)⟩ : Iic T), ω)) :=
    ((continuous_real_toNNReal.measurable.min measurable_const).subtype_mk).prodMk measurable_const
  have hsm : StronglyMeasurable (fun s : ℝ ↦ g (min s.toNNReal T) ω) := (hg T).comp_measurable hm1
  have : Fact (volume (uIoc (a : ℝ) (b : ℝ)) < ∞) := ⟨measure_Ioc_lt_top⟩
  have hint_cap : IntegrableOn (fun s : ℝ ↦ g (min s.toNNReal T) ω) (uIoc (a : ℝ) (b : ℝ)) volume :=
    Integrable.of_bound hsm.aestronglyMeasurable.restrict K
      (ae_of_all _ fun _ ↦ by simpa [Real.norm_eq_abs] using hbdd _ _)
  refine intervalIntegrable_iff.mpr (hint_cap.congr_fun (fun s hs ↦ ?_) measurableSet_uIoc)
  have hs_le : s ≤ (T : ℝ) := by rw [uIoc] at hs; exact hs.2.trans (by simp [T])
  simp [min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hs_le)]

private lemma setIntegral_intervalIntegral_swap {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {G : ℝ → Ω → ℝ} {K : ℝ}
    (hG : StronglyMeasurable (Function.uncurry G)) (hbdd : ∀ u ω, |G u ω| ≤ K)
    {s t : ℝ≥0} (hst : s ≤ t) (A : Set Ω) :
    ∫ ω in A, (∫ u in (s : ℝ)..(t : ℝ), G u ω) ∂P =
      ∫ u in (s : ℝ)..(t : ℝ), (∫ ω in A, G u ω ∂P) := by
  let μI : Measure ℝ := volume.restrict (Ioc (s : ℝ) (t : ℝ))
  have : IsFiniteMeasure μI := ⟨by simp [μI]⟩
  have hint : Integrable (Function.uncurry G) (μI.prod (P.restrict A)) :=
    Integrable.of_bound hG.aestronglyMeasurable K
      (ae_of_all _ fun _ ↦ by simpa [Function.uncurry, Real.norm_eq_abs] using hbdd _ _)
  have hst_coe : (s : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr hst
  rw [intervalIntegral.integral_of_le hst_coe]
  exact (integral_congr_ae (ae_of_all _ fun _ ↦
    intervalIntegral.integral_of_le hst_coe)).trans (integral_integral_swap hint).symm

private lemma setIntegral_intervalIntegral_swap_of_isStronglyProgressive
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {g : ℝ≥0 → Ω → ℝ} {K : ℝ}
    (hg : IsStronglyProgressive ℱ g) (hbdd : ∀ u ω, |g u ω| ≤ K)
    {s t : ℝ≥0} (hst : s ≤ t) (A : Set Ω) :
    ∫ ω in A, (∫ u in (s : ℝ)..(t : ℝ), g u.toNNReal ω) ∂P =
      ∫ u in (s : ℝ)..(t : ℝ), (∫ ω in A, g u.toNNReal ω ∂P) := by
  have hsub : Measurable (fun p : ℝ × Ω ↦ (⟨min (Real.toNNReal p.1) t,
      mem_Iic.mpr (min_le_right _ _)⟩ : Iic t)) :=
    ((continuous_real_toNNReal.measurable.comp measurable_fst).min measurable_const).subtype_mk
  have hg_joint : StronglyMeasurable
      (Function.uncurry fun (u : ℝ) (ω : Ω) ↦ g (min u.toNNReal t) ω) :=
    ((hg t).mono (MeasurableSpace.prod_mono le_rfl (ℱ.le t))).comp_measurable
      (hsub.prodMk measurable_snd)
  have hst_coe : (s : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr hst
  have hswap := setIntegral_intervalIntegral_swap (P := P) hg_joint (fun _ _ ↦ hbdd _ _) hst A
  rw [show (fun ω ↦ ∫ u in (s : ℝ)..(t : ℝ), g u.toNNReal ω) =
      fun ω ↦ ∫ u in (s : ℝ)..(t : ℝ), g (min u.toNNReal t) ω from funext fun _ ↦
        intervalIntegral.integral_congr fun u hu ↦ by
          rw [uIcc_of_le hst_coe] at hu
          simp [min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hu.2)], hswap]
  exact intervalIntegral.integral_congr fun u hu ↦ by
    rw [uIcc_of_le hst_coe] at hu; simp [min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hu.2)]

private lemma continuous_gaussian_avg {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {g : ℝ → ℝ} {C : ℝ}
    (hg : Continuous g) (hbdd : ∀ y, |g y| ≤ C) {α β : X → ℝ}
    (hα : Continuous α) (hβ : Continuous β) :
    Continuous (fun x ↦ ∫ z, g (α x + β x * z) ∂(gaussianReal 0 1)) :=
  MeasureTheory.continuous_of_dominated
    (fun _ ↦ (hg.comp (by fun_prop)).aestronglyMeasurable)
    (bound := fun _ ↦ C) (fun _ ↦ ae_of_all _ fun _ ↦ by simpa using hbdd _)
    (integrable_const C) (ae_of_all _ fun _ ↦ hg.comp (by fun_prop))

private lemma abs_affine_gen_le {f : ℝ → ℝ} {C₁ C₂ : ℝ} (b₀ σ₀ : ℝ)
    (h₁ : ∀ y, |deriv f y| ≤ C₁) (h₂ : ∀ y, |deriv (deriv f) y| ≤ C₂) (y : ℝ) :
    |b₀ * deriv f y + (1 / 2 : ℝ) * σ₀ ^ 2 * deriv (deriv f) y| ≤
      |b₀| * C₁ + (1 / 2 : ℝ) * σ₀ ^ 2 * C₂ := by
  have ha1 : |b₀ * deriv f y| ≤ |b₀| * C₁ := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h₁ y) (abs_nonneg _)
  have ha2 : |(1 / 2 : ℝ) * σ₀ ^ 2 * deriv (deriv f) y| ≤ (1 / 2 : ℝ) * σ₀ ^ 2 * C₂ := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) * σ₀ ^ 2)]
    exact mul_le_mul_of_nonneg_left (h₂ y) (by positivity)
  exact (abs_add_le _ _).trans (add_le_add ha1 ha2)

private lemma gaussian_semigroup_ftc {f : ℝ → ℝ} (hf : IsContDiffTwoBounded f)
    (b₀ σ₀ x T : ℝ) (hT : 0 ≤ T) :
    ∫ z, f (x + b₀ * T + σ₀ * √T * z) ∂(gaussianReal 0 1) - f x = ∫ τ in (0 : ℝ)..T,
      (∫ z, (b₀ * deriv f (x + b₀ * τ + σ₀ * √τ * z) +
        (1 / 2 : ℝ) * σ₀ ^ 2 * deriv (deriv f) (x + b₀ * τ + σ₀ * √τ * z))
        ∂(gaussianReal 0 1)) := by
  obtain ⟨hf2, ⟨C₀, h₀⟩, ⟨C₁, h₁⟩, ⟨C₂, h₂⟩⟩ := hf
  have hC₁ : 0 ≤ C₁ := (abs_nonneg _).trans (h₁ 0)
  have hf1 : ContDiff ℝ 1 f := hf2.of_le one_le_two
  have hdf1 : ContDiff ℝ 1 (deriv f) := by
    simpa using (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) f from hf2)).2.2
  have hc_f : Continuous f := hf2.continuous
  have hc_df : Continuous (deriv f) := hdf1.continuous
  have hc_ddf : Continuous (deriv (deriv f)) := hdf1.continuous_deriv le_rfl
  let Q : ℝ → ℝ := fun τ ↦ ∫ z, f (x + b₀ * τ + σ₀ * √τ * z) ∂(gaussianReal 0 1)
  let R : ℝ → ℝ := fun τ ↦ ∫ z, (b₀ * deriv f (x + b₀ * τ + σ₀ * √τ * z) +
      (1 / 2 : ℝ) * σ₀ ^ 2 * deriv (deriv f) (x + b₀ * τ + σ₀ * √τ * z)) ∂(gaussianReal 0 1)
  have hQ_cont : Continuous Q := continuous_gaussian_avg hc_f h₀ (by fun_prop) (by fun_prop)
  have hR_cont : Continuous R := continuous_gaussian_avg (by fun_prop)
    (abs_affine_gen_le b₀ σ₀ h₁ h₂) (by fun_prop) (by fun_prop)
  have hderiv : ∀ τ > 0, HasDerivAt Q (R τ) τ := fun τ hτ ↦ by
    have hpos_ball : ∀ u ∈ Metric.ball τ (τ / 2), τ / 2 ≤ u := fun u hu ↦ by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hu; linarith
    have hd_pt : ∀ z u, 0 < u → HasDerivAt (fun r ↦ f (x + b₀ * r + σ₀ * √r * z))
        (deriv f (x + b₀ * u + σ₀ * √u * z) * (b₀ + σ₀ * (1 / (2 * √u)) * z)) u := fun z u hu ↦ by
      have h1 : HasDerivAt (fun r : ℝ ↦ x + b₀ * r) b₀ u := by
        simpa using ((hasDerivAt_id u).const_mul b₀).const_add x
      have h2 : HasDerivAt (fun r : ℝ ↦ σ₀ * √r * z) (σ₀ * (1 / (2 * √u)) * z) u := by
        simpa [one_div] using ((hasDerivAt_sqrt hu.ne').const_mul σ₀).mul_const z
      exact (hf1.differentiable one_ne_zero _).hasDerivAt.comp u (h1.add h2)
    have hdom := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun r z ↦ f (x + b₀ * r + σ₀ * √r * z))
      (F' := fun r z ↦ deriv f (x + b₀ * r + σ₀ * √r * z) * (b₀ + σ₀ * (1 / (2 * √r)) * z))
      (x₀ := τ) (bound := fun z ↦ C₁ * |b₀| + C₁ * |σ₀| / (2 * √(τ / 2)) * |z|)
      (s := Metric.ball τ (τ / 2)) (Metric.ball_mem_nhds τ (half_pos hτ))
      (Eventually.of_forall fun _ ↦ (by fun_prop : Continuous _).aestronglyMeasurable)
      (Integrable.of_bound (by fun_prop : Continuous _).aestronglyMeasurable C₀
        (ae_of_all _ fun _ ↦ by simpa using h₀ _))
      (by fun_prop : Continuous _).aestronglyMeasurable (ae_of_all _ fun z r hr ↦ by
        have hr_half : τ / 2 ≤ r := hpos_ball r hr
        have hr_pos : 0 < r := lt_of_lt_of_le (half_pos hτ) hr_half
        have hsq_le : √(τ / 2) ≤ √r := Real.sqrt_le_sqrt hr_half
        have hsq_pos : 0 < √(τ / 2) := Real.sqrt_pos.mpr (half_pos hτ)
        rw [Real.norm_eq_abs, abs_mul]
        have hdiv : 1 / (2 * √r) ≤ 1 / (2 * √(τ / 2)) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        have hmul := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hdiv (mul_nonneg hC₁ (abs_nonneg σ₀))) (abs_nonneg z)
        have hstep1 := mul_le_mul (h₁ (x + b₀ * r + σ₀ * √r * z))
          (abs_add_le b₀ (σ₀ * (1 / (2 * √r)) * z)) (abs_nonneg _) hC₁
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * √r))] at hstep1
        linarith [show C₁ * |σ₀| * (1 / (2 * √(τ / 2))) * |z| =
          C₁ * |σ₀| / (2 * √(τ / 2)) * |z| by ring])
      ((integrable_const (C₁ * |b₀|)).add
        ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul _))
      (ae_of_all _ fun z r hr ↦ hd_pt z r (lt_of_lt_of_le (half_pos hτ) (hpos_ball r hr)))).2
    have hsq_ne : √τ ≠ 0 := (Real.sqrt_pos.mpr hτ).ne'
    have hsplit : (fun z ↦ deriv f (x + b₀ * τ + σ₀ * √τ * z) * (b₀ + σ₀ * (1 / (2 * √τ)) * z)) =
        fun z ↦ b₀ * deriv f (x + b₀ * τ + σ₀ * √τ * z) +
          (σ₀ / (2 * √τ)) * (z * deriv f (x + b₀ * τ + σ₀ * √τ * z)) := funext fun _ ↦ by ring
    have hi1 : Integrable (fun z ↦ b₀ * deriv f (x + b₀ * τ + σ₀ * √τ * z)) (gaussianReal 0 1) :=
      Integrable.of_bound (by fun_prop : Continuous _).aestronglyMeasurable (|b₀| * C₁)
        (ae_of_all _ fun _ ↦ by
          rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left (h₁ _) (abs_nonneg _))
    have hi2 : Integrable (fun z ↦ (σ₀ / (2 * √τ)) *
        (z * deriv f (x + b₀ * τ + σ₀ * √τ * z))) (gaussianReal 0 1) :=
      (((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul C₁).const_mul
        |σ₀ / (2 * √τ)|).mono' (by fun_prop : Continuous _).aestronglyMeasurable
        (ae_of_all _ fun _ ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_left
            ((mul_le_mul_of_nonneg_left (h₁ _) (abs_nonneg _)).trans_eq (mul_comm _ _))
            (abs_nonneg _))
    have hi3 : Integrable (fun z ↦ (1 / 2 : ℝ) * σ₀ ^ 2 *
        deriv (deriv f) (x + b₀ * τ + σ₀ * √τ * z)) (gaussianReal 0 1) :=
      Integrable.of_bound (by fun_prop : Continuous _).aestronglyMeasurable
        ((1 / 2 : ℝ) * σ₀ ^ 2 * C₂) (ae_of_all _ fun _ ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (h₂ _) (by positivity))
    refine hdom.congr_deriv ?_
    rw [hsplit, integral_add hi1 hi2, integral_const_mul (σ₀ / (2 * √τ)),
      TauCeti.Probability.integral_mul_comp_affine_gaussianReal hdf1 h₁ h₂ (x + b₀ * τ) (σ₀ * √τ),
      ← mul_assoc, show σ₀ / (2 * √τ) * (σ₀ * √τ) = (1 / 2 : ℝ) * σ₀ ^ 2 by field_simp [hsq_ne],
      ← integral_const_mul ((1 / 2 : ℝ) * σ₀ ^ 2), ← integral_add hi1 hi3]
  rw [← (by simp [Q] : Q 0 = f x)]
  exact (intervalIntegral.integral_eq_sub_of_hasDeriv_right hQ_cont.continuousOn
    (fun τ hτ ↦ (hderiv τ (by rw [min_eq_left hT] at hτ; exact hτ.1)).hasDerivWithinAt)
    (hR_cont.intervalIntegrable 0 T)).symm

private lemma setIntegral_affine_brownian_eq
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (x₀ b₀ σ₀ : ℝ) {g : ℝ → ℝ} {C : ℝ} (hg : Continuous g) (hbdd : ∀ x, |g x| ≤ C)
    {s u : ℝ≥0} (hsu : s ≤ u) {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    ∫ ω in A, g (x₀ + b₀ * (u : ℝ) + σ₀ * W u ω) ∂P =
      ∫ ω in A, (∫ z, g ((x₀ + b₀ * (s : ℝ) + σ₀ * W s ω) +
        b₀ * ((u : ℝ) - (s : ℝ)) + σ₀ * √((u : ℝ) - (s : ℝ)) * z) ∂(gaussianReal 0 1)) ∂P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let X_s : Ω → ℝ := fun ω ↦ x₀ + b₀ * (s : ℝ) + σ₀ * W s ω
  have hXs_meas : Measurable[ℱ s] X_s := ((hW.adapted s).const_mul σ₀).const_add _
  let F : ℝ × ℝ → ℝ := fun p ↦ g (p.1 + b₀ * ((u : ℝ) - (s : ℝ)) + σ₀ * p.2)
  have hF_meas : StronglyMeasurable F := (hg.comp (by fun_prop)).stronglyMeasurable
  have h_eq : (fun ω ↦ g (x₀ + b₀ * (u : ℝ) + σ₀ * W u ω)) =
      fun ω ↦ F (X_s ω, (W u - W s) ω) := funext fun _ ↦ by
    simp only [F, X_s, Pi.sub_apply]; congr 1; ring
  have hY : Measurable (W u - W s) :=
    ((hW.adapted u).mono (ℱ.le u) le_rfl).sub ((hW.adapted s).mono (ℱ.le s) le_rfl)
  have hint : Integrable (fun ω ↦ F (X_s ω, (W u - W s) ω)) P := Integrable.of_bound
    (hF_meas.comp_measurable ((hXs_meas.mono (ℱ.le s) le_rfl).prodMk hY)).aestronglyMeasurable
    C (ae_of_all _ fun _ ↦ by simpa [F, Real.norm_eq_abs] using hbdd _)
  have hlaw : P.map (W u - W s) = (gaussianReal 0 1).map (√((u - s : ℝ≥0) : ℝ) * ·) := by
    rw [(hW.hasLaw_sub_of_le hsu).map_eq, gaussianReal_map_const_mul, mul_zero, mul_one]
    congr; ext; simp
  rw [h_eq, ← setIntegral_condExp (ℱ.le s) hint hA]
  refine setIntegral_congr_ae (ℱ.le s A hA) ?_
  filter_upwards [TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    (ℱ.le s) hXs_meas hY (hW.indep_sub hsu) hF_meas hint] with ω hω _
  have hFω : AEStronglyMeasurable (fun y ↦ F (X_s ω, y))
      ((gaussianReal 0 1).map (√((u - s : ℝ≥0) : ℝ) * ·)) :=
    (hF_meas.comp_measurable measurable_prodMk_left).aestronglyMeasurable
  rw [hω, hlaw, integral_map (by fun_prop) hFω]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only [F, X_s]; rw [NNReal.coe_sub hsu]; exact congrArg g (by ring)

/-- Constant-coefficient affine Brownian motion solves the Stroock–Varadhan martingale problem on
$C^2_b(\mathbb{R})$: if $W$ is a strongly $\mathcal{F}$-progressively measurable real pre-Brownian
motion relative to $\mathcal{F}$ under $P$, then for any $x_0, b_0, \sigma_0 \in \mathbb{R}$,
$X_t(\omega) = x_0 + b_0 t + \sigma_0 W_t(\omega)$ solves the martingale problem for
$(L f)(x) = b_0 f'(x) + \frac{1}{2}\sigma_0^2 f''(x)$ on `IsContDiffTwoBounded`. -/
theorem isMartingaleProblemSolution_affine_preBrownian
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (hprog : IsStronglyProgressive ℱ W) (x₀ b₀ σ₀ : ℝ) : IsMartingaleProblemSolution
      (itoGenerator (fun _ ↦ b₀) (fun _ ↦ σ₀))
      {f | IsContDiffTwoBounded f} ℱ (fun t ω ↦ x₀ + b₀ * (t : ℝ) + σ₀ * W t ω) P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let X : ℝ≥0 → Ω → ℝ := fun t ω ↦ x₀ + b₀ * (t : ℝ) + σ₀ * W t ω
  let L : (ℝ → ℝ) → ℝ → ℝ := fun f x ↦ b₀ * deriv f x + (1 / 2 : ℝ) * σ₀ ^ 2 * deriv (deriv f) x
  have hX_prog : IsStronglyProgressive ℱ X := fun t ↦ by
    let : MeasurableSpace Ω := ℱ t
    exact (by fun_prop : Continuous (fun q : ℝ × ℝ ↦ x₀ + b₀ * q.1 + σ₀ * q.2))
      |>.comp_stronglyMeasurable (((NNReal.continuous_coe.measurable.comp
        (measurable_subtypeVal.comp measurable_fst)).stronglyMeasurable).prodMk (hprog t))
  have hX_adp : StronglyAdapted ℱ X := hX_prog.stronglyAdapted
  intro f hf; have hc_f : Continuous f := hf.continuous
  have hLf_cont : Continuous (L f) :=
    (continuous_const.mul hf.continuous_deriv).add (continuous_const.mul hf.continuous_deriv_deriv)
  obtain ⟨C₀, h₀⟩ := hf.2.1; obtain ⟨C₁, h₁⟩ := hf.2.2.1; obtain ⟨C₂, h₂⟩ := hf.2.2.2
  let K : ℝ := |b₀| * C₁ + (1 / 2 : ℝ) * σ₀ ^ 2 * C₂
  have hLf_bdd : ∀ x, |L f x| ≤ K := abs_affine_gen_le b₀ σ₀ h₁ h₂
  have hLfX_prog : IsStronglyProgressive ℱ (fun t ω ↦ L f (X t ω)) :=
    fun t ↦ hLf_cont.comp_stronglyMeasurable (hX_prog t)
  have h_int_traj := intervalIntegrable_of_isStronglyProgressive_bdd hLfX_prog fun _ _ ↦ hLf_bdd _
  refine ⟨fun t ↦ ae_of_all _ fun ω ↦ h_int_traj 0 t ω, ?_⟩
  have hM_adp : StronglyAdapted ℱ (dynkinProcess L X f) := fun t ↦
    ((hc_f.comp_stronglyMeasurable (hX_adp t)).sub
      ((hc_f.comp_stronglyMeasurable (hX_adp 0)).mono (ℱ.mono (zero_le (a := t))))).sub
      (hLfX_prog.stronglyAdapted_timeIntegral t)
  have hM_int : ∀ t : ℝ≥0, Integrable (dynkinProcess L X f t) P := fun t ↦ by
    refine Integrable.of_bound ((hM_adp t).mono (ℱ.le t)).aestronglyMeasurable
      (2 * C₀ + K * (t : ℝ)) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, dynkinProcess_apply]
    have hb : |∫ s in (0 : ℝ)..(t : ℝ), L f (X s.toNNReal ω)| ≤ K * (t : ℝ) := by
      simpa [Real.norm_eq_abs, abs_of_nonneg t.coe_nonneg] using
        intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := (t : ℝ)) (C := K)
          (f := fun s ↦ L f (X s.toNNReal ω)) fun _ _ ↦ by simpa [Real.norm_eq_abs] using hLf_bdd _
    linarith [abs_sub (f (X t ω) - f (X 0 ω)) (∫ s in (0 : ℝ)..(t : ℝ), L f (X s.toNNReal ω)),
      abs_sub (f (X t ω)) (f (X 0 ω)), h₀ (X t ω), h₀ (X 0 ω)]
  refine (hM_adp.martingale_iff_setIntegral_eq hM_int).mpr fun s t hst A hA ↦ ?_
  have hst_coe : (s : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr hst
  have hpt : ∀ ω, dynkinProcess L X f t ω - dynkinProcess L X f s ω =
      (f (X t ω) - f (X s ω)) - ∫ u in (s : ℝ)..(t : ℝ), L f (X u.toNNReal ω) :=
    fun ω ↦ dynkinProcess_sub L X f (h_int_traj 0 s ω) (h_int_traj s t ω)
  have hfX_int : ∀ r : ℝ≥0, Integrable (fun ω ↦ f (X r ω)) P := fun r ↦ Integrable.of_bound
    (hc_f.comp_stronglyMeasurable ((hX_adp r).mono (ℱ.le r))).aestronglyMeasurable
    C₀ (ae_of_all _ fun _ ↦ by simpa using h₀ _)
  have hI_int : Integrable (fun ω ↦ ∫ u in (s : ℝ)..(t : ℝ), L f (X u.toNNReal ω)) P :=
    (((hfX_int t).sub (hfX_int s)).sub ((hM_int t).sub (hM_int s))).congr
      (ae_of_all _ fun ω ↦ by dsimp only [Pi.sub_apply]; linarith [hpt ω])
  have hQ_int : Integrable (fun ω ↦ ∫ z, f (X s ω + b₀ * ((t : ℝ) - (s : ℝ)) +
      σ₀ * √((t : ℝ) - (s : ℝ)) * z) ∂(gaussianReal 0 1)) (P.restrict A) := Integrable.of_bound
    ((continuous_gaussian_avg hc_f h₀ (continuous_id.add continuous_const)
      continuous_const).comp_stronglyMeasurable
      ((hX_adp s).mono (ℱ.le s))).aestronglyMeasurable.restrict C₀ (ae_of_all _ fun ω ↦ by
      simpa using norm_integral_le_of_norm_le_const (μ := gaussianReal 0 1) (C := C₀)
        (f := fun z ↦ f (X s ω + b₀ * ((t : ℝ) - (s : ℝ)) + σ₀ * √((t : ℝ) - (s : ℝ)) * z))
        (ae_of_all _ fun _ ↦ by simpa using h₀ _))
  let RL : ℝ × ℝ → ℝ := fun q ↦
    ∫ z, L f (q.2 + b₀ * (q.1 - (s : ℝ)) + σ₀ * √(q.1 - (s : ℝ)) * z) ∂(gaussianReal 0 1)
  have hRL_cont : Continuous RL := continuous_gaussian_avg hLf_cont hLf_bdd
    (continuous_snd.add (continuous_const.mul (continuous_fst.sub continuous_const)))
    (continuous_const.mul (Real.continuous_sqrt.comp (continuous_fst.sub continuous_const)))
  have hRL_shift : ∀ ω : Ω, ∫ τ in (0 : ℝ)..((t : ℝ) - (s : ℝ)),
      (∫ z, L f (X s ω + b₀ * τ + σ₀ * √τ * z) ∂(gaussianReal 0 1)) =
      ∫ u in (s : ℝ)..(t : ℝ), RL (u, X s ω) := fun ω ↦ by
    simpa [sub_self, RL] using (intervalIntegral.integral_comp_sub_right (a := (s : ℝ))
      (b := (t : ℝ)) (fun τ ↦ ∫ z, L f (X s ω + b₀ * τ + σ₀ * √τ * z) ∂(gaussianReal 0 1))
      (s : ℝ)).symm
  have h_lhs := setIntegral_intervalIntegral_swap (P := P) (K := K) (G := fun u ω ↦ RL (u, X s ω))
    (hRL_cont.comp_stronglyMeasurable (measurable_fst.stronglyMeasurable.prodMk
      (((hX_adp s).mono (ℱ.le s)).comp_measurable measurable_snd))) (fun u ω ↦ by
      simpa [RL, Real.norm_eq_abs] using norm_integral_le_of_norm_le_const
        (μ := gaussianReal 0 1) (C := K)
        (f := fun z ↦ L f (X s ω + b₀ * (u - (s : ℝ)) + σ₀ * √(u - (s : ℝ)) * z))
        (ae_of_all _ fun _ ↦ by simpa using hLf_bdd _)) hst A
  have h_rhs_eq : ∫ u in (s : ℝ)..(t : ℝ), (∫ ω in A, RL (u, X s ω) ∂P) =
      ∫ u in (s : ℝ)..(t : ℝ), (∫ ω in A, L f (X u.toNNReal ω) ∂P) := by
    rw [intervalIntegral.integral_of_le hst_coe, intervalIntegral.integral_of_le hst_coe]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    have hsu := (Real.le_toNNReal_iff_coe_le (s.coe_nonneg.trans hu.1.le)).mpr hu.1.le
    have hu_coe : (u.toNNReal : ℝ) = u := Real.coe_toNNReal u (s.coe_nonneg.trans hu.1.le)
    simpa only [RL, X, hu_coe] using
      (setIntegral_affine_brownian_eq hW x₀ b₀ σ₀ hLf_cont hLf_bdd hsu hA).symm
  have hf_diff_int : Integrable (fun ω ↦ f (X t ω) - f (X s ω)) P := (hfX_int t).sub (hfX_int s)
  have hdiff_eq : ∫ ω in A, (dynkinProcess L X f t ω - dynkinProcess L X f s ω) ∂P = 0 := by
    have hstep1 : ∫ ω in A, (dynkinProcess L X f t ω - dynkinProcess L X f s ω) ∂P =
        ((∫ ω in A, f (X t ω) ∂P) - (∫ ω in A, f (X s ω) ∂P)) -
          ∫ ω in A, (∫ u in (s : ℝ)..(t : ℝ), L f (X u.toNNReal ω)) ∂P := by
      simp_rw [hpt]
      rw [integral_sub hf_diff_int.integrableOn hI_int.integrableOn,
        integral_sub (hfX_int t).integrableOn (hfX_int s).integrableOn]
    have hftc_omega : ∫ ω in A, ((∫ z, f (X s ω + b₀ * ((t : ℝ) - (s : ℝ)) +
          σ₀ * √((t : ℝ) - (s : ℝ)) * z) ∂(gaussianReal 0 1)) - f (X s ω)) ∂P =
        ∫ ω in A, (∫ u in (s : ℝ)..(t : ℝ), RL (u, X s ω)) ∂P :=
      setIntegral_congr_fun (ℱ.le s A hA) fun ω _ ↦
        (gaussian_semigroup_ftc hf b₀ σ₀ (X s ω) ((t : ℝ) - (s : ℝ))
          (sub_nonneg.mpr hst_coe)).trans (hRL_shift ω)
    rw [hstep1, setIntegral_affine_brownian_eq hW x₀ b₀ σ₀ hc_f h₀ hst hA,
      setIntegral_intervalIntegral_swap_of_isStronglyProgressive hLfX_prog
        (fun _ _ ↦ hLf_bdd _) hst A,
      ← integral_sub hQ_int (hfX_int s).integrableOn, hftc_omega, h_lhs, h_rhs_eq, sub_self]
  rw [integral_sub (hM_int t).integrableOn (hM_int s).integrableOn] at hdiff_eq; linarith

/-- Strongly $\mathcal{F}$-progressively measurable real pre-Brownian motion solves the Laplacian
martingale problem $(\frac{1}{2}\partial_x^2, C^2_b(\mathbb{R}))$. -/
theorem isMartingaleProblemSolution_preBrownian
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (hprog : IsStronglyProgressive ℱ W) :
    IsMartingaleProblemSolution (diffusionGenerator 0 1)
      {f | IsContDiffTwoBounded f} ℱ W P := by
  have haff := isMartingaleProblemSolution_affine_preBrownian hW hprog 0 0 1
  rw [show (fun (t : ℝ≥0) ω ↦ (0 : ℝ) + 0 * (t : ℝ) + 1 * W t ω) = W from
    funext₂ fun _ _ ↦ by ring] at haff
  exact haff.congr_op fun _ _ ↦ funext fun _ ↦ by simp

/-- Any real pre-Brownian motion relative to $\mathcal{F}$ with everywhere right-continuous sample
paths solves the Laplacian martingale problem on $C^2_b(\mathbb{R})$. -/
theorem isMartingaleProblemSolution_preBrownian_of_isRightContinuous
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (hrc : ∀ ω, IsRightContinuous (fun t ↦ W t ω)) :
    IsMartingaleProblemSolution (diffusionGenerator 0 1)
      {f | IsContDiffTwoBounded f} ℱ W P :=
  isMartingaleProblemSolution_preBrownian hW
    (hW.adapted.stronglyAdapted.isStronglyProgressive_of_isRightContinuous hrc)

/-- Any real pre-Brownian motion relative to $\mathcal{F}$ with everywhere continuous sample paths
solves the Laplacian martingale problem on $C^2_b(\mathbb{R})$. -/
theorem isMartingaleProblemSolution_preBrownian_of_continuous
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (fun t ↦ W t ω)) :
    IsMartingaleProblemSolution (diffusionGenerator 0 1)
      {f | IsContDiffTwoBounded f} ℱ W P :=
  isMartingaleProblemSolution_preBrownian hW
    (hW.adapted.stronglyAdapted.isStronglyProgressive_of_continuous hcont)

/-- Unconditional quadratic polynomial theorem: without any progressive-measurability or path
regularity assumption, every real pre-Brownian motion $W$ relative to $\mathcal{F}$ solves the
Laplacian martingale problem on any quadratic polynomial $q(x) = c_0 + c_1 x + c_2 x^2$. -/
theorem isMartingaleProblemSolution_preBrownian_quadratic
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P) (c₀ c₁ c₂ : ℝ) :
    IsMartingaleProblemSolution (diffusionGenerator 0 1)
      {fun x ↦ c₀ + c₁ * x + c₂ * x ^ 2} ℱ W P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  intro f hf; rw [mem_singleton_iff] at hf; subst hf
  have hd1 : deriv (fun y : ℝ ↦ c₀ + c₁ * y + c₂ * y ^ 2) = fun y ↦ c₁ + 2 * c₂ * y :=
    funext fun y ↦ ((((hasDerivAt_id y).const_mul c₁).const_add c₀).add
      ((hasDerivAt_pow 2 y).const_mul c₂)).congr_deriv (by ring) |>.deriv
  have hd2 : ∀ x, (1 / 2 : ℝ) * deriv (deriv (fun y : ℝ ↦ c₀ + c₁ * y + c₂ * y ^ 2)) x = c₂ :=
    fun x ↦ by
      have hl : HasDerivAt (fun y : ℝ ↦ c₁ + 2 * c₂ * y) (2 * c₂) x :=
        (((hasDerivAt_id x).const_mul (2 * c₂)).const_add c₁).congr_deriv (by ring)
      rw [hd1, hl.deriv]; ring
  refine ⟨fun _ ↦ ae_of_all _ fun ω ↦ ?_, ?_⟩
  · rw [show (fun s : ℝ ↦ diffusionGenerator 0 1 (fun x ↦ c₀ + c₁ * x + c₂ * x ^ 2)
        (W s.toNNReal ω)) = fun _ ↦ c₂ from funext fun s ↦ by
      rw [diffusionGenerator_zero_drift, Pi.one_apply, mul_one]; exact hd2 _]
    exact intervalIntegrable_const
  · have hM1 : Martingale (fun t ω ↦ W t ω - W 0 ω) ℱ P := hW.martingale.sub
      (martingale_const_fun ℱ P (hW.adapted.stronglyAdapted 0) (hW.integrable_eval 0))
    have hM2 : Martingale (fun t ω ↦ (W t ω ^ 2 - (t : ℝ)) - W 0 ω ^ 2) ℱ P :=
      hW.martingale_sq_sub.sub (martingale_const_fun ℱ P
        ((hW.adapted 0).pow_const 2).stronglyMeasurable
        (hW.memLp_eval 0 (p := 2) (by simp)).integrable_sq)
    rw [show dynkinProcess (diffusionGenerator 0 1) W
        (fun x ↦ c₀ + c₁ * x + c₂ * x ^ 2) =
        c₁ • (fun t ω ↦ W t ω - W 0 ω) + c₂ • (fun t ω ↦ (W t ω ^ 2 - (t : ℝ)) - W 0 ω ^ 2) from
      funext₂ fun t ω ↦ by
        simp only [dynkinProcess_apply, diffusionGenerator_zero_drift, Pi.one_apply, mul_one, hd2,
          intervalIntegral.integral_const, sub_zero, smul_eq_mul, Pi.add_apply, Pi.smul_apply]
        ring]
    exact (hM1.smul c₁).add (hM2.smul c₂)

/-- Separating non-example: on any filtered probability space, the deterministic drift process
$X_t(\omega) = t$ does not solve the Laplacian martingale problem
$(\frac{1}{2}\partial_x^2, \{\mathrm{id}\})$. -/
theorem not_isMartingaleProblemSolution_drift_laplacian
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 mΩ) : ¬ IsMartingaleProblemSolution
      (diffusionGenerator 0 1) {id} ℱ (fun t _ ↦ (t : ℝ)) P := by
  intro hsol; have h0 := hsol.integral_dynkinProcess_eq_zero (mem_singleton id) 1
  have hdyn : ∀ ω : Ω, dynkinProcess (diffusionGenerator 0 1)
      (fun t _ ↦ (t : ℝ)) id 1 ω = 1 := fun _ ↦ by
    rw [dynkinProcess_of_eq_zero _ (funext fun x ↦ diffusionGenerator_id 0 1 x)]; simp
  simp only [hdyn, integral_const, probReal_univ, one_smul] at h0; norm_num at h0

/-- Separating non-example: no real pre-Brownian motion $W$ relative to $\mathcal{F}$ under $P$
solves the drifted Laplacian martingale problem
$(\partial_x + \frac{1}{2}\partial_x^2, \{\mathrm{id}\})$. -/
theorem not_isMartingaleProblemSolution_preBrownian_drift_laplacian
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P) : ¬ IsMartingaleProblemSolution
      (diffusionGenerator 1 1) {id} ℱ W P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure; intro hsol
  have h0 := hsol.integral_dynkinProcess_eq_zero (mem_singleton id) 1
  have hdyn : ∀ ω : Ω, dynkinProcess (diffusionGenerator 1 1)
      W id 1 ω = (W 1 ω - W 0 ω) - 1 := fun _ ↦ by
    rw [dynkinProcess_apply]; simp_rw [diffusionGenerator_id, Pi.one_apply]; simp
  have hdiff_int : Integrable (fun ω ↦ W 1 ω - W 0 ω) P :=
    (hW.integrable_eval 1).sub (hW.integrable_eval 0)
  simp_rw [hdyn] at h0
  rw [integral_sub hdiff_int (integrable_const 1),
    integral_sub (hW.integrable_eval 1) (hW.integrable_eval 0),
    hW.integral_eval 1, hW.integral_eval 0, integral_const, probReal_univ, one_smul] at h0
  norm_num at h0

/-- Concrete non-vacuity witness on the nontrivial probability space
$(\mathbb{R}, \mathcal{N}(0, 1))$: the drifted random-initial-state trajectory
$X_t(\omega) = \omega + t$ solves the martingale problem for $(\partial_x, C^2_b(\mathbb{R}))$
under `ProbabilityTheory.gaussianReal` $0$ $1$, while failing the pure Laplacian martingale problem
$(\frac{1}{2}\partial_x^2, \{\mathrm{id}\})$. -/
theorem exists_isMartingaleProblemSolution_gaussianReal :
    ∃ (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace ℝ)) (X : ℝ≥0 → ℝ → ℝ),
      (∀ t, Function.Injective (X t)) ∧
      IsMartingaleProblemSolution (diffusionGenerator 1 0) {f | IsContDiffTwoBounded f}
        ℱ X (gaussianReal 0 1) ∧
      ¬ IsMartingaleProblemSolution (diffusionGenerator 0 1) {id}
        ℱ X (gaussianReal 0 1) := by
  let mR : MeasurableSpace ℝ := inferInstance
  let ℱ : Filtration ℝ≥0 mR := ⟨fun _ ↦ mR, fun _ _ _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  let X : ℝ≥0 → ℝ → ℝ := fun t ω ↦ ω + (t : ℝ)
  refine ⟨ℱ, X, fun _ _ _ h ↦ by dsimp only [X] at h; linarith, fun f hf ↦ ?_, fun hbad ↦ ?_⟩
  · have hdf_cont : Continuous (deriv f) := hf.continuous_deriv
    refine ⟨fun t ↦ ae_of_all _ fun ω ↦ ?_, ?_⟩
    · exact ((by fun_prop : Continuous (fun s : ℝ ↦ deriv f (ω + s))).intervalIntegrable
        0 (t : ℝ)).congr fun s hs ↦ by
        rw [uIoc_of_le t.coe_nonneg] at hs; simp [X, Real.coe_toNNReal s hs.1.le]
    · rw [show dynkinProcess (diffusionGenerator 1 0) X f = 0 from funext₂ fun t ω ↦ by
        have h_eq_int : (∫ s in (0 : ℝ)..(t : ℝ), diffusionGenerator 1 0 f (X s.toNNReal ω)) =
            ∫ s in (0 : ℝ)..(t : ℝ), deriv f (ω + s) :=
          intervalIntegral.integral_congr fun s hs ↦ by
            rw [uIcc_of_le t.coe_nonneg] at hs; simp [X, Real.coe_toNNReal s hs.1]
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s _ ↦ (((hf.isContDiffOneBounded.contDiff.differentiable one_ne_zero
            (ω + s)).hasDerivAt.comp s (((hasDerivAt_id s).const_add ω).congr_deriv
              (by ring))).congr_deriv (mul_one _)))
          ((by fun_prop : Continuous (fun s : ℝ ↦ deriv f (ω + s))).intervalIntegrable 0 (t : ℝ))
        rw [dynkinProcess_apply, h_eq_int, hftc]; simp [X]]
      exact martingale_zero ℝ ℱ (gaussianReal 0 1)
  · have h0 := hbad.integral_dynkinProcess_eq_zero (mem_singleton id) 1
    have hdyn : ∀ ω : ℝ, dynkinProcess (diffusionGenerator 0 1) X id 1 ω = 1 := fun ω ↦ by
      rw [dynkinProcess_of_eq_zero _ (funext fun x ↦ diffusionGenerator_id 0 1 x)]
      simp [X]
    simp only [hdyn, integral_const, probReal_univ, one_smul] at h0; norm_num at h0

end BrownianMartingaleProblem

end ProbabilityTheory
