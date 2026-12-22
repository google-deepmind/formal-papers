module

public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Independence.DisjointBlocks

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Independence.ZeroOne
import TauCeti.Dynamics.SymbolicDynamics.Shift
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Probability.Ergodic.Bernoulli.Action
import TauCeti.Probability.Independence.CondExp
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Martingale.Convergence

/-!
# Functional Dependence Measures, Hannan Projections, and Long-Memory Variance Bounds

This module develops two-sided Bernoulli shift ergodicity on `(ℤ → E, μ^{⊗ℤ})`, innovation
filtrations with remote-past $L^p$ tail triviality, Hannan martingale-difference projection
operators and their $L^2$ partial-sum variance envelope inequality (valid without absolute
summability of the projection envelope, covering long-memory dependence), Wu's (2005) physical
functional and predictive dependence measures with the inequality $\theta_{k, p} \le \delta_{k, p}$,
and the three-regime polynomial convolution variance rate for $\gamma > 1/2$.

## Main declarations

- `ProbabilityTheory.intShift`, `ProbabilityTheory.measurable_intShift`,
  `ProbabilityTheory.measurePreserving_intShift_infinitePi_const`,
  `ProbabilityTheory.ergodic_intShift_infinitePi_const`: two-sided shift on `ℤ → E` and its
  ergodicity under any i.i.d. product probability measure.
- `ProbabilityTheory.innovationFiltration`, `ProbabilityTheory.futureInnovationFiltration`,
  `ProbabilityTheory.indep_innovationFiltration_futureInnovationFiltration`,
  `ProbabilityTheory.measure_zero_or_one_iInf_innovationFiltration`,
  `ProbabilityTheory.tendsto_eLpNorm_condExp_innovationFiltration_neg`: past/future innovation
  $\sigma$-algebras, independence across the present, and remote-past $L^p$ convergence to the mean.
- `ProbabilityTheory.hannanProj`, `ProbabilityTheory.integral_hannanProj_eq_zero`,
  `ProbabilityTheory.integral_hannanProj_mul_eq_zero`, `ProbabilityTheory.summable_sq_sum_shifted`,
  `ProbabilityTheory.variance_sum_le_tsum_sq_projection_envelope`: Hannan projection operators,
  pairwise $L^2$ orthogonality, and the general filtered $L^2$ partial-sum variance bound.
- `ProbabilityTheory.causalProcess`, `ProbabilityTheory.functionalDependence`,
  `ProbabilityTheory.predictiveDependence`,
  `ProbabilityTheory.predictiveDependence_le_functionalDependence`,
  `ProbabilityTheory.variance_sum_causalProcess_le_functionalDependence`: Wu's causal process
  functional and predictive dependence measures and partial-sum variance bound.
- `ProbabilityTheory.polyConvolutionRate`,
  `ProbabilityTheory.tsum_sq_sum_shifted_div_sq_le_of_gt_one`,
  `ProbabilityTheory.tsum_sq_sum_shifted_div_sq_le_of_eq_one`,
  `ProbabilityTheory.tsum_sq_sum_shifted_div_sq_le_of_lt_one`,
  `ProbabilityTheory.tsum_sq_sum_shifted_div_sq_le_polyConvolutionRate`: three-regime polynomial
  convolution variance rates for $\gamma > 1$, $\gamma = 1$, and $1/2 < \gamma < 1$.

## References

* Dhrubajyoti Ghosh, Tucker McElroy, Soumendra Lahiri, *Polyspectral Mean Estimation of General
  Nonlinear Processes*, arXiv:2410.15187 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

section TwoSidedShift

/-- The two-sided left shift $(T x)_t = x_{t + 1}$ on $\mathbb{Z}$-indexed sequences in `E`. -/
def intShift (E : Type*) (x : ℤ → E) (t : ℤ) : E := x (t + 1)

/-- Definitional equality for `intShift`. -/
lemma intShift_def (E : Type*) : intShift E = fun x t ↦ x (t + 1) := rfl

/-- Evaluation of `intShift` at index `t`. -/
@[simp, grind =]
lemma intShift_apply (E : Type*) (x : ℤ → E) (t : ℤ) : intShift E x t = x (t + 1) := rfl

/-- Iterates of `intShift` translate sequence indices by `n`. -/
@[simp]
lemma intShift_iterate_apply (E : Type*) (n : ℕ) (x : ℤ → E) (t : ℤ) :
    (intShift E)^[n] x t = x (t + (n : ℤ)) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply, ih, intShift_apply]; push_cast; ring_nf

/-- The two-sided shift `intShift E` is measurable on `ℤ → E`. -/
@[fun_prop]
theorem measurable_intShift {E : Type*} [MeasurableSpace E] : Measurable (intShift E) :=
  Measurable.of_eval fun t ↦ measurable_pi_apply (t + 1)

/-- The two-sided shift preserves any i.i.d. product probability measure on `ℤ → E`. -/
theorem measurePreserving_intShift_infinitePi_const {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] :
    MeasurePreserving (intShift E)
      (Measure.infinitePi fun _ : ℤ ↦ μ) (Measure.infinitePi fun _ : ℤ ↦ μ) :=
  ⟨measurable_intShift,
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℤ ↦ μ) (add_left_injective 1)⟩

/-- **Ergodicity of the two-sided Bernoulli shift.** For any measurable space `E` and any
probability measure `μ` on `E`, the two-sided left shift `intShift E` is ergodic for the i.i.d.
product law `Measure.infinitePi (fun _ : ℤ ↦ μ)`. -/
theorem ergodic_intShift_infinitePi_const {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] :
    Ergodic (intShift E) (Measure.infinitePi fun _ : ℤ ↦ μ) := by
  have hshift : intShift E = SymbolicDynamics.FullShift.shift (1 : ℤ) := by
    funext x t
    simp [intShift_apply, add_comm]
  let := arrowAction (G := Multiplicative ℤ) (A := ℤ) (B := E)
  have h := TauCeti.Probability.ergodicSMul_arrowAction_multiplicative_infinitePi_const
    (Λ := ℤ) (ν := μ)
  refine Ergodic.of_preimage_eq (measurePreserving_intShift_infinitePi_const μ) fun s hs hinv ↦
    h.aeconst_of_forall_preimage_smul_ae_eq hs fun g ↦ ?_
  rw [hshift] at hinv
  have hg : (fun x : ℤ → E ↦ g • x) = SymbolicDynamics.FullShift.shift (-Multiplicative.toAdd g) :=
    funext (SymbolicDynamics.FullShift.arrowAction_multiplicative_smul_eq_shift g)
  have hk := SymbolicDynamics.FullShift.preimage_shift_zsmul_eq_of_preimage_shift_eq hinv
    (-Multiplicative.toAdd g)
  rw [smul_eq_mul, mul_one] at hk
  rw [hg, hk]

end TwoSidedShift

section InnovationFiltration

/-- Past innovation $\sigma$-algebra $\mathcal{F}_j = \sigma(\varepsilon_k : k \le j)$ on
$\mathbb{Z} \to E$. -/
@[implicit_reducible]
def innovationFiltration (E : Type*) [MeasurableSpace E] (j : ℤ) : MeasurableSpace (ℤ → E) :=
  TauCeti.Probability.blockSigma (fun k (x : ℤ → E) ↦ x k) (Set.Iic j)

/-- Definitional equality for `innovationFiltration`. -/
lemma innovationFiltration_def (E : Type*) [MeasurableSpace E] (j : ℤ) :
    innovationFiltration E j =
      TauCeti.Probability.blockSigma (fun k (x : ℤ → E) ↦ x k) (Set.Iic j) := rfl

/-- Pullback characterization of `innovationFiltration`. -/
lemma innovationFiltration_eq_comap_restrict (E : Type*) [MeasurableSpace E] (j : ℤ) :
    innovationFiltration E j =
      MeasurableSpace.comap (fun (x : ℤ → E) (k : {i : ℤ // i ≤ j}) ↦ x k.val) inferInstance :=
  TauCeti.Probability.blockSigma_eq_comap_restrict _ _

/-- `innovationFiltration E` is monotone in the time index `j : ℤ`. -/
theorem innovationFiltration_mono (E : Type*) [MeasurableSpace E] :
    Monotone (innovationFiltration E) :=
  fun _ _ h ↦ TauCeti.Probability.blockSigma_mono (Set.Iic_subset_Iic.mpr h)

/-- Every `innovationFiltration E j` is a sub-$\sigma$-algebra of the product $\sigma$-algebra. -/
theorem innovationFiltration_le (E : Type*) [MeasurableSpace E] (j : ℤ) :
    innovationFiltration E j ≤ (inferInstance : MeasurableSpace (ℤ → E)) :=
  TauCeti.Probability.blockSigma_le _ fun k _ ↦ measurable_pi_apply k

/-- Strictly future innovation $\sigma$-algebra $\mathcal{F}_j^+ = \sigma(\varepsilon_k : k > j)$
on $\mathbb{Z} \to E$. -/
@[implicit_reducible]
def futureInnovationFiltration (E : Type*) [MeasurableSpace E] (j : ℤ) :
    MeasurableSpace (ℤ → E) :=
  TauCeti.Probability.blockSigma (fun k (x : ℤ → E) ↦ x k) (Set.Ioi j)

/-- Definitional equality for `futureInnovationFiltration`. -/
lemma futureInnovationFiltration_def (E : Type*) [MeasurableSpace E] (j : ℤ) :
    futureInnovationFiltration E j =
      TauCeti.Probability.blockSigma (fun k (x : ℤ → E) ↦ x k) (Set.Ioi j) := rfl

/-- `futureInnovationFiltration E` is antitone in the time index `j : ℤ`. -/
theorem futureInnovationFiltration_anti (E : Type*) [MeasurableSpace E] :
    Antitone (futureInnovationFiltration E) :=
  fun _ _ h ↦ TauCeti.Probability.blockSigma_mono (Set.Ioi_subset_Ioi h)

/-- Every `futureInnovationFiltration E j` is a sub-$\sigma$-algebra of the ambient product
$\sigma$-algebra. -/
theorem futureInnovationFiltration_le (E : Type*) [MeasurableSpace E] (j : ℤ) :
    futureInnovationFiltration E j ≤ (inferInstance : MeasurableSpace (ℤ → E)) :=
  TauCeti.Probability.blockSigma_le _ fun k _ ↦ measurable_pi_apply k

variable {E : Type*} [MeasurableSpace E]

/-- Under any product probability measure on `ℤ → E`, the past innovation $\sigma$-algebra
`innovationFiltration E j` and strictly future innovation $\sigma$-algebra
`futureInnovationFiltration E j` are independent. -/
theorem indep_innovationFiltration_futureInnovationFiltration
    (P : ℤ → Measure E) [∀ i, IsProbabilityMeasure (P i)] (j : ℤ) :
    Indep (innovationFiltration E j) (futureInnovationFiltration E j) (Measure.infinitePi P) :=
  TauCeti.Probability.indep_blockSigma_of_disjoint
    (TauCeti.Probability.iIndepFun_eval_infinitePi P) (fun k ↦ measurable_pi_apply k)
    (Set.disjoint_left.mpr fun _ (h1 : _ ≤ j) (h2 : j < _) ↦ not_lt_of_ge h1 h2)

/-- **Remote-past Kolmogorov 0–1 law.** Every event in the remote-past intersection
$\bigcap_{L \in \mathbb{N}} \mathcal{F}_{-L}$ has probability `0` or `1` under any product
probability measure on `ℤ → E`. -/
theorem measure_zero_or_one_iInf_innovationFiltration
    (P : ℤ → Measure E) [∀ i, IsProbabilityMeasure (P i)] {s : Set (ℤ → E)}
    (hs : MeasurableSet[⨅ L : ℕ, innovationFiltration E (-(L : ℤ))] s) :
    Measure.infinitePi P s = 0 ∨ Measure.infinitePi P s = 1 := by
  let mC : ℤ → MeasurableSpace (ℤ → E) :=
    fun k ↦ MeasurableSpace.comap (fun x : ℤ → E ↦ x k) inferInstance
  have hle : (⨅ L : ℕ, innovationFiltration E (-(L : ℤ))) ≤ limsup mC atBot := by
    rw [Filter.limsup_eq]
    refine le_sInf fun M hM ↦ ?_
    obtain ⟨b, hb⟩ := Filter.eventually_atBot.mp hM
    refine (iInf_le (fun L : ℕ ↦ innovationFiltration E (-(L : ℤ))) b.natAbs).trans ?_
    rw [innovationFiltration_def, TauCeti.Probability.blockSigma_def]
    refine iSup₂_le fun k (hk : k ≤ -(b.natAbs : ℤ)) ↦ ?_
    have hkb : k ≤ b := hk.trans (neg_le.mp (by simpa [abs_le] using Int.le_natAbs (a := -b)))
    exact hb k hkb
  exact measure_zero_or_one_of_measurableSet_limsup_atBot
    (fun k ↦ (measurable_pi_apply k).comap_le)
    (TauCeti.Probability.iIndepFun_eval_infinitePi P).iIndep (hle s hs)

/-- **Automatic remote-past $L^p$ decay to the mean.** For any finite exponent $p < \infty$ and
any $X \in L^p(\mu)$ on an independent product space `(ℤ → E, Measure.infinitePi P)`, the
conditional expectation $\mathbb{E}[X \mid \mathcal{F}_{-L}]$ converges in $L^p$ to the constant
mean $\mathbb{E}[X]$ as $L \to \infty$. -/
theorem tendsto_eLpNorm_condExp_innovationFiltration_neg
    (P : ℤ → Measure E) [∀ i, IsProbabilityMeasure (P i)]
    {p : ℝ≥0∞} (hp : p ≠ ∞) {X : (ℤ → E) → ℝ} (hX : MemLp X p (Measure.infinitePi P)) :
    Tendsto (fun L : ℕ ↦ eLpNorm ((Measure.infinitePi P)[X | innovationFiltration E (-(L : ℤ))] -
      fun _ ↦ ∫ x, X x ∂Measure.infinitePi P) p (Measure.infinitePi P)) atTop (𝓝 0) := by
  set μ := Measure.infinitePi P
  let 𝔽 : ℕ → MeasurableSpace (ℤ → E) := fun L ↦ innovationFiltration E (-(L : ℤ))
  have hanti : Antitone 𝔽 := fun _ _ hmn ↦
    innovationFiltration_mono E (neg_le_neg (Int.ofNat_le.mpr hmn))
  have hle0 : 𝔽 0 ≤ (inferInstance : MeasurableSpace (ℤ → E)) := innovationFiltration_le E 0
  have hinf_le : (⨅ L : ℕ, 𝔽 L) ≤ (inferInstance : MeasurableSpace (ℤ → E)) :=
    (iInf_le 𝔽 0).trans hle0
  have hconst : μ[X | ⨅ L : ℕ, 𝔽 L] =ᵐ[μ] fun _ ↦ ∫ x, X x ∂μ :=
    TauCeti.MeasureTheory.condExp_ae_eq_integral_of_forall_zero_or_one hinf_le
      (fun _ hs ↦ measure_zero_or_one_iInf_innovationFiltration P hs) X
  have hconv : Tendsto (fun L : ℕ ↦ eLpNorm (μ[X | 𝔽 L] - μ[X | ⨅ L : ℕ, 𝔽 L]) p μ) atTop (𝓝 0) :=
    (le_total 1 p).elim
      (fun hp1 ↦ hX.tendsto_eLpNorm_condExp_iInf hanti hle0 hp1 hp)
      (fun hp1 ↦ TauCeti.MeasureTheory.tendsto_eLpNorm_of_tendsto_eLpNorm_one hp1
        (MeasureTheory.tendsto_eLpNorm_condExp_iInf hanti hle0 X))
  exact hconv.congr fun L ↦ eLpNorm_congr_ae (Filter.EventuallyEq.sub .rfl hconst)

end InnovationFiltration

section HannanProjections

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- The Hannan martingale-difference projection operator
$\mathcal{P}_j X = \mathbb{E}[X \mid \mathcal{F}_j] - \mathbb{E}[X \mid \mathcal{F}_{j - 1}]$
associated with a $\mathbb{Z}$-indexed filtration `ℱ`. -/
noncomputable def hannanProj (ℱ : ℤ → MeasurableSpace Ω) (P : Measure Ω)
    (X : Ω → ℝ) (j : ℤ) : Ω → ℝ :=
  P[X | ℱ j] - P[X | ℱ (j - 1)]

/-- Definitional equality for `hannanProj`. -/
lemma hannanProj_def (ℱ : ℤ → MeasurableSpace Ω) (P : Measure Ω) (X : Ω → ℝ) (j : ℤ) :
    hannanProj ℱ P X j = P[X | ℱ j] - P[X | ℱ (j - 1)] := rfl

/-- Pointwise evaluation of `hannanProj`. -/
@[simp, grind =]
lemma hannanProj_apply (ℱ : ℤ → MeasurableSpace Ω) (P : Measure Ω) (X : Ω → ℝ) (j : ℤ) (ω : Ω) :
    hannanProj ℱ P X j ω = P[X | ℱ j] ω - P[X | ℱ (j - 1)] ω := rfl

/-- When `ℱ` is monotone, `hannanProj ℱ P X j` is strongly `ℱ j`-measurable. -/
theorem hannanProj_stronglyMeasurable {ℱ : ℤ → MeasurableSpace Ω} (hmono : Monotone ℱ)
    (X : Ω → ℝ) (j : ℤ) : StronglyMeasurable[ℱ j] (hannanProj ℱ P X j) :=
  stronglyMeasurable_condExp.sub (stronglyMeasurable_condExp.mono (hmono (by omega)))

/-- Conditional expectation contraction implies `hannanProj ℱ P X j ∈ L^p(P)` for `1 ≤ p`. -/
theorem memLp_hannanProj {ℱ : ℤ → MeasurableSpace Ω} {p : ℝ≥0∞} (hp : 1 ≤ p) {X : Ω → ℝ}
    (hX : MemLp X p P) (j : ℤ) : MemLp (hannanProj ℱ P X j) p P :=
  (hX.condExp hp).sub (hX.condExp hp)

/-- Every Hannan projection has mean zero. -/
theorem integral_hannanProj_eq_zero [IsFiniteMeasure P] {ℱ : ℤ → MeasurableSpace Ω}
    (hle : ∀ j, ℱ j ≤ mΩ) (X : Ω → ℝ) (j : ℤ) : ∫ ω, hannanProj ℱ P X j ω ∂P = 0 := by
  change ∫ ω, (P[X | ℱ j] ω - P[X | ℱ (j - 1)] ω) ∂P = 0
  rw [integral_sub integrable_condExp integrable_condExp,
    integral_condExp (hle j), integral_condExp (hle (j - 1)), sub_self]

/-- For an `ℱ t`-measurable integrable variable `X`, every strictly future Hannan projection
(`t < j`) vanishes almost everywhere. -/
theorem hannanProj_ae_eq_zero_of_lt [IsFiniteMeasure P] {ℱ : ℤ → MeasurableSpace Ω}
    (hmono : Monotone ℱ) (hle : ∀ j, ℱ j ≤ mΩ) {X : Ω → ℝ} {t j : ℤ}
    (hX_meas : StronglyMeasurable[ℱ t] X) (hX_int : Integrable X P) (htj : t < j) :
    hannanProj ℱ P X j =ᵐ[P] 0 := by
  have h1 : P[X | ℱ j] = X :=
    condExp_of_stronglyMeasurable (hle j) (hX_meas.mono (hmono (le_of_lt htj))) hX_int
  have h2 : P[X | ℱ (j - 1)] = X :=
    condExp_of_stronglyMeasurable (hle (j - 1)) (hX_meas.mono (hmono (by omega))) hX_int
  filter_upwards with ω
  simp [hannanProj_apply, h1, h2]

/-- Hannan projections are linear over finite sums up to almost-everywhere equality. -/
theorem hannanProj_sum_ae {ι : Type*} {s : Finset ι}
    {ℱ : ℤ → MeasurableSpace Ω} {X : ι → Ω → ℝ} (hX : ∀ i ∈ s, Integrable (X i) P) (j : ℤ) :
    hannanProj ℱ P (∑ i ∈ s, X i) j =ᵐ[P] ∑ i ∈ s, hannanProj ℱ P (X i) j := by
  filter_upwards [condExp_finsetSum hX (ℱ j), condExp_finsetSum hX (ℱ (j - 1))] with ω h1 h2
  simp only [hannanProj_apply, Finset.sum_apply, h1, h2, Finset.sum_sub_distrib]

/-- **Orthogonality of Hannan projections across distinct innovations.** For `j₁ ≠ j₂` and
square-integrable `X, Y ∈ L²(P)`, the Hannan projections `hannanProj ℱ P X j₁` and
`hannanProj ℱ P Y j₂` are orthogonal in `L²(P)`. -/
theorem integral_hannanProj_mul_eq_zero [IsFiniteMeasure P] {ℱ : ℤ → MeasurableSpace Ω}
    (hmono : Monotone ℱ) (hle : ∀ j, ℱ j ≤ mΩ) {X Y : Ω → ℝ}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) {j₁ j₂ : ℤ} (hne : j₁ ≠ j₂) :
    ∫ ω, hannanProj ℱ P X j₁ ω * hannanProj ℱ P Y j₂ ω ∂P = 0 := by
  have hlt : ∀ {U V : Ω → ℝ} {a b : ℤ}, MemLp U 2 P → MemLp V 2 P → a < b →
      ∫ ω, hannanProj ℱ P U a ω * hannanProj ℱ P V b ω ∂P = 0 := by
    intro U V a b hU hV hab
    have hUa : StronglyMeasurable[ℱ (b - 1)] (hannanProj ℱ P U a) :=
      (hannanProj_stronglyMeasurable hmono U a).mono (hmono (by omega))
    have hprod_int : Integrable (hannanProj ℱ P U a * hannanProj ℱ P V b) P :=
      (memLp_hannanProj one_le_two hU a).integrable_mul (memLp_hannanProj one_le_two hV b)
    have hVb_int : Integrable (hannanProj ℱ P V b) P :=
      (memLp_hannanProj one_le_two hV b).integrable one_le_two
    have hcond_zero : P[hannanProj ℱ P V b | ℱ (b - 1)] =ᵐ[P] 0 := by
      have hsub := condExp_sub (integrable_condExp (m := ℱ b) (μ := P) (f := V))
        (integrable_condExp (m := ℱ (b - 1)) (μ := P) (f := V)) (ℱ (b - 1))
      have htow := condExp_condExp_of_le (μ := P) (f := V)
        (hmono (show b - 1 ≤ b by omega)) (hle b)
      have hself := condExp_condExp_of_le (μ := P) (f := V) (le_refl (ℱ (b - 1))) (hle (b - 1))
      filter_upwards [hsub, htow, hself] with ω h1 h2 h3
      change P[P[V | ℱ b] - P[V | ℱ (b - 1)] | ℱ (b - 1)] ω = 0
      rw [h1, Pi.sub_apply, h2, h3, sub_self]
    calc ∫ ω, hannanProj ℱ P U a ω * hannanProj ℱ P V b ω ∂P
        = ∫ ω, P[hannanProj ℱ P U a * hannanProj ℱ P V b | ℱ (b - 1)] ω ∂P :=
          (integral_condExp (hle (b - 1))).symm
      _ = ∫ ω, hannanProj ℱ P U a ω * P[hannanProj ℱ P V b | ℱ (b - 1)] ω ∂P :=
          integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hUa hprod_int hVb_int)
      _ = ∫ ω, (0 : ℝ) ∂P := integral_congr_ae (hcond_zero.mono fun ω hω ↦ by simp [hω])
      _ = 0 := integral_zero _ _
  rcases lt_or_gt_of_ne hne with h | h
  · exact hlt hX hY h
  · simpa only [mul_comm] using hlt hY hX h

private lemma sum_Ioc_hannanProj_eq_sub {ℱ : ℤ → MeasurableSpace Ω} (P : Measure Ω)
    (S : Ω → ℝ) {a b : ℤ} (hab : a ≤ b) (ω : Ω) :
    ∑ j ∈ Finset.Ioc a b, hannanProj ℱ P S j ω = P[S | ℱ b] ω - P[S | ℱ a] ω := by
  obtain ⟨k, rfl⟩ := Int.exists_add_of_le hab
  clear hab
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Ioc a (a + ((k + 1 : ℕ) : ℤ)) =
        insert (a + ((k + 1 : ℕ) : ℤ)) (Finset.Ioc a (a + (k : ℤ))) := by
      ext j; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hnotmem : a + ((k + 1 : ℕ) : ℤ) ∉ Finset.Ioc a (a + (k : ℤ)) := by
      simp only [Finset.mem_Ioc]; omega
    rw [hsplit, Finset.sum_insert hnotmem, ih, hannanProj_apply,
      show a + ((k + 1 : ℕ) : ℤ) - 1 = a + (k : ℤ) by push_cast; ring]
    ring

private lemma integral_sq_sum_Ioc_hannanProj [IsFiniteMeasure P] {ℱ : ℤ → MeasurableSpace Ω}
    (hmono : Monotone ℱ) (hle : ∀ j, ℱ j ≤ mΩ) {S : Ω → ℝ} (hS : MemLp S 2 P) (a b : ℤ) :
    ∫ ω, (∑ j ∈ Finset.Ioc a b, hannanProj ℱ P S j ω) ^ 2 ∂P =
      ∑ j ∈ Finset.Ioc a b, ∫ ω, (hannanProj ℱ P S j ω) ^ 2 ∂P := by
  have hexp : ∀ ω, (∑ j ∈ Finset.Ioc a b, hannanProj ℱ P S j ω) ^ 2 =
      ∑ j ∈ Finset.Ioc a b, ∑ k ∈ Finset.Ioc a b,
        hannanProj ℱ P S j ω * hannanProj ℱ P S k ω := fun ω ↦ by
    rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _
  simp_rw [hexp]
  rw [integral_finsetSum (Finset.Ioc a b) (f := fun j ω ↦ ∑ k ∈ Finset.Ioc a b,
    hannanProj ℱ P S j ω * hannanProj ℱ P S k ω) fun j _ ↦
      integrable_finsetSum (Finset.Ioc a b) fun k _ ↦
        (memLp_hannanProj one_le_two hS j).integrable_mul (memLp_hannanProj one_le_two hS k)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [integral_finsetSum (Finset.Ioc a b) (f := fun k ω ↦
    hannanProj ℱ P S j ω * hannanProj ℱ P S k ω) fun k _ ↦
      (memLp_hannanProj one_le_two hS j).integrable_mul (memLp_hannanProj one_le_two hS k),
    Finset.sum_eq_single j]
  · simp_rw [sq]
  · intro k _ hkj; exact integral_hannanProj_mul_eq_zero hmono hle hS hS hkj.symm
  · intro hnot; exact (hnot hj).elim

/-- Square-summability of a nonnegative envelope `π : ℕ → ℝ` implies summability over `j : ℤ` of
the squared finite-horizon shifted projection sums. No `Summable π` hypothesis is needed. -/
theorem summable_sq_sum_shifted {π : ℕ → ℝ} (hπ_sq : Summable (fun k : ℕ ↦ (π k) ^ 2)) (m : ℕ) :
    Summable (fun j : ℤ ↦
      (∑ t ∈ Finset.range m, if j ≤ (t : ℤ) then π ((t : ℤ) - j).toNat else 0) ^ 2) := by
  have hsingle : ∀ t : ℕ, Summable (fun j : ℤ ↦
      (if j ≤ (t : ℤ) then π ((t : ℤ) - j).toNat else 0) ^ 2) := fun t ↦ by
    let e : ℕ → ℤ := fun k ↦ (t : ℤ) - (k : ℤ)
    have he_inj : Function.Injective e := fun k₁ k₂ h ↦ by dsimp [e] at h; omega
    rw [← Function.Injective.summable_iff he_inj]
    · exact hπ_sq.congr fun k ↦ by
        have hle : e k ≤ (t : ℤ) := by dsimp [e]; omega
        have hnat : ((t : ℤ) - e k).toNat = k := by dsimp [e]; omega
        simp [hle, hnat]
    · intro j hj
      by_cases hjt : j ≤ (t : ℤ)
      · exact (hj ⟨((t : ℤ) - j).toNat, by dsimp [e]; omega⟩).elim
      · simp [hjt]
  have hdom : Summable (fun j : ℤ ↦ (m : ℝ) * ∑ t ∈ Finset.range m,
      (if j ≤ (t : ℤ) then π ((t : ℤ) - j).toNat else 0) ^ 2) :=
    (summable_sum (s := Finset.range m) fun t _ ↦ hsingle t).mul_left (m : ℝ)
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun j ↦ ?_) hdom
  simpa only [Finset.card_range] using
    sq_sum_le_card_mul_sum_sq (s := Finset.range m)
      (f := fun t ↦ if j ≤ (t : ℤ) then π ((t : ℤ) - j).toNat else 0)

private lemma integral_sq_eq_eLpNorm_toReal_sq {f : Ω → ℝ} (hf : MemLp f 2 P) :
    ∫ ω, (f ω) ^ 2 ∂P = ((eLpNorm f 2 P).toReal) ^ 2 := by
  rw [← Lp.norm_toLp f hf, ← Lp.integral_norm_sq_eq_norm_sq (hf.toLp f)]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with ω hω
  simp [hω, Real.norm_eq_abs, sq_abs]

/-- **Hannan $L^2$ partial-sum variance envelope inequality.** Let `X_0, …, X_{m-1} ∈ L²(P)` be
adapted to a filtration `ℱ` with vanishing remote-past conditional expectations
$\mathbb{E}[X_t \mid \mathcal{F}_{-L}] \to \mathbb{E}[X_t]$ in $L^2(P)$. If each Hannan
projection obeys $\|\mathcal{P}_j X_t\|_{L^2} \le \pi(t - j)$ for a square-summable envelope
`π : ℕ → ℝ` (without requiring `Summable π`), then
$$\mathrm{Var}\!\left(\sum_{t = 0}^{m - 1} X_t\right) \le \sum_{j \in \mathbb{Z}}
\left(\sum_{\substack{0 \le t < m \\ j \le t}} \pi(t - j)\right)^2.$$ -/
theorem variance_sum_le_tsum_sq_projection_envelope [IsProbabilityMeasure P]
    {ℱ : ℤ → MeasurableSpace Ω} (hmono : Monotone ℱ) (hle : ∀ j, ℱ j ≤ mΩ)
    {m : ℕ} {X : ℕ → Ω → ℝ}
    (hmem : ∀ t ∈ Finset.range m, MemLp (X t) 2 P)
    (hadapt : ∀ t ∈ Finset.range m, StronglyMeasurable[ℱ (t : ℤ)] (X t))
    (hremote : ∀ t ∈ Finset.range m,
      Tendsto (fun L : ℕ ↦ eLpNorm (P[X t | ℱ (-(L : ℤ))] - fun _ ↦ ∫ ω, X t ω ∂P) 2 P)
        atTop (𝓝 0))
    {π : ℕ → ℝ} (hπ_nonneg : ∀ k, 0 ≤ π k) (hπ_sq : Summable (fun k : ℕ ↦ (π k) ^ 2))
    (hproj : ∀ t ∈ Finset.range m, ∀ j : ℤ, j ≤ (t : ℤ) →
      eLpNorm (hannanProj ℱ P (X t) j) 2 P ≤ ENNReal.ofReal (π ((t : ℤ) - j).toNat)) :
    Var[∑ t ∈ Finset.range m, X t; P] ≤
      ∑' j : ℤ, (∑ t ∈ Finset.range m, if j ≤ (t : ℤ) then π ((t : ℤ) - j).toNat else 0) ^ 2 := by
  let S : Ω → ℝ := ∑ t ∈ Finset.range m, X t
  have hS_mem : MemLp S 2 P := memLp_finsetSum' (Finset.range m) hmem
  have hS_int : Integrable S P := hS_mem.integrable one_le_two
  have hS_adapt : StronglyMeasurable[ℱ (m : ℤ)] S :=
    Finset.stronglyMeasurable_sum (Finset.range m) fun t ht ↦
      (hadapt t ht).mono (hmono (Int.ofNat_le.mpr (le_of_lt (Finset.mem_range.mp ht))))
  have hS_remote : Tendsto
      (fun L : ℕ ↦ eLpNorm (P[S | ℱ (-(L : ℤ))] - fun _ ↦ ∫ ω, S ω ∂P) 2 P) atTop (𝓝 0) := by
    have hsum_tend : Tendsto (fun L : ℕ ↦ ∑ t ∈ Finset.range m,
        eLpNorm (P[X t | ℱ (-(L : ℤ))] - fun _ ↦ ∫ ω, X t ω ∂P) 2 P) atTop (𝓝 0) := by
      simpa only [Finset.sum_const_zero] using
        tendsto_finsetSum (Finset.range m) fun t ht ↦ hremote t ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_tend
      (fun _ ↦ zero_le) fun L ↦ ?_
    have hint_sum : ∫ ω, S ω ∂P = ∑ t ∈ Finset.range m, ∫ ω, X t ω ∂P := by
      change ∫ ω, (∑ t ∈ Finset.range m, X t) ω ∂P = _
      simp_rw [Finset.sum_apply]
      exact integral_finsetSum (Finset.range m) fun t ht ↦ (hmem t ht).integrable one_le_two
    have hS_eq : P[S | ℱ (-(L : ℤ))] - (fun _ ↦ ∫ ω, S ω ∂P) =ᵐ[P]
        ∑ t ∈ Finset.range m, (P[X t | ℱ (-(L : ℤ))] - fun _ ↦ ∫ ω, X t ω ∂P) := by
      filter_upwards [condExp_finsetSum (fun t ht ↦ (hmem t ht).integrable one_le_two)
        (ℱ (-(L : ℤ)))] with ω hω
      change P[∑ t ∈ Finset.range m, X t | ℱ (-(L : ℤ))] ω - ∫ ω', S ω' ∂P = _
      rw [hω, hint_sum]
      simp only [Finset.sum_apply, Pi.sub_apply, Finset.sum_sub_distrib]
    rw [eLpNorm_congr_ae hS_eq]
    exact eLpNorm_sum_le one_le_two
  have hvar_lim : Tendsto (fun L : ℕ ↦ ∫ ω, (S ω - P[S | ℱ (-(L : ℤ))] ω) ^ 2 ∂P)
      atTop (𝓝 (Var[S; P])) := by
    rw [variance_eq_integral hS_mem.aemeasurable]
    have hdiff_mem : ∀ L : ℕ, MemLp (S - P[S | ℱ (-(L : ℤ))]) 2 P := fun L ↦
      hS_mem.sub (hS_mem.condExp one_le_two)
    have hcent_mem : MemLp (S - fun _ ↦ ∫ ω', S ω' ∂P) 2 P := hS_mem.sub (memLp_const _)
    have hLp : Tendsto (fun L : ℕ ↦ (hdiff_mem L).toLp (S - P[S | ℱ (-(L : ℤ))])) atTop
        (𝓝 (hcent_mem.toLp (S - fun _ ↦ ∫ ω', S ω' ∂P))) := by
      rw [tendsto_iff_edist_tendsto_0]
      refine hS_remote.congr fun L ↦ ?_
      rw [Lp.edist_toLp_toLp]
      have hsub : (S - P[S | ℱ (-(L : ℤ))]) - (S - fun _ ↦ ∫ ω', S ω' ∂P) =
          -(P[S | ℱ (-(L : ℤ))] - fun _ ↦ ∫ ω', S ω' ∂P) := by ext ω; simp
      rw [hsub, eLpNorm_neg]
    have hnorm_eq : ∀ L : ℕ, ‖(hdiff_mem L).toLp (S - P[S | ℱ (-(L : ℤ))])‖ ^ 2 =
        ∫ ω, (S ω - P[S | ℱ (-(L : ℤ))] ω) ^ 2 ∂P := fun L ↦ by
      rw [Lp.norm_toLp, ← integral_sq_eq_eLpNorm_toReal_sq (hdiff_mem L)]; rfl
    have hnorm_lim : ‖hcent_mem.toLp (S - fun _ ↦ ∫ ω', S ω' ∂P)‖ ^ 2 =
        ∫ ω, (S ω - ∫ ω', S ω' ∂P) ^ 2 ∂P := by
      rw [Lp.norm_toLp, ← integral_sq_eq_eLpNorm_toReal_sq hcent_mem]; rfl
    simpa only [hnorm_eq, hnorm_lim] using hLp.norm.pow 2
  have hproj_S : ∀ j : ℤ, ∫ ω, (hannanProj ℱ P S j ω) ^ 2 ∂P ≤
      (∑ t ∈ Finset.range m, if j ≤ (t : ℤ) then π ((t : ℤ) - j).toNat else 0) ^ 2 := fun j ↦ by
    rw [integral_sq_eq_eLpNorm_toReal_sq (memLp_hannanProj one_le_two hS_mem j)]
    have heLp : eLpNorm (hannanProj ℱ P S j) 2 P ≤
        ENNReal.ofReal (∑ t ∈ Finset.range m,
          if j ≤ (t : ℤ) then π ((t : ℤ) - j).toNat else 0) := by
      rw [eLpNorm_congr_ae (hannanProj_sum_ae (ℱ := ℱ)
        (fun t ht ↦ (hmem t ht).integrable one_le_two) j)]
      calc eLpNorm (∑ t ∈ Finset.range m, hannanProj ℱ P (X t) j) 2 P
          ≤ ∑ t ∈ Finset.range m, eLpNorm (hannanProj ℱ P (X t) j) 2 P := eLpNorm_sum_le one_le_two
        _ ≤ ∑ t ∈ Finset.range m, ENNReal.ofReal
              (if j ≤ (t : ℤ) then π ((t : ℤ) - j).toNat else 0) := by
            refine Finset.sum_le_sum fun t ht ↦ ?_
            split_ifs with hjt
            · exact hproj t ht j hjt
            · rw [eLpNorm_congr_ae (hannanProj_ae_eq_zero_of_lt hmono hle (hadapt t ht)
                ((hmem t ht).integrable one_le_two) (not_le.mp hjt)),
                eLpNorm_zero, ENNReal.ofReal_zero]
        _ = ENNReal.ofReal (∑ t ∈ Finset.range m,
              if j ≤ (t : ℤ) then π ((t : ℤ) - j).toNat else 0) := by
            rw [ENNReal.ofReal_sum_of_nonneg]
            intro t _; split_ifs; exacts [hπ_nonneg _, le_rfl]
    have hnonneg : 0 ≤ ∑ t ∈ Finset.range m,
        if j ≤ (t : ℤ) then π ((t : ℤ) - j).toNat else 0 :=
      Finset.sum_nonneg fun t _ ↦ by split_ifs; exacts [hπ_nonneg _, le_rfl]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg
      ((ENNReal.toReal_mono ENNReal.ofReal_ne_top heLp).trans_eq (ENNReal.toReal_ofReal hnonneg)) 2
  refine le_of_tendsto hvar_lim (Eventually.of_forall fun L ↦ ?_)
  have hPm : P[S | ℱ (m : ℤ)] = S := condExp_of_stronglyMeasurable (hle m) hS_adapt hS_int
  have htel : ∀ ω, S ω - P[S | ℱ (-(L : ℤ))] ω =
      ∑ j ∈ Finset.Ioc (-(L : ℤ)) (m : ℤ), hannanProj ℱ P S j ω := fun ω ↦ by
    rw [sum_Ioc_hannanProj_eq_sub P S (by omega), hPm]
  simp_rw [htel]
  rw [integral_sq_sum_Ioc_hannanProj hmono hle hS_mem (-(L : ℤ)) (m : ℤ)]
  exact (Finset.sum_le_sum fun j _ ↦ hproj_S j).trans
    ((summable_sq_sum_shifted hπ_sq m).sum_le_tsum _ fun _ _ ↦ sq_nonneg _)

end HannanProjections

section CausalProcessDefs

/-- Causal process $X_t(x) = G(x_t, x_{t-1}, x_{t-2}, \dots)$ generated by a functional
`G : (ℕ → E) → ℝ` acting on the past innovations of `x : ℤ → E`. -/
def causalProcess {E : Type*} (G : (ℕ → E) → ℝ) (t : ℤ) (x : ℤ → E) : ℝ :=
  G (fun k : ℕ ↦ x (t - (k : ℤ)))

/-- Definitional equality for `causalProcess`. -/
lemma causalProcess_def {E : Type*} (G : (ℕ → E) → ℝ) :
    causalProcess G = fun t x ↦ G (fun k : ℕ ↦ x (t - (k : ℤ))) := rfl

/-- Evaluation of `causalProcess` at time `t` and innovation sequence `x`. -/
@[simp, grind =]
lemma causalProcess_apply {E : Type*} (G : (ℕ → E) → ℝ) (t : ℤ) (x : ℤ → E) :
    causalProcess G t x = G (fun k : ℕ ↦ x (t - (k : ℤ))) := rfl

/-- Applying the two-sided shift advances the time index of a causal process by `1`. -/
lemma causalProcess_intShift {E : Type*} (G : (ℕ → E) → ℝ) (t : ℤ) (x : ℤ → E) :
    causalProcess G t (intShift E x) = causalProcess G (t + 1) x := by
  simp only [causalProcess_apply, intShift_apply]; congr 1; ext k; congr 1; ring

end CausalProcessDefs

section WuFunctionalDependence

variable {E : Type*} [MeasurableSpace E]

/-- A measurable causal functional produces an `innovationFiltration E t`-measurable process. -/
theorem measurable_innovationFiltration_causalProcess {G : (ℕ → E) → ℝ} (hG : Measurable G)
    (t : ℤ) : Measurable[innovationFiltration E t] (causalProcess G t) := by
  have hlag : @Measurable (ℤ → E) (ℕ → E) (innovationFiltration E t) inferInstance
      (fun x (k : ℕ) ↦ x (t - (k : ℤ))) :=
    @Measurable.of_eval (ℤ → E) ℕ (fun _ ↦ E) (innovationFiltration E t) _ _ fun k ↦
      TauCeti.Probability.measurable_blockSigma_of_mem
        (Z := fun i (x : ℤ → E) ↦ x i) (S := Set.Iic t) (show t - (k : ℤ) ≤ t by omega)
  exact hG.comp hlag

/-- Under an i.i.d. innovation measure `Measure.infinitePi (fun _ : ℤ ↦ μ)`, a measurable causal
process is identically distributed across all time indices `s, t : ℤ`. -/
theorem identDistrib_causalProcess {G : (ℕ → E) → ℝ} (hG : Measurable G)
    (μ : Measure E) [IsProbabilityMeasure μ] (s t : ℤ) :
    IdentDistrib (causalProcess G s) (causalProcess G t)
      (Measure.infinitePi fun _ : ℤ ↦ μ) (Measure.infinitePi fun _ : ℤ ↦ μ) := by
  have hmeas (r : ℤ) : Measurable (fun (x : ℤ → E) (k : ℕ) ↦ x (r - (k : ℤ))) :=
    Measurable.of_eval fun k ↦ measurable_pi_apply _
  have hmap (r : ℤ) : (Measure.infinitePi fun _ : ℤ ↦ μ).map
      (fun (x : ℤ → E) (k : ℕ) ↦ x (r - (k : ℤ))) = Measure.infinitePi fun _ : ℕ ↦ μ :=
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℤ ↦ μ)
      (fun k₁ k₂ (h : r - (k₁ : ℤ) = r - (k₂ : ℤ)) ↦ by omega)
  refine ⟨(hG.comp (hmeas s)).aemeasurable, (hG.comp (hmeas t)).aemeasurable, ?_⟩
  rw [show causalProcess G s = G ∘ (fun (x : ℤ → E) (k : ℕ) ↦ x (s - (k : ℤ))) from rfl,
    show causalProcess G t = G ∘ (fun (x : ℤ → E) (k : ℕ) ↦ x (t - (k : ℤ))) from rfl,
    ← Measure.map_map hG (hmeas s), ← Measure.map_map hG (hmeas t), hmap s, hmap t]

/-- Wu's (2005) physical functional dependence measure
$\delta_{k, p}(G, \mu) = \|G(\varepsilon_0, \dots, \varepsilon_{-k}, \dots) -
G(\varepsilon_0, \dots, \varepsilon'_{-k}, \dots)\|_{L^p}$ at lag `k : ℕ`. -/
noncomputable def functionalDependence (G : (ℕ → E) → ℝ) (μ : Measure E)
    (p : ℝ≥0∞) (k : ℕ) : ℝ≥0∞ :=
  eLpNorm (fun z : (ℕ → E) × E ↦ G z.1 - G (Function.update z.1 k z.2)) p
    ((Measure.infinitePi fun _ : ℕ ↦ μ).prod μ)

/-- Definitional equality for `functionalDependence`. -/
lemma functionalDependence_def (G : (ℕ → E) → ℝ) (μ : Measure E) (p : ℝ≥0∞) (k : ℕ) :
    functionalDependence G μ p k =
      eLpNorm (fun z : (ℕ → E) × E ↦ G z.1 - G (Function.update z.1 k z.2)) p
        ((Measure.infinitePi fun _ : ℕ ↦ μ).prod μ) := rfl

/-- Wu's (2005) predictive dependence measure
$\theta_{k, p}(G, \mu) = \|\mathcal{P}_{-k} X_0\|_{L^p}$ at lag `k : ℕ`. -/
noncomputable def predictiveDependence (G : (ℕ → E) → ℝ) (μ : Measure E)
    (p : ℝ≥0∞) (k : ℕ) : ℝ≥0∞ :=
  eLpNorm (hannanProj (innovationFiltration E) (Measure.infinitePi fun _ : ℤ ↦ μ)
    (causalProcess G 0) (-(k : ℤ))) p (Measure.infinitePi fun _ : ℤ ↦ μ)

/-- Definitional equality for `predictiveDependence`. -/
lemma predictiveDependence_def (G : (ℕ → E) → ℝ) (μ : Measure E) (p : ℝ≥0∞) (k : ℕ) :
    predictiveDependence G μ p k =
      eLpNorm (hannanProj (innovationFiltration E) (Measure.infinitePi fun _ : ℤ ↦ μ)
        (causalProcess G 0) (-(k : ℤ))) p (Measure.infinitePi fun _ : ℤ ↦ μ) := rfl

private lemma measurable_update_pi {ι : Type*} [DecidableEq ι] (k : ι) :
    Measurable (fun z : (ι → E) × E ↦ Function.update z.1 k z.2) :=
  Measurable.of_eval fun i ↦ by
    by_cases hi : i = k
    · subst hi; simpa only [Function.update_self] using measurable_snd
    · have h1 : Measurable (fun z : (ι → E) × E ↦ z.1 i) :=
        (measurable_pi_apply i).comp measurable_fst
      simpa only [Function.update_of_ne hi] using h1

private lemma measurePreserving_swap_update (μ : Measure E) [IsProbabilityMeasure μ] (k : ℤ) :
    MeasurePreserving (fun z : (ℤ → E) × E ↦ (Function.update z.1 k z.2, z.1 k))
      ((Measure.infinitePi fun _ : ℤ ↦ μ).prod μ)
      ((Measure.infinitePi fun _ : ℤ ↦ μ).prod μ) := by
  set P : Measure (ℤ → E) := Measure.infinitePi fun _ : ℤ ↦ μ
  let J : Set ℤ := {k}ᶜ
  set Prest : Measure (J → E) := Measure.infinitePi fun _ : J ↦ μ
  let split : (ℤ → E) → (J → E) × E := fun x ↦ (J.domRestrict x, x k)
  let join : (J → E) × E → (ℤ → E) :=
    fun p i ↦ if h : i = k then p.2 else p.1 ⟨i, h⟩
  have hsplit_meas : Measurable split :=
    (Set.measurable_restrict J).prodMk (measurable_pi_apply k)
  have hjoin_meas : Measurable join := Measurable.of_eval fun i ↦ by
    by_cases h : i = k
    · subst h; simpa only [join, ↓reduceDIte] using measurable_snd
    · have h1 : Measurable (fun p : (J → E) × E ↦ p.1 ⟨i, h⟩) :=
        (measurable_pi_apply (⟨i, h⟩ : J)).comp measurable_fst
      simpa only [join, h, ↓reduceDIte] using h1
  have hsplit_mp : MeasurePreserving split P (Prest.prod μ) := by
    refine ⟨hsplit_meas, ?_⟩
    have hind : IndepFun (fun x : ℤ → E ↦ J.domRestrict x) (fun x ↦ x k) P := by
      have h := TauCeti.Probability.indepFun_domRestrict_infinitePi (fun _ : ℤ ↦ μ)
        (S := J) (T := {k}) disjoint_compl_left
      exact h.comp measurable_id (measurable_pi_apply (⟨k, rfl⟩ : ({k} : Set ℤ)))
    rw [hind.map_prod_eq_prod_map_map (Set.measurable_restrict _).aemeasurable
      (measurable_pi_apply k).aemeasurable, Measure.infinitePi_map_restrict',
      Measure.infinitePi_map_eval]
  have hjoin_split : join ∘ split = id := by
    ext x i; by_cases h : i = k <;> simp [join, split, h]
  have hjoin_mp : MeasurePreserving join (Prest.prod μ) P :=
    ⟨hjoin_meas, by rw [← hsplit_mp.map_eq, Measure.map_map hjoin_meas hsplit_meas,
      hjoin_split, Measure.map_id]⟩
  have hassoc := MeasureTheory.measurePreserving_prodAssoc Prest μ μ
  have hto_mp := hassoc.comp (hsplit_mp.prod (MeasurePreserving.id μ))
  have hfrom_mp := (hjoin_mp.prod (MeasurePreserving.id μ)).comp
    (MeasurePreserving.symm MeasurableEquiv.prodAssoc hassoc)
  have hmid_mp : MeasurePreserving (Prod.map id Prod.swap)
      (Prest.prod (μ.prod μ)) (Prest.prod (μ.prod μ)) :=
    (MeasurePreserving.id Prest).prod Measure.measurePreserving_swap
  have hcomp : (fun z : (ℤ → E) × E ↦ (Function.update z.1 k z.2, z.1 k)) =
      ((Prod.map join id ∘ ⇑MeasurableEquiv.prodAssoc.symm) ∘
        Prod.map id Prod.swap ∘
        (⇑MeasurableEquiv.prodAssoc ∘ Prod.map split id)) := by
    ext ⟨x, e⟩ i
    · by_cases h : i = k
      · subst h; simp [join, split, MeasurableEquiv.prodAssoc]
      · simp [join, split, h, MeasurableEquiv.prodAssoc]
    · rfl
  rw [hcomp]
  exact hfrom_mp.comp (hmid_mp.comp hto_mp)

/-- **Wu's (2005) Theorem 1 (`θ_{k, p} ≤ δ_{k, p}`).** For any measurable causal functional
`G : (ℕ → E) → ℝ`, probability law `μ` on `E`, exponent `1 ≤ p`, and lag `k : ℕ`, the predictive
dependence measure is bounded above by the physical functional dependence measure. -/
theorem predictiveDependence_le_functionalDependence {G : (ℕ → E) → ℝ} (hG : Measurable G)
    (μ : Measure E) [IsProbabilityMeasure μ] {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hG_int : Integrable (causalProcess G 0) (Measure.infinitePi fun _ : ℤ ↦ μ)) (k : ℕ) :
    predictiveDependence G μ p k ≤ functionalDependence G μ p k := by
  set P : Measure (ℤ → E) := Measure.infinitePi fun _ : ℤ ↦ μ
  set Q : Measure ((ℤ → E) × E) := P.prod μ
  let X : (ℤ → E) → ℝ := causalProcess G 0
  let X₁ : (ℤ → E) × E → ℝ := fun z ↦ X z.1
  let X₂ : (ℤ → E) × E → ℝ := fun z ↦ X (Function.update z.1 (-(k : ℤ)) z.2)
  let swap : (ℤ → E) × E → (ℤ → E) × E :=
    fun z ↦ (Function.update z.1 (-(k : ℤ)) z.2, z.1 (-(k : ℤ)))
  let mf : ℤ → MeasurableSpace ((ℤ → E) × E) :=
    fun r ↦ MeasurableSpace.comap Prod.fst (innovationFiltration E r)
  let mfut : ℤ → MeasurableSpace ((ℤ → E) × E) := fun r ↦
    MeasurableSpace.comap Prod.fst (futureInnovationFiltration E r) ⊔
      MeasurableSpace.comap Prod.snd inferInstance
  have hswap := measurePreserving_swap_update μ (-(k : ℤ))
  have hswap_inv : ∀ z, swap (swap z) = z := fun ⟨x, e⟩ ↦ by ext <;> simp [swap]
  have hswap_emb : MeasurableEmbedding swap :=
    ⟨Function.LeftInverse.injective hswap_inv, hswap.measurable, fun U hU ↦ by
      have : swap '' U = swap ⁻¹' U := by
        ext z; exact ⟨fun ⟨w, hw, hwz⟩ ↦ by subst hwz; simpa [hswap_inv] using hw,
          fun hz ↦ ⟨swap z, hz, hswap_inv z⟩⟩
      rw [this]; exact hswap.measurable hU⟩
  have hX₁_int : Integrable X₁ Q := hG_int.comp_fst μ
  have hX₂_int : Integrable X₂ Q := hswap.integrable_comp_of_integrable hX₁_int
  have hm₁₂ : mf (-(k : ℤ) - 1) ≤ mf (-(k : ℤ)) :=
    MeasurableSpace.comap_mono (innovationFiltration_mono E (by omega))
  have hm_fst : ∀ r : ℤ, mf r ≤ (inferInstance : MeasurableSpace ((ℤ → E) × E)) := fun r ↦
    (measurable_fst.mono le_rfl (innovationFiltration_le E r)).comap_le
  have hm₃ : mfut (-(k : ℤ)) ≤ (inferInstance : MeasurableSpace ((ℤ → E) × E)) :=
    sup_le ((measurable_fst.mono le_rfl (futureInnovationFiltration_le E (-(k : ℤ)))).comap_le)
      measurable_snd.comap_le
  have hsetInt_fst : ∀ (f : (ℤ → E) → ℝ) (A : Set (ℤ → E)),
      ∫ z in Prod.fst ⁻¹' A, f z.1 ∂Q = ∫ x in A, f x ∂P := fun f A ↦ by
    rw [show Prod.fst ⁻¹' A = A ×ˢ (Set.univ : Set E) by ext ⟨x, e⟩; simp,
      show (fun z : (ℤ → E) × E ↦ f z.1) = fun z ↦ f z.1 * (1 : ℝ) by ext z; simp,
      setIntegral_prod_mul (f := f) (g := fun _ : E ↦ (1 : ℝ))]
    simp
  have hcond_fst : ∀ r : ℤ, Q[X₁ | mf r] =ᵐ[Q] fun z ↦ P[X | innovationFiltration E r] z.1 :=
    fun r ↦ by
      refine (ae_eq_condExp_of_forall_setIntegral_eq (hm_fst r) hX₁_int
        (fun _ _ _ ↦ (integrable_condExp.comp_fst μ).integrableOn) (fun _ ⟨A, hA, hAs⟩ _ ↦ by
          subst hAs; rw [hsetInt_fst, hsetInt_fst]
          exact setIntegral_condExp (innovationFiltration_le E r) hG_int hA)
        (stronglyMeasurable_condExp.comp_measurable
          (Measurable.of_comap_le le_rfl)).aestronglyMeasurable).symm
  have hind₂₃ : Indep (mf (-(k : ℤ))) (mfut (-(k : ℤ))) Q := by
    have hind_pf := indep_innovationFiltration_futureInnovationFiltration (fun _ : ℤ ↦ μ) (-(k : ℤ))
    let C : Set (Set ((ℤ → E) × E)) := {t | ∃ (B : Set (ℤ → E)) (D : Set E),
      MeasurableSet[futureInnovationFiltration E (-(k : ℤ))] B ∧ MeasurableSet D ∧ t = B ×ˢ D}
    have hpi : IsPiSystem C := by
      rintro _ ⟨B₁, D₁, hB₁, hD₁, rfl⟩ _ ⟨B₂, D₂, hB₂, hD₂, rfl⟩ _
      exact ⟨B₁ ∩ B₂, D₁ ∩ D₂, hB₁.inter hB₂, hD₁.inter hD₂, Set.prod_inter_prod⟩
    have hm₃_gen : mfut (-(k : ℤ)) = MeasurableSpace.generateFrom C := by
      refine le_antisymm (sup_le ?_ ?_) (MeasurableSpace.generateFrom_le ?_)
      · rintro _ ⟨B, hB, rfl⟩
        exact MeasurableSpace.measurableSet_generateFrom
          ⟨B, Set.univ, hB, MeasurableSet.univ, by ext ⟨x, e⟩; simp⟩
      · rintro _ ⟨D, hD, rfl⟩
        exact MeasurableSpace.measurableSet_generateFrom
          ⟨Set.univ, D, MeasurableSet.univ, hD, by ext ⟨x, e⟩; simp⟩
      · rintro _ ⟨B, D, hB, hD, rfl⟩
        have h1 : MeasurableSet[mfut (-(k : ℤ))] (Prod.fst ⁻¹' B) :=
          (le_sup_left : MeasurableSpace.comap (Prod.fst : (ℤ → E) × E → ℤ → E)
            (futureInnovationFiltration E (-(k : ℤ))) ≤ mfut (-(k : ℤ))) _ ⟨B, hB, rfl⟩
        have h2 : MeasurableSet[mfut (-(k : ℤ))] (Prod.snd ⁻¹' D) :=
          (le_sup_right : MeasurableSpace.comap (Prod.snd : (ℤ → E) × E → E) inferInstance ≤
            mfut (-(k : ℤ))) _ ⟨D, hD, rfl⟩
        simpa [Set.prod_eq] using h1.inter h2
    refine IndepSets.indep (hm_fst (-(k : ℤ))) hm₃
      (p1 := {s | MeasurableSet[mf (-(k : ℤ))] s})
      (fun _ hs _ ht _ ↦ MeasurableSet.inter (m := mf (-(k : ℤ))) hs ht) hpi
      (@MeasurableSpace.generateFrom_measurableSet _ (mf (-(k : ℤ)))).symm hm₃_gen ?_
    rw [IndepSets_iff]
    rintro _ _ ⟨A, hA, rfl⟩ ⟨B, D, hB, hD, rfl⟩
    rw [show Prod.fst ⁻¹' A = A ×ˢ (Set.univ : Set E) by ext ⟨x, e⟩; simp, Set.prod_inter_prod,
      Set.univ_inter, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, measure_univ,
      mul_one, ← mul_assoc, (Indep_iff _ _ P).mp hind_pf A B hA hB]
  have hX₂_meas : StronglyMeasurable[mf (-(k : ℤ) - 1) ⊔ mfut (-(k : ℤ))] X₂ := by
    refine (hG.comp ((@measurable_pi_iff ((ℤ → E) × E) ℕ (fun _ ↦ E)
        (mf (-(k : ℤ) - 1) ⊔ mfut (-(k : ℤ))) _ _).mpr fun j ↦ ?_)).stronglyMeasurable
    by_cases hjk : (0 : ℤ) - (j : ℤ) = -(k : ℤ)
    · rw [show (fun z : (ℤ → E) × E ↦ Function.update z.1 (-(k : ℤ)) z.2 (0 - (j : ℤ))) =
        Prod.snd by ext z; rw [hjk, Function.update_self]]
      exact (Measurable.of_comap_le le_rfl).mono (le_sup_right.trans le_sup_right) le_rfl
    · rw [show (fun z : (ℤ → E) × E ↦ Function.update z.1 (-(k : ℤ)) z.2 (0 - (j : ℤ))) =
        fun z ↦ z.1 (0 - (j : ℤ)) by ext z; exact Function.update_of_ne hjk _ _]
      rcases lt_or_gt_of_ne hjk with hlt | hgt
      · exact ((TauCeti.Probability.measurable_blockSigma_of_mem
            (Z := fun i (x : ℤ → E) ↦ x i) (S := Set.Iic (-(k : ℤ) - 1))
            (Set.mem_Iic.mpr (by omega))).comp (Measurable.of_comap_le le_rfl)).mono
          le_sup_left le_rfl
      · exact ((TauCeti.Probability.measurable_blockSigma_of_mem
            (Z := fun i (x : ℤ → E) ↦ x i) (S := Set.Ioi (-(k : ℤ))) hgt).comp
          (Measurable.of_comap_le le_rfl)).mono (le_sup_left.trans le_sup_right) le_rfl
  have hcond_X₂_m₁ : Q[X₂ | mf (-(k : ℤ) - 1)] =ᵐ[Q]
      fun z ↦ P[X | innovationFiltration E (-(k : ℤ) - 1)] z.1 := by
    refine (ae_eq_condExp_of_forall_setIntegral_eq (hm_fst (-(k : ℤ) - 1)) hX₂_int
      (fun _ _ _ ↦ (integrable_condExp.comp_fst μ).integrableOn) ?_
      (stronglyMeasurable_condExp.comp_measurable
        (Measurable.of_comap_le le_rfl)).aestronglyMeasurable).symm
    rintro _ ⟨A, hA, rfl⟩ _
    have hA_fix : swap ⁻¹' (Prod.fst ⁻¹' A) = Prod.fst ⁻¹' A := by
      rw [innovationFiltration_eq_comap_restrict] at hA
      rcases hA with ⟨B, _, rfl⟩
      ext ⟨x, e⟩; simp only [Set.mem_preimage, swap]
      rw [show (fun (i : {j : ℤ // j ≤ -(k : ℤ) - 1}) ↦ Function.update x (-(k : ℤ)) e i.val) =
        fun i ↦ x i.val by ext ⟨i, hi⟩; dsimp only; exact Function.update_of_ne (by omega) _ _]
    have hX₂_setInt : ∫ z in Prod.fst ⁻¹' A, X₂ z ∂Q = ∫ z in Prod.fst ⁻¹' A, X₁ z ∂Q := by
      calc ∫ z in Prod.fst ⁻¹' A, X₂ z ∂Q
          = ∫ z in swap ⁻¹' (Prod.fst ⁻¹' A), X₁ (swap z) ∂Q := by rw [hA_fix]
        _ = ∫ z in Prod.fst ⁻¹' A, X₁ z ∂Q := hswap.setIntegral_preimage_emb hswap_emb X₁ _
    rw [hX₂_setInt, hsetInt_fst, hsetInt_fst]
    exact setIntegral_condExp (innovationFiltration_le E (-(k : ℤ) - 1)) hG_int hA
  have hcond_diff : Q[X₁ - X₂ | mf (-(k : ℤ))] =ᵐ[Q]
      fun z ↦ hannanProj (innovationFiltration E) P X (-(k : ℤ)) z.1 := by
    have hcond_X₂ := (hind₂₃.condExp_eq_of_le_of_stronglyMeasurable_sup hm₁₂ (hm_fst (-(k : ℤ)))
      hm₃ hX₂_meas hX₂_int).trans hcond_X₂_m₁
    filter_upwards [condExp_sub hX₁_int hX₂_int (mf (-(k : ℤ))), hcond_fst (-(k : ℤ)),
      hcond_X₂] with z h0 h1 h2
    simp only [Pi.sub_apply, hannanProj_apply, h0, h1, h2]
  have hproj_eq : predictiveDependence G μ p k = eLpNorm (Q[X₁ - X₂ | mf (-(k : ℤ))]) p Q := by
    rw [predictiveDependence_def, eLpNorm_congr_ae hcond_diff]
    exact (eLpNorm_comp_measurePreserving
      ((hannanProj_stronglyMeasurable (innovationFiltration_mono E) X (-(k : ℤ))).mono
        (innovationFiltration_le E (-(k : ℤ)))).aestronglyMeasurable
      (measurePreserving_fst (μ := P) (ν := μ))).symm
  have hmap_nat : MeasurePreserving
      (Prod.map (fun (x : ℤ → E) (j : ℕ) ↦ x (0 - (j : ℤ))) (id : E → E)) Q
      ((Measure.infinitePi fun _ : ℕ ↦ μ).prod μ) :=
    MeasurePreserving.prod
      ⟨Measurable.of_eval fun j ↦ measurable_pi_apply _,
        Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℤ ↦ μ)
          (fun j₁ j₂ (h : (0 : ℤ) - (j₁ : ℤ) = 0 - (j₂ : ℤ)) ↦ by omega)⟩
      (MeasurePreserving.id μ)
  have hfunc_eq : eLpNorm (X₁ - X₂) p Q = functionalDependence G μ p k := by
    have hcomp : (X₁ - X₂) = (fun w : (ℕ → E) × E ↦ G w.1 - G (Function.update w.1 k w.2)) ∘
        Prod.map (fun (x : ℤ → E) (j : ℕ) ↦ x (0 - (j : ℤ))) (id : E → E) := by
      ext ⟨x, e⟩
      simp only [Pi.sub_apply, Function.comp_apply, Prod.map_apply, id_eq, X₁, X₂, X,
        causalProcess_apply]
      congr 2; ext j; by_cases hjk : j = k
      · subst hjk; simp
      · rw [Function.update_of_ne hjk,
          Function.update_of_ne (show (0 : ℤ) - (j : ℤ) ≠ -(k : ℤ) by omega)]
    rw [functionalDependence_def, hcomp]
    exact eLpNorm_comp_measurePreserving
      ((hG.comp measurable_fst).sub (hG.comp (measurable_update_pi k))).aestronglyMeasurable
      hmap_nat
  calc predictiveDependence G μ p k = eLpNorm (Q[X₁ - X₂ | mf (-(k : ℤ))]) p Q := hproj_eq
    _ ≤ eLpNorm (X₁ - X₂) p Q := eLpNorm_condExp_le_eLpNorm (X₁ - X₂) hp
    _ = functionalDependence G μ p k := hfunc_eq

private lemma eLpNorm_hannanProj_causalProcess_eq (G : (ℕ → E) → ℝ)
    (μ : Measure E) [IsProbabilityMeasure μ] (p : ℝ≥0∞) (t : ℤ) (k : ℕ) :
    eLpNorm (hannanProj (innovationFiltration E) (Measure.infinitePi fun _ : ℤ ↦ μ)
      (causalProcess G t) (t - (k : ℤ))) p (Measure.infinitePi fun _ : ℤ ↦ μ) =
      predictiveDependence G μ p k := by
  set P : Measure (ℤ → E) := Measure.infinitePi fun _ : ℤ ↦ μ
  let τ : (ℤ → E) → (ℤ → E) := fun x i ↦ x (i + t)
  let τinv : (ℤ → E) → (ℤ → E) := fun x i ↦ x (i - t)
  have hτ_mp : MeasurePreserving τ P P :=
    ⟨Measurable.of_eval fun i ↦ measurable_pi_apply (i + t),
      Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℤ ↦ μ) (add_left_injective t)⟩
  have hτinv_mp : MeasurePreserving τinv P P :=
    ⟨Measurable.of_eval fun i ↦ measurable_pi_apply (i - t),
      Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℤ ↦ μ)
        (fun i₁ i₂ (h : i₁ - t = i₂ - t) ↦ by omega)⟩
  have hτ_left : ∀ x, τinv (τ x) = x := fun x ↦ by ext i; dsimp [τ, τinv]; congr 1; ring
  have hτ_right : ∀ x, τ (τinv x) = x := fun x ↦ by ext i; dsimp [τ, τinv]; congr 1; ring
  have hτ_emb : MeasurableEmbedding τ :=
    ⟨Function.LeftInverse.injective hτ_left, hτ_mp.measurable, fun U hU ↦ by
      have : τ '' U = τinv ⁻¹' U := by
        ext x; constructor
        · rintro ⟨y, hy, rfl⟩; simpa only [Set.mem_preimage, hτ_left] using hy
        · intro hx; exact ⟨τinv x, hx, hτ_right x⟩
      rw [this]; exact hτinv_mp.measurable hU⟩
  have hcomap : ∀ r : ℤ, MeasurableSpace.comap τ (innovationFiltration E r) =
      innovationFiltration E (r + t) := fun r ↦ by
    refine le_antisymm ?_ ?_
    · rw [innovationFiltration_def, TauCeti.Probability.blockSigma_def, MeasurableSpace.comap_iSup]
      refine iSup_le fun i ↦ ?_
      rw [MeasurableSpace.comap_iSup]
      refine iSup_le fun (hi : i ≤ r) ↦ ?_
      rw [MeasurableSpace.comap_comp]
      have hcomp : ((fun x : ℤ → E ↦ x i) ∘ τ) = fun x ↦ x (i + t) := rfl
      rw [hcomp]
      exact (TauCeti.Probability.measurable_blockSigma_of_mem
        (Z := fun j (x : ℤ → E) ↦ x j) (S := Set.Iic (r + t))
        (show i + t ≤ r + t by omega)).comap_le
    · rw [innovationFiltration_def, TauCeti.Probability.blockSigma_def]
      refine iSup₂_le fun j (hj : j ≤ r + t) ↦ ?_
      have hm : Measurable[innovationFiltration E r] (fun x : ℤ → E ↦ x (j - t)) :=
        TauCeti.Probability.measurable_blockSigma_of_mem
          (Z := fun i (x : ℤ → E) ↦ x i) (S := Set.Iic r) (show j - t ≤ r by omega)
      have hcomp : (fun x : ℤ → E ↦ x j) = (fun x : ℤ → E ↦ x (j - t)) ∘ τ := by
        ext x; simp [τ]
      rw [hcomp, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono hm.comap_le
  have hcond_shift : ∀ r : ℤ, P[causalProcess G t | innovationFiltration E (r + t)] =ᵐ[P]
      fun x ↦ P[causalProcess G 0 | innovationFiltration E r] (τ x) := fun r ↦ by
    have hGt_eq : causalProcess G t = causalProcess G 0 ∘ τ := by
      ext x; simp only [Function.comp_apply, causalProcess_apply, τ]; congr 1; ext j; congr 1; ring
    by_cases hInt : Integrable (causalProcess G 0) P
    · have hInt_t : Integrable (causalProcess G t) P := by
        rw [hGt_eq]; exact hτ_mp.integrable_comp_of_integrable hInt
      have hmeas_rhs : StronglyMeasurable[innovationFiltration E (r + t)]
          (fun x ↦ P[causalProcess G 0 | innovationFiltration E r] (τ x)) := by
        have h1 : StronglyMeasurable[MeasurableSpace.comap τ (innovationFiltration E r)]
            (fun x ↦ P[causalProcess G 0 | innovationFiltration E r] (τ x)) :=
          stronglyMeasurable_condExp.comp_measurable (Measurable.of_comap_le le_rfl)
        rwa [hcomap r] at h1
      refine (ae_eq_condExp_of_forall_setIntegral_eq (innovationFiltration_le E (r + t)) hInt_t
        (fun _ _ _ ↦ (hτ_mp.integrable_comp_of_integrable integrable_condExp).integrableOn) ?_
        hmeas_rhs.aestronglyMeasurable).symm
      intro s hs _
      rw [← hcomap r] at hs; rcases hs with ⟨A, hA, rfl⟩
      change ∫ x in τ ⁻¹' A, P[causalProcess G 0 | innovationFiltration E r] (τ x) ∂P =
        ∫ x in τ ⁻¹' A, causalProcess G t x ∂P
      rw [hτ_mp.setIntegral_preimage_emb hτ_emb, hGt_eq]
      change ∫ y in A, P[causalProcess G 0 | innovationFiltration E r] y ∂P =
        ∫ x in τ ⁻¹' A, causalProcess G 0 (τ x) ∂P
      rw [hτ_mp.setIntegral_preimage_emb hτ_emb]
      exact setIntegral_condExp (innovationFiltration_le E r) hInt hA
    · have hInt_t : ¬ Integrable (causalProcess G t) P := fun h ↦ hInt (by
        have h0_eq : causalProcess G 0 = causalProcess G t ∘ τinv := by
          ext x; simp only [Function.comp_apply, causalProcess_apply, τinv]
          congr 1; ext j; congr 1; ring
        rw [h0_eq]; exact hτinv_mp.integrable_comp_of_integrable h)
      rw [condExp_of_not_integrable hInt_t, condExp_of_not_integrable hInt]; rfl
  have hproj_shift : hannanProj (innovationFiltration E) P (causalProcess G t) (t - (k : ℤ)) =ᵐ[P]
      (hannanProj (innovationFiltration E) P (causalProcess G 0) (-(k : ℤ))) ∘ τ := by
    have h1 : -(k : ℤ) + t = t - (k : ℤ) := by ring
    have h2 : -(k : ℤ) - 1 + t = t - (k : ℤ) - 1 := by ring
    filter_upwards [h1 ▸ hcond_shift (-(k : ℤ)), h2 ▸ hcond_shift (-(k : ℤ) - 1)] with x hx1 hx2
    simp only [hannanProj_apply, Function.comp_apply, hx1, hx2]
  rw [eLpNorm_congr_ae hproj_shift, predictiveDependence_def]
  exact eLpNorm_comp_measurePreserving
    ((hannanProj_stronglyMeasurable (innovationFiltration_mono E)
      (causalProcess G 0) (-(k : ℤ))).mono
      (innovationFiltration_le E (-(k : ℤ)))).aestronglyMeasurable hτ_mp

/-- **Partial-sum variance bound under Wu's functional dependence measure.** For any measurable
causal functional `G : (ℕ → E) → ℝ` with `X_0 ∈ L²(μ^{⊗ℤ})` and square-summable functional
dependence sequence $\delta_{k, 2}(G, \mu)$,
$$\mathrm{Var}\!\left(\sum_{t = 0}^{m - 1} X_t\right) \le \sum_{j \in \mathbb{Z}}
\left(\sum_{\substack{0 \le t < m \\ j \le t}} \delta_{t - j, 2}(G, \mu)\right)^2.$$ -/
theorem variance_sum_causalProcess_le_functionalDependence {G : (ℕ → E) → ℝ} (hG : Measurable G)
    (μ : Measure E) [IsProbabilityMeasure μ]
    (hmem : MemLp (causalProcess G 0) 2 (Measure.infinitePi fun _ : ℤ ↦ μ))
    (hfin : ∀ k : ℕ, functionalDependence G μ 2 k ≠ ⊤)
    (hsq : Summable (fun k : ℕ ↦ (functionalDependence G μ 2 k).toReal ^ 2)) (m : ℕ) :
    Var[∑ t ∈ Finset.range m, causalProcess G (t : ℤ); Measure.infinitePi fun _ : ℤ ↦ μ] ≤
      ∑' j : ℤ, (∑ t ∈ Finset.range m, if j ≤ (t : ℤ) then
        (functionalDependence G μ 2 ((t : ℤ) - j).toNat).toReal else 0) ^ 2 := by
  set P : Measure (ℤ → E) := Measure.infinitePi fun _ : ℤ ↦ μ
  have hmem_t : ∀ t : ℕ, MemLp (causalProcess G (t : ℤ)) 2 P := fun t ↦
    (identDistrib_causalProcess hG μ (t : ℤ) 0).memLp_iff.mpr hmem
  refine variance_sum_le_tsum_sq_projection_envelope (innovationFiltration_mono E)
    (innovationFiltration_le E) (fun t _ ↦ hmem_t t)
    (fun t _ ↦ (measurable_innovationFiltration_causalProcess hG (t : ℤ)).stronglyMeasurable)
    (fun t _ ↦ tendsto_eLpNorm_condExp_innovationFiltration_neg (fun _ : ℤ ↦ μ)
      (by simp : (2 : ℝ≥0∞) ≠ ∞) (hmem_t t))
    (fun _ ↦ ENNReal.toReal_nonneg) hsq (fun t _ j hjt ↦ ?_)
  have hj_eq : j = (t : ℤ) - (((t : ℤ) - j).toNat : ℤ) := by omega
  conv_lhs => rw [hj_eq]
  rw [eLpNorm_hannanProj_causalProcess_eq G μ 2 (t : ℤ) ((t : ℤ) - j).toNat,
    ENNReal.ofReal_toReal (hfin _)]
  exact predictiveDependence_le_functionalDependence hG μ one_le_two
    (hmem.integrable one_le_two) ((t : ℤ) - j).toNat

end WuFunctionalDependence

section PolyConvolutionRate

/-- The canonical three-regime variance rate for sample means of processes with polynomial
projection-envelope decay $\pi(k) \lesssim (k + 1)^{-\gamma}$ ($\gamma > 1/2$):
$m^{-1}$ for $\gamma > 1$, $(\log m)^2 / m$ for $\gamma = 1$, and $m^{1 - 2\gamma}$ for
$1/2 < \gamma < 1$. -/
noncomputable def polyConvolutionRate (γ : ℝ) (m : ℕ) : ℝ :=
  if 1 < γ then (m : ℝ)⁻¹
  else if γ = 1 then (Real.log (m : ℝ)) ^ 2 / (m : ℝ)
  else (m : ℝ) ^ (1 - 2 * γ)

/-- Definitional equality for `polyConvolutionRate`. -/
lemma polyConvolutionRate_def (γ : ℝ) (m : ℕ) :
    polyConvolutionRate γ m =
      if 1 < γ then (m : ℝ)⁻¹
      else if γ = 1 then (Real.log (m : ℝ)) ^ 2 / (m : ℝ)
      else (m : ℝ) ^ (1 - 2 * γ) := rfl

private lemma rpow_neg_le_sub_of_ne_one {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) {k : ℕ} (hk : 1 ≤ k) :
    ((k : ℝ) + 1) ^ (-α) ≤ (((k : ℝ) + 1) ^ (1 - α) - (k : ℝ) ^ (1 - α)) / (1 - α) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  let g : ℝ → ℝ := fun x ↦ x ^ (1 - α) / (1 - α)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (fun x ↦ x ^ (-α))
    (by linarith : (k : ℝ) < (k : ℝ) + 1)
    ((ContinuousOn.rpow_const (continuousOn_id (s := Set.Icc (k : ℝ) ((k : ℝ) + 1)))
      fun x hx ↦ Or.inl (hkpos.trans_le hx.1).ne').div_const _)
    (fun x hx ↦ by
      convert (Real.hasDerivAt_rpow_const (p := 1 - α)
        (Or.inl (hkpos.trans hx.1).ne')).div_const (1 - α) using 1
      rw [show 1 - α - 1 = -α by ring]; field_simp [sub_ne_zero.mpr hα1.symm])
  have hcpos : 0 < c := hkpos.trans hc.1
  calc ((k : ℝ) + 1) ^ (-α) ≤ c ^ (-α) := by
        rw [Real.rpow_neg (by positivity), Real.rpow_neg hcpos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hcpos α) (Real.rpow_le_rpow hcpos.le hc.2.le hα0.le)
    _ = (((k : ℝ) + 1) ^ (1 - α) - (k : ℝ) ^ (1 - α)) / (1 - α) := by
        have hden : (k : ℝ) + 1 - (k : ℝ) = 1 := by ring
        simpa [g, hden, sub_div] using hslope

private lemma inv_succ_le_log_sub {k : ℕ} (hk : 1 ≤ k) :
    ((k : ℝ) + 1)⁻¹ ≤ Real.log ((k : ℝ) + 1) - Real.log (k : ℝ) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.log (fun x ↦ x⁻¹)
    (by linarith : (k : ℝ) < (k : ℝ) + 1)
    (Real.continuousOn_log.mono fun x hx ↦ (hkpos.trans_le hx.1).ne')
    (fun x hx ↦ Real.hasDerivAt_log (hkpos.trans hx.1).ne')
  rw [← show c⁻¹ = Real.log ((k : ℝ) + 1) - Real.log (k : ℝ) by
    simpa [show (k : ℝ) + 1 - (k : ℝ) = 1 by ring] using hslope]
  exact inv_anti₀ (hkpos.trans hc.1) hc.2.le

private lemma summable_rpow_neg_succ {α : ℝ} (hα : 1 < α) :
    Summable (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-α)) :=
  ((summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr hα)).congr fun k ↦ by
    push_cast; exact (Real.rpow_neg (by positivity) α).symm

private lemma tsum_rpow_neg_tail_le {α : ℝ} (hα : 1 < α) {m : ℕ} (hm : 1 ≤ m) :
    ∑' r : ℕ, (((m + r : ℕ) : ℝ) + 1) ^ (-α) ≤ (m : ℝ) ^ (1 - α) / (α - 1) := by
  have hsum : Summable (fun r : ℕ ↦ (((m + r : ℕ) : ℝ) + 1) ^ (-α)) := by
    simpa only [add_comm m] using (summable_nat_add_iff m).mpr (summable_rpow_neg_succ hα)
  refine hsum.tsum_le_of_sum_range_le fun N ↦ (?_ : _ ≤ ((m : ℝ) ^ (1 - α) -
      ((m + N : ℕ) : ℝ) ^ (1 - α)) / (α - 1)).trans (div_le_div_of_nonneg_right
        (sub_le_self _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (by linarith))
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have hstep : (((m + N : ℕ) : ℝ) + 1) ^ (-α) ≤
        (((m + N : ℕ) : ℝ) ^ (1 - α) - (((m + N : ℕ) : ℝ) + 1) ^ (1 - α)) / (α - 1) :=
      (rpow_neg_le_sub_of_ne_one (by linarith) hα.ne' (k := m + N) (by omega)).trans_eq
        (by rw [div_eq_div_iff (by linarith : 1 - α ≠ 0) (by linarith : α - 1 ≠ 0)]; ring)
    have hcast : ((m + (N + 1) : ℕ) : ℝ) = ((m + N : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [hcast, show ((m : ℝ) ^ (1 - α) - (((m + N : ℕ) : ℝ) + 1) ^ (1 - α)) / (α - 1) =
      ((m : ℝ) ^ (1 - α) - ((m + N : ℕ) : ℝ) ^ (1 - α)) / (α - 1) +
      (((m + N : ℕ) : ℝ) ^ (1 - α) - (((m + N : ℕ) : ℝ) + 1) ^ (1 - α)) / (α - 1) by ring]
    exact add_le_add ih hstep

private lemma sum_range_rpow_neg_le_of_gt_one {γ : ℝ} (hγ : 1 < γ) (m : ℕ) :
    ∑ k ∈ Finset.range m, ((k : ℝ) + 1) ^ (-γ) ≤ γ / (γ - 1) := by
  cases m with
  | zero => simpa using div_nonneg (by linarith : (0 : ℝ) ≤ γ) (by linarith)
  | succ m =>
    rw [Finset.sum_range_succ']; simp only [Nat.cast_zero, zero_add, Real.one_rpow]
    have hsum : Summable (fun r : ℕ ↦ (((1 + r : ℕ) : ℝ) + 1) ^ (-γ)) := by
      simpa only [add_comm 1] using (summable_nat_add_iff 1).mpr (summable_rpow_neg_succ hγ)
    have htail : ∑ k ∈ Finset.range m, (((k + 1 : ℕ) : ℝ) + 1) ^ (-γ) ≤ 1 / (γ - 1) :=
      calc ∑ k ∈ Finset.range m, (((k + 1 : ℕ) : ℝ) + 1) ^ (-γ)
          = ∑ r ∈ Finset.range m, (((1 + r : ℕ) : ℝ) + 1) ^ (-γ) :=
            Finset.sum_congr rfl fun _ _ ↦ by ring_nf
        _ ≤ ∑' r : ℕ, (((1 + r : ℕ) : ℝ) + 1) ^ (-γ) :=
            hsum.sum_le_tsum _ fun _ _ ↦ Real.rpow_nonneg (by positivity) _
        _ ≤ 1 / (γ - 1) := by simpa using tsum_rpow_neg_tail_le hγ (m := 1) le_rfl
    have heq : 1 / (γ - 1) + 1 = γ / (γ - 1) := by field_simp [show γ - 1 ≠ 0 by linarith]; ring
    linarith

private lemma sum_range_inv_succ_le_one_add_log {m : ℕ} (hm : 1 ≤ m) :
    ∑ k ∈ Finset.range m, ((k : ℝ) + 1) ^ (-(1 : ℝ)) ≤ 1 + Real.log (m : ℝ) := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ m =>
      rw [Finset.sum_range_succ, Real.rpow_neg_one,
        show ((m + 1 + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 by push_cast; ring]
      linarith [ih (by omega), inv_succ_le_log_sub (k := m + 1) (by omega)]

private lemma sum_range_rpow_neg_le_of_lt_one {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {m : ℕ} (hm : 1 ≤ m) :
    ∑ k ∈ Finset.range m, ((k : ℝ) + 1) ^ (-γ) ≤ (m : ℝ) ^ (1 - γ) / (1 - γ) := by
  have htel : ∑ k ∈ Finset.range m, ((k : ℝ) + 1) ^ (-γ) ≤
      1 + ((m : ℝ) ^ (1 - γ) - 1) / (1 - γ) := by
    induction m with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero => simp
      | succ m =>
        rw [Finset.sum_range_succ,
          show ((m + 1 + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
          show 1 + ((((m + 1 : ℕ) : ℝ) + 1) ^ (1 - γ) - 1) / (1 - γ) =
            (1 + (((m + 1 : ℕ) : ℝ) ^ (1 - γ) - 1) / (1 - γ)) +
            ((((m + 1 : ℕ) : ℝ) + 1) ^ (1 - γ) - ((m + 1 : ℕ) : ℝ) ^ (1 - γ)) / (1 - γ) by ring]
        exact add_le_add (ih (by omega))
          (rpow_neg_le_sub_of_ne_one hγ0 hγ1.ne (k := m + 1) (by omega))
  have hsimp : 1 + ((m : ℝ) ^ (1 - γ) - 1) / (1 - γ) = ((m : ℝ) ^ (1 - γ) - γ) / (1 - γ) := by
    field_simp [show 1 - γ ≠ 0 by linarith]; ring
  rw [hsimp] at htel
  exact htel.trans (div_le_div_of_nonneg_right (by linarith) (by linarith))

private lemma tsum_sq_sum_shifted_rpow_div_sq_le {γ : ℝ} (hγ : 1 / 2 < γ) {m : ℕ} (hm : 1 ≤ m) :
    (∑' j : ℤ, (∑ t ∈ Finset.range m,
      if j ≤ (t : ℤ) then ((((t : ℤ) - j).toNat : ℝ) + 1) ^ (-γ) else 0) ^ 2) / (m : ℝ) ^ 2 ≤
      2 * (∑ k ∈ Finset.range m, ((k : ℝ) + 1) ^ (-γ)) ^ 2 / (m : ℝ) +
        (m : ℝ) ^ (1 - 2 * γ) / (2 * γ - 1) := by
  let p : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) ^ (-γ)
  let A : ℤ → ℝ := fun j ↦ ∑ t ∈ Finset.range m, if j ≤ (t : ℤ) then p ((t : ℤ) - j).toNat else 0
  let H : ℝ := ∑ k ∈ Finset.range m, p k
  have hp_nn : ∀ k, 0 ≤ p k := fun k ↦ Real.rpow_nonneg (by positivity) _
  have hp_anti : Antitone p := fun _ _ h12 ↦ by
    dsimp [p]; rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) γ)
      (Real.rpow_le_rpow (by positivity) (by gcongr) (by linarith))
  have hp_sq : Summable (fun k : ℕ ↦ (p k) ^ 2) :=
    (summable_rpow_neg_succ (by linarith : 1 < 2 * γ)).congr fun k ↦ by
      dsimp [p]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; push_cast; ring
  have hA_sum : Summable (fun j : ℤ ↦ (A j) ^ 2) := summable_sq_sum_shifted hp_sq m
  have hA_zero : ∀ j : ℤ, (m : ℤ) ≤ j → A j = 0 := fun j hj ↦ Finset.sum_eq_zero fun t ht ↦ by
    simp [show ¬ j ≤ (t : ℤ) by have := Finset.mem_range.mp ht; omega]
  have hA_nn : ∀ j : ℤ, 0 ≤ A j := fun j ↦
    Finset.sum_nonneg fun t _ ↦ by split_ifs; exacts [hp_nn _, le_rfl]
  have hA_le_H : ∀ j : ℤ, A j ≤ H := fun j ↦ by
    by_cases hj0 : 0 ≤ j
    · obtain ⟨j₀, rfl⟩ := Int.eq_ofNat_of_zero_le hj0
      dsimp [A, H]
      rw [show ∑ t ∈ Finset.range m,
          (if (j₀ : ℤ) ≤ (t : ℤ) then p ((t : ℤ) - (j₀ : ℤ)).toNat else 0) =
          ∑ t ∈ (Finset.range m).filter (fun t ↦ j₀ ≤ t), p (t - j₀) by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun t _ ↦ ?_
        by_cases h : j₀ ≤ t
        · simp [h, Int.ofNat_le.mpr h, show ((t : ℤ) - (j₀ : ℤ)).toNat = t - j₀ by omega]
        · simp [h, show ¬ (j₀ : ℤ) ≤ (t : ℤ) from fun h' ↦ h (Int.ofNat_le.mp h')]]
      have hinj : Set.InjOn (fun t : ℕ ↦ t - j₀) ((Finset.range m).filter (fun t ↦ j₀ ≤ t)) := by
        intro t₁ ht₁ t₂ ht₂ h
        have := (Finset.mem_filter.mp ht₁).2; have := (Finset.mem_filter.mp ht₂).2
        dsimp at h; omega
      rw [← Finset.sum_image hinj]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_) (fun _ _ _ ↦ hp_nn _)
      rcases Finset.mem_image.mp hk with ⟨t, ht, rfl⟩
      exact Finset.mem_range.mpr (by have := Finset.mem_range.mp (Finset.mem_filter.mp ht).1; omega)
    · refine Finset.sum_le_sum fun t _ ↦ ?_
      simp only [show j ≤ (t : ℤ) by omega, ↓reduceIte]; exact hp_anti (by omega)
  let W : Finset ℤ := Finset.Ico (-(m : ℤ)) (m : ℤ)
  have hsplit : ∑' j : ℤ, (A j) ^ 2 =
      (∑ j ∈ W, (A j) ^ 2) + ∑' r : ℕ, (A (-(m : ℤ) - 1 - (r : ℤ))) ^ 2 := by
    let f : ℕ → (↑(W : Set ℤ)ᶜ : Type) := fun r ↦ ⟨-(m : ℤ) - 1 - (r : ℤ), by simp [W]; omega⟩
    have hf_inj : Function.Injective f := fun _ _ h ↦ by
      have := congrArg Subtype.val h; dsimp [f] at this; omega
    have htsum_tail : ∑' r : ℕ, (A (-(m : ℤ) - 1 - (r : ℤ))) ^ 2 =
        ∑' j : ↑(W : Set ℤ)ᶜ, (A j.val) ^ 2 := by
      refine hf_inj.tsum_eq (f := fun j : ↑(W : Set ℤ)ᶜ ↦ (A j.val) ^ 2) ?_
      rintro ⟨j, hjW⟩ hsupp
      by_cases hlt : j < -(m : ℤ)
      · exact ⟨(-(m : ℤ) - 1 - j).toNat, Subtype.ext (by dsimp [f]; omega)⟩
      · have hj_ge : (m : ℤ) ≤ j := by
          simp only [Set.mem_compl_iff, Finset.mem_coe, W, Finset.mem_Ico, not_and_or,
            not_le] at hjW
          omega
        exact (hsupp (by dsimp only; rw [hA_zero j hj_ge, zero_pow two_ne_zero])).elim
    rw [htsum_tail]; exact (hA_sum.sum_add_tsum_compl (s := W)).symm
  have hW_bound : ∑ j ∈ W, (A j) ^ 2 ≤ 2 * (m : ℝ) * H ^ 2 :=
    calc ∑ j ∈ W, (A j) ^ 2
        ≤ ∑ _j ∈ W, H ^ 2 := Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (hA_nn j) (hA_le_H j) 2
      _ = 2 * (m : ℝ) * H ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul,
            show W.card = 2 * m by simp only [W, Int.card_Ico]; omega]
          push_cast; ring
  have htail_bound : ∑' r : ℕ, (A (-(m : ℤ) - 1 - (r : ℤ))) ^ 2 ≤
      (m : ℝ) ^ 2 * ((m : ℝ) ^ (1 - 2 * γ) / (2 * γ - 1)) := by
    have hterm : ∀ r : ℕ, (A (-(m : ℤ) - 1 - (r : ℤ))) ^ 2 ≤
        (m : ℝ) ^ 2 * (((m + r : ℕ) : ℝ) + 1) ^ (-(2 * γ)) := fun r ↦ by
      have hA_le : A (-(m : ℤ) - 1 - (r : ℤ)) ≤ (m : ℝ) * p (m + r) := by
        calc A (-(m : ℤ) - 1 - (r : ℤ))
            ≤ ∑ _t ∈ Finset.range m, p (m + r) := Finset.sum_le_sum fun t _ ↦ by
              simp only [show -(m : ℤ) - 1 - (r : ℤ) ≤ (t : ℤ) by omega, ↓reduceIte]
              exact hp_anti (by omega)
          _ = (m : ℝ) * p (m + r) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      refine (pow_le_pow_left₀ (hA_nn _) hA_le 2).trans_eq ?_
      rw [mul_pow]; congr 1; dsimp [p]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; push_cast; ring
    have hsum_rhs : Summable (fun r : ℕ ↦ (m : ℝ) ^ 2 * (((m + r : ℕ) : ℝ) + 1) ^ (-(2 * γ))) :=
      (((summable_nat_add_iff m).mpr (summable_rpow_neg_succ (by linarith : 1 < 2 * γ))).congr
        fun r ↦ by simp only [add_comm m r]).mul_left ((m : ℝ) ^ 2)
    calc ∑' r : ℕ, (A (-(m : ℤ) - 1 - (r : ℤ))) ^ 2
        ≤ ∑' r : ℕ, (m : ℝ) ^ 2 * (((m + r : ℕ) : ℝ) + 1) ^ (-(2 * γ)) :=
          (Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hterm hsum_rhs).tsum_le_tsum
            hterm hsum_rhs
      _ = (m : ℝ) ^ 2 * ∑' r : ℕ, (((m + r : ℕ) : ℝ) + 1) ^ (-(2 * γ)) := tsum_mul_left
      _ ≤ (m : ℝ) ^ 2 * ((m : ℝ) ^ (1 - 2 * γ) / (2 * γ - 1)) :=
          mul_le_mul_of_nonneg_left (tsum_rpow_neg_tail_le (by linarith) hm) (sq_nonneg _)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  change (∑' j : ℤ, (A j) ^ 2) / (m : ℝ) ^ 2 ≤ _
  rw [hsplit]
  calc ((∑ j ∈ W, (A j) ^ 2) + ∑' r : ℕ, (A (-(m : ℤ) - 1 - (r : ℤ))) ^ 2) / (m : ℝ) ^ 2
      ≤ (2 * (m : ℝ) * H ^ 2 + (m : ℝ) ^ 2 * ((m : ℝ) ^ (1 - 2 * γ) / (2 * γ - 1))) /
          (m : ℝ) ^ 2 := div_le_div_of_nonneg_right (add_le_add hW_bound htail_bound) (sq_nonneg _)
    _ = 2 * H ^ 2 / (m : ℝ) + (m : ℝ) ^ (1 - 2 * γ) / (2 * γ - 1) := by field_simp [hm_pos.ne']

private lemma tsum_sq_sum_shifted_div_sq_le_of_envelope {γ C K B : ℝ} (hγ : 1 / 2 < γ)
    {π : ℕ → ℝ} (hπ_nn : ∀ k, 0 ≤ π k) (hπ_le : ∀ k, π k ≤ C * ((k : ℝ) + 1) ^ (-γ))
    {m : ℕ} (hm : 1 ≤ m)
    (hB : 2 * (∑ k ∈ Finset.range m, ((k : ℝ) + 1) ^ (-γ)) ^ 2 / (m : ℝ) +
      (m : ℝ) ^ (1 - 2 * γ) / (2 * γ - 1) ≤ K * B) :
    (∑' j : ℤ, (∑ t ∈ Finset.range m,
      if j ≤ (t : ℤ) then π ((t : ℤ) - j).toNat else 0) ^ 2) / (m : ℝ) ^ 2 ≤ K * C ^ 2 * B := by
  have hp_sq : Summable (fun k : ℕ ↦ (((k : ℝ) + 1) ^ (-γ)) ^ 2) :=
    (summable_rpow_neg_succ (by linarith : 1 < 2 * γ)).congr fun k ↦ by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; push_cast; ring
  have hdom := (summable_sq_sum_shifted hp_sq m).mul_left (C ^ 2)
  have hterm : ∀ j : ℤ,
      (∑ t ∈ Finset.range m, if j ≤ (t : ℤ) then π ((t : ℤ) - j).toNat else 0) ^ 2 ≤
      C ^ 2 * (∑ t ∈ Finset.range m,
        if j ≤ (t : ℤ) then ((((t : ℤ) - j).toNat : ℝ) + 1) ^ (-γ) else 0) ^ 2 := fun j ↦ by
    have h1 : 0 ≤ ∑ t ∈ Finset.range m, (if j ≤ (t : ℤ) then π ((t : ℤ) - j).toNat else 0) :=
      Finset.sum_nonneg fun t _ ↦ by split_ifs; exacts [hπ_nn _, le_rfl]
    have h2 : ∑ t ∈ Finset.range m, (if j ≤ (t : ℤ) then π ((t : ℤ) - j).toNat else 0) ≤
        C * ∑ t ∈ Finset.range m,
          (if j ≤ (t : ℤ) then ((((t : ℤ) - j).toNat : ℝ) + 1) ^ (-γ) else 0) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun t _ ↦ by split_ifs; exacts [hπ_le _, by simp]
    simpa only [mul_pow] using pow_le_pow_left₀ h1 h2 2
  have htsum : ∑' j : ℤ, (∑ t ∈ Finset.range m,
        if j ≤ (t : ℤ) then π ((t : ℤ) - j).toNat else 0) ^ 2 ≤
      C ^ 2 * ∑' j : ℤ, (∑ t ∈ Finset.range m,
        if j ≤ (t : ℤ) then ((((t : ℤ) - j).toNat : ℝ) + 1) ^ (-γ) else 0) ^ 2 := by
    rw [← tsum_mul_left]
    exact (Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hterm hdom).tsum_le_tsum hterm hdom
  calc _ ≤ C ^ 2 * ((∑' j : ℤ, (∑ t ∈ Finset.range m,
          if j ≤ (t : ℤ) then ((((t : ℤ) - j).toNat : ℝ) + 1) ^ (-γ) else 0) ^ 2) /
          (m : ℝ) ^ 2) := by
        rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right htsum (sq_nonneg _)
    _ ≤ C ^ 2 * (K * B) := mul_le_mul_of_nonneg_left
          ((tsum_sq_sum_shifted_rpow_div_sq_le hγ hm).trans hB) (sq_nonneg _)
    _ = K * C ^ 2 * B := by ring

/-- **Short-memory polynomial convolution rate (`1 < γ`).** There exists `K > 0` depending only on
`γ` such that any nonnegative envelope `π k ≤ C * (k + 1) ^ (-γ)` obeys the $O(C^2 m^{-1})$
sample-mean variance rate for all `m ≥ 2`. -/
theorem tsum_sq_sum_shifted_div_sq_le_of_gt_one {γ : ℝ} (hγ : 1 < γ) :
    ∃ K > 0, ∀ {C : ℝ} {π : ℕ → ℝ}, (∀ k, 0 ≤ π k) →
      (∀ k, π k ≤ C * ((k : ℝ) + 1) ^ (-γ)) → ∀ m : ℕ, 2 ≤ m →
      (∑' j : ℤ, (∑ t ∈ Finset.range m,
        if j ≤ (t : ℤ) then π ((t : ℤ) - j).toNat else 0) ^ 2) / (m : ℝ) ^ 2 ≤
        K * C ^ 2 * (m : ℝ)⁻¹ := by
  have h1 : 0 < γ - 1 := by linarith
  have h2 : 0 < 2 * γ - 1 := by linarith
  refine ⟨2 * (γ / (γ - 1)) ^ 2 + 1 / (2 * γ - 1), by positivity, fun hnn hle m hm ↦ ?_⟩
  refine tsum_sq_sum_shifted_div_sq_le_of_envelope (by linarith) hnn hle (by omega) ?_
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hH_nn : 0 ≤ ∑ k ∈ Finset.range m, ((k : ℝ) + 1) ^ (-γ) :=
    Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (by positivity) _
  have hrpow : (m : ℝ) ^ (1 - 2 * γ) ≤ (m : ℝ)⁻¹ := by
    rw [← Real.rpow_neg_one (m : ℝ)]; exact Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)
  have hb1 : 2 * (∑ k ∈ Finset.range m, ((k : ℝ) + 1) ^ (-γ)) ^ 2 / (m : ℝ) ≤
      2 * (γ / (γ - 1)) ^ 2 * (m : ℝ)⁻¹ := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hH_nn (sum_range_rpow_neg_le_of_gt_one hγ m) 2) (by norm_num))
      (inv_nonneg.mpr (by linarith))
  have hb2 : (m : ℝ) ^ (1 - 2 * γ) / (2 * γ - 1) ≤ (1 / (2 * γ - 1)) * (m : ℝ)⁻¹ :=
    (div_le_div_of_nonneg_right hrpow h2.le).trans_eq (by ring)
  linarith

/-- **Critical-boundary polynomial convolution rate (`γ = 1`).** There exists an absolute constant
`K > 0` such that any nonnegative envelope `π k ≤ C * (k + 1) ^ (-1)` obeys the
$O(C^2 (\log m)^2 / m)$ sample-mean variance rate for all `m ≥ 2`. -/
theorem tsum_sq_sum_shifted_div_sq_le_of_eq_one :
    ∃ K > 0, ∀ {C : ℝ} {π : ℕ → ℝ}, (∀ k, 0 ≤ π k) →
      (∀ k, π k ≤ C * ((k : ℝ) + 1) ^ (-(1 : ℝ))) → ∀ m : ℕ, 2 ≤ m →
      (∑' j : ℤ, (∑ t ∈ Finset.range m,
        if j ≤ (t : ℤ) then π ((t : ℤ) - j).toNat else 0) ^ 2) / (m : ℝ) ^ 2 ≤
        K * C ^ 2 * ((Real.log (m : ℝ)) ^ 2 / (m : ℝ)) := by
  let c : ℝ := 1 / Real.log 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc_pos : 0 < c := div_pos one_pos hlog2
  refine ⟨2 * (c + 1) ^ 2 + c ^ 2, by positivity, fun hnn hle m hm ↦ ?_⟩
  refine tsum_sq_sum_shifted_div_sq_le_of_envelope (by norm_num) hnn hle (by omega) ?_
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have h1_le : 1 ≤ c * Real.log (m : ℝ) := by
    have := mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) hm2) hc_pos.le
    have : c * Real.log 2 = 1 := by dsimp [c]; field_simp [hlog2.ne']
    linarith
  have hH : ∑ k ∈ Finset.range m, ((k : ℝ) + 1) ^ (-(1 : ℝ)) ≤ (c + 1) * Real.log (m : ℝ) := by
    linarith [sum_range_inv_succ_le_one_add_log (m := m) (by omega)]
  have hH_nn : 0 ≤ ∑ k ∈ Finset.range m, ((k : ℝ) + 1) ^ (-(1 : ℝ)) :=
    Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (by positivity) _
  have hpow1 : (m : ℝ) ^ (1 - 2 * (1 : ℝ)) / (2 * (1 : ℝ) - 1) = (m : ℝ)⁻¹ := by
    rw [show (1 : ℝ) - 2 * 1 = -1 by norm_num, show 2 * (1 : ℝ) - 1 = 1 by norm_num,
      div_one, Real.rpow_neg_one]
  have hb1 : 2 * (∑ k ∈ Finset.range m, ((k : ℝ) + 1) ^ (-(1 : ℝ))) ^ 2 / (m : ℝ) ≤
      2 * (c + 1) ^ 2 * ((Real.log (m : ℝ)) ^ 2 / (m : ℝ)) := by
    have hsq : (∑ k ∈ Finset.range m, ((k : ℝ) + 1) ^ (-(1 : ℝ))) ^ 2 ≤
        (c + 1) ^ 2 * (Real.log (m : ℝ)) ^ 2 := by
      simpa only [mul_pow] using pow_le_pow_left₀ hH_nn hH 2
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num))
      hm_pos.le).trans_eq (by ring)
  have hb2 : (m : ℝ)⁻¹ ≤ c ^ 2 * ((Real.log (m : ℝ)) ^ 2 / (m : ℝ)) := by
    have hsq1 : (1 : ℝ) ≤ c ^ 2 * (Real.log (m : ℝ)) ^ 2 := by
      simpa only [one_pow, mul_pow] using pow_le_pow_left₀ zero_le_one h1_le 2
    have hmul : (m : ℝ)⁻¹ ≤ (c ^ 2 * (Real.log (m : ℝ)) ^ 2) * (m : ℝ)⁻¹ := by
      simpa using mul_le_mul_of_nonneg_right hsq1 (inv_nonneg.mpr hm_pos.le)
    exact hmul.trans_eq (by rw [div_eq_mul_inv]; ring)
  rw [hpow1]; linarith

/-- **Long-memory polynomial convolution rate (`1 / 2 < γ < 1`).** There exists `K > 0` depending
only on `γ` such that any nonnegative envelope `π k ≤ C * (k + 1) ^ (-γ)` obeys the
$O(C^2 m^{1 - 2\gamma})$ sample-mean variance rate for all `m ≥ 2`. -/
theorem tsum_sq_sum_shifted_div_sq_le_of_lt_one {γ : ℝ} (hγ_lo : 1 / 2 < γ) (hγ_hi : γ < 1) :
    ∃ K > 0, ∀ {C : ℝ} {π : ℕ → ℝ}, (∀ k, 0 ≤ π k) →
      (∀ k, π k ≤ C * ((k : ℝ) + 1) ^ (-γ)) → ∀ m : ℕ, 2 ≤ m →
      (∑' j : ℤ, (∑ t ∈ Finset.range m,
        if j ≤ (t : ℤ) then π ((t : ℤ) - j).toNat else 0) ^ 2) / (m : ℝ) ^ 2 ≤
        K * C ^ 2 * (m : ℝ) ^ (1 - 2 * γ) := by
  have h1m : 0 < 1 - γ := by linarith
  have h2m : 0 < 2 * γ - 1 := by linarith
  refine ⟨2 / (1 - γ) ^ 2 + 1 / (2 * γ - 1), by positivity, fun hnn hle m hm ↦ ?_⟩
  refine tsum_sq_sum_shifted_div_sq_le_of_envelope hγ_lo hnn hle (by omega) ?_
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hH_nn : 0 ≤ ∑ k ∈ Finset.range m, ((k : ℝ) + 1) ^ (-γ) :=
    Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (by positivity) _
  have hrpow_id : ((m : ℝ) ^ (1 - γ)) ^ 2 / (m : ℝ) = (m : ℝ) ^ (1 - 2 * γ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le, ← Real.rpow_sub_one hm_pos.ne']
    congr 1; push_cast; ring
  have hb1 : 2 * (∑ k ∈ Finset.range m, ((k : ℝ) + 1) ^ (-γ)) ^ 2 / (m : ℝ) ≤
      2 / (1 - γ) ^ 2 * (m : ℝ) ^ (1 - 2 * γ) := by
    have hsq := pow_le_pow_left₀ hH_nn
      (sum_range_rpow_neg_le_of_lt_one (by linarith) hγ_hi (by omega)) 2
    rw [div_pow] at hsq
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num))
      hm_pos.le).trans_eq (by rw [← hrpow_id]; ring)
  have hb2 : (m : ℝ) ^ (1 - 2 * γ) / (2 * γ - 1) =
      1 / (2 * γ - 1) * (m : ℝ) ^ (1 - 2 * γ) := by ring
  linarith

/-- **Unified three-regime polynomial convolution variance rate.** For every `γ > 1 / 2`, there
exists `K > 0` depending only on `γ` such that any nonnegative envelope `π k ≤ C * (k + 1) ^ (-γ)`
satisfies the sample-mean variance rate `K * C ^ 2 * polyConvolutionRate γ m` for all `m ≥ 2`. -/
theorem tsum_sq_sum_shifted_div_sq_le_polyConvolutionRate {γ : ℝ} (hγ : 1 / 2 < γ) :
    ∃ K > 0, ∀ {C : ℝ} {π : ℕ → ℝ}, (∀ k, 0 ≤ π k) →
      (∀ k, π k ≤ C * ((k : ℝ) + 1) ^ (-γ)) → ∀ m : ℕ, 2 ≤ m →
      (∑' j : ℤ, (∑ t ∈ Finset.range m,
        if j ≤ (t : ℤ) then π ((t : ℤ) - j).toNat else 0) ^ 2) / (m : ℝ) ^ 2 ≤
        K * C ^ 2 * polyConvolutionRate γ m := by
  by_cases hgt : 1 < γ
  · obtain ⟨K, hK, hbound⟩ := tsum_sq_sum_shifted_div_sq_le_of_gt_one hgt
    exact ⟨K, hK, fun hnn hle m hm ↦ by
      simpa only [polyConvolutionRate_def, hgt, ↓reduceIte] using hbound hnn hle m hm⟩
  · by_cases heq : γ = 1
    · subst heq
      obtain ⟨K, hK, hbound⟩ := tsum_sq_sum_shifted_div_sq_le_of_eq_one
      exact ⟨K, hK, fun hnn hle m hm ↦ by
        simpa only [polyConvolutionRate_def, lt_irrefl, ↓reduceIte] using hbound hnn hle m hm⟩
    · obtain ⟨K, hK, hbound⟩ :=
        tsum_sq_sum_shifted_div_sq_le_of_lt_one hγ (lt_of_le_of_ne (not_lt.mp hgt) heq)
      exact ⟨K, hK, fun hnn hle m hm ↦ by
        simpa only [polyConvolutionRate_def, hgt, heq, ↓reduceIte] using hbound hnn hle m hm⟩

end PolyConvolutionRate

end ProbabilityTheory
