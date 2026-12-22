module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Process.Filtration
public import TauCeti.Probability.Kernel.ProbabilityMeasure

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.TightNormed
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Martingale.Convergence
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Borel
import TauCeti.Probability.Distributions.Gaussian.Continuity
import TauCeti.Probability.Distributions.Rademacher.Basic
import TauCeti.Probability.Independence.CondExp
import TauCeti.Probability.Independence.InfinitePi

/-!
# Almost Sure Conditional Convergence, Conditional DCT, and Conditional Mixtures

Regular conditional distributions on sub-$\sigma$-algebras without a standard Borel ambient
space, almost sure conditional convergence, real and characteristic-function characterizations,
conditional dominated convergence along filtrations, filtration-coarsening transfer,
unconditional convergence to conditional mixtures, and centered Gaussian mixture kernels with
non-vacuity and sharpness witnesses.

## Main declarations

* `MeasureTheory.ProbabilityMeasure.tendsto_of_isTightMeasureSet_of_tendsto_charFun_dense`
* `ProbabilityTheory.condLawMeasure` (`condLawMeasure_def`, `condLawMeasure_toMeasure`,
  `measurable_condLawMeasure`, `measurable_condLawMeasure_ambient`, `condLawMeasure_congr`,
  `condLawMeasure_real_ae_eq_condExp`, `condExp_ae_eq_integral_condLawMeasure`,
  `condExp_boundedContinuous_ae_eq_integral_condLawMeasure`)
* `ProbabilityTheory.AlmostSureCondConverges` (`almostSureCondConverges_def`, `.congr`,
  `.ae_congr`, `.tendsto_ae_condExp_boundedContinuous`)
* `ProbabilityTheory.almostSureCondConverges_real_iff_forall_boundedContinuous`,
  `ProbabilityTheory.almostSureCondConverges_real_iff_forall_charFun`,
  `ProbabilityTheory.AlmostSureCondConverges.tendsto_ae_condExp_exp_I_mul`,
  `ProbabilityTheory.almostSureCondConverges_real_of_tight_of_tendsto_ae_charFun_dense`
* `ProbabilityTheory.ae_tendsto_condExp_of_dominated` (`_filtration`, `_sub_of_dominated`,
  `_real_of_dominated`, `_complex_of_dominated`) and `AlmostSureCondConverges.mono_filtration`
* `ProbabilityTheory.condMixture` (`condMixture_def`, `condMixture_eq_bind`,
  `isProbabilityMeasure_condMixture`, `integral_condMixture_boundedContinuous`,
  `charFun_condMixture`, `tendstoInDistribution_of_almostSureCondConverges`,
  `tendstoInDistribution_of_almostSureCondConverges_of_ae_sub_zero`)
* `ProbabilityTheory.gaussianKernel`, `ProbabilityTheory.gaussianMixture`, and witnesses
  (`exists_almostSureCondConverges_witness`, `exists_not_almostSureCondConverges_mono_filtration`,
  `exists_not_tendstoInDistribution_of_ae_sub_ne_zero`).

## References

* Nina Gantert, Fabian Michel, Guilherme Reis, *Interacting Edge-Reinforced Random Walks*,
  arXiv:2311.08796 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory BoundedContinuousFunction
open scoped ENNReal NNReal Topology

/-! ### Dense Characteristic-Function Convergence in `ProbabilityMeasure` -/

namespace MeasureTheory.ProbabilityMeasure

/-- A tight family of Borel probability measures on a separable real Hilbert space whose
characteristic functions converge on a dense subset to that of $\mu$ converges weakly to $\mu$. -/
theorem tendsto_of_isTightMeasureSet_of_tendsto_charFun_dense {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {l : Filter ι} {μs : ι → ProbabilityMeasure E} {μ : ProbabilityMeasure E} {s : Set E}
    (h_tight : IsTightMeasureSet {((μs i : ProbabilityMeasure E) : Measure E) | i})
    (hs : Dense s)
    (h : ∀ t ∈ s, Tendsto (fun i ↦ charFun (μs i : Measure E) t) l
      (𝓝 (charFun (μ : Measure E) t))) :
    Tendsto μs l (𝓝 μ) := by
  have h_compact : IsCompact (closure {μs i | i}) :=
    isCompact_closure_of_isTightMeasureSet (by simpa using h_tight)
  refine (Filter.tendsto_iff_ultrafilter _ _ _).2 fun U hU ↦ ?_
  obtain ⟨μ', -, hμ' : Tendsto μs U (𝓝 μ')⟩ := h_compact.ultrafilter_le_nhds (U.map μs)
    (.trans (by simp) (monotone_principal subset_closure))
  suffices (μ' : Measure E) = (μ : Measure E) by
    simpa [ProbabilityMeasure.toMeasure_injective this] using hμ'
  refine Measure.ext_of_charFun
    (Continuous.ext_on hs continuous_charFun continuous_charFun fun t ht ↦ ?_)
  have h1 : Tendsto (fun i ↦ charFun (μs i : Measure E) t) U
      (𝓝 (charFun (μ' : Measure E) t)) := by
    have hbc := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hμ'
      (innerProbChar t)
    simpa only [← charFun_eq_integral_innerProbChar] using hbc
  exact tendsto_nhds_unique h1 ((h t ht).mono_left hU)

end MeasureTheory.ProbabilityMeasure

namespace ProbabilityTheory

/-! ### Regular Conditional Distributions Given Sub-$\sigma$-Algebras -/

section CondLawMeasure

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E]
  [StandardBorelSpace E] [Nonempty E]

/-- Regular conditional distribution of $X : \Omega \to E$ given $m \le m_\Omega$, as an
$m$-measurable map $\Omega \to \mathrm{ProbabilityMeasure}\,E$ without standard Borel $\Omega$. -/
noncomputable def condLawMeasure (P : @Measure Ω mΩ) [IsFiniteMeasure P]
    (m : MeasurableSpace Ω) (hm : m ≤ mΩ) (X : Ω → E) (ω : Ω) : ProbabilityMeasure E :=
  @Kernel.probabilityMeasure Ω E _ (m ⊓ mΩ)
    (@Kernel.comap Ω E m _ Ω (m ⊓ mΩ)
      (@ProbabilityTheory.condDistrib Ω Ω E _ _ _ mΩ m X id P _) id
      (@measurable_id'' Ω m (m ⊓ mΩ) (le_inf le_rfl hm)))
    inferInstance ω

/-- The underlying measure of `condLawMeasure P m hm X ω` equals the fiber of
`condDistrib X id P`. -/
@[simp]
theorem condLawMeasure_toMeasure (P : @Measure Ω mΩ) [IsFiniteMeasure P]
    (m : MeasurableSpace Ω) (hm : m ≤ mΩ) (X : Ω → E) (ω : Ω) :
    (condLawMeasure P m hm X ω : Measure E) =
      @ProbabilityTheory.condDistrib Ω Ω E _ _ _ mΩ m X id P _ ω := by
  rw [condLawMeasure, @Kernel.probabilityMeasure_toMeasure Ω E _ (m ⊓ mΩ),
    @Kernel.comap_apply Ω E m _ Ω (m ⊓ mΩ), id_eq]

/-- Definitional identification of `condLawMeasure` with `Kernel.probabilityMeasure` of
`condDistrib`. -/
theorem condLawMeasure_def (P : @Measure Ω mΩ) [IsFiniteMeasure P]
    (m : MeasurableSpace Ω) (hm : m ≤ mΩ) (X : Ω → E) (ω : Ω) :
    condLawMeasure P m hm X ω =
      @Kernel.probabilityMeasure Ω E _ m
        (@ProbabilityTheory.condDistrib Ω Ω E _ _ _ mΩ m X id P _) inferInstance ω := by
  ext s hs; rw [condLawMeasure_toMeasure, @Kernel.probabilityMeasure_toMeasure Ω E _ m]

/-- `condLawMeasure P m hm X` is $m$-measurable into `ProbabilityMeasure E`. -/
theorem measurable_condLawMeasure (P : @Measure Ω mΩ) [IsFiniteMeasure P]
    (m : MeasurableSpace Ω) (hm : m ≤ mΩ) (X : Ω → E) :
    Measurable[m] (condLawMeasure P m hm X) :=
  (@Kernel.measurable_probabilityMeasure Ω E _ (m ⊓ mΩ) _ _).mono inf_le_left le_rfl

/-- `condLawMeasure P m hm X` is $m_\Omega$-measurable into `ProbabilityMeasure E`. -/
theorem measurable_condLawMeasure_ambient (P : @Measure Ω mΩ) [IsFiniteMeasure P]
    (m : MeasurableSpace Ω) (hm : m ≤ mΩ) (X : Ω → E) :
    Measurable[mΩ] (condLawMeasure P m hm X) :=
  (measurable_condLawMeasure P m hm X).mono hm le_rfl

/-- Almost everywhere equal random elements have identical regular conditional distributions. -/
theorem condLawMeasure_congr (P : @Measure Ω mΩ) [IsFiniteMeasure P]
    (m : MeasurableSpace Ω) (hm : m ≤ mΩ) {X Y : Ω → E} (hXY : X =ᵐ[P] Y) :
    condLawMeasure P m hm X = condLawMeasure P m hm Y := by
  ext ω s hs
  rw [condLawMeasure_toMeasure, condLawMeasure_toMeasure,
    @condDistrib_congr_left Ω Ω E _ _ _ mΩ P _ id X m Y hXY]

/-- For measurable $s \subseteq E$,
`ω ↦ (condLawMeasure P m hm X ω).real s =ᵐ[P] P⟦X ⁻¹' s | m⟧`. -/
theorem condLawMeasure_real_ae_eq_condExp (P : @Measure Ω mΩ) [IsFiniteMeasure P]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {X : Ω → E} (hX : Measurable[mΩ] X)
    {s : Set E} (hs : MeasurableSet s) :
    (fun ω ↦ (condLawMeasure P m hm X ω : Measure E).real s) =ᵐ[P] P⟦X ⁻¹' s | m⟧ := by
  have h := @condDistrib_ae_eq_condExp Ω Ω E _ _ _ mΩ P _ id X m s (measurable_id'' hm) hX hs
  rw [MeasurableSpace.comap_id] at h
  filter_upwards [h] with ω hω; rw [condLawMeasure_toMeasure]; simpa using hω

/-- Disintegration of conditional expectation through `condLawMeasure` for integrable
$f \circ X$. -/
theorem condExp_ae_eq_integral_condLawMeasure {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (P : @Measure Ω mΩ) [IsFiniteMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {X : Ω → E} (hX : @AEMeasurable Ω E _ mΩ X P) {f : E → F} (hf : StronglyMeasurable f)
    (hf_int : Integrable (fun ω ↦ f (X ω)) P) :
    P[fun ω ↦ f (X ω) | m] =ᵐ[P]
      fun ω ↦ ∫ x, f x ∂(condLawMeasure P m hm X ω : Measure E) := by
  have h := @condExp_ae_eq_integral_condDistrib Ω Ω E F _ _ _ _ mΩ P _ id X m _ _
    (measurable_id'' hm) hX f hf hf_int
  rw [MeasurableSpace.comap_id] at h
  filter_upwards [h] with ω hω; rw [condLawMeasure_toMeasure]; simpa using hω

/-- Specialization of `condExp_ae_eq_integral_condLawMeasure` to $f : E \to_b F$. -/
theorem condExp_boundedContinuous_ae_eq_integral_condLawMeasure [TopologicalSpace E]
    [OpensMeasurableSpace E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] [SecondCountableTopology F]
    (P : @Measure Ω mΩ) [IsFiniteMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {X : Ω → E} (hX : @AEMeasurable Ω E _ mΩ X P) (f : E →ᵇ F) :
    P[fun ω ↦ f (X ω) | m] =ᵐ[P]
      fun ω ↦ ∫ x, f x ∂(condLawMeasure P m hm X ω : Measure E) := by
  let _ : MeasurableSpace F := borel F; have _ : BorelSpace F := ⟨rfl⟩
  exact condExp_ae_eq_integral_condLawMeasure P hm hX
    f.continuous.measurable.stronglyMeasurable <|
      Integrable.mono' (integrable_const ‖f‖)
        (f.continuous.measurable.comp_aemeasurable hX).aestronglyMeasurable
        (.of_forall fun ω ↦ f.norm_coe_le_norm (X ω))

end CondLawMeasure

/-! ### Almost Sure Conditional Convergence -/

section AlmostSureCondConverges

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E] [TopologicalSpace E]
  [OpensMeasurableSpace E] [StandardBorelSpace E] [Nonempty E]

/-- A sequence $(X_n)$ converges almost surely conditionally to $\kappa$ along $(\mathcal{F}_n)$
under $P$ if for $P$-a.e. $\omega$, `condLawMeasure P (ℱ n) (hℱ n) (X n) ω → κ ω` weakly. -/
def AlmostSureCondConverges (P : @Measure Ω mΩ) [IsFiniteMeasure P]
    (ℱ : ℕ → MeasurableSpace Ω) (hℱ : ∀ n, ℱ n ≤ mΩ)
    (X : ℕ → Ω → E) (κ : Ω → ProbabilityMeasure E) : Prop :=
  ∀ᵐ ω ∂P, Tendsto (fun n ↦ condLawMeasure P (ℱ n) (hℱ n) (X n) ω) atTop (𝓝 (κ ω))

/-- Definitional characterization of `AlmostSureCondConverges`. -/
theorem almostSureCondConverges_def (P : @Measure Ω mΩ) [IsFiniteMeasure P]
    (ℱ : ℕ → MeasurableSpace Ω) (hℱ : ∀ n, ℱ n ≤ mΩ)
    (X : ℕ → Ω → E) (κ : Ω → ProbabilityMeasure E) :
    AlmostSureCondConverges P ℱ hℱ X κ ↔
      ∀ᵐ ω ∂P, Tendsto (fun n ↦ condLawMeasure P (ℱ n) (hℱ n) (X n) ω) atTop (𝓝 (κ ω)) :=
  Iff.rfl

/-- Pointwise congruence for `AlmostSureCondConverges`. -/
theorem AlmostSureCondConverges.congr {P : @Measure Ω mΩ} [IsFiniteMeasure P]
    {ℱ : ℕ → MeasurableSpace Ω} {hℱ : ∀ n, ℱ n ≤ mΩ}
    {X Y : ℕ → Ω → E} {κ κ' : Ω → ProbabilityMeasure E}
    (hXY : ∀ n ω, X n ω = Y n ω) (hκ : ∀ ω, κ ω = κ' ω)
    (h : AlmostSureCondConverges P ℱ hℱ X κ) : AlmostSureCondConverges P ℱ hℱ Y κ' := by
  have hfun : (fun n ω ↦ X n ω) = Y := funext fun n ↦ funext (hXY n)
  have hκfun : κ = κ' := funext hκ
  simpa only [← hfun, ← hκfun] using h

/-- Almost everywhere congruence for `AlmostSureCondConverges`. -/
theorem AlmostSureCondConverges.ae_congr {P : @Measure Ω mΩ} [IsFiniteMeasure P]
    {ℱ : ℕ → MeasurableSpace Ω} {hℱ : ∀ n, ℱ n ≤ mΩ}
    {X Y : ℕ → Ω → E} {κ κ' : Ω → ProbabilityMeasure E}
    (hXY : ∀ n, X n =ᵐ[P] Y n) (hκ : κ =ᵐ[P] κ')
    (h : AlmostSureCondConverges P ℱ hℱ X κ) : AlmostSureCondConverges P ℱ hℱ Y κ' := by
  have heq : ∀ n, condLawMeasure P (ℱ n) (hℱ n) (X n) =
      condLawMeasure P (ℱ n) (hℱ n) (Y n) :=
    fun n ↦ condLawMeasure_congr P (ℱ n) (hℱ n) (hXY n)
  filter_upwards [h, hκ] with ω hω hκω; simpa only [← heq, ← hκω] using hω

/-- Almost sure conditional convergence implies a.e. convergence of conditional expectations for
every scalar bounded continuous function $f : E \to_b \mathbb{k}$. -/
theorem AlmostSureCondConverges.tendsto_ae_condExp_boundedContinuous {𝕜 : Type*} [RCLike 𝕜]
    {P : @Measure Ω mΩ} [IsFiniteMeasure P]
    {ℱ : ℕ → MeasurableSpace Ω} {hℱ : ∀ n, ℱ n ≤ mΩ}
    {X : ℕ → Ω → E} {κ : Ω → ProbabilityMeasure E}
    (h : AlmostSureCondConverges P ℱ hℱ X κ) (hX : ∀ n, @AEMeasurable Ω E _ mΩ (X n) P)
    (f : E →ᵇ 𝕜) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ P[fun ω' ↦ f (X n ω') | ℱ n] ω) atTop
      (𝓝 (∫ x, f x ∂(κ ω : Measure E))) := by
  have hae : ∀ n, P[fun ω' ↦ f (X n ω') | ℱ n] =ᵐ[P]
      fun ω ↦ ∫ x, f x ∂(condLawMeasure P (ℱ n) (hℱ n) (X n) ω : Measure E) :=
    fun n ↦ condExp_boundedContinuous_ae_eq_integral_condLawMeasure P (hℱ n) (hX n) f
  filter_upwards [h, ae_all_iff.mpr hae] with ω hω heq
  simpa only [← heq] using
    (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto 𝕜).mp hω f

end AlmostSureCondConverges

/-! ### Real and Characteristic-Function Characterizations -/

section RealChar

private noncomputable def ramp (q : ℚ) (k : ℕ) : ℝ →ᵇ ℝ where
  toFun x := max 0 (min 1 (1 - (x - (q : ℝ)) * ((k : ℝ) + 1)))
  continuous_toFun := by fun_prop
  map_bounded' := ⟨1, fun x y ↦ by
    have hb (z : ℝ) : 0 ≤ max (0 : ℝ) (min 1 (1 - (z - q) * (k + 1))) ∧
        max (0 : ℝ) (min 1 (1 - (z - q) * (k + 1))) ≤ 1 :=
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    rw [Real.dist_eq, abs_le]; constructor <;> linarith [hb x, hb y]⟩

private lemma ramp_range (q : ℚ) (k : ℕ) (x : ℝ) : 0 ≤ ramp q k x ∧ ramp q k x ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma ramp_eq_one_of_le (q : ℚ) (k : ℕ) {x : ℝ} (hx : x ≤ q) : ramp q k x = 1 := by
  have hk : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
  simp [ramp, min_eq_left (show 1 ≤ 1 - (x - q) * ((k : ℝ) + 1) by nlinarith)]

private lemma ramp_eq_zero_of_ge (q : ℚ) (k : ℕ) {x : ℝ}
    (hx : (q : ℝ) + ((k : ℝ) + 1)⁻¹ ≤ x) : ramp q k x = 0 := by
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h1 : 1 ≤ (x - q) * ((k : ℝ) + 1) :=
    (inv_mul_cancel₀ hk.ne').symm.trans_le (mul_le_mul_of_nonneg_right (by linarith) hk.le)
  simp [ramp, max_eq_left (min_le_of_right_le (show 1 - (x - q) * ((k : ℝ) + 1) ≤ 0 by linarith))]

private lemma tendsto_ramp_atTop (q : ℚ) (x : ℝ) :
    Tendsto (fun k ↦ ramp q k x) atTop (𝓝 (Set.indicator (Set.Iic (q : ℝ)) 1 x)) := by
  by_cases hx : x ≤ q
  · rw [Set.indicator_of_mem hx]; simp [ramp_eq_one_of_le q _ hx]
  · rw [Set.indicator_of_notMem hx]
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt (sub_pos.mpr (lt_of_not_ge hx))
    refine tendsto_atTop_of_eventually_const (i₀ := K) fun k hk ↦ ramp_eq_zero_of_ge q k ?_
    have hk' : ((k : ℝ) + 1)⁻¹ ≤ ((K : ℝ) + 1)⁻¹ := by gcongr
    rw [one_div] at hK; linarith

private noncomputable def cutTail (N : ℕ) : ℝ →ᵇ ℝ :=
  1 - (ramp (N : ℚ) 0 - ramp (-(N + 1 : ℤ) : ℚ) 0)

private lemma cutTail_range (N : ℕ) (x : ℝ) : 0 ≤ cutTail N x ∧ cutTail N x ≤ 1 := by
  have hq : ((-(N + 1 : ℤ) : ℚ) : ℝ) ≤ (N : ℚ) := Rat.cast_le.mpr (by norm_cast; omega)
  have hmono : ramp (-(N + 1 : ℤ) : ℚ) 0 x ≤ ramp (N : ℚ) 0 x := by dsimp [ramp]; gcongr
  simp only [cutTail, FunLike.coe_sub, FunLike.coe_one, Pi.sub_apply, Pi.one_apply]
  exact ⟨by linarith [(ramp_range (N : ℚ) 0 x).2, (ramp_range (-(N + 1 : ℤ) : ℚ) 0 x).1],
    by linarith⟩

private lemma cutTail_eq_one_of_norm_gt (N : ℕ) {x : ℝ} (hx : (N + 1 : ℝ) < ‖x‖) :
    cutTail N x = 1 := by
  rw [Real.norm_eq_abs, lt_abs] at hx
  simp only [cutTail, FunLike.coe_sub, FunLike.coe_one, Pi.sub_apply, Pi.one_apply]
  rcases hx with h | h
  · rw [ramp_eq_zero_of_ge (N : ℚ) 0 (by push_cast; linarith),
      ramp_eq_zero_of_ge (-(N + 1 : ℤ) : ℚ) 0 (by push_cast; linarith)]; ring
  · rw [ramp_eq_one_of_le (N : ℚ) 0 (by push_cast; linarith),
      ramp_eq_one_of_le (-(N + 1 : ℤ) : ℚ) 0 (by push_cast; linarith)]; ring

private lemma tendsto_cutTail_atTop (x : ℝ) : Tendsto (fun N ↦ cutTail N x) atTop (𝓝 0) := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt |x|
  refine tendsto_atTop_of_eventually_const (i₀ := N₀) fun N hN ↦ ?_
  have hx := abs_le.mp ((hN₀.le).trans (Nat.cast_le.mpr hN))
  simp only [cutTail, FunLike.coe_sub, FunLike.coe_one, Pi.sub_apply, Pi.one_apply]
  rw [ramp_eq_one_of_le (N : ℚ) 0 (by push_cast; linarith),
    ramp_eq_zero_of_ge (-(N + 1 : ℤ) : ℚ) 0 (by push_cast; linarith)]; ring

private lemma measure_Iic_eq_of_rat {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hq : ∀ q : ℚ, μ (Set.Iic (q : ℝ)) = ν (Set.Iic (q : ℝ))) (a : ℝ) :
    μ (Set.Iic a) = ν (Set.Iic a) := by
  obtain ⟨u, hu_anti, hu_gt, hu_lim⟩ := exists_seq_strictAnti_tendsto a
  choose q hq1 hq2 using fun n ↦ exists_rat_btwn (hu_anti (Nat.lt_succ_self n))
  have hanti : Antitone (fun n ↦ Set.Iic ((q n : ℝ))) := fun m n hmn ↦ by
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · exact le_rfl
    · exact Set.Iic_subset_Iic.2 (by
        have h1 := hu_anti.antitone (Nat.succ_le_of_lt hlt); linarith [hq2 n, hq1 m])
  have hinter : (⋂ n, Set.Iic ((q n : ℝ))) = Set.Iic a := by
    ext x; simp only [Set.mem_iInter, Set.mem_Iic]
    exact ⟨fun hx ↦ le_of_tendsto_of_tendsto' tendsto_const_nhds hu_lim fun n ↦
        (hx n).trans (hq2 n).le,
      fun hx n ↦ hx.trans ((hu_gt (n + 1)).trans (hq1 n)).le⟩
  have hμ := (tendsto_measure_iInter_atTop (μ := μ)
    (fun n ↦ measurableSet_Iic.nullMeasurableSet) hanti ⟨0, measure_ne_top μ _⟩).congr
    fun n ↦ hq (q n)
  have hν := tendsto_measure_iInter_atTop (μ := ν)
    (fun n ↦ measurableSet_Iic.nullMeasurableSet) hanti ⟨0, measure_ne_top ν _⟩
  rw [hinter] at hμ hν; exact tendsto_nhds_unique hμ hν

private lemma tendsto_probabilityMeasure_real_of_forall_ramp
    {μs : ℕ → ProbabilityMeasure ℝ} {μ₀ : ProbabilityMeasure ℝ}
    (h : ∀ (q : ℚ) (k : ℕ),
      Tendsto (fun n ↦ ∫ x, ramp q k x ∂(μs n : Measure ℝ)) atTop
        (𝓝 (∫ x, ramp q k x ∂(μ₀ : Measure ℝ)))) :
    Tendsto μs atTop (𝓝 μ₀) := by
  have hcut (N : ℕ) : Tendsto (fun n ↦ ∫ x, cutTail N x ∂(μs n : Measure ℝ)) atTop
      (𝓝 (∫ x, cutTail N x ∂(μ₀ : Measure ℝ))) := by
    have heq (ν : ProbabilityMeasure ℝ) : ∫ x, cutTail N x ∂(ν : Measure ℝ) =
        1 - (∫ x, ramp (N : ℚ) 0 x ∂(ν : Measure ℝ) -
          ∫ x, ramp (-(N + 1 : ℤ) : ℚ) 0 x ∂(ν : Measure ℝ)) := by
      have hsub : Integrable (fun x ↦ ramp (N : ℚ) 0 x - ramp (-(N + 1 : ℤ) : ℚ) 0 x)
          (ν : Measure ℝ) :=
        ((ramp _ _).integrable _).sub ((ramp _ _).integrable _)
      simp only [cutTail, FunLike.coe_sub, FunLike.coe_one, Pi.sub_apply, Pi.one_apply]
      rw [integral_sub (integrable_const (1 : ℝ)) hsub,
        integral_sub ((ramp _ _).integrable _) ((ramp _ _).integrable _), integral_const]; simp
    simp_rw [heq]; exact tendsto_const_nhds.sub ((h _ 0).sub (h _ 0))
  have hcut0 : Tendsto (fun N ↦ ∫ x, cutTail N x ∂(μ₀ : Measure ℝ)) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ x, (0 : ℝ) ∂(μ₀ : Measure ℝ) by simp]
    exact tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun N ↦ (cutTail N).continuous.measurable.aestronglyMeasurable) (integrable_const 1)
      (fun N ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (cutTail_range N x).1]; exact (cutTail_range N x).2)
      (ae_of_all _ tendsto_cutTail_atTop)
  have htight : IsTightMeasureSet (Set.range (fun n ↦ (μs n : Measure ℝ))) := by
    refine isTightMeasureSet_range_of_tendsto_limsup_measure_norm_gt ?_
    rw [ENNReal.tendsto_nhds_zero]; intro ε hε
    rcases eq_or_ne ε ⊤ with rfl | htop
    · exact eventually_atTop.2 ⟨0, fun _ _ ↦ le_top⟩
    have hε' : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
    obtain ⟨N, hN⟩ := (hcut0.eventually (gt_mem_nhds
      (lt_min (half_pos hε') (by norm_num : (0 : ℝ) < 1 / 2)))).exists
    refine eventually_atTop.2 ⟨(N : ℝ) + 1, fun r hr ↦ ?_⟩
    have hev : ∀ᶠ n in atTop, ((μs n : Measure ℝ) {x | r < ‖x‖}) ≤
        ENNReal.ofReal (min (ε.toReal / 2) (1 / 2)) := by
      filter_upwards [(hcut N).eventually (gt_mem_nhds hN)] with n hn
      have hind_int : Integrable (Set.indicator {x | r < ‖x‖} (fun _ ↦ (1 : ℝ)))
          (μs n : Measure ℝ) :=
        (integrable_const (1 : ℝ)).indicator (measurableSet_lt measurable_const measurable_norm)
      have h1 : ((μs n : Measure ℝ) {x | r < ‖x‖}).toReal ≤
          ∫ x, cutTail N x ∂(μs n : Measure ℝ) :=
        calc ((μs n : Measure ℝ) {x | r < ‖x‖}).toReal
            = ∫ x, Set.indicator {x | r < ‖x‖} (fun _ ↦ (1 : ℝ)) x ∂(μs n : Measure ℝ) := by
              rw [integral_indicator (measurableSet_lt measurable_const measurable_norm),
                setIntegral_const, smul_eq_mul, mul_one]; rfl
          _ ≤ ∫ x, cutTail N x ∂(μs n : Measure ℝ) := by
              refine integral_mono hind_int ((cutTail N).integrable _) fun x ↦ ?_
              by_cases hx : r < ‖x‖
              · rw [Set.indicator_of_mem hx, cutTail_eq_one_of_norm_gt N (hr.trans_lt hx)]
              · rw [Set.indicator_of_notMem hx]; exact (cutTail_range N x).1
      rw [← ENNReal.ofReal_toReal (measure_ne_top (μs n : Measure ℝ) _)]
      exact ENNReal.ofReal_le_ofReal (h1.trans hn.le)
    calc limsup (fun n ↦ (μs n : Measure ℝ) {x | r < ‖x‖}) atTop
        ≤ ENNReal.ofReal (min (ε.toReal / 2) (1 / 2)) :=
          limsup_le_of_le (by isBoundedDefault) hev
      _ ≤ ε := by
          nth_rw 2 [← ENNReal.ofReal_toReal htop]
          exact ENNReal.ofReal_le_ofReal (le_trans (min_le_left _ _) (half_le_self hε'.le))
  have hcomp : IsCompact (closure (Set.range μs)) :=
    isCompact_closure_of_isTightMeasureSet (by simpa [Set.range] using htight)
  refine (Filter.tendsto_iff_ultrafilter _ _ _).2 fun U hU ↦ ?_
  obtain ⟨μ', -, hμ' : Tendsto μs U (𝓝 μ')⟩ := hcomp.ultrafilter_le_nhds (U.map μs)
    (.trans (by simp) (monotone_principal subset_closure))
  suffices (μ' : Measure ℝ) = (μ₀ : Measure ℝ) by
    simpa [ProbabilityMeasure.toMeasure_injective this] using hμ'
  refine Measure.ext_of_Iic _ _ (measure_Iic_eq_of_rat fun q ↦ ?_)
  have h_ramp (k : ℕ) : ∫ x, ramp q k x ∂(μ' : Measure ℝ) =
      ∫ x, ramp q k x ∂(μ₀ : Measure ℝ) := tendsto_nhds_unique
    ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ') (ramp q k))
    ((h q k).mono_left hU)
  have hIic (ν : ProbabilityMeasure ℝ) :
      Tendsto (fun k ↦ ∫ x, ramp q k x ∂(ν : Measure ℝ)) atTop
        (𝓝 ((ν : Measure ℝ).real (Set.Iic (q : ℝ)))) := by
    have hlim : ∫ x, Set.indicator (Set.Iic (q : ℝ)) (fun _ ↦ (1 : ℝ)) x ∂(ν : Measure ℝ) =
        (ν : Measure ℝ).real (Set.Iic (q : ℝ)) := by
      rw [integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_one]
    rw [← hlim]
    exact tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun k ↦ (ramp q k).continuous.measurable.aestronglyMeasurable) (integrable_const 1)
      (fun k ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (ramp_range q k x).1]; exact (ramp_range q k x).2)
      (ae_of_all _ (tendsto_ramp_atTop q))
  have hreal : (μ' : Measure ℝ).real (Set.Iic (q : ℝ)) =
      (μ₀ : Measure ℝ).real (Set.Iic (q : ℝ)) :=
    tendsto_nhds_unique (by simpa only [h_ramp] using hIic μ') (hIic μ₀)
  rwa [Measure.real, Measure.real, ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    (measure_ne_top _ _)] at hreal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- On $\mathbb{R}$, almost sure conditional convergence along $(\mathcal{F}_n)$ is equivalent
to a.e. convergence of conditional expectations for every $f : \mathbb{R} \to_b \mathbb{R}$. -/
theorem almostSureCondConverges_real_iff_forall_boundedContinuous
    (P : @Measure Ω mΩ) [IsFiniteMeasure P]
    {ℱ : ℕ → MeasurableSpace Ω} {hℱ : ∀ n, ℱ n ≤ mΩ}
    {X : ℕ → Ω → ℝ} (hX : ∀ n, @AEMeasurable Ω ℝ _ mΩ (X n) P)
    {κ : Ω → ProbabilityMeasure ℝ} :
    AlmostSureCondConverges P ℱ hℱ X κ ↔
      ∀ f : ℝ →ᵇ ℝ, ∀ᵐ ω ∂P,
        Tendsto (fun n ↦ P[fun ω' ↦ f (X n ω') | ℱ n] ω) atTop
          (𝓝 (∫ x, f x ∂(κ ω : Measure ℝ))) := by
  refine ⟨fun h f ↦ h.tendsto_ae_condExp_boundedContinuous hX f, fun h ↦ ?_⟩
  have hcount : ∀ᵐ ω ∂P, ∀ p : ℚ × ℕ,
      Tendsto (fun n ↦ P[fun ω' ↦ ramp p.1 p.2 (X n ω') | ℱ n] ω) atTop
        (𝓝 (∫ x, ramp p.1 p.2 x ∂(κ ω : Measure ℝ))) := ae_all_iff.mpr fun p ↦ h (ramp p.1 p.2)
  have hdisint : ∀ᵐ ω ∂P, ∀ (n : ℕ) (p : ℚ × ℕ),
      P[fun ω' ↦ ramp p.1 p.2 (X n ω') | ℱ n] ω =
        ∫ x, ramp p.1 p.2 x ∂(condLawMeasure P (ℱ n) (hℱ n) (X n) ω : Measure ℝ) :=
    ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun p ↦
      condExp_boundedContinuous_ae_eq_integral_condLawMeasure P (hℱ n) (hX n) (ramp p.1 p.2)
  filter_upwards [hcount, hdisint] with ω hω heq
  exact tendsto_probabilityMeasure_real_of_forall_ramp fun q k ↦
    by simpa only [← heq _ (q, k)] using hω (q, k)

/-- On $\mathbb{R}$, almost sure conditional convergence is equivalent to almost sure pointwise
convergence of conditional characteristic functions for all $t \in \mathbb{R}$. -/
theorem almostSureCondConverges_real_iff_forall_charFun
    (P : @Measure Ω mΩ) [IsFiniteMeasure P]
    {ℱ : ℕ → MeasurableSpace Ω} {hℱ : ∀ n, ℱ n ≤ mΩ}
    {X : ℕ → Ω → ℝ} {κ : Ω → ProbabilityMeasure ℝ} :
    AlmostSureCondConverges P ℱ hℱ X κ ↔
      ∀ᵐ ω ∂P, ∀ t : ℝ,
        Tendsto (fun n ↦ charFun (condLawMeasure P (ℱ n) (hℱ n) (X n) ω : Measure ℝ) t) atTop
          (𝓝 (charFun (κ ω : Measure ℝ) t)) :=
  eventually_congr (.of_forall fun _ ↦ ProbabilityMeasure.tendsto_iff_tendsto_charFun)

/-- Almost sure conditional convergence on $\mathbb{R}$ implies almost sure convergence of
$P[\exp(i t X_n) \mid \mathcal{F}_n]$ for each $t \in \mathbb{R}$. -/
theorem AlmostSureCondConverges.tendsto_ae_condExp_exp_I_mul
    {P : @Measure Ω mΩ} [IsFiniteMeasure P]
    {ℱ : ℕ → MeasurableSpace Ω} {hℱ : ∀ n, ℱ n ≤ mΩ}
    {X : ℕ → Ω → ℝ} {κ : Ω → ProbabilityMeasure ℝ}
    (h : AlmostSureCondConverges P ℱ hℱ X κ) (hX : ∀ n, @AEMeasurable Ω ℝ _ mΩ (X n) P)
    (t : ℝ) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n ↦ P[fun ω' ↦ Complex.exp (Complex.I * (t : ℂ) * (X n ω' : ℂ)) | ℱ n] ω)
      atTop (𝓝 (charFun (κ ω : Measure ℝ) t)) := by
  have heq_fn : ∀ n ω', innerProbChar t (X n ω') =
      Complex.exp (Complex.I * (t : ℂ) * (X n ω' : ℂ)) := fun n ω' ↦ by
    rw [innerProbChar_apply, Real.inner_apply]; congr 1; push_cast; ring
  simpa only [heq_fn, ← charFun_eq_integral_innerProbChar] using
    h.tendsto_ae_condExp_boundedContinuous hX (innerProbChar t)

/-- Almost sure conditional tightness plus a.s. characteristic-function convergence on a dense
set $s \subseteq \mathbb{R}$ implies almost sure conditional convergence. -/
theorem almostSureCondConverges_real_of_tight_of_tendsto_ae_charFun_dense
    {P : @Measure Ω mΩ} [IsFiniteMeasure P]
    {ℱ : ℕ → MeasurableSpace Ω} {hℱ : ∀ n, ℱ n ≤ mΩ}
    {X : ℕ → Ω → ℝ} {κ : Ω → ProbabilityMeasure ℝ} {s : Set ℝ}
    (htight : ∀ᵐ ω ∂P, IsTightMeasureSet
      {((condLawMeasure P (ℱ n) (hℱ n) (X n) ω : ProbabilityMeasure ℝ) : Measure ℝ) | n})
    (hs : Dense s)
    (hchar : ∀ᵐ ω ∂P, ∀ t ∈ s,
      Tendsto (fun n ↦ charFun (condLawMeasure P (ℱ n) (hℱ n) (X n) ω : Measure ℝ) t) atTop
        (𝓝 (charFun (κ ω : Measure ℝ) t))) :
    AlmostSureCondConverges P ℱ hℱ X κ := by
  filter_upwards [htight, hchar] with ω hωt hωc
  exact ProbabilityMeasure.tendsto_of_isTightMeasureSet_of_tendsto_charFun_dense hωt hs hωc

end RealChar

/-! ### Conditional Dominated Convergence Theorem -/

section CondDCT

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Conditional dominated convergence theorem** (zero-limit form) in an arbitrary real Banach
space $E$: along monotone $\mathcal{G}_n \le m_\Omega$, if $\|Y_n\| \le Z$ a.e. for integrable
$Z$ and $Y_n \to 0$ a.e., then $P[Y_n \mid \mathcal{G}_n] \to 0$ a.e. -/
theorem ae_tendsto_condExp_of_dominated
    (P : @Measure Ω mΩ) [IsFiniteMeasure P]
    {𝒢 : ℕ → MeasurableSpace Ω} (h𝒢_mono : Monotone 𝒢) (h𝒢_le : ∀ n, 𝒢 n ≤ mΩ)
    {Y : ℕ → Ω → E} {Z : Ω → ℝ}
    (hY_meas : ∀ n, AEStronglyMeasurable (Y n) P)
    (hY_bound : ∀ n, ∀ᵐ ω ∂P, ‖Y n ω‖ ≤ Z ω) (hZ_int : Integrable Z P)
    (hY_lim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Y n ω) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ P[Y n | 𝒢 n] ω) atTop (𝓝 0) := by
  let ℱ : Filtration ℕ mΩ := ⟨𝒢, fun _ _ hij ↦ h𝒢_mono hij, h𝒢_le⟩
  let U : ℕ → Ω → ℝ := fun m ω ↦ ENNReal.toReal (⨆ k, ENNReal.ofReal ‖Y (m + k) ω‖)
  have hY_int (n : ℕ) : Integrable (Y n) P :=
    Integrable.mono' hZ_int (hY_meas n) (hY_bound n)
  have hZ_nonneg : ∀ᵐ ω ∂P, 0 ≤ Z ω := by
    filter_upwards [hY_bound 0] with ω hω; exact (norm_nonneg _).trans hω
  have hU_nonneg (m : ℕ) (ω : Ω) : 0 ≤ U m ω := ENNReal.toReal_nonneg
  have hU_bound (m : ℕ) : ∀ᵐ ω ∂P, U m ω ≤ Z ω := by
    filter_upwards [ae_all_iff.mpr hY_bound, hZ_nonneg] with ω hω hZω
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (iSup_le fun k ↦ ENNReal.ofReal_le_ofReal (hω (m + k)))).trans_eq
      (ENNReal.toReal_ofReal hZω)
  have hU_meas (m : ℕ) : AEStronglyMeasurable (U m) P :=
    (AEMeasurable.ennreal_toReal (AEMeasurable.iSup fun k ↦ ENNReal.measurable_ofReal
      |>.comp_aemeasurable (hY_meas (m + k)).norm.aemeasurable)).aestronglyMeasurable
  have hU_int (m : ℕ) : Integrable (U m) P := Integrable.mono' hZ_int (hU_meas m) (by
    filter_upwards [hU_bound m] with ω hω; rwa [Real.norm_of_nonneg (hU_nonneg m ω)])
  have hU_anti : ∀ᵐ ω ∂P, Antitone (fun m ↦ U m ω) := by
    filter_upwards [ae_all_iff.mpr hY_bound] with ω hbd m n hmn
    have hne : (⨆ k, ENNReal.ofReal ‖Y (m + k) ω‖) ≠ ⊤ := ne_top_of_le_ne_top
      ENNReal.ofReal_ne_top (iSup_le fun k ↦ ENNReal.ofReal_le_ofReal (hbd (m + k)))
    refine ENNReal.toReal_mono hne (iSup_le fun k ↦ ?_)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
    rw [add_assoc]; exact le_iSup (fun j ↦ ENNReal.ofReal ‖Y (m + j) ω‖) (d + k)
  have hU_tendsto_zero : ∀ᵐ ω ∂P, Tendsto (fun m ↦ U m ω) atTop (𝓝 0) := by
    filter_upwards [hY_lim, ae_all_iff.mpr hY_bound] with ω hω _
    rw [Metric.tendsto_atTop] at hω ⊢; intro ε hε
    obtain ⟨M, hM⟩ := hω (ε / 2) (half_pos hε)
    refine ⟨M, fun m hm ↦ ?_⟩
    have hsup : (⨆ k, ENNReal.ofReal ‖Y (m + k) ω‖) ≤ ENNReal.ofReal (ε / 2) :=
      iSup_le fun k ↦ ENNReal.ofReal_le_ofReal
        (by simpa [dist_zero_right] using (hM (m + k) (hm.trans (Nat.le_add_right m k))).le)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hU_nonneg m ω)]
    exact ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hsup).trans_eq
      (ENNReal.toReal_ofReal (half_pos hε).le)).trans_lt (half_lt_self hε)
  have h_norm_le (m k : ℕ) : ∀ᵐ ω ∂P,
      ‖P[Y (m + k) | 𝒢 (m + k)] ω‖ ≤ P[U m | 𝒢 (m + k)] ω := by
    have h_pt : ∀ᵐ ω ∂P, ‖Y (m + k) ω‖ ≤ U m ω := by
      filter_upwards [ae_all_iff.mpr hY_bound] with ω hbd
      have hne : (⨆ j, ENNReal.ofReal ‖Y (m + j) ω‖) ≠ ⊤ := ne_top_of_le_ne_top
        ENNReal.ofReal_ne_top (iSup_le fun j ↦ ENNReal.ofReal_le_ofReal (hbd (m + j)))
      exact (ENNReal.toReal_ofReal (norm_nonneg _)).symm.le.trans
        (ENNReal.toReal_mono hne (le_iSup (fun j ↦ ENNReal.ofReal ‖Y (m + j) ω‖) k))
    filter_upwards [norm_condExp_le (μ := P) (m := 𝒢 (m + k)) (Y (m + k)),
      condExp_mono (μ := P) (m := 𝒢 (m + k)) (hY_int (m + k)).norm (hU_int m) h_pt] with
      ω h1ω h2ω; exact h1ω.trans h2ω
  let W : ℕ → Ω → ℝ := fun m ω ↦ max 0 (P[U m | ⨆ k, 𝒢 k] ω)
  let W_inf : Ω → ℝ := fun ω ↦ ⨅ m, W m ω
  have hW_ae (m : ℕ) : W m =ᵐ[P] P[U m | ⨆ k, 𝒢 k] := by
    filter_upwards [condExp_nonneg (.of_forall (hU_nonneg m))] with ω hω; exact max_eq_right hω
  have hW_nonneg (m : ℕ) (ω : Ω) : 0 ≤ W m ω := le_max_left _ _
  have hW_inf_nonneg (ω : Ω) : 0 ≤ W_inf ω := le_ciInf fun m ↦ hW_nonneg m ω
  have hW_inf_le (m : ℕ) (ω : Ω) : W_inf ω ≤ W m ω :=
    ciInf_le ⟨0, Set.forall_mem_range.2 fun k ↦ hW_nonneg k ω⟩ m
  have hW_inf_int : Integrable W_inf P :=
    Integrable.mono' (integrable_condExp.congr (hW_ae 0).symm)
      ((AEMeasurable.iInf fun m ↦
        ((stronglyMeasurable_condExp (m := ⨆ k, 𝒢 k) (μ := P) (f := U m)).mono (iSup_le h𝒢_le)
          |>.aestronglyMeasurable.congr (hW_ae m).symm).aemeasurable).aestronglyMeasurable)
      (.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (hW_inf_nonneg ω)]; exact hW_inf_le 0 ω)
  have hU_int_zero : Tendsto (fun m ↦ ∫ ω, U m ω ∂P) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ ω, (0 : ℝ) ∂P by simp]
    exact tendsto_integral_of_dominated_convergence Z hU_meas hZ_int
      (fun m ↦ by
        filter_upwards [hU_bound m] with ω hω; rwa [Real.norm_of_nonneg (hU_nonneg m ω)])
      hU_tendsto_zero
  have hW_int_zero : Tendsto (fun m ↦ ∫ ω, W m ω ∂P) atTop (𝓝 0) := by
    have heq (m : ℕ) : ∫ ω, W m ω ∂P = ∫ ω, U m ω ∂P := by
      rw [integral_congr_ae (hW_ae m), integral_condExp (iSup_le h𝒢_le)]
    exact hU_int_zero.congr fun m ↦ (heq m).symm
  have hW_inf_ae_zero : W_inf =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg hW_inf_nonneg hW_inf_int).mp <| le_antisymm
      (le_of_tendsto_of_tendsto' tendsto_const_nhds hW_int_zero fun m ↦
        integral_mono hW_inf_int (integrable_condExp.congr (hW_ae m).symm) (hW_inf_le m))
      (integral_nonneg hW_inf_nonneg)
  have hW_anti : ∀ᵐ ω ∂P, Antitone (fun m ↦ W m ω) := by
    have hle (m k : ℕ) : ∀ᵐ ω ∂P, W (m + k) ω ≤ W m ω := by
      have hc := condExp_mono (m := ⨆ j, 𝒢 j) (hU_int (m + k)) (hU_int m)
        (by filter_upwards [hU_anti] with ω hω; exact hω (Nat.le_add_right m k))
      filter_upwards [hc, hW_ae (m + k), hW_ae m] with ω hω hk hm; rwa [hk, hm]
    filter_upwards [ae_all_iff.mpr fun p : ℕ × ℕ ↦ hle p.1 p.2] with ω hω m n hmn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn; exact hω (m, k)
  filter_upwards [hW_inf_ae_zero, hW_anti, ae_all_iff.mpr hW_ae,
    ae_all_iff.mpr fun m ↦ tendsto_ae_condExp (ℱ := ℱ) (U m),
    ae_all_iff.mpr fun m ↦ ae_all_iff.mpr fun k ↦ h_norm_le m k] with
    ω hinf0 hanti hweq hmart hle
  rw [Metric.tendsto_atTop]; intro ε hε
  have h0 : W_inf ω = (0 : ℝ) := hinf0
  have hW_lim : Tendsto (fun m ↦ W m ω) atTop (𝓝 0) := by
    simpa only [W_inf, h0] using
      tendsto_atTop_ciInf hanti ⟨0, Set.forall_mem_range.2 fun k ↦ hW_nonneg k ω⟩
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hW_lim (ε / 2) (half_pos hε)
  have hm' : P[U M | ⨆ k, 𝒢 k] ω < ε / 2 := by
    rw [← hweq M]; simpa [Real.dist_eq, abs_of_nonneg (hW_nonneg M ω)] using hM M le_rfl
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hmart M) (ε / 2) (half_pos hε)
  refine ⟨max M N, fun n hn ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ((le_max_left M N).trans hn)
  have h1 : ‖P[Y (M + k) | 𝒢 (M + k)] ω‖ ≤ P[U M | 𝒢 (M + k)] ω := hle M k
  have h2 : P[U M | 𝒢 (M + k)] ω - P[U M | ⨆ j, 𝒢 j] ω < ε / 2 := (le_abs_self _).trans_lt
    (by simpa [Real.dist_eq] using hN (M + k) ((le_max_right M N).trans hn))
  rw [dist_zero_right]; linarith

/-- Filtration-bundled variant of `ae_tendsto_condExp_of_dominated`. -/
theorem ae_tendsto_condExp_of_dominated_filtration
    (P : @Measure Ω mΩ) [IsFiniteMeasure P] (ℱ : Filtration ℕ mΩ)
    {Y : ℕ → Ω → E} {Z : Ω → ℝ} (hY_meas : ∀ n, AEStronglyMeasurable (Y n) P)
    (hY_bound : ∀ n, ∀ᵐ ω ∂P, ‖Y n ω‖ ≤ Z ω) (hZ_int : Integrable Z P)
    (hY_lim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Y n ω) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ P[Y n | ℱ n] ω) atTop (𝓝 0) :=
  ae_tendsto_condExp_of_dominated P (fun _ _ hij ↦ ℱ.mono hij) ℱ.le hY_meas hY_bound hZ_int hY_lim

/-- Difference form of conditional dominated convergence in a real Banach space $E$. -/
theorem ae_tendsto_condExp_sub_of_dominated
    (P : @Measure Ω mΩ) [IsFiniteMeasure P]
    {𝒢 : ℕ → MeasurableSpace Ω} (h𝒢_mono : Monotone 𝒢) (h𝒢_le : ∀ n, 𝒢 n ≤ mΩ)
    {Y_seq : ℕ → Ω → E} {Y : Ω → E} {Z : Ω → ℝ}
    (hY_meas : ∀ n, AEStronglyMeasurable (Y_seq n) P)
    (hY_bound : ∀ n, ∀ᵐ ω ∂P, ‖Y_seq n ω‖ ≤ Z ω) (hZ_int : Integrable Z P)
    (hY_lim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Y_seq n ω) atTop (𝓝 (Y ω))) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ P[Y_seq n | 𝒢 n] ω - P[Y | 𝒢 n] ω) atTop (𝓝 0) := by
  have hY_sm := aestronglyMeasurable_of_tendsto_ae atTop hY_meas hY_lim
  have hY_bd : ∀ᵐ ω ∂P, ‖Y ω‖ ≤ Z ω := by
    filter_upwards [hY_lim, ae_all_iff.mpr hY_bound] with ω hω hbd
    exact le_of_tendsto hω.norm (.of_forall hbd)
  have hY_int : Integrable Y P := Integrable.mono' hZ_int hY_sm hY_bd
  have hdiff_bd (n : ℕ) : ∀ᵐ ω ∂P, ‖Y_seq n ω - Y ω‖ ≤ 2 * Z ω := by
    filter_upwards [hY_bound n, hY_bd] with ω h1 h2; linarith [norm_sub_le (Y_seq n ω) (Y ω)]
  have h0 := ae_tendsto_condExp_of_dominated P h𝒢_mono h𝒢_le
    (fun n ↦ (hY_meas n).sub hY_sm) hdiff_bd (hZ_int.const_mul 2) (by
      filter_upwards [hY_lim] with ω hω
      simpa only [Pi.sub_apply, sub_self] using hω.sub (tendsto_const_nhds (x := Y ω)))
  have hsub (n : ℕ) : P[fun ω ↦ Y_seq n ω - Y ω | 𝒢 n] =ᵐ[P]
      fun ω ↦ P[Y_seq n | 𝒢 n] ω - P[Y | 𝒢 n] ω :=
    condExp_sub (Integrable.mono' hZ_int (hY_meas n) (hY_bound n)) hY_int (𝒢 n)
  filter_upwards [h0, ae_all_iff.mpr hsub] with ω hω heq; exact hω.congr heq

/-- Real conditional dominated convergence theorem along a monotone filtration. -/
theorem ae_tendsto_condExp_real_of_dominated
    (P : @Measure Ω mΩ) [IsFiniteMeasure P]
    {𝒢 : ℕ → MeasurableSpace Ω} (h𝒢_mono : Monotone 𝒢) (h𝒢_le : ∀ n, 𝒢 n ≤ mΩ)
    {Y_seq : ℕ → Ω → ℝ} {Y : Ω → ℝ} {Z : Ω → ℝ}
    (hY_meas : ∀ n, AEStronglyMeasurable (Y_seq n) P)
    (hY_bound : ∀ n, ∀ᵐ ω ∂P, ‖Y_seq n ω‖ ≤ Z ω) (hZ_int : Integrable Z P)
    (hY_lim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Y_seq n ω) atTop (𝓝 (Y ω))) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ P[Y_seq n | 𝒢 n] ω) atTop (𝓝 (P[Y | ⨆ n, 𝒢 n] ω)) := by
  let ℱ : Filtration ℕ mΩ := ⟨𝒢, fun _ _ hij ↦ h𝒢_mono hij, h𝒢_le⟩
  have hsub := ae_tendsto_condExp_sub_of_dominated P h𝒢_mono h𝒢_le hY_meas hY_bound hZ_int hY_lim
  have hl : ∀ᵐ ω ∂P, Tendsto (fun n ↦ P[Y | 𝒢 n] ω) atTop (𝓝 (P[Y | ⨆ n, 𝒢 n] ω)) :=
    tendsto_ae_condExp (ℱ := ℱ) (μ := P) Y
  filter_upwards [hsub, hl] with ω hs hlω; simpa using hs.add hlω

/-- Complex conditional dominated convergence theorem along a monotone filtration. -/
theorem ae_tendsto_condExp_complex_of_dominated
    (P : @Measure Ω mΩ) [IsFiniteMeasure P]
    {𝒢 : ℕ → MeasurableSpace Ω} (h𝒢_mono : Monotone 𝒢) (h𝒢_le : ∀ n, 𝒢 n ≤ mΩ)
    {Y_seq : ℕ → Ω → ℂ} {Y : Ω → ℂ} {Z : Ω → ℝ}
    (hY_meas : ∀ n, AEStronglyMeasurable (Y_seq n) P)
    (hY_bound : ∀ n, ∀ᵐ ω ∂P, ‖Y_seq n ω‖ ≤ Z ω) (hZ_int : Integrable Z P)
    (hY_lim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Y_seq n ω) atTop (𝓝 (Y ω))) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ P[Y_seq n | 𝒢 n] ω) atTop (𝓝 (P[Y | ⨆ n, 𝒢 n] ω)) := by
  have hY_sm := aestronglyMeasurable_of_tendsto_ae atTop hY_meas hY_lim
  have hY_int : Integrable Y P := Integrable.mono' hZ_int hY_sm (by
    filter_upwards [hY_lim, ae_all_iff.mpr hY_bound] with ω hω hbd
    exact le_of_tendsto hω.norm (.of_forall hbd))
  have hYn_int (n : ℕ) : Integrable (Y_seq n) P :=
    Integrable.mono' hZ_int (hY_meas n) (hY_bound n)
  have hre := ae_tendsto_condExp_real_of_dominated P h𝒢_mono h𝒢_le (Y := fun ω ↦ (Y ω).re)
    (fun n ↦ Complex.continuous_re.comp_aestronglyMeasurable (hY_meas n))
    (fun n ↦ by filter_upwards [hY_bound n] with ω hω; exact (Complex.abs_re_le_norm _).trans hω)
    hZ_int (by
      filter_upwards [hY_lim] with ω hω; exact Complex.continuous_re.continuousAt.tendsto.comp hω)
  have him := ae_tendsto_condExp_real_of_dominated P h𝒢_mono h𝒢_le (Y := fun ω ↦ (Y ω).im)
    (fun n ↦ Complex.continuous_im.comp_aestronglyMeasurable (hY_meas n))
    (fun n ↦ by filter_upwards [hY_bound n] with ω hω; exact (Complex.abs_im_le_norm _).trans hω)
    hZ_int (by
      filter_upwards [hY_lim] with ω hω; exact Complex.continuous_im.continuousAt.tendsto.comp hω)
  filter_upwards [hre, him,
    ae_all_iff.mpr fun n ↦ Complex.reCLM.comp_condExp_comm (m := 𝒢 n) (hYn_int n),
    ae_all_iff.mpr fun n ↦ Complex.imCLM.comp_condExp_comm (m := 𝒢 n) (hYn_int n),
    Complex.reCLM.comp_condExp_comm (m := ⨆ n, 𝒢 n) hY_int,
    Complex.imCLM.comp_condExp_comm (m := ⨆ n, 𝒢 n) hY_int] with ω hωr hωi hrc hic hrl hil
  simp only [Function.comp_def, Complex.reCLM_apply, Complex.imCLM_apply] at hrc hic hrl hil
  have hrt : Tendsto (fun n ↦ (P[Y_seq n | 𝒢 n] ω).re) atTop (𝓝 ((P[Y | ⨆ n, 𝒢 n] ω).re)) := by
    simpa only [← hrc, ← hrl] using hωr
  have hit : Tendsto (fun n ↦ (P[Y_seq n | 𝒢 n] ω).im) atTop (𝓝 ((P[Y | ⨆ n, 𝒢 n] ω).im)) := by
    simpa only [← hic, ← hil] using hωi
  simpa only [Function.comp_def, Complex.re_add_im] using
    ((Complex.continuous_ofReal.tendsto _).comp hrt).add
      (((Complex.continuous_ofReal.tendsto _).comp hit).mul_const Complex.I)

end CondDCT

/-! ### Filtration-Coarsening Transfer -/

section MonoFiltration

private lemma norm_condExp_boundedContinuous_le {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace E] [TopologicalSpace E] [OpensMeasurableSpace E]
    (P : @Measure Ω mΩ) [IsFiniteMeasure P] (m : MeasurableSpace Ω)
    {X : Ω → E} (hX : @AEMeasurable Ω E _ mΩ X P) (f : E →ᵇ ℝ) :
    ∀ᵐ ω ∂P, ‖P[fun ω' ↦ f (X ω') | m] ω‖ ≤ ‖f‖ := by
  have hint1 : Integrable (fun ω' ↦ f (X ω')) P := Integrable.mono' (integrable_const ‖f‖)
    (f.continuous.measurable.comp_aemeasurable hX).aestronglyMeasurable
    (.of_forall fun ω' ↦ f.norm_coe_le_norm (X ω'))
  by_cases hm : m ≤ mΩ
  · filter_upwards [norm_condExp_le (μ := P) (m := m) (fun ω' ↦ f (X ω')),
      condExp_mono (μ := P) (m := m) hint1.norm (integrable_const ‖f‖)
        (.of_forall fun ω' ↦ f.norm_coe_le_norm (X ω'))] with ω h1ω h2ω
    exact (h1ω.trans h2ω).trans_eq (by rw [condExp_const hm])
  · simp only [condExp_of_not_le hm, Pi.zero_apply, norm_zero]
    exact .of_forall fun _ ↦ norm_nonneg _

/-- **Filtration-coarsening transfer** on $\mathbb{R}$: if $(X_n)$ converges almost surely
conditionally to $\kappa$ along $(\mathcal{F}_n)$ and $(\mathcal{G}_n)$ is a monotone coarser
sub-filtration with $\kappa$ measurable w.r.t. $\bigvee_n \mathcal{G}_n$, then $(X_n)$ converges
almost surely conditionally to $\kappa$ along $(\mathcal{G}_n)$. -/
theorem AlmostSureCondConverges.mono_filtration {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : @Measure Ω mΩ} [IsFiniteMeasure P]
    {ℱ : ℕ → MeasurableSpace Ω} {hℱ : ∀ n, ℱ n ≤ mΩ}
    {X : ℕ → Ω → ℝ} {κ : Ω → ProbabilityMeasure ℝ}
    (h : AlmostSureCondConverges P ℱ hℱ X κ) (hX : ∀ n, @AEMeasurable Ω ℝ _ mΩ (X n) P)
    {𝒢 : ℕ → MeasurableSpace Ω} (h𝒢_mono : Monotone 𝒢) (h𝒢_le : ∀ n, 𝒢 n ≤ ℱ n)
    (hκ : @Measurable Ω (ProbabilityMeasure ℝ) (⨆ n, 𝒢 n) _ κ) :
    AlmostSureCondConverges P 𝒢 (fun n ↦ (h𝒢_le n).trans (hℱ n)) X κ := by
  have h𝒢_amb : ∀ n, 𝒢 n ≤ mΩ := fun n ↦ (h𝒢_le n).trans (hℱ n)
  let ℋ : Filtration ℕ mΩ := ⟨𝒢, fun _ _ hij ↦ h𝒢_mono hij, h𝒢_amb⟩
  rw [almostSureCondConverges_real_iff_forall_boundedContinuous P hX]; intro f
  let g : Ω → ℝ := fun ω ↦ ∫ x, f x ∂(κ ω : Measure ℝ)
  let Y : ℕ → Ω → ℝ := fun n ω ↦ P[fun ω' ↦ f (X n ω') | ℱ n] ω
  have hg_sm : StronglyMeasurable[⨆ n, 𝒢 n] g := by
    have heq : g = fun ω ↦ (∫⁻ x, ENNReal.ofReal (f x) ∂(κ ω : Measure ℝ)).toReal -
        (∫⁻ x, ENNReal.ofReal (-f x) ∂(κ ω : Measure ℝ)).toReal := funext fun ω ↦
      integral_eq_lintegral_pos_part_sub_lintegral_neg_part (f.integrable _)
    rw [heq]
    have h1 := ((Measure.measurable_lintegral
      (ENNReal.measurable_ofReal.comp f.continuous.measurable)).comp
      (measurable_subtypeVal.comp hκ)).ennreal_toReal
    have h2 := ((Measure.measurable_lintegral
      (ENNReal.measurable_ofReal.comp f.continuous.measurable.neg)).comp
      (measurable_subtypeVal.comp hκ)).ennreal_toReal
    exact (h1.sub h2).stronglyMeasurable
  have hg_bd (ω : Ω) : ‖g ω‖ ≤ ‖f‖ := (norm_integral_le_integral_norm _).trans <|
    (integral_mono (f.integrable _).norm (integrable_const _) f.norm_coe_le_norm).trans_eq
      (by simp)
  have hg_int : Integrable g P := Integrable.mono' (integrable_const ‖f‖)
    (hg_sm.mono (iSup_le h𝒢_amb)).aestronglyMeasurable (.of_forall hg_bd)
  have hY_bd (n : ℕ) : ∀ᵐ ω ∂P, ‖Y n ω - g ω‖ ≤ 2 * ‖f‖ := by
    filter_upwards [norm_condExp_boundedContinuous_le P (ℱ n) (hX n) f] with ω hω
    linarith [norm_sub_le (Y n ω) (g ω), hg_bd ω]
  have hdiff_zero := ae_tendsto_condExp_of_dominated P h𝒢_mono h𝒢_amb
    (fun n ↦ (stronglyMeasurable_condExp.mono (hℱ n)).aestronglyMeasurable.sub
      (hg_sm.mono (iSup_le h𝒢_amb)).aestronglyMeasurable)
    hY_bd (integrable_const (2 * ‖f‖)) (by
      filter_upwards [h.tendsto_ae_condExp_boundedContinuous hX f] with ω hω
      simpa only [g, Pi.sub_apply, sub_self] using hω.sub (tendsto_const_nhds (x := g ω)))
  have hm_lim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ P[g | 𝒢 n] ω) atTop (𝓝 (g ω)) :=
    Integrable.tendsto_ae_condExp (ℱ := ℋ) hg_int hg_sm
  have hY_int (n : ℕ) : Integrable (Y n) P := integrable_condExp
  have hsub (n : ℕ) : P[fun ω ↦ Y n ω - g ω | 𝒢 n] =ᵐ[P]
      fun ω ↦ P[Y n | 𝒢 n] ω - P[g | 𝒢 n] ω :=
    condExp_sub (hY_int n) hg_int (𝒢 n)
  filter_upwards [hdiff_zero, hm_lim,
    ae_all_iff.mpr fun n ↦
      (condExp_condExp_of_le (f := fun ω' ↦ f (X n ω')) (h𝒢_le n) (hℱ n)).symm,
    ae_all_iff.mpr hsub] with ω hd hm ht hs
  have hsum : Tendsto (fun n ↦ P[Y n | 𝒢 n] ω) atTop (𝓝 (g ω)) := by
    simpa only [zero_add, sub_add_cancel] using (hd.congr hs).add hm
  exact hsum.congr fun n ↦ (ht n).symm

end MonoFiltration

/-! ### Conditional Mixture Measures and Weak Convergence -/

section CondMixture

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E]

/-- Conditional mixture measure obtained by pushing $P$ forward along $\kappa$ and integrating
against the sampling kernel. -/
noncomputable def condMixture (P : @Measure Ω mΩ) (κ : Ω → ProbabilityMeasure E) : Measure E :=
  (TauCeti.Probability.samplingKernel E) ∘ₘ (P.map κ)

/-- Definitional expansion of `condMixture`. -/
theorem condMixture_def (P : @Measure Ω mΩ) (κ : Ω → ProbabilityMeasure E) :
    condMixture P κ = (TauCeti.Probability.samplingKernel E) ∘ₘ (P.map κ) := by rw [condMixture]

/-- Identification of `condMixture P κ` with `P.bind (fun ω ↦ (κ ω : Measure E))`. -/
theorem condMixture_eq_bind (P : @Measure Ω mΩ) (κ : Ω → ProbabilityMeasure E)
    (hκ : @AEMeasurable Ω (ProbabilityMeasure E) _ mΩ κ P) :
    condMixture P κ = P.bind (fun ω ↦ (κ ω : Measure E)) := by
  rw [condMixture,
    Measure.bind_map hκ (TauCeti.Probability.samplingKernel E).measurable.aemeasurable]
  simp only [TauCeti.Probability.samplingKernel_apply]

/-- `condMixture P κ` is a probability measure when $P$ is a probability measure and $\kappa$ is
a.e. measurable. -/
theorem isProbabilityMeasure_condMixture (P : @Measure Ω mΩ) [IsProbabilityMeasure P]
    {κ : Ω → ProbabilityMeasure E} (hκ : @AEMeasurable Ω (ProbabilityMeasure E) _ mΩ κ P) :
    IsProbabilityMeasure (condMixture P κ) := by
  rw [condMixture]
  have hp : IsProbabilityMeasure (P.map κ) :=
    (Measure.isProbabilityMeasure_map_iff hκ).2 inferInstance
  infer_instance

/-- Disintegration of bounded continuous integrals against `condMixture P κ`. -/
theorem integral_condMixture_boundedContinuous [TopologicalSpace E] [OpensMeasurableSpace E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [SecondCountableTopology F]
    (P : @Measure Ω mΩ) [IsProbabilityMeasure P]
    {κ : Ω → ProbabilityMeasure E} (hκ : @AEMeasurable Ω (ProbabilityMeasure E) _ mΩ κ P)
    (f : E →ᵇ F) :
    ∫ x, f x ∂condMixture P κ = ∫ ω, ∫ x, f x ∂(κ ω : Measure E) ∂P := by
  let _ : MeasurableSpace F := borel F; have _ : BorelSpace F := ⟨rfl⟩
  have _ : IsProbabilityMeasure (condMixture P κ) := isProbabilityMeasure_condMixture P hκ
  have hf_int : Integrable f (condMixture P κ) := f.integrable (condMixture P κ)
  rw [condMixture_eq_bind P κ hκ] at hf_int ⊢
  exact Measure.integral_bind (measurable_subtypeVal.comp_aemeasurable hκ) hf_int

/-- Characteristic function of a conditional mixture on a real Hilbert space. -/
theorem charFun_condMixture [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E]
    (P : @Measure Ω mΩ) [IsProbabilityMeasure P]
    {κ : Ω → ProbabilityMeasure E} (hκ : @AEMeasurable Ω (ProbabilityMeasure E) _ mΩ κ P)
    (t : E) :
    charFun (condMixture P κ) t = ∫ ω, charFun (κ ω : Measure E) t ∂P := by
  have h := integral_condMixture_boundedContinuous P hκ (innerProbChar t)
  simpa only [← charFun_eq_integral_innerProbChar] using h

/-- Almost sure conditional convergence implies unconditional convergence in distribution to
`condMixture P κ`. -/
theorem tendstoInDistribution_of_almostSureCondConverges [TopologicalSpace E]
    [OpensMeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    {P : @Measure Ω mΩ} [IsProbabilityMeasure P]
    {ℱ : ℕ → MeasurableSpace Ω} {hℱ : ∀ n, ℱ n ≤ mΩ}
    {X : ℕ → Ω → E} {κ : Ω → ProbabilityMeasure E}
    (h : AlmostSureCondConverges P ℱ hℱ X κ) (hX : ∀ n, @AEMeasurable Ω E _ mΩ (X n) P)
    (hκ : @AEMeasurable Ω (ProbabilityMeasure E) _ mΩ κ P) :
    @TendstoInDistribution ℕ E E (fun _ ↦ Ω) (fun _ ↦ mΩ) _ _ _ _ X atTop id (fun _ ↦ P) _
      (condMixture P κ) (isProbabilityMeasure_condMixture P hκ) := by
  have _ : MeasurableSpace Ω := mΩ
  have _ : IsProbabilityMeasure (condMixture P κ) := isProbabilityMeasure_condMixture P hκ
  refine (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hX aemeasurable_id).mpr
    fun f ↦ ?_
  have heq_lhs (n : ℕ) : ∫ ω, f (X n ω) ∂P = ∫ ω, P[fun ω' ↦ f (X n ω') | ℱ n] ω ∂P :=
    (integral_condExp (hℱ n)).symm
  have heq_rhs : ∫ x, f (id x) ∂condMixture P κ = ∫ ω, ∫ x, f x ∂(κ ω : Measure E) ∂P :=
    integral_condMixture_boundedContinuous P hκ f
  simp_rw [heq_lhs, heq_rhs]
  exact tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
    (fun n ↦ (stronglyMeasurable_condExp.mono (hℱ n)).aestronglyMeasurable)
    (integrable_const ‖f‖) (fun n ↦ norm_condExp_boundedContinuous_le P (ℱ n) (hX n) f)
    (h.tendsto_ae_condExp_boundedContinuous hX f)

/-- Almost sure conditional convergence with $Y_n - X_n \to 0$ a.e. implies unconditional
convergence in distribution of $(Y_n)$ to `condMixture P κ`. -/
theorem tendstoInDistribution_of_almostSureCondConverges_of_ae_sub_zero
    [NormedAddCommGroup E] [SecondCountableTopology E] [BorelSpace E]
    [StandardBorelSpace E] [Nonempty E]
    {P : @Measure Ω mΩ} [IsProbabilityMeasure P]
    {ℱ : ℕ → MeasurableSpace Ω} {hℱ : ∀ n, ℱ n ≤ mΩ}
    {X Y : ℕ → Ω → E} {κ : Ω → ProbabilityMeasure E}
    (h : AlmostSureCondConverges P ℱ hℱ X κ) (hX : ∀ n, @AEMeasurable Ω E _ mΩ (X n) P)
    (hY : ∀ n, @AEMeasurable Ω E _ mΩ (Y n) P)
    (hκ : @AEMeasurable Ω (ProbabilityMeasure E) _ mΩ κ P)
    (hsub : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Y n ω - X n ω) atTop (𝓝 0)) :
    @TendstoInDistribution ℕ E E (fun _ ↦ Ω) (fun _ ↦ mΩ) _ _ _ _ Y atTop id (fun _ ↦ P) _
      (condMixture P κ) (isProbabilityMeasure_condMixture P hκ) := by
  have _ : MeasurableSpace Ω := mΩ
  have _ : IsProbabilityMeasure (condMixture P κ) := isProbabilityMeasure_condMixture P hκ
  have hZX := tendstoInDistribution_of_almostSureCondConverges h hX hκ
  have hmeas : TendstoInMeasure P (fun n ω ↦ Y n ω - X n ω) atTop 0 :=
    tendstoInMeasure_of_tendsto_ae (fun n ↦ ((hY n).sub (hX n)).aestronglyMeasurable) hsub
  exact tendstoInDistribution_of_tendstoInMeasure_sub Y id hZX hmeas hY

end CondMixture

/-! ### Centered Gaussian Kernels, Mixtures, and Non-Vacuity / Sharpness Witnesses -/

section GaussianMixtureAndWitnesses

/-- Centered real Gaussian probability kernel $v \mapsto \mathcal{N}(0, v_+)$ in
`ProbabilityMeasure ℝ`. -/
noncomputable def gaussianKernel (v : ℝ) : ProbabilityMeasure ℝ :=
  (gaussianReal 0 v.toNNReal).toProbabilityMeasure

/-- Definitional identity for `gaussianKernel`. -/
theorem gaussianKernel_def (v : ℝ) :
    gaussianKernel v = (gaussianReal 0 v.toNNReal).toProbabilityMeasure := by rw [gaussianKernel]

/-- Coercion of `gaussianKernel v` to `Measure ℝ`. -/
@[simp]
theorem gaussianKernel_toMeasure (v : ℝ) :
    (gaussianKernel v : Measure ℝ) = gaussianReal 0 v.toNNReal := by
  rw [gaussianKernel, Measure.coe_toProbabilityMeasure]

/-- Weak continuity of `gaussianKernel : ℝ → ProbabilityMeasure ℝ`. -/
theorem continuous_gaussianKernel : Continuous gaussianKernel :=
  Continuous.gaussianReal continuous_const continuous_real_toNNReal

/-- Borel measurability of `gaussianKernel : ℝ → ProbabilityMeasure ℝ`. -/
theorem measurable_gaussianKernel : Measurable gaussianKernel :=
  continuous_gaussianKernel.measurable_probabilityMeasure

/-- Exact characteristic function of `gaussianKernel v`. -/
theorem charFun_gaussianKernel (v t : ℝ) :
    charFun (gaussianKernel v : Measure ℝ) t =
      Complex.exp (-((v.toNNReal : ℂ) * (t : ℂ) ^ 2 / 2)) := by
  rw [gaussianKernel_toMeasure, charFun_gaussianReal]; simp

/-- Conditional centered Gaussian mixture $\int \mathcal{N}(0, V(\omega)_+)\,dP(\omega)$. -/
noncomputable def gaussianMixture {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : @Measure Ω mΩ) (V : Ω → ℝ) : Measure ℝ :=
  condMixture P (fun ω ↦ gaussianKernel (V ω))

/-- Definitional expansion of `gaussianMixture`. -/
theorem gaussianMixture_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : @Measure Ω mΩ) (V : Ω → ℝ) :
    gaussianMixture P V = condMixture P (fun ω ↦ gaussianKernel (V ω)) := by rw [gaussianMixture]

/-- `gaussianMixture P V` is a probability measure when $P$ is a probability measure and $V$ is
a.e. measurable. -/
theorem isProbabilityMeasure_gaussianMixture {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : @Measure Ω mΩ) [IsProbabilityMeasure P] {V : Ω → ℝ} (hV : @AEMeasurable Ω ℝ _ mΩ V P) :
    IsProbabilityMeasure (gaussianMixture P V) :=
  isProbabilityMeasure_condMixture P (measurable_gaussianKernel.comp_aemeasurable hV)

/-- Exact characteristic function of `gaussianMixture P V`. -/
theorem charFun_gaussianMixture {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : @Measure Ω mΩ) [IsProbabilityMeasure P]
    {V : Ω → ℝ} (hV : @AEMeasurable Ω ℝ _ mΩ V P) (t : ℝ) :
    charFun (gaussianMixture P V) t =
      ∫ ω, Complex.exp (-(((V ω).toNNReal : ℂ) * (t : ℂ) ^ 2 / 2)) ∂P := by
  have hκ : @AEMeasurable Ω (ProbabilityMeasure ℝ) _ mΩ (fun ω ↦ gaussianKernel (V ω)) P :=
    measurable_gaussianKernel.comp_aemeasurable hV
  simpa only [gaussianMixture_def, charFun_gaussianKernel] using charFun_condMixture P hκ t

private lemma rademacher_map_two_singleton (x : ℝ) :
    (TauCeti.Probability.rademacherMeasure.map (fun y ↦ (2 : ℝ) * y)) {x} =
      if x = -2 ∨ x = 2 then (1 / 2 : ℝ≥0∞) else 0 := by
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton x)]
  have hpre : (fun y : ℝ ↦ (2 : ℝ) * y) ⁻¹' {x} = {x / 2} := by
    ext y; simp [eq_div_iff (by norm_num : (2 : ℝ) ≠ 0), mul_comm]
  rw [hpre, TauCeti.Probability.rademacherMeasure_singleton]
  have heq : (x / 2 = -1 ∨ x / 2 = 1) ↔ (x = -2 ∨ x = 2) := by
    constructor <;> (rintro (h | h) <;> [left; right] <;> linarith)
  simp [heq]

/-- Intended-domain non-vacuity witness on $(\mathbb{R}^{\mathbb{N}}, P)$: there exist a natural
filtration $(\mathcal{F}_n)$, an adapted-perturbed sequence $(X_n)$, and a non-constant kernel
$\kappa$ with $X_n \to \kappa$ a.s. conditionally and $X_n \xrightarrow{d} \nu$ for a non-Dirac
mixture $\nu = \mathrm{condMixture}\,P\,\kappa$. -/
theorem exists_almostSureCondConverges_witness :
    ∃ (P : Measure (ℕ → ℝ)) (_ : IsProbabilityMeasure P)
      (ℱ : ℕ → MeasurableSpace (ℕ → ℝ))
      (hℱ : ∀ n, ℱ n ≤ (inferInstance : MeasurableSpace (ℕ → ℝ)))
      (X : ℕ → (ℕ → ℝ) → ℝ) (κ : (ℕ → ℝ) → ProbabilityMeasure ℝ) (hκ : Measurable κ),
      (∃ ω₁ ω₂, κ ω₁ ≠ κ ω₂) ∧ (∀ c : ℝ, condMixture P κ ≠ Measure.dirac c) ∧
      AlmostSureCondConverges P ℱ hℱ X κ ∧
      @TendstoInDistribution ℕ ℝ ℝ (fun _ ↦ ℕ → ℝ) (fun _ ↦ inferInstance)
        inferInstance inferInstance _ _ X atTop id (fun _ ↦ P) inferInstance
        (condMixture P κ) (isProbabilityMeasure_condMixture P hκ.aemeasurable) := by
  let P : Measure (ℕ → ℝ) :=
    Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)
  have hP : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  let hcoord : ∀ i : ℕ, StronglyMeasurable (fun ω : ℕ → ℝ ↦ ω i) :=
    fun i ↦ (measurable_pi_apply i).stronglyMeasurable
  let ℱNat := Filtration.natural (fun i (ω : ℕ → ℝ) ↦ ω i) hcoord
  let V : (ℕ → ℝ) → ℝ := fun ω ↦ if ω 0 = 1 then 2 else 1
  let X : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦ V ω * ω (n + 1) + ((n : ℝ) + 1)⁻¹
  let μ₁ : ProbabilityMeasure ℝ := TauCeti.Probability.rademacherMeasure.toProbabilityMeasure
  let μ₂ : ProbabilityMeasure ℝ :=
    (TauCeti.Probability.rademacherMeasure.map (fun y ↦ (2 : ℝ) * y)).toProbabilityMeasure
  let κ : (ℕ → ℝ) → ProbabilityMeasure ℝ := fun ω ↦ if ω 0 = 1 then μ₂ else μ₁
  have hκ : Measurable κ :=
    Measurable.ite (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const)
      measurable_const measurable_const
  have hX_meas (n : ℕ) : AEMeasurable (X n) P :=
    ((Measurable.ite (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const)
      measurable_const measurable_const).mul (measurable_pi_apply (n + 1))).add_const _
      |>.aemeasurable
  have hκ_ne : ∃ ω₁ ω₂, κ ω₁ ≠ κ ω₂ := by
    refine ⟨fun _ ↦ 1, fun _ ↦ -1, fun heq ↦ ?_⟩
    have hval := congrArg (fun ν : ProbabilityMeasure ℝ ↦ (ν : Measure ℝ) {2}) heq
    have h21 : (2 : ℝ) ≠ -1 := by norm_num
    have h22 : (2 : ℝ) ≠ 1 := by norm_num
    have hne : (-1 : ℝ) ≠ 1 := by norm_num
    simp [κ, hne, h21, h22, μ₁, μ₂, Measure.coe_toProbabilityMeasure,
      rademacher_map_two_singleton, TauCeti.Probability.rademacherMeasure_singleton] at hval
  have hmix_not_dirac : ∀ c : ℝ, condMixture P κ ≠ Measure.dirac c := by
    intro c hc
    have hmap0 : Measure.map (fun ω : ℕ → ℝ ↦ ω 0) P = TauCeti.Probability.rademacherMeasure :=
      (measurePreserving_eval_infinitePi
        (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure) 0).map_eq
    have hset (a : ℝ) (ha : a = -1 ∨ a = 1) : P {ω : ℕ → ℝ | ω 0 = a} = 1 / 2 := by
      rw [show {ω : ℕ → ℝ | ω 0 = a} = (fun ω : ℕ → ℝ ↦ ω 0) ⁻¹' {a} from rfl,
        ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton a), hmap0,
        TauCeti.Probability.rademacherMeasure_singleton]; simp [ha]
    have hpos (a x : ℝ) (ha : a = -1 ∨ a = 1)
        (hka : ∀ ω : ℕ → ℝ, ω 0 = a → (κ ω : Measure ℝ) {x} = 1 / 2) : x = c := by
      have hκm : AEMeasurable (fun ω ↦ (κ ω : Measure ℝ)) P :=
        (measurable_subtypeVal.comp hκ).aemeasurable
      have hle : (1 / 2 : ℝ≥0∞) * (1 / 2) ≤ (condMixture P κ) {x} := by
        rw [condMixture_eq_bind P κ hκ.aemeasurable,
          Measure.bind_apply (measurableSet_singleton x) hκm]
        refine le_trans ?_ (setLIntegral_le_lintegral {ω : ℕ → ℝ | ω 0 = a} _)
        nth_rw 1 [← hset a ha]; rw [mul_comm, ← setLIntegral_const]
        exact setLIntegral_mono_ae'
          (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const)
          (.of_forall fun ω hω ↦ (hka ω hω).ge)
      have hne0 : (condMixture P κ) {x} ≠ 0 := fun h0 ↦ by
        rw [h0] at hle; exact absurd (le_antisymm hle bot_le) (by simp)
      rw [hc, Measure.dirac_apply' _ (measurableSet_singleton x)] at hne0
      by_contra hne; exact hne0 (Set.indicator_of_notMem (by simp [Ne.symm hne]) _)
    have h1 := hpos (-1) 1 (Or.inl rfl) fun ω h0 ↦ by
      have hne : (-1 : ℝ) ≠ 1 := by norm_num
      simp [κ, h0, hne, μ₁, Measure.coe_toProbabilityMeasure,
        TauCeti.Probability.rademacherMeasure_singleton]
    have h2 := hpos 1 2 (Or.inr rfl) fun ω h0 ↦ by
      simp [κ, h0, μ₂, Measure.coe_toProbabilityMeasure, rademacher_map_two_singleton]
    linarith
  have hasc : AlmostSureCondConverges P ℱNat ℱNat.le X κ := by
    rw [almostSureCondConverges_real_iff_forall_boundedContinuous P hX_meas]; intro f
    have hce (n : ℕ) : P[fun ω ↦ f (X n ω) | ℱNat n] =ᵐ[P] fun ω ↦
        (1 / 2 : ℝ) * f (-(V ω) + ((n : ℝ) + 1)⁻¹) +
          (1 / 2 : ℝ) * f (V ω + ((n : ℝ) + 1)⁻¹) := by
      have hm0 : Measurable[ℱNat n] (fun ω : ℕ → ℝ ↦ ω 0) := measurable_iff_comap_le.mpr
        (le_iSup₂ (f := fun j (_ : j ≤ n) ↦
          MeasurableSpace.comap (fun ω : ℕ → ℝ ↦ ω j) inferInstance) 0 (Nat.zero_le n))
      have hV_meas : Measurable[ℱNat n] V := Measurable.ite
        (measurableSet_eq_fun hm0 measurable_const) measurable_const measurable_const
      have hind := (TauCeti.Probability.iIndepFun_eval_infinitePi
        (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)).indep_comap_natural_of_lt
        hcoord (Nat.lt_succ_self n)
      let g : ℝ × ℝ → ℝ := fun p ↦ f (p.1 * p.2 + ((n : ℝ) + 1)⁻¹)
      have hg_sm : StronglyMeasurable g :=
        (f.continuous.comp (by fun_prop)).measurable.stronglyMeasurable
      have hg_int : Integrable (fun ω ↦ g (V ω, ω (n + 1))) P := Integrable.mono'
        (integrable_const ‖f‖) (hg_sm.comp_measurable ((hV_meas.mono (ℱNat.le n) le_rfl).prodMk
          (measurable_pi_apply (n + 1)))).aestronglyMeasurable
        (.of_forall fun ω ↦ f.norm_coe_le_norm _)
      have hce0 := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
        (μ := P) (ℱNat.le n) hV_meas (measurable_pi_apply (n + 1)) hind hg_sm hg_int
      have hmap : Measure.map (fun ω : ℕ → ℝ ↦ ω (n + 1)) P =
          TauCeti.Probability.rademacherMeasure :=
        (measurePreserving_eval_infinitePi
          (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure) (n + 1)).map_eq
      filter_upwards [hce0] with ω hω
      change P[fun ω' ↦ f (X n ω') | ℱNat n] ω = _
      rw [show (fun ω' ↦ f (X n ω')) = (fun ω' ↦ g (V ω', ω' (n + 1))) from rfl, hω, hmap,
        TauCeti.Probability.integral_rademacherMeasure]; simp [g, smul_eq_mul]
    filter_upwards [ae_all_iff.mpr hce] with ω hω
    have hκ_int : ∫ x, f x ∂(κ ω : Measure ℝ) =
        (1 / 2 : ℝ) * f (-(V ω)) + (1 / 2 : ℝ) * f (V ω) := by
      by_cases h0 : ω 0 = 1
      · simp only [κ, h0, ↓reduceIte, μ₂, Measure.coe_toProbabilityMeasure, V]
        rw [integral_map (by fun_prop) f.continuous.measurable.aestronglyMeasurable,
          TauCeti.Probability.integral_rademacherMeasure]; simp [smul_eq_mul]
      · simp only [κ, h0, ↓reduceIte, μ₁, Measure.coe_toProbabilityMeasure, V]
        rw [TauCeti.Probability.integral_rademacherMeasure]; simp [smul_eq_mul]
    rw [hκ_int]
    have htinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have ht1 : Tendsto (fun n : ℕ ↦ f (-(V ω) + ((n : ℝ) + 1)⁻¹)) atTop (𝓝 (f (-(V ω)))) :=
      (f.continuous.tendsto _).comp
        (by simpa only [add_zero] using (tendsto_const_nhds (x := -(V ω))).add htinv)
    have ht2 : Tendsto (fun n : ℕ ↦ f (V ω + ((n : ℝ) + 1)⁻¹)) atTop (𝓝 (f (V ω))) :=
      (f.continuous.tendsto _).comp
        (by simpa only [add_zero] using (tendsto_const_nhds (x := V ω)).add htinv)
    exact (((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul ht1).add
      ((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul ht2)).congr fun n ↦ (hω n).symm
  exact ⟨P, hP, ℱNat, ℱNat.le, X, κ, hκ, hκ_ne, hmix_not_dirac, hasc,
    tendstoInDistribution_of_almostSureCondConverges hasc hX_meas hκ.aemeasurable⟩

/-- Sharpness of $\bigvee_n \mathcal{G}_n$-measurability in
`AlmostSureCondConverges.mono_filtration`. -/
theorem exists_not_almostSureCondConverges_mono_filtration :
    ∃ (P : Measure ℝ) (_ : IsProbabilityMeasure P)
      (ℱ 𝒢 : ℕ → MeasurableSpace ℝ) (hℱ : ∀ n, ℱ n ≤ (inferInstance : MeasurableSpace ℝ))
      (_ : Monotone 𝒢) (h𝒢_le : ∀ n, 𝒢 n ≤ ℱ n)
      (X : ℕ → ℝ → ℝ) (κ : ℝ → ProbabilityMeasure ℝ),
      AlmostSureCondConverges P ℱ hℱ X κ ∧
      ¬ AlmostSureCondConverges P 𝒢 (fun n ↦ (h𝒢_le n).trans (hℱ n)) X κ := by
  let P : Measure ℝ := TauCeti.Probability.rademacherMeasure
  let ℱ : ℕ → MeasurableSpace ℝ := fun _ ↦ inferInstance
  let 𝒢 : ℕ → MeasurableSpace ℝ := fun _ ↦ ⊥
  let X : ℕ → ℝ → ℝ := fun _ x ↦ x
  let κ : ℝ → ProbabilityMeasure ℝ := fun x ↦ (Measure.dirac x).toProbabilityMeasure
  have hℱ : ∀ n, ℱ n ≤ (inferInstance : MeasurableSpace ℝ) := fun _ ↦ le_rfl
  have hX_meas : ∀ n, AEMeasurable (X n) P := fun _ ↦ aemeasurable_id
  have hasc_F : AlmostSureCondConverges P ℱ hℱ X κ := by
    rw [almostSureCondConverges_real_iff_forall_boundedContinuous P hX_meas]; intro f
    have heq : ∀ n, P[fun x ↦ f (X n x) | ℱ n] =ᵐ[P] f := fun _ ↦ .of_eq <|
      condExp_of_stronglyMeasurable le_rfl f.continuous.measurable.stronglyMeasurable
        (f.integrable P)
    filter_upwards [ae_all_iff.mpr heq] with x hx; simp [κ, Measure.coe_toProbabilityMeasure, hx]
  refine ⟨P, inferInstance, ℱ, 𝒢, hℱ, fun _ _ _ ↦ le_rfl, fun _ ↦ bot_le, X, κ, hasc_F, ?_⟩
  intro hasc_G; let f : ℝ →ᵇ ℝ := ramp 0 0
  have hbot : ∀ n, P[fun x ↦ f (X n x) | 𝒢 n] =ᵐ[P] fun _ ↦ ∫ y, f y ∂P := fun _ ↦
    .of_eq (condExp_bot (μ := P) (f : ℝ → ℝ))
  have hne_null : ∀ᵐ x ∂P, x ≠ 1 := by
    filter_upwards [hasc_G.tendsto_ae_condExp_boundedContinuous hX_meas f,
      ae_all_iff.mpr hbot] with x hx hb
    have hlim : ∫ y, f y ∂(κ x : Measure ℝ) = ∫ y, f y ∂P :=
      tendsto_nhds_unique hx (tendsto_const_nhds.congr fun n ↦ (hb n).symm)
    intro hx1; subst hx1
    have hlhs : ∫ y, f y ∂(κ (1 : ℝ) : Measure ℝ) = 0 := by
      simp only [κ, Measure.coe_toProbabilityMeasure, integral_dirac]
      exact @ramp_eq_zero_of_ge 0 0 1 (by norm_num)
    have hrhs : ∫ y, f y ∂P = 1 / 2 := by
      rw [TauCeti.Probability.integral_rademacherMeasure,
        @ramp_eq_one_of_le 0 0 (-1) (by norm_num), @ramp_eq_zero_of_ge 0 0 1 (by norm_num)]
      norm_num
    linarith
  have hzero : P {1} = 0 := by rw [ae_iff] at hne_null; simpa using hne_null
  have hhalf : P {1} = 1 / 2 := by simp [P, TauCeti.Probability.rademacherMeasure_singleton]
  rw [hzero] at hhalf; exact absurd hhalf.symm (by simp)

/-- Sharpness of $Y_n - X_n \to 0$ in
`tendstoInDistribution_of_almostSureCondConverges_of_ae_sub_zero`. -/
theorem exists_not_tendstoInDistribution_of_ae_sub_ne_zero :
    ∃ (P : Measure ℝ) (_ : IsProbabilityMeasure P)
      (ℱ : ℕ → MeasurableSpace ℝ) (hℱ : ∀ n, ℱ n ≤ (inferInstance : MeasurableSpace ℝ))
      (X Y : ℕ → ℝ → ℝ) (κ : ℝ → ProbabilityMeasure ℝ) (hκ : Measurable κ),
      AlmostSureCondConverges P ℱ hℱ X κ ∧
      (∀ᵐ x ∂P, ¬ Tendsto (fun n ↦ Y n x - X n x) atTop (𝓝 0)) ∧
      ¬ @TendstoInDistribution ℕ ℝ ℝ (fun _ ↦ ℝ) (fun _ ↦ inferInstance)
        inferInstance inferInstance _ _ Y atTop id (fun _ ↦ P) inferInstance
        (condMixture P κ) (isProbabilityMeasure_condMixture P hκ.aemeasurable) := by
  let P : Measure ℝ := TauCeti.Probability.rademacherMeasure
  let ℱ : ℕ → MeasurableSpace ℝ := fun _ ↦ ⊥
  let X : ℕ → ℝ → ℝ := fun _ _ ↦ 0
  let Y : ℕ → ℝ → ℝ := fun _ _ ↦ 1
  let κ : ℝ → ProbabilityMeasure ℝ := fun _ ↦ (Measure.dirac (0 : ℝ)).toProbabilityMeasure
  have hℱ : ∀ n, ℱ n ≤ (inferInstance : MeasurableSpace ℝ) := fun _ ↦ bot_le
  have hκ : Measurable κ := measurable_const
  have hasc : AlmostSureCondConverges P ℱ hℱ X κ := by
    rw [almostSureCondConverges_real_iff_forall_boundedContinuous P (fun _ ↦ aemeasurable_const)]
    intro f
    have hce (n : ℕ) : P[fun ω ↦ f (X n ω) | ℱ n] =ᵐ[P] fun _ ↦ f 0 :=
      .of_eq (condExp_const (hℱ n) (f 0))
    filter_upwards [ae_all_iff.mpr hce] with x hx
    simpa only [κ, Measure.coe_toProbabilityMeasure, integral_dirac] using
      tendsto_const_nhds.congr fun n ↦ (hx n).symm
  have hmix : condMixture P κ = Measure.dirac (0 : ℝ) := by
    have hκm : AEMeasurable (fun ω ↦ (κ ω : Measure ℝ)) P :=
      (measurable_subtypeVal.comp hκ).aemeasurable
    rw [condMixture_eq_bind P κ hκ.aemeasurable]
    ext s hs; rw [Measure.bind_apply hs hκm]; simp [κ]
  refine ⟨P, inferInstance, ℱ, hℱ, X, Y, κ, hκ, hasc, ?_, ?_⟩
  · filter_upwards with x ht; simp [X, Y] at ht
  · intro ht
    have hp : IsProbabilityMeasure (condMixture P κ) :=
      isProbabilityMeasure_condMixture P hκ.aemeasurable
    have h2 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp ht.tendsto) (ramp 0 0)
    have hlhs (n : ℕ) : ∫ x, ramp 0 0 x ∂(P.map (Y n)) = 0 := by
      rw [integral_map (measurable_const.aemeasurable)
        (ramp 0 0).continuous.measurable.aestronglyMeasurable]
      simp [@ramp_eq_zero_of_ge 0 0 1 (by norm_num)]
    have hrhs : ∫ x, ramp 0 0 x ∂((condMixture P κ).map id) = 1 := by
      rw [Measure.map_id, hmix, integral_dirac]; exact @ramp_eq_one_of_le 0 0 0 (by norm_num)
    have h01 : (0 : ℝ) = 1 :=
      tendsto_nhds_unique (tendsto_const_nhds.congr fun n ↦ (hlhs n).symm)
        (by simpa only [Measure.coe_toProbabilityMeasure, hrhs] using h2)
    norm_num at h01

end GaussianMixtureAndWitnesses

end ProbabilityTheory
