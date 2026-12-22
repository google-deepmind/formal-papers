module

public import Mathlib.Topology.Order.Cadlag
public import TauCeti.MeasureTheory.Measure.NNReal
public import TauCeti.Probability.Distributions.CompoundPoisson.Basic
public import TauCeti.Probability.Renewal.ArrivalMeasure

import TauCeti.Probability.Distributions.CompoundPoisson.Intensity
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Renewal.Exponential.Independence
import TauCeti.Probability.Renewal.Restart.Exponential

/-!
# Convolution Semigroups, Compound Poisson Semigroups, and Canonical Poisson Counting Processes

This module develops foundational continuous-time convolution semigroups on measurable additive
monoids, the compound Poisson convolution semigroup with its infinitesimal generator and exponential
series expansion, and the canonical rate-$r$ càdlàg Poisson counting process realized on the
product space of i.i.d. unit exponential inter-arrival times:

1. **Convolution semigroups** (`ProbabilityTheory.IsConvSemigroup`): families
   $(P_t)_{t \in \mathbb{R}_{\ge 0}}$ of probability measures on a measurable additive monoid
   satisfying $P_0 = \delta_0$ and $P_{s+t} = P_s \ast P_t$, together with convolution-power
   identification at integer times, time scaling, pushforward along measurable additive
   homomorphisms, and pointwise convolution of commuting semigroups.
2. **Compound Poisson convolution semigroups** (`ProbabilityTheory.compoundPoissonSemigroup`):
   defined directly on `TauCeti.Probability.compoundPoissonMeasure` with intensity scaling
   $(\nu(E)\cdot t)$ and normalized jump distribution $\nu(\cdot \mid E)$, covering the zero-measure
   case cleanly without positivity guards. Establishes the semigroup property, Poisson mixture
   expansion, intensity superposition on complete second-countable real inner product spaces,
   characteristic function $\exp(t \int (e^{i\langle z, u\rangle} - 1)\,\mathrm{d}\nu(z))$, and
   bounded measurable expectation series.
3. **Compound Poisson generator and exponential series**
   (`ProbabilityTheory.compoundPoissonGenerator`):
   $(L_\nu f)(x) = \int (f(x+z) - f(x))\,\mathrm{d}\nu(z)$, measurability, uniform norm bounds on
   iterates, absolute convergence of $\sum_{n=0}^\infty \frac{t^n}{n!} (L_\nu^n f)(x)$, the exact
   exponential semigroup identity
   $\int f\,\mathrm{d}(\delta_x \ast P_t^\nu) = \sum_{n=0}^\infty \frac{t^n}{n!} (L_\nu^n f)(x)$,
   and the harmonicity equivalence
   $(\forall t, x,\; \int f\,\mathrm{d}(\delta_x \ast P_t^\nu) = f(x)) \iff L_\nu f = 0$.
4. **Canonical rate-$r$ càdlàg Poisson counting process** (`ProbabilityTheory.unitExpSeqLaw`,
   `ProbabilityTheory.poissonCountingProcess`): constructed on $(\mathbb{R}_{\ge 0}^{\mathbb{N}},
   \mathrm{Exp}_+(1)^{\otimes \mathbb{N}})$ via `TauCeti.Probability.renewalCountNat`, yielding
   every-path monotonicity, vanishing at $t = 0$, right-continuity and càdlàg regularity,
   almost-sure divergence for $r > 0$, Poisson marginal laws $\mathrm{Po}(r t)$ for all
   $r, t \in \mathbb{R}_{\ge 0}$, and independent stationary Poisson increments relative to the
   full past history.
5. **Non-vacuity and separation witnesses**: nontrivial positive and negative witnesses on
   $\mathbb{Z}$ for `IsConvSemigroup`, generator non-vanishing, and nontriviality of
   `unitExpSeqLaw` and `poissonCountingProcess 1`.

## Main declarations

* `ProbabilityTheory.IsConvSemigroup`,
  `ProbabilityTheory.IsConvSemigroup.natCast_eq_convolutionPower`,
  `ProbabilityTheory.IsConvSemigroup.conv_semigroup`,
  `ProbabilityTheory.isConvSemigroup_dirac_zero`.
* `ProbabilityTheory.compoundPoissonSemigroup`,
  `ProbabilityTheory.isConvSemigroup_compoundPoissonSemigroup`,
  `ProbabilityTheory.compoundPoissonSemigroup_eq_sum`,
  `ProbabilityTheory.compoundPoissonSemigroup_add_intensity`,
  `ProbabilityTheory.charFun_compoundPoissonSemigroup`,
  `ProbabilityTheory.integral_compoundPoissonSemigroup_eq_tsum`.
* `ProbabilityTheory.compoundPoissonGenerator`,
  `ProbabilityTheory.integral_dirac_conv_compoundPoissonSemigroup_eq_tsum_generator`,
  `ProbabilityTheory.integral_dirac_conv_compoundPoissonSemigroup_eq_self_iff`.
* `ProbabilityTheory.unitExpSeqLaw`, `ProbabilityTheory.poissonCountingProcess`,
  `ProbabilityTheory.hasLaw_poissonCountingProcess`,
  `ProbabilityTheory.hasLaw_poissonCountingProcess_sub`,
  `ProbabilityTheory.indepFun_poissonCountingProcess_sub_history`,
  `ProbabilityTheory.indepFun_poissonCountingProcess_sub`,
  `ProbabilityTheory.isCadlag_poissonCountingProcess`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal Nat NNReal MeasureTheory Topology

namespace ProbabilityTheory

/-! ### Convolution semigroups -/

section ConvSemigroup

variable {E : Type*} [MeasurableSpace E] [AddMonoid E]

/-- A family $(P_t)_{t \in \mathbb{R}_{\ge 0}}$ of measures on a measurable additive monoid is a
convolution semigroup if $P_0 = \delta_0$, each $P_t$ is a probability measure, and
$P_{s+t} = P_s \ast P_t$ for all $s, t \in \mathbb{R}_{\ge 0}$. -/
def IsConvSemigroup (P : ℝ≥0 → Measure E) : Prop :=
  P 0 = Measure.dirac 0 ∧ (∀ t, IsProbabilityMeasure (P t)) ∧ ∀ s t, P (s + t) = P s ∗ P t

/-- Unfolding characterization of `ProbabilityTheory.IsConvSemigroup`. -/
@[simp, grind =]
theorem isConvSemigroup_iff (P : ℝ≥0 → Measure E) :
    IsConvSemigroup P ↔
      P 0 = Measure.dirac 0 ∧ (∀ t, IsProbabilityMeasure (P t)) ∧ ∀ s t, P (s + t) = P s ∗ P t :=
  Iff.rfl

/-- A convolution semigroup starts at the Dirac point mass at zero. -/
theorem IsConvSemigroup.zero {P : ℝ≥0 → Measure E} (hP : IsConvSemigroup P) :
    P 0 = Measure.dirac 0 := hP.1

/-- Every marginal of a convolution semigroup is a probability measure. -/
theorem IsConvSemigroup.isProbabilityMeasure {P : ℝ≥0 → Measure E} (hP : IsConvSemigroup P)
    (t : ℝ≥0) : IsProbabilityMeasure (P t) := hP.2.1 t

/-- The Chapman–Kolmogorov convolution identity $P_{s+t} = P_s \ast P_t$. -/
theorem IsConvSemigroup.conv {P : ℝ≥0 → Measure E} (hP : IsConvSemigroup P) (s t : ℝ≥0) :
    P (s + t) = P s ∗ P t := hP.2.2 s t

/-- At integer times $n \in \mathbb{N}$, a convolution semigroup equals the $n$-fold convolution
power of its time-$1$ marginal $P_1$. -/
theorem IsConvSemigroup.natCast_eq_convolutionPower {P : ℝ≥0 → Measure E} (hP : IsConvSemigroup P)
    (n : ℕ) : P (n : ℝ≥0) = (P 1).convolutionPower n := by
  induction n with
  | zero => simpa only [Nat.cast_zero, Measure.convolutionPower_zero] using hP.zero
  | succ n ih => rw [Nat.cast_succ, hP.conv, ih, Measure.convolutionPower_succ]

/-- Rescaling time by a nonnegative constant $c \in \mathbb{R}_{\ge 0}$ preserves convolution
semigroups. -/
theorem IsConvSemigroup.scale {P : ℝ≥0 → Measure E} (hP : IsConvSemigroup P) (c : ℝ≥0) :
    IsConvSemigroup fun t ↦ P (c * t) := by
  refine ⟨by simpa only [mul_zero] using hP.zero, fun t ↦ hP.isProbabilityMeasure (c * t),
    fun s t ↦ ?_⟩
  dsimp only
  rw [mul_add, hP.conv]

variable [MeasurableAdd₂ E]

/-- Pushing a convolution semigroup forward along a measurable additive monoid homomorphism
produces a convolution semigroup on the target monoid. -/
theorem IsConvSemigroup.map {F : Type*} [MeasurableSpace F] [AddMonoid F] [MeasurableAdd₂ F]
    {P : ℝ≥0 → Measure E} (hP : IsConvSemigroup P) (f : E →+ F) (hf : Measurable f) :
    IsConvSemigroup fun t ↦ (P t).map f := by
  refine ⟨?_, fun t ↦ ?_, fun s t ↦ ?_⟩
  · dsimp only
    rw [hP.zero, Measure.map_dirac' hf, map_zero]
  · let := hP.isProbabilityMeasure t
    exact (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  · let := hP.isProbabilityMeasure t
    dsimp only
    rw [hP.conv, Measure.map_conv_addMonoidHom f hf]

/-- The constant Dirac mass at zero is a convolution semigroup on any measurable additive monoid. -/
theorem isConvSemigroup_dirac_zero :
    IsConvSemigroup (fun _ : ℝ≥0 ↦ Measure.dirac (0 : E)) :=
  ⟨rfl, fun _ ↦ inferInstance, fun _ _ ↦ by simp⟩

/-- Pointwise convolution of two convolution semigroups on a measurable commutative additive monoid
is again a convolution semigroup. -/
theorem IsConvSemigroup.conv_semigroup {M : Type*} [MeasurableSpace M] [AddCommMonoid M]
    [MeasurableAdd₂ M] {P Q : ℝ≥0 → Measure M} (hP : IsConvSemigroup P) (hQ : IsConvSemigroup Q) :
    IsConvSemigroup fun t ↦ P t ∗ Q t := by
  refine ⟨by dsimp only; rw [hP.zero, hQ.zero, Measure.dirac_zero_conv], fun t ↦ ?_, fun s t ↦ ?_⟩
  · let := hP.isProbabilityMeasure t
    let := hQ.isProbabilityMeasure t
    infer_instance
  · let := hP.isProbabilityMeasure s
    let := hP.isProbabilityMeasure t
    let := hQ.isProbabilityMeasure s
    let := hQ.isProbabilityMeasure t
    dsimp only
    rw [hP.conv, hQ.conv, Measure.conv_assoc, ← Measure.conv_assoc (P t) (Q s) (Q t),
      Measure.conv_comm (P t) (Q s), Measure.conv_assoc (Q s) (P t) (Q t), ← Measure.conv_assoc]

end ConvSemigroup

/-! ### Compound Poisson convolution semigroups -/

section CompoundPoissonSemigroup

variable {E : Type*} [MeasurableSpace E] [AddMonoid E]

/-- The compound Poisson convolution semigroup associated with a jump intensity measure $\nu$ on a
measurable additive monoid: at time $t \in \mathbb{R}_{\ge 0}$, it is the compound Poisson law
with rate $\nu(E)\cdot t$ and normalized jump distribution $\nu(\cdot \mid E)$. -/
def compoundPoissonSemigroup (ν : Measure E) (t : ℝ≥0) : Measure E :=
  compoundPoissonMeasure ((ν Set.univ).toNNReal * t) (ProbabilityTheory.cond ν Set.univ)

/-- Defining equation for `ProbabilityTheory.compoundPoissonSemigroup`. -/
theorem compoundPoissonSemigroup_def (ν : Measure E) (t : ℝ≥0) :
    compoundPoissonSemigroup ν t =
      compoundPoissonMeasure ((ν Set.univ).toNNReal * t) (ProbabilityTheory.cond ν Set.univ) :=
  (rfl)

/-- At time $t = 0$, the compound Poisson semigroup equals the Dirac point mass at zero. -/
@[simp, grind =]
theorem compoundPoissonSemigroup_zero_time (ν : Measure E) :
    compoundPoissonSemigroup ν 0 = Measure.dirac 0 := by
  simp [compoundPoissonSemigroup_def]

/-- For the zero jump intensity, the compound Poisson semigroup is identically $\delta_0$. -/
@[simp, grind =]
theorem compoundPoissonSemigroup_zero_measure (t : ℝ≥0) :
    compoundPoissonSemigroup (0 : Measure E) t = Measure.dirac 0 := by
  simp [compoundPoissonSemigroup_def]

/-- For any finite jump intensity $\nu$ (including $\nu = 0$) and any time
$t \in \mathbb{R}_{\ge 0}$, `compoundPoissonSemigroup ν t` is a probability measure. -/
instance isProbabilityMeasure_compoundPoissonSemigroup (ν : Measure E) [IsFiniteMeasure ν]
    (t : ℝ≥0) : IsProbabilityMeasure (compoundPoissonSemigroup ν t) := by
  rw [compoundPoissonSemigroup_def]
  by_cases hν : ν Set.univ = 0
  · simp only [hν, ENNReal.toNNReal_zero, zero_mul, compoundPoissonMeasure_zero]
    infer_instance
  · let := cond_isProbabilityMeasure hν
    infer_instance

/-- For any finite jump intensity $\nu$ on a measurable additive monoid,
`compoundPoissonSemigroup ν` is a convolution semigroup. -/
theorem isConvSemigroup_compoundPoissonSemigroup [MeasurableAdd₂ E] (ν : Measure E)
    [IsFiniteMeasure ν] : IsConvSemigroup (compoundPoissonSemigroup ν) := by
  refine ⟨compoundPoissonSemigroup_zero_time ν,
    isProbabilityMeasure_compoundPoissonSemigroup ν, fun s t ↦ ?_⟩
  by_cases hν : ν Set.univ = 0
  · have hν0 : ν = 0 := Measure.measure_univ_eq_zero.mp hν
    simp [hν0]
  · let := cond_isProbabilityMeasure hν
    rw [compoundPoissonSemigroup_def, compoundPoissonSemigroup_def, compoundPoissonSemigroup_def,
      mul_add, compoundPoissonMeasure_conv_compoundPoissonMeasure]

/-- Poisson-mixture series representation of `compoundPoissonSemigroup ν t` in terms of the
convolution powers of the normalized jump measure `cond ν Set.univ`. -/
theorem compoundPoissonSemigroup_eq_sum (ν : Measure E) (t : ℝ≥0) :
    compoundPoissonSemigroup ν t = Measure.sum fun n ↦
      ENNReal.ofReal (Real.exp (-(ν.real Set.univ * (t : ℝ))) *
        (ν.real Set.univ * (t : ℝ)) ^ n / (n ! : ℝ)) •
        (ProbabilityTheory.cond ν Set.univ).convolutionPower n := by
  rw [compoundPoissonSemigroup_def, compoundPoissonMeasure_eq_sum]
  simp only [NNReal.coe_mul, ENNReal.coe_toNNReal_eq_toReal, measureReal_def]

/-- Set evaluation of `compoundPoissonSemigroup ν t` as a Poisson-weighted series of convolution
powers. -/
theorem compoundPoissonSemigroup_apply_eq_tsum (ν : Measure E) (t : ℝ≥0) (s : Set E) :
    compoundPoissonSemigroup ν t s =
      ∑' n, ENNReal.ofReal (Real.exp (-(ν.real Set.univ * (t : ℝ))) *
        (ν.real Set.univ * (t : ℝ)) ^ n / (n ! : ℝ)) *
        (ProbabilityTheory.cond ν Set.univ).convolutionPower n s := by
  rw [compoundPoissonSemigroup_def, compoundPoissonMeasure_apply_eq_tsum]
  simp only [NNReal.coe_mul, ENNReal.coe_toNNReal_eq_toReal, measureReal_def]

private lemma compoundPoissonSemigroup_eq_compoundPoissonMeasure_smul (ν : Measure E)
    (t : ℝ≥0) :
    compoundPoissonSemigroup ν t =
      compoundPoissonMeasure (((t : ℝ≥0∞) • ν) Set.univ).toNNReal
        (ProbabilityTheory.cond ((t : ℝ≥0∞) • ν) Set.univ) := by
  by_cases ht : t = 0
  · subst ht; simp [compoundPoissonSemigroup_def]
  · by_cases hν : ν Set.univ = 0
    · have hν0 : ν = 0 := Measure.measure_univ_eq_zero.mp hν
      simp [hν0, compoundPoissonSemigroup_def]
    · have hrate : (((t : ℝ≥0∞) • ν) Set.univ).toNNReal = (ν Set.univ).toNNReal * t := by
        simp [ENNReal.toNNReal_mul, mul_comm]
      have hcond : ProbabilityTheory.cond ((t : ℝ≥0∞) • ν) Set.univ =
          ProbabilityTheory.cond ν Set.univ := by
        simp only [ProbabilityTheory.cond, Measure.restrict_univ, smul_apply, smul_eq_mul,
          ENNReal.mul_inv (Or.inl (ENNReal.coe_ne_zero.mpr ht)) (Or.inl ENNReal.coe_ne_top)]
        rw [mul_comm (t : ℝ≥0∞)⁻¹, smul_smul, mul_assoc,
          ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.mpr ht) ENNReal.coe_ne_top, mul_one]
      rw [compoundPoissonSemigroup_def, hrate, hcond]

private lemma isFiniteMeasure_coe_smul {F : Type*} [MeasurableSpace F] (ν : Measure F)
    [IsFiniteMeasure ν] (t : ℝ≥0) : IsFiniteMeasure ((t : ℝ≥0∞) • ν) :=
  ⟨by simpa only [smul_apply, smul_eq_mul] using
    ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top ν Set.univ)⟩

/-- Superposition of finite jump intensities corresponds to convolution of the associated compound
Poisson semigroups at every time $t \in \mathbb{R}_{\ge 0}$. -/
theorem compoundPoissonSemigroup_add_intensity {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    [CompleteSpace F] (ν₁ ν₂ : Measure F) [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂] (t : ℝ≥0) :
    compoundPoissonSemigroup (ν₁ + ν₂) t =
      compoundPoissonSemigroup ν₁ t ∗ compoundPoissonSemigroup ν₂ t := by
  let := isFiniteMeasure_coe_smul ν₁ t
  let := isFiniteMeasure_coe_smul ν₂ t
  rw [compoundPoissonSemigroup_eq_compoundPoissonMeasure_smul,
    compoundPoissonSemigroup_eq_compoundPoissonMeasure_smul ν₁,
    compoundPoissonSemigroup_eq_compoundPoissonMeasure_smul ν₂, smul_add]
  exact compoundPoissonMeasure_add_intensity ((t : ℝ≥0∞) • ν₁) ((t : ℝ≥0∞) • ν₂)

/-- Characteristic function of the compound Poisson semigroup with finite jump intensity $\nu$ on a
second-countable real inner product space:
$\widehat{P_t^\nu}(u) =
  \exp\bigl(t \int (e^{i \langle z, u \rangle} - 1)\,\mathrm{d}\nu(z)\bigr)$. -/
theorem charFun_compoundPoissonSemigroup {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    (ν : Measure F) [IsFiniteMeasure ν] (t : ℝ≥0) (u : F) :
    charFun (compoundPoissonSemigroup ν t) u =
      Complex.exp ((t : ℂ) * ∫ z, (Complex.exp (inner ℝ z u * Complex.I) - 1) ∂ν) := by
  let := isFiniteMeasure_coe_smul ν t
  rw [compoundPoissonSemigroup_eq_compoundPoissonMeasure_smul, charFun_compoundPoissonMeasure_cond,
    integral_smul_measure, ENNReal.coe_toReal, Complex.real_smul]

/-- For a finite jump intensity $\nu$ and a bounded measurable real observable $f$, integration
against `compoundPoissonSemigroup ν t` expands as the Poisson-weighted series of integrals against
the convolution powers of `cond ν Set.univ`. -/
theorem integral_compoundPoissonSemigroup_eq_tsum (ν : Measure E)
    [IsFiniteMeasure ν] (t : ℝ≥0) {f : E → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) :
    ∫ y, f y ∂(compoundPoissonSemigroup ν t) =
      Real.exp (-(ν.real Set.univ * (t : ℝ))) *
        ∑' n : ℕ, ((ν.real Set.univ * (t : ℝ)) ^ n / (n ! : ℝ)) *
          ∫ y, f y ∂((ProbabilityTheory.cond ν Set.univ).convolutionPower n) := by
  by_cases hν : ν Set.univ = 0
  · have hν0 : ν = 0 := Measure.measure_univ_eq_zero.mp hν
    rw [hν0, compoundPoissonSemigroup_zero_measure, integral_dirac' f 0 hf.stronglyMeasurable]
    simp only [FunLike.coe_zero, Pi.zero_apply, measureReal_def, ENNReal.toReal_zero, zero_mul,
      neg_zero, Real.exp_zero, one_mul]
    rw [tsum_eq_single 0]
    · simp [integral_dirac' f 0 hf.stronglyMeasurable]
    · intro n hn; simp [zero_pow hn]
  · let := cond_isProbabilityMeasure hν
    have hint : Integrable f (compoundPoissonSemigroup ν t) :=
      Integrable.of_bound hf.aestronglyMeasurable C
        (ae_of_all _ fun y ↦ by simpa only [Real.norm_eq_abs] using hC y)
    rw [compoundPoissonSemigroup_eq_sum] at hint ⊢
    rw [integral_sum_measure hint, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
    ring

end CompoundPoissonSemigroup

/-! ### Compound Poisson generator and exponential series -/

section CompoundPoissonGenerator

variable {E : Type*} [MeasurableSpace E] [AddMonoid E]

/-- The infinitesimal generator $(L_\nu f)(x) = \int_E (f(x + z) - f(x))\,\mathrm{d}\nu(z)$ of the
compound Poisson semigroup with jump intensity measure $\nu$. -/
def compoundPoissonGenerator (ν : Measure E) (f : E → ℝ) (x : E) : ℝ :=
  ∫ z, (f (x + z) - f x) ∂ν

/-- Defining equation for `ProbabilityTheory.compoundPoissonGenerator`. -/
theorem compoundPoissonGenerator_def (ν : Measure E) (f : E → ℝ) :
    compoundPoissonGenerator ν f = fun x ↦ ∫ z, (f (x + z) - f x) ∂ν := (rfl)

/-- Pointwise evaluation of `ProbabilityTheory.compoundPoissonGenerator`. -/
@[simp, grind =]
theorem compoundPoissonGenerator_apply (ν : Measure E) (f : E → ℝ) (x : E) :
    compoundPoissonGenerator ν f x = ∫ z, (f (x + z) - f x) ∂ν := (rfl)

/-- The generator with zero jump intensity vanishes identically. -/
theorem compoundPoissonGenerator_zero (f : E → ℝ) (x : E) :
    compoundPoissonGenerator (0 : Measure E) f x = 0 := by simp

/-- The compound Poisson generator annihilates every constant observable. -/
theorem compoundPoissonGenerator_const (ν : Measure E) (c : ℝ) (x : E) :
    compoundPoissonGenerator ν (fun _ ↦ c) x = 0 := by simp

/-- Rewriting `compoundPoissonGenerator` in terms of the total mass $\nu(E)$ and the normalized
jump distribution `cond ν Set.univ`. -/
theorem compoundPoissonGenerator_eq_mul_cond (ν : Measure E) [IsFiniteMeasure ν]
    (f : E → ℝ) (x : E) :
    compoundPoissonGenerator ν f x =
      ν.real Set.univ * ∫ z, (f (x + z) - f x) ∂(ProbabilityTheory.cond ν Set.univ) := by
  by_cases hν : ν Set.univ = 0
  · have hν0 : ν = 0 := Measure.measure_univ_eq_zero.mp hν
    simp [hν0]
  · have hmass : ν.real Set.univ ≠ 0 := by
      rw [measureReal_def]
      exact ENNReal.toReal_ne_zero.mpr ⟨hν, measure_ne_top ν Set.univ⟩
    simp only [compoundPoissonGenerator_apply, ProbabilityTheory.cond, Measure.restrict_univ,
      integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, ← measureReal_def]
    rw [← mul_assoc, mul_inv_cancel₀ hmass, one_mul]

/-- If $f : E \to \mathbb{R}$ is measurable and $\nu$ is s-finite on a measurable additive monoid,
then `compoundPoissonGenerator ν f` is measurable. -/
@[fun_prop]
theorem measurable_compoundPoissonGenerator [MeasurableAdd₂ E] (ν : Measure E) [SFinite ν]
    {f : E → ℝ} (hf : Measurable f) :
    Measurable (compoundPoissonGenerator ν f) := by
  have hprod : Measurable fun p : E × E ↦ f (p.1 + p.2) - f p.1 :=
    (hf.comp measurable_add).sub (hf.comp measurable_fst)
  exact hprod.stronglyMeasurable.integral_prod_right'.measurable

/-- Uniform sup-norm bound $|(L_\nu f)(x)| \le 2 C \nu(E)$ for a bounded observable $f$ with
$|f| \le C$. -/
theorem abs_compoundPoissonGenerator_le (ν : Measure E) [IsFiniteMeasure ν]
    {f : E → ℝ} {C : ℝ} (hC : ∀ y, |f y| ≤ C) (x : E) :
    |compoundPoissonGenerator ν f x| ≤ 2 * C * ν.real Set.univ := by
  have hC0 : 0 ≤ C := (abs_nonneg (f x)).trans (hC x)
  rw [compoundPoissonGenerator_apply]
  by_cases hint : Integrable (fun z ↦ f (x + z) - f x) ν
  · rw [← Real.norm_eq_abs]
    calc
      ‖∫ z, (f (x + z) - f x) ∂ν‖ ≤ ∫ z, ‖f (x + z) - f x‖ ∂ν :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ _, 2 * C ∂ν := by
        refine integral_mono hint.norm (integrable_const (2 * C)) fun z ↦ ?_
        rw [Real.norm_eq_abs]
        linarith [abs_sub (f (x + z)) (f x), hC (x + z), hC x]
      _ = 2 * C * ν.real Set.univ := by rw [integral_const, smul_eq_mul, mul_comm]
  · rw [integral_undef hint, abs_zero]; positivity

/-- Uniform sup-norm bound $|(L_\nu^n f)(x)| \le (2 \nu(E))^n C$ on all iterates of the compound
Poisson generator. -/
theorem abs_iterate_compoundPoissonGenerator_le (ν : Measure E) [IsFiniteMeasure ν]
    {f : E → ℝ} {C : ℝ} (hC : ∀ y, |f y| ≤ C) (n : ℕ) (x : E) :
    |(compoundPoissonGenerator ν)^[n] f x| ≤ (2 * ν.real Set.univ) ^ n * C := by
  induction n generalizing x with
  | zero => simpa only [Function.iterate_zero_apply, pow_zero, one_mul] using hC x
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    calc
      |compoundPoissonGenerator ν ((compoundPoissonGenerator ν)^[n] f) x|
          ≤ 2 * ((2 * ν.real Set.univ) ^ n * C) * ν.real Set.univ :=
        abs_compoundPoissonGenerator_le ν ih x
      _ = (2 * ν.real Set.univ) ^ (n + 1) * C := by rw [pow_succ]; ring

/-- For every finite jump intensity $\nu$, bounded observable $f$, real time $t \in \mathbb{R}$,
and state $x \in E$, the exponential generator series
$\sum_{n=0}^\infty \frac{t^n}{n!} (L_\nu^n f)(x)$ is summable. -/
theorem summable_pow_div_factorial_mul_iterate_compoundPoissonGenerator (ν : Measure E)
    [IsFiniteMeasure ν] {f : E → ℝ} {C : ℝ} (hC : ∀ y, |f y| ≤ C) (t : ℝ) (x : E) :
    Summable fun n : ℕ ↦ (t ^ n / (n ! : ℝ)) * (compoundPoissonGenerator ν)^[n] f x := by
  have hC0 : 0 ≤ C := (abs_nonneg (f x)).trans (hC x)
  have hdom : Summable fun n : ℕ ↦ C * ((|t| * (2 * ν.real Set.univ)) ^ n / (n ! : ℝ)) :=
    (Real.summable_pow_div_factorial (|t| * (2 * ν.real Set.univ))).mul_left C
  refine Summable.of_norm_bounded hdom fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
    abs_of_nonneg (a := (n ! : ℝ)) (Nat.cast_nonneg _)]
  calc
    |t| ^ n / (n ! : ℝ) * |(compoundPoissonGenerator ν)^[n] f x|
        ≤ |t| ^ n / (n ! : ℝ) * ((2 * ν.real Set.univ) ^ n * C) :=
      mul_le_mul_of_nonneg_left (abs_iterate_compoundPoissonGenerator_le ν hC n x) (by positivity)
    _ = C * ((|t| * (2 * ν.real Set.univ)) ^ n / (n ! : ℝ)) := by rw [mul_pow]; ring

private def jumpShiftOp (ν : Measure E) (f : E → ℝ) (x : E) : ℝ :=
  ∫ z, f (x + z) ∂ν

private lemma measurable_iterate_jumpShiftOp [MeasurableAdd₂ E] (ν : Measure E) [SFinite ν]
    {f : E → ℝ} (hf : Measurable f) (n : ℕ) : Measurable ((jumpShiftOp ν)^[n] f) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    rw [Function.iterate_succ']
    exact (ih.comp measurable_add).stronglyMeasurable.integral_prod_right'.measurable

private lemma abs_iterate_jumpShiftOp_le (ν : Measure E) [IsFiniteMeasure ν]
    {f : E → ℝ} {C : ℝ} (hC : ∀ y, |f y| ≤ C) (n : ℕ) (x : E) :
    |(jumpShiftOp ν)^[n] f x| ≤ ν.real Set.univ ^ n * C := by
  have hC0 : 0 ≤ C := (abs_nonneg (f x)).trans (hC x)
  induction n generalizing x with
  | zero => simpa only [Function.iterate_zero_apply, pow_zero, one_mul] using hC x
  | succ n ih =>
    rw [Function.iterate_succ_apply', jumpShiftOp]
    by_cases hint : Integrable (fun z ↦ (jumpShiftOp ν)^[n] f (x + z)) ν
    · rw [← Real.norm_eq_abs]
      calc
        ‖∫ z, (jumpShiftOp ν)^[n] f (x + z) ∂ν‖
            ≤ ∫ z, ‖(jumpShiftOp ν)^[n] f (x + z)‖ ∂ν := norm_integral_le_integral_norm _
        _ ≤ ∫ _, ν.real Set.univ ^ n * C ∂ν :=
          integral_mono hint.norm (integrable_const _) fun z ↦ by
            simpa only [Real.norm_eq_abs] using ih (x + z)
        _ = ν.real Set.univ ^ (n + 1) * C := by
          rw [integral_const, smul_eq_mul, pow_succ]; ring
    · rw [integral_undef hint, abs_zero]; positivity

private lemma jumpShiftOp_iterate_eq_integral_convolutionPower [MeasurableAdd₂ E] (ν : Measure E)
    [IsFiniteMeasure ν] {f : E → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ y, |f y| ≤ C) (n : ℕ)
    (x : E) :
    (jumpShiftOp ν)^[n] f x = ∫ y, f (x + y) ∂(ν.convolutionPower n) := by
  induction n generalizing x with
  | zero =>
    have hshift : Measurable fun y ↦ f (x + y) := hf.comp (measurable_const_add x)
    simp [integral_dirac' (fun y ↦ f (x + y)) 0 hshift.stronglyMeasurable]
  | succ n ih =>
    rw [Function.iterate_succ_apply', jumpShiftOp, Measure.convolutionPower_succ', Measure.conv]
    have hshift : Measurable fun y ↦ f (x + y) := hf.comp (measurable_const_add x)
    have hint_prod : Integrable (fun p : E × E ↦ f (x + (p.1 + p.2)))
        (ν.prod (ν.convolutionPower n)) :=
      Integrable.of_bound (hshift.comp measurable_add).aestronglyMeasurable C
        (ae_of_all _ fun p ↦ by simpa only [Real.norm_eq_abs] using hC (x + (p.1 + p.2)))
    rw [integral_map (f := fun y ↦ f (x + y)) measurable_add.aemeasurable
      hshift.aestronglyMeasurable, integral_prod _ hint_prod]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    simp_rw [ih (x + z), add_assoc]

private lemma iterate_compoundPoissonGenerator_eq_sum [MeasurableAdd₂ E] (ν : Measure E)
    [IsFiniteMeasure ν] {f : E → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ y, |f y| ≤ C) (n : ℕ)
    (x : E) :
    (compoundPoissonGenerator ν)^[n] f x =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (-(ν.real Set.univ)) ^ (n - k) * (jumpShiftOp ν)^[k] f x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have hL_meas : Measurable ((compoundPoissonGenerator ν)^[n] f) := by
      clear ih x
      induction n with
      | zero => exact hf
      | succ m ihm =>
        rw [Function.iterate_succ']
        exact measurable_compoundPoissonGenerator ν ihm
    have hL_int : Integrable (fun z ↦ (compoundPoissonGenerator ν)^[n] f (x + z)) ν :=
      Integrable.of_bound (hL_meas.comp (measurable_const_add x)).aestronglyMeasurable
        ((2 * ν.real Set.univ) ^ n * C)
        (ae_of_all _ fun z ↦ by
          simpa only [Real.norm_eq_abs] using
            abs_iterate_compoundPoissonGenerator_le ν hC n (x + z))
    rw [Function.iterate_succ_apply', compoundPoissonGenerator_apply,
      integral_sub hL_int (integrable_const _), integral_const, smul_eq_mul]
    have hK_step : (∫ z, (compoundPoissonGenerator ν)^[n] f (x + z) ∂ν) =
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * (-(ν.real Set.univ)) ^ (n - k) * (jumpShiftOp ν)^[k + 1] f x := by
      simp_rw [ih]
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [integral_const_mul, Function.iterate_succ_apply', jumpShiftOp]
      · intro k _
        refine Integrable.const_mul ?_ _
        exact Integrable.of_bound
          ((measurable_iterate_jumpShiftOp ν hf k).comp
            (measurable_const_add x)).aestronglyMeasurable
          (ν.real Set.univ ^ k * C)
          (ae_of_all _ fun z ↦ by
            simpa only [Real.norm_eq_abs] using abs_iterate_jumpShiftOp_le ν hC k (x + z))
    rw [hK_step, ih x, Finset.mul_sum]
    set a : ℕ → ℝ := fun k ↦ (jumpShiftOp ν)^[k] f x
    set r : ℝ := -(ν.real Set.univ)
    have hsub :
        (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * r ^ (n - k) * a (k + 1)) -
          ∑ k ∈ Finset.range (n + 1),
            ν.real Set.univ * ((n.choose k : ℝ) * r ^ (n - k) * a k) =
        (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * r ^ (n - k) * a (k + 1)) +
          ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * r ^ (n + 1 - k) * a k := by
      rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Nat.succ_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), pow_succ']
      dsimp only [r]; ring
    rw [hsub]
    conv_lhs =>
      rw [Finset.sum_range_succ _ n, Finset.sum_range_succ' _ n]
    conv_rhs =>
      rw [Finset.sum_range_succ' _ (n + 1), Finset.sum_range_succ _ n]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.sub_self, Nat.sub_zero, pow_zero,
      Nat.cast_one, one_mul, Nat.choose_succ_succ, Nat.cast_add, Nat.add_sub_add_right]
    have hcomb :
        (∑ k ∈ Finset.range n, (n.choose k : ℝ) * r ^ (n - k) * a (k + 1)) +
          ∑ k ∈ Finset.range n, (n.choose (k + 1) : ℝ) * r ^ (n - k) * a (k + 1) =
        ∑ k ∈ Finset.range n,
          ((n.choose k : ℝ) + (n.choose (k + 1) : ℝ)) * r ^ (n - k) * a (k + 1) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    linarith [hcomb]

private lemma convolutionPower_eq_pow_smul_cond [MeasurableAdd₂ E] (ν : Measure E)
    [IsFiniteMeasure ν] (hν : ν Set.univ ≠ 0) (n : ℕ) :
    ν.convolutionPower n =
      (ν Set.univ) ^ n • (ProbabilityTheory.cond ν Set.univ).convolutionPower n := by
  let := cond_isProbabilityMeasure hν
  have hν_eq : ν = (ν Set.univ) • ProbabilityTheory.cond ν Set.univ := by
    simp only [ProbabilityTheory.cond, Measure.restrict_univ, smul_smul,
      ENNReal.mul_inv_cancel hν (measure_ne_top ν Set.univ), one_smul]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Measure.convolutionPower_succ, Measure.convolutionPower_succ, ih, pow_succ]
    conv_lhs => rhs; rw [hν_eq]
    rw [Measure.conv_smul_left, Measure.conv_smul_right, smul_smul]

/-- **Exponential semigroup series for compound Poisson processes**: for any finite jump intensity
$\nu$, bounded measurable observable $f : E \to \mathbb{R}$, time $t \in \mathbb{R}_{\ge 0}$, and
state $x \in E$,
$\int_E f(y)\,\mathrm{d}(\delta_x \ast P_t^\nu)(y) =
  \sum_{n=0}^\infty \frac{t^n}{n!} (L_\nu^n f)(x)$. -/
theorem integral_dirac_conv_compoundPoissonSemigroup_eq_tsum_generator [MeasurableAdd₂ E]
    (ν : Measure E) [IsFiniteMeasure ν] {f : E → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ y, |f y| ≤ C) (t : ℝ≥0) (x : E) :
    ∫ y, f y ∂(Measure.dirac x ∗ compoundPoissonSemigroup ν t) =
      ∑' n : ℕ, ((t : ℝ) ^ n / (n ! : ℝ)) * (compoundPoissonGenerator ν)^[n] f x := by
  have hC0 : 0 ≤ C := (abs_nonneg (f x)).trans (hC x)
  have hf_shift : Measurable fun y ↦ f (x + y) := hf.comp (measurable_const_add x)
  rw [Measure.dirac_conv,
    integral_map (measurable_const_add x).aemeasurable hf.aestronglyMeasurable,
    integral_compoundPoissonSemigroup_eq_tsum ν t hf_shift (fun y ↦ hC (x + y))]
  have hK_tsum :
      (∑' k : ℕ, ((ν.real Set.univ * (t : ℝ)) ^ k / (k ! : ℝ)) *
        ∫ y, f (x + y) ∂((ProbabilityTheory.cond ν Set.univ).convolutionPower k)) =
      ∑' k : ℕ, ((t : ℝ) ^ k / (k ! : ℝ)) * (jumpShiftOp ν)^[k] f x := by
    refine tsum_congr fun k ↦ ?_
    rw [jumpShiftOp_iterate_eq_integral_convolutionPower ν hf hC k x]
    by_cases hν : ν Set.univ = 0
    · have hν0 : ν = 0 := Measure.measure_univ_eq_zero.mp hν
      cases k with
      | zero => simp [hν0]
      | succ k => simp [hν0]
    · rw [convolutionPower_eq_pow_smul_cond ν hν k, integral_smul_measure, ENNReal.toReal_pow,
        ← measureReal_def, smul_eq_mul, mul_pow]
      ring
  rw [hK_tsum]
  have hsum_a : Summable fun k : ℕ ↦ ‖((t : ℝ) ^ k / (k ! : ℝ)) * (jumpShiftOp ν)^[k] f x‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      ((Real.summable_pow_div_factorial ((t : ℝ) * ν.real Set.univ)).mul_left C)
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_of_nonneg t.coe_nonneg,
      abs_of_nonneg (Nat.cast_nonneg (k !))]
    calc
      (t : ℝ) ^ k / (k ! : ℝ) * |(jumpShiftOp ν)^[k] f x|
          ≤ (t : ℝ) ^ k / (k ! : ℝ) * (ν.real Set.univ ^ k * C) :=
        mul_le_mul_of_nonneg_left (abs_iterate_jumpShiftOp_le ν hC k x) (by positivity)
      _ = C * (((t : ℝ) * ν.real Set.univ) ^ k / (k ! : ℝ)) := by rw [mul_pow]; ring
  have hsum_b :
      Summable fun m : ℕ ↦ ‖(-(ν.real Set.univ * (t : ℝ))) ^ m / (m ! : ℝ)‖ := by
    refine (Real.summable_pow_div_factorial (ν.real Set.univ * (t : ℝ))).congr fun m ↦ ?_
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg,
      abs_of_nonneg (mul_nonneg measureReal_nonneg t.coe_nonneg),
      abs_of_nonneg (Nat.cast_nonneg (m !))]
  have hexp : Real.exp (-(ν.real Set.univ * (t : ℝ))) =
      ∑' m : ℕ, (-(ν.real Set.univ * (t : ℝ))) ^ m / (m ! : ℝ) := by
    rw [Real.exp_eq_exp_ℝ, (NormedSpace.expSeries_div_hasSum_exp _).tsum_eq]
  rw [mul_comm, hexp, tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hsum_a hsum_b]
  refine tsum_congr fun n ↦ ?_
  rw [iterate_compoundPoissonGenerator_eq_sum ν hf hC n x, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hfac : (n.choose k : ℝ) * (k ! : ℝ) * ((n - k) ! : ℝ) = (n ! : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hpow_t : (t : ℝ) ^ k * (t : ℝ) ^ (n - k) = (t : ℝ) ^ n := by
    rw [← pow_add, Nat.add_sub_of_le hkn]
  have hk_ne : (k ! : ℝ) ≠ 0 := by positivity
  have hnk_ne : ((n - k) ! : ℝ) ≠ 0 := by positivity
  have hn_ne : (n ! : ℝ) ≠ 0 := by positivity
  have hneg : (-(ν.real Set.univ * (t : ℝ))) ^ (n - k) =
      (-(ν.real Set.univ)) ^ (n - k) * (t : ℝ) ^ (n - k) := by
    rw [← neg_mul, mul_pow]
  rw [hneg]
  field_simp [hk_ne, hnk_ne, hn_ne]
  rw [← hfac, ← hpow_t]
  ring

/-- **Generator harmonicity characterization**: a bounded measurable observable $f$ is invariant
under the compound Poisson transition semigroup for all $t \in \mathbb{R}_{\ge 0}$ if and only if
it is annihilated by `compoundPoissonGenerator ν`. -/
theorem integral_dirac_conv_compoundPoissonSemigroup_eq_self_iff [MeasurableAdd₂ E]
    (ν : Measure E) [IsFiniteMeasure ν] {f : E → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ y, |f y| ≤ C) :
    (∀ t : ℝ≥0, ∀ x : E,
      ∫ y, f y ∂(Measure.dirac x ∗ compoundPoissonSemigroup ν t) = f x) ↔
      ∀ x : E, compoundPoissonGenerator ν f x = 0 := by
  constructor
  · intro hinv x
    have hC0 : 0 ≤ C := (abs_nonneg (f x)).trans (hC x)
    set M : ℝ := (2 * ν.real Set.univ) ^ 2 * C * Real.exp (2 * ν.real Set.univ)
    have hM0 : 0 ≤ M := by positivity
    have hbound : ∀ t : ℝ≥0, 0 < t → t ≤ 1 → |compoundPoissonGenerator ν f x| ≤ (t : ℝ) * M := by
      intro t ht_pos ht_le
      have htsum :=
        (integral_dirac_conv_compoundPoissonSemigroup_eq_tsum_generator ν hf hC t x).symm.trans
          (hinv t x)
      have hsum0 :=
        summable_pow_div_factorial_mul_iterate_compoundPoissonGenerator ν hC (t : ℝ) x
      have hsum1 : Summable fun n : ℕ ↦
          ((t : ℝ) ^ (n + 1) / ((n + 1) ! : ℝ)) * (compoundPoissonGenerator ν)^[n + 1] f x :=
        (summable_nat_add_iff 1).mpr hsum0
      have hsum2 : Summable fun n : ℕ ↦
          ((t : ℝ) ^ (n + 2) / ((n + 2) ! : ℝ)) * (compoundPoissonGenerator ν)^[n + 2] f x :=
        (summable_nat_add_iff 1).mpr hsum1
      rw [hsum0.tsum_eq_zero_add, hsum1.tsum_eq_zero_add] at htsum
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, Function.iterate_zero_apply,
        one_mul, zero_add, pow_one, Nat.factorial_one, Function.iterate_one] at htsum
      have htail_eq :
          (t : ℝ) * compoundPoissonGenerator ν f x =
            -(∑' n : ℕ, ((t : ℝ) ^ (n + 2) / ((n + 2) ! : ℝ)) *
              (compoundPoissonGenerator ν)^[n + 2] f x) := by linarith
      have hdom : Summable fun n : ℕ ↦
          (t : ℝ) ^ 2 * ((2 * ν.real Set.univ) ^ 2 * C) *
            ((2 * ν.real Set.univ) ^ n / (n ! : ℝ)) :=
        (Real.summable_pow_div_factorial (2 * ν.real Set.univ)).mul_left _
      have htail_le :
          |∑' n : ℕ, ((t : ℝ) ^ (n + 2) / ((n + 2) ! : ℝ)) *
            (compoundPoissonGenerator ν)^[n + 2] f x| ≤ (t : ℝ) ^ 2 * M := by
        calc
          |∑' n : ℕ, ((t : ℝ) ^ (n + 2) / ((n + 2) ! : ℝ)) *
              (compoundPoissonGenerator ν)^[n + 2] f x|
              ≤ ∑' n : ℕ, |((t : ℝ) ^ (n + 2) / ((n + 2) ! : ℝ)) *
                  (compoundPoissonGenerator ν)^[n + 2] f x| := by
                simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum2.norm
          _ ≤ ∑' n : ℕ, (t : ℝ) ^ 2 * ((2 * ν.real Set.univ) ^ 2 * C) *
                ((2 * ν.real Set.univ) ^ n / (n ! : ℝ)) := by
                refine hsum2.abs.tsum_le_tsum (fun n ↦ ?_) hdom
                rw [abs_mul, abs_div, abs_pow, abs_of_nonneg t.coe_nonneg,
                  abs_of_nonneg (Nat.cast_nonneg ((n + 2) !))]
                have ht_pow : (t : ℝ) ^ (n + 2) ≤ (t : ℝ) ^ 2 := by
                  rw [pow_add]
                  exact mul_le_of_le_one_left (sq_nonneg _)
                    (pow_le_one₀ t.coe_nonneg (NNReal.coe_le_coe.mpr ht_le))
                have hfac_le : (n ! : ℝ) ≤ ((n + 2) ! : ℝ) := by
                  exact_mod_cast Nat.factorial_le (Nat.le_add_right n 2)
                calc
                  (t : ℝ) ^ (n + 2) / ((n + 2) ! : ℝ) *
                      |(compoundPoissonGenerator ν)^[n + 2] f x|
                      ≤ (t : ℝ) ^ 2 / (n ! : ℝ) * ((2 * ν.real Set.univ) ^ (n + 2) * C) :=
                    mul_le_mul (div_le_div₀ (sq_nonneg _) ht_pow (by positivity) hfac_le)
                      (abs_iterate_compoundPoissonGenerator_le ν hC (n + 2) x)
                      (abs_nonneg _) (by positivity)
                  _ = (t : ℝ) ^ 2 * ((2 * ν.real Set.univ) ^ 2 * C) *
                        ((2 * ν.real Set.univ) ^ n / (n ! : ℝ)) := by rw [pow_add]; ring
          _ = (t : ℝ) ^ 2 * M := by
                rw [tsum_mul_left,
                  (NormedSpace.expSeries_div_hasSum_exp (2 * ν.real Set.univ)).tsum_eq,
                  ← Real.exp_eq_exp_ℝ]
                dsimp only [M]; ring
      have habs_mul : (t : ℝ) * |compoundPoissonGenerator ν f x| ≤ (t : ℝ) * ((t : ℝ) * M) := by
        have h1 : (t : ℝ) * |compoundPoissonGenerator ν f x| =
            |(t : ℝ) * compoundPoissonGenerator ν f x| := by
          rw [abs_mul, abs_of_pos (NNReal.coe_pos.mpr ht_pos)]
        rw [h1, htail_eq, abs_neg]
        simpa only [sq, mul_assoc] using htail_le
      exact le_of_mul_le_mul_left habs_mul (NNReal.coe_pos.mpr ht_pos)
    by_contra hne
    have hpos : 0 < |compoundPoissonGenerator ν f x| := abs_pos.mpr hne
    set t : ℝ≥0 := min 1 ((|compoundPoissonGenerator ν f x| / (2 * (M + 1))).toNNReal)
    have ht_pos : 0 < t := lt_min zero_lt_one (Real.toNNReal_pos.mpr (by positivity))
    have ht_le2 : (t : ℝ) ≤ |compoundPoissonGenerator ν f x| / (2 * (M + 1)) := by
      calc
        (t : ℝ) ≤ ((|compoundPoissonGenerator ν f x| / (2 * (M + 1))).toNNReal : ℝ) :=
          NNReal.coe_le_coe.mpr (min_le_right _ _)
        _ = |compoundPoissonGenerator ν f x| / (2 * (M + 1)) := Real.coe_toNNReal _ (by positivity)
    have hlt : (t : ℝ) * M < |compoundPoissonGenerator ν f x| := by
      calc
        (t : ℝ) * M ≤ (|compoundPoissonGenerator ν f x| / (2 * (M + 1))) * M :=
          mul_le_mul_of_nonneg_right ht_le2 hM0
        _ = |compoundPoissonGenerator ν f x| * (M / (2 * (M + 1))) := by ring
        _ < |compoundPoissonGenerator ν f x| * 1 := by
          refine mul_lt_mul_of_pos_left ?_ hpos
          rw [div_lt_one (by positivity)]; linarith
        _ = |compoundPoissonGenerator ν f x| := mul_one _
    exact not_lt_of_ge (hbound t ht_pos (min_le_left _ _)) hlt
  · intro hzero t x
    rw [integral_dirac_conv_compoundPoissonSemigroup_eq_tsum_generator ν hf hC t x]
    have hiter : ∀ m : ℕ, (compoundPoissonGenerator ν)^[m + 1] f = 0 := by
      intro m
      induction m with
      | zero => ext y; simpa using hzero y
      | succ m ih =>
        rw [Function.iterate_succ_apply', ih]
        ext y; exact compoundPoissonGenerator_const ν 0 y
    rw [tsum_eq_single 0]
    · simp
    · intro n hn
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      rw [hiter m, Pi.zero_apply, mul_zero]

end CompoundPoissonGenerator

/-! ### Canonical rate-$r$ càdlàg Poisson counting process -/

section PoissonCountingProcess

/-- The canonical product probability measure $\mathrm{Exp}_+(1)^{\otimes \mathbb{N}}$ on
sequences of nonnegative inter-arrival times $\mathbb{N} \to \mathbb{R}_{\ge 0}$. -/
def unitExpSeqLaw : Measure (ℕ → ℝ≥0) :=
  Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure 1

/-- Defining equation for `ProbabilityTheory.unitExpSeqLaw`. -/
theorem unitExpSeqLaw_def :
    unitExpSeqLaw = Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure 1 := (rfl)

/-- `ProbabilityTheory.unitExpSeqLaw` is a probability measure. -/
instance isProbabilityMeasure_unitExpSeqLaw : IsProbabilityMeasure unitExpSeqLaw := by
  let := isProbabilityMeasure_nnrealExpMeasure zero_lt_one
  rw [unitExpSeqLaw_def]
  infer_instance

private lemma iIndepFun_eval_unitExpSeqLaw :
    iIndepFun (fun n (ω : ℕ → ℝ≥0) ↦ ω n) unitExpSeqLaw := by
  let := isProbabilityMeasure_nnrealExpMeasure zero_lt_one
  exact iIndepFun_eval_infinitePi (fun _ : ℕ ↦ nnrealExpMeasure 1)

private lemma hasLaw_coe_eval_unitExpSeqLaw (n : ℕ) :
    HasLaw (fun ω : ℕ → ℝ≥0 ↦ (ω n : ℝ)) (expMeasure ((1 : ℝ≥0) : ℝ)) unitExpSeqLaw := by
  let := isProbabilityMeasure_nnrealExpMeasure zero_lt_one
  let := isProbabilityMeasure_expMeasure zero_lt_one
  have heval : HasLaw (fun ω : ℕ → ℝ≥0 ↦ ω n) (nnrealExpMeasure 1) unitExpSeqLaw :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ nnrealExpMeasure 1) n).hasLaw
  have hmap : (nnrealExpMeasure 1).map NNReal.toReal = expMeasure 1 := by
    rw [nnrealExpMeasure_def, Measure.map_map (by fun_prop) measurable_real_toNNReal]
    refine (Measure.map_congr ?_).trans Measure.map_id
    filter_upwards [ae_pos_expMeasure 1] with x hx
    exact Real.coe_toNNReal x hx.le
  have hcomp := (hasLaw_map (P := nnrealExpMeasure 1) (X := NNReal.toReal) (by fun_prop)).fun_comp
    heval
  simpa only [NNReal.coe_one, hmap] using hcomp

private lemma ae_renewalCountNat_zero_eq_zero_unitExpSeqLaw :
    ∀ᵐ ω ∂unitExpSeqLaw, renewalCountNat (fun n (w : ℕ → ℝ≥0) ↦ w n) 0 ω = 0 := by
  filter_upwards [ae_renewalArrivalMeasure_Ioc_eq_of_expMeasure (r := (1 : ℝ≥0))
    iIndepFun_eval_unitExpSeqLaw hasLaw_coe_eval_unitExpSeqLaw] with ω hω
  have h0 : (renewalCountNat (fun n (w : ℕ → ℝ≥0) ↦ w n) 0 ω : ℝ≥0∞) = 0 := by
    simpa only [Set.Ioc_self, measure_empty] using (hω 0).symm
  exact_mod_cast h0

/-- The canonical rate-$r$ càdlàg Poisson counting process on $\mathbb{N} \to \mathbb{R}_{\ge 0}$,
defined by time-scaling the natural-valued unit-rate renewal count and subtracting its value at
$t = 0$ so that every sample path starts at $0$, is monotone, and is right-continuous with left
limits. -/
def poissonCountingProcess (r t : ℝ≥0) (ω : ℕ → ℝ≥0) : ℕ :=
  renewalCountNat (fun n (w : ℕ → ℝ≥0) ↦ w n) (r * t) ω -
    renewalCountNat (fun n (w : ℕ → ℝ≥0) ↦ w n) 0 ω

/-- Defining equation for `ProbabilityTheory.poissonCountingProcess`. -/
theorem poissonCountingProcess_def (r t : ℝ≥0) (ω : ℕ → ℝ≥0) :
    poissonCountingProcess r t ω =
      renewalCountNat (fun n (w : ℕ → ℝ≥0) ↦ w n) (r * t) ω -
        renewalCountNat (fun n (w : ℕ → ℝ≥0) ↦ w n) 0 ω := (rfl)

/-- Every path of `poissonCountingProcess` starts at zero at time $t = 0$. -/
@[simp, grind =]
theorem poissonCountingProcess_zero_time (r : ℝ≥0) (ω : ℕ → ℝ≥0) :
    poissonCountingProcess r 0 ω = 0 := by
  simp [poissonCountingProcess_def]

/-- At rate $r = 0$, every path of `poissonCountingProcess` vanishes identically. -/
@[simp, grind =]
theorem poissonCountingProcess_zero_rate (t : ℝ≥0) (ω : ℕ → ℝ≥0) :
    poissonCountingProcess 0 t ω = 0 := by
  simp [poissonCountingProcess_def]

/-- Every path $t \mapsto N_t^{(r)}(\omega)$ of `poissonCountingProcess` is monotone nondecreasing
on $\mathbb{R}_{\ge 0}$. -/
theorem monotone_poissonCountingProcess (r : ℝ≥0) (ω : ℕ → ℝ≥0) :
    Monotone fun t : ℝ≥0 ↦ poissonCountingProcess r t ω := fun _ _ hst ↦
  Nat.sub_le_sub_right
    (monotone_renewalCountNat (fun n (w : ℕ → ℝ≥0) ↦ w n) ω (mul_le_mul_of_nonneg_left hst bot_le))
    _

/-- Every path $t \mapsto N_t^{(r)}(\omega)$ of `poissonCountingProcess` is right-continuous on
$\mathbb{R}_{\ge 0}$. -/
theorem rightContinuous_poissonCountingProcess (r : ℝ≥0) (ω : ℕ → ℝ≥0) :
    IsRightContinuous fun t : ℝ≥0 ↦ poissonCountingProcess r t ω := by
  intro t
  rw [continuousWithinAt_Ioi_iff_Ici]
  rcases eq_or_ne r 0 with rfl | _
  · simpa only [poissonCountingProcess_zero_rate] using continuousWithinAt_const
  · have hmul : ContinuousWithinAt (fun s : ℝ≥0 ↦ r * s) (Set.Ici t) t :=
      (continuous_const_mul r).continuousWithinAt
    have hmap : MapsTo (fun s : ℝ≥0 ↦ r * s) (Set.Ici t) (Set.Ici (r * t)) := fun _ hs ↦
      mul_le_mul_of_nonneg_left (Set.mem_Ici.mp hs) (zero_le (α := ℝ≥0))
    have hrc := (continuousWithinAt_renewalCountNat_Ici (fun n (w : ℕ → ℝ≥0) ↦ w n) (r * t) ω).comp
      hmul hmap
    exact (continuous_of_discreteTopology (f := fun k : ℕ ↦
      k - renewalCountNat (fun n (w : ℕ → ℝ≥0) ↦ w n) 0 ω)).continuousAt.comp_continuousWithinAt hrc

/-- Every path $t \mapsto N_t^{(r)}(\omega)$ of `poissonCountingProcess` is càdlàg (right-continuous
with left limits) on $\mathbb{R}_{\ge 0}$. -/
theorem isCadlag_poissonCountingProcess (r : ℝ≥0) (ω : ℕ → ℝ≥0) :
    IsCadlag fun t : ℝ≥0 ↦ poissonCountingProcess r t ω := by
  refine ⟨rightContinuous_poissonCountingProcess r ω, fun t ↦ ?_⟩
  rcases eq_or_ne t 0 with rfl | ht
  · refine ⟨0, ?_⟩
    have hempty : Set.Iio (0 : ℝ≥0) = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx ↦ not_lt_of_ge (by exact zero_le : (0 : ℝ≥0) ≤ x) hx
    rw [nhdsWithin, hempty, Filter.principal_empty, inf_bot_eq]
    exact tendsto_bot
  · let f : ℝ≥0 → ℕ := fun s ↦ poissonCountingProcess r s ω
    have h0lt : (0 : ℝ≥0) < t := lt_of_le_of_ne (zero_le (α := ℝ≥0)) ht.symm
    have hne : (f '' Set.Iio t).Nonempty := ⟨f 0, 0, h0lt, rfl⟩
    have hfin : (f '' Set.Iio t).Finite :=
      (Set.finite_Iic (f t)).subset (by
        rintro _ ⟨s, hs, rfl⟩
        exact monotone_poissonCountingProcess r ω (le_of_lt hs))
    let S : Finset ℕ := hfin.toFinset
    have hSne : S.Nonempty := by simpa only [S, Set.Finite.toFinset_nonempty] using hne
    have hmax_mem : S.max' hSne ∈ f '' Set.Iio t :=
      (hfin.mem_toFinset).mp (Finset.max'_mem S hSne)
    obtain ⟨s₀, hs₀_lt, hs₀_eq⟩ := hmax_mem
    refine ⟨f s₀, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [Ioo_mem_nhdsLT hs₀_lt] with s hs
    have hle : f s ≤ f s₀ := by
      rw [hs₀_eq]
      exact Finset.le_max' S (f s) (hfin.mem_toFinset.mpr ⟨s, hs.2, rfl⟩)
    exact (le_antisymm hle (monotone_poissonCountingProcess r ω hs.1.le)).symm

/-- For every strictly positive rate $r > 0$, the Poisson counting process diverges to $+\infty$
almost surely as $t \to \infty$. -/
theorem ae_tendsto_poissonCountingProcess_atTop {r : ℝ≥0} (hr : 0 < r) :
    ∀ᵐ ω ∂unitExpSeqLaw,
      Tendsto (fun t : ℝ≥0 ↦ poissonCountingProcess r t ω) atTop atTop := by
  filter_upwards [ae_tendsto_arrival_atTop_of_expMeasure (r := (1 : ℝ≥0))
    iIndepFun_eval_unitExpSeqLaw hasLaw_coe_eval_unitExpSeqLaw,
    ae_renewalCountNat_zero_eq_zero_unitExpSeqLaw] with ω hω h0
  simpa only [poissonCountingProcess_def, h0, Nat.sub_zero, Function.comp_def, id_eq] using
    (tendsto_renewalCountNat_atTop hω).comp (Tendsto.const_mul_atTop hr tendsto_id)

/-- At every rate $r$ and time $t$, `poissonCountingProcess r t` is measurable. -/
@[fun_prop]
theorem measurable_poissonCountingProcess (r t : ℝ≥0) :
    Measurable (poissonCountingProcess r t) :=
  (measurable_renewalCountNat (fun n ↦ measurable_pi_apply n) (r * t)).sub
    (measurable_renewalCountNat (fun n ↦ measurable_pi_apply n) 0)

/-- At every rate $r \in \mathbb{R}_{\ge 0}$ and time $t \in \mathbb{R}_{\ge 0}$,
`poissonCountingProcess r t` has the Poisson law $\mathrm{Po}(r t)$ under `unitExpSeqLaw`. -/
theorem hasLaw_poissonCountingProcess (r t : ℝ≥0) :
    HasLaw (poissonCountingProcess r t) (poissonMeasure (r * t)) unitExpSeqLaw := by
  have hraw : HasLaw (renewalCountNat (fun n (w : ℕ → ℝ≥0) ↦ w n) (r * t))
      (poissonMeasure (r * t)) unitExpSeqLaw := by
    simpa only [one_mul] using hasLaw_renewalCountNat_poissonMeasure (r := (1 : ℝ≥0))
      iIndepFun_eval_unitExpSeqLaw hasLaw_coe_eval_unitExpSeqLaw (r * t)
  refine hraw.congr ?_
  filter_upwards [ae_renewalCountNat_zero_eq_zero_unitExpSeqLaw] with ω h0
  simp [poissonCountingProcess_def, h0]

private lemma poissonCountingProcess_sub_eq_renewalCountNat_sub (r : ℝ≥0) {s t : ℝ≥0} (hst : s ≤ t)
    (ω : ℕ → ℝ≥0) :
    poissonCountingProcess r t ω - poissonCountingProcess r s ω =
      renewalCountNat (fun n (w : ℕ → ℝ≥0) ↦ w n) (r * s + r * (t - s)) ω -
        renewalCountNat (fun n (w : ℕ → ℝ≥0) ↦ w n) (r * s) ω := by
  have hadd : r * s + r * (t - s) = r * t := by rw [← mul_add, add_tsub_cancel_of_le hst]
  have h0s : renewalCountNat (fun n (w : ℕ → ℝ≥0) ↦ w n) 0 ω ≤
      renewalCountNat (fun n (w : ℕ → ℝ≥0) ↦ w n) (r * s) ω :=
    monotone_renewalCountNat (fun n (w : ℕ → ℝ≥0) ↦ w n) ω bot_le
  have hst' : renewalCountNat (fun n (w : ℕ → ℝ≥0) ↦ w n) (r * s) ω ≤
      renewalCountNat (fun n (w : ℕ → ℝ≥0) ↦ w n) (r * t) ω :=
    monotone_renewalCountNat (fun n (w : ℕ → ℝ≥0) ↦ w n) ω (mul_le_mul_of_nonneg_left hst bot_le)
  rw [hadd, poissonCountingProcess_def, poissonCountingProcess_def]
  omega

/-- For $s \le t$, the increment $N_t^{(r)} - N_s^{(r)}$ has the stationary Poisson law
$\mathrm{Po}(r(t - s))$ under `unitExpSeqLaw`. -/
theorem hasLaw_poissonCountingProcess_sub (r : ℝ≥0) {s t : ℝ≥0} (hst : s ≤ t) :
    HasLaw (fun ω ↦ poissonCountingProcess r t ω - poissonCountingProcess r s ω)
      (poissonMeasure (r * (t - s))) unitExpSeqLaw := by
  have hraw : HasLaw (fun ω ↦
      renewalCountNat (fun n (w : ℕ → ℝ≥0) ↦ w n) (r * s + r * (t - s)) ω -
        renewalCountNat (fun n (w : ℕ → ℝ≥0) ↦ w n) (r * s) ω)
      (poissonMeasure (r * (t - s))) unitExpSeqLaw := by
    simpa only [one_mul] using hasLaw_renewalCountNat_sub_poissonMeasure (r := (1 : ℝ≥0))
      (fun n ↦ measurable_pi_apply n) iIndepFun_eval_unitExpSeqLaw hasLaw_coe_eval_unitExpSeqLaw
      (r * s) (r * (t - s))
  exact hraw.congr (ae_of_all _ fun ω ↦ poissonCountingProcess_sub_eq_renewalCountNat_sub r hst ω)

/-- For $s \le t$, the increment $N_t^{(r)} - N_s^{(r)}$ is independent of the entire history
$(N_u^{(r)})_{u \le s}$ under `unitExpSeqLaw`. -/
theorem indepFun_poissonCountingProcess_sub_history (r : ℝ≥0) {s t : ℝ≥0} (hst : s ≤ t) :
    IndepFun (fun ω ↦ poissonCountingProcess r t ω - poissonCountingProcess r s ω)
      (fun ω (u : Set.Iic s) ↦ poissonCountingProcess r u.val ω) unitExpSeqLaw := by
  have hind := indepFun_renewalCountNat_future_history_of_expMeasure (r := (1 : ℝ≥0))
    (fun n ↦ measurable_pi_apply n) iIndepFun_eval_unitExpSeqLaw hasLaw_coe_eval_unitExpSeqLaw
    (r * s)
  have hφ : Measurable (fun g : ℝ≥0 → ℕ ↦ g (r * (t - s))) := measurable_pi_apply (r * (t - s))
  have hru (u : Set.Iic s) : r * u.val ≤ r * s :=
    mul_le_mul_of_nonneg_left (α := ℝ≥0) u.property (zero_le (α := ℝ≥0))
  have h0rs : (0 : ℝ≥0) ≤ r * s := zero_le (α := ℝ≥0)
  have hψ : Measurable (fun h : Set.Iic (r * s) → ℕ ↦
      fun u : Set.Iic s ↦ h ⟨r * u.val, hru u⟩ - h ⟨0, h0rs⟩) :=
    measurable_pi_iff.mpr fun u ↦
      (measurable_pi_apply (⟨r * u.val, hru u⟩ : Set.Iic (r * s))).sub
        (measurable_pi_apply (⟨0, h0rs⟩ : Set.Iic (r * s)))
  refine (hind.comp hφ hψ).congr (ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun _ ↦ rfl)
  exact (poissonCountingProcess_sub_eq_renewalCountNat_sub r hst ω).symm

/-- For $s \le t$, the increment $N_t^{(r)} - N_s^{(r)}$ is independent of $N_s^{(r)}$ under
`unitExpSeqLaw`. -/
theorem indepFun_poissonCountingProcess_sub (r : ℝ≥0) {s t : ℝ≥0} (hst : s ≤ t) :
    IndepFun (fun ω ↦ poissonCountingProcess r t ω - poissonCountingProcess r s ω)
      (poissonCountingProcess r s) unitExpSeqLaw := by
  have hcomp := (indepFun_poissonCountingProcess_sub_history r hst).comp measurable_id
    (measurable_pi_apply (⟨s, le_rfl⟩ : Set.Iic s))
  exact hcomp.congr (ae_of_all _ fun _ ↦ rfl) (ae_of_all _ fun _ ↦ rfl)

/-- Almost surely under `unitExpSeqLaw`, the unit-rate counting process coincides at all times
with the $(0, t]$-mass of the canonical renewal arrival random measure. -/
theorem ae_poissonCountingProcess_eq_renewalArrivalMeasure :
    ∀ᵐ ω ∂unitExpSeqLaw, ∀ t : ℝ≥0,
      (poissonCountingProcess 1 t ω : ℝ≥0∞) =
        renewalArrivalMeasure (fun n (w : ℕ → ℝ≥0) ↦ w n) ω (Set.Ioc 0 t) := by
  filter_upwards [ae_renewalArrivalMeasure_Ioc_eq_of_expMeasure (r := (1 : ℝ≥0))
    iIndepFun_eval_unitExpSeqLaw hasLaw_coe_eval_unitExpSeqLaw,
    ae_renewalCountNat_zero_eq_zero_unitExpSeqLaw] with ω hω h0 t
  simp [poissonCountingProcess_def, h0, hω t]

end PoissonCountingProcess

/-! ### Non-vacuity and separation witnesses -/

section Witnesses

/-- Concrete nontrivial positive witness: the compound Poisson semigroup with unit jump intensity
$\delta_1$ on $\mathbb{Z}$ is a convolution semigroup. -/
theorem isConvSemigroup_compoundPoissonSemigroup_dirac_one_int :
    IsConvSemigroup (compoundPoissonSemigroup (Measure.dirac (1 : ℤ))) :=
  isConvSemigroup_compoundPoissonSemigroup (Measure.dirac (1 : ℤ))

/-- Existence of a nontrivial convolution semigroup on $\mathbb{Z}$ whose time-$1$ marginal is not
$\delta_0$. -/
theorem exists_isConvSemigroup_int :
    ∃ P : ℝ≥0 → Measure ℤ, IsConvSemigroup P ∧ P 1 ≠ Measure.dirac 0 := by
  refine ⟨compoundPoissonSemigroup (Measure.dirac (1 : ℤ)),
    isConvSemigroup_compoundPoissonSemigroup_dirac_one_int, fun h ↦ ?_⟩
  have h1 := congrArg (fun μ : Measure ℤ ↦ μ {1}) h
  rw [compoundPoissonSemigroup_apply_eq_tsum] at h1
  have hdirac : (Measure.dirac (0 : ℤ)) {1} = 0 := by simp
  rw [hdirac] at h1
  set F : ℕ → ℝ≥0∞ := fun n ↦
    ENNReal.ofReal (Real.exp (-((Measure.dirac (1 : ℤ)).real Set.univ * (1 : ℝ≥0))) *
      ((Measure.dirac (1 : ℤ)).real Set.univ * (1 : ℝ≥0)) ^ n / (n ! : ℝ)) *
      (ProbabilityTheory.cond (Measure.dirac (1 : ℤ)) Set.univ).convolutionPower n {1}
  have hpos : (0 : ℝ≥0∞) < F 1 := by
    have hcond : ProbabilityTheory.cond (Measure.dirac (1 : ℤ)) Set.univ = Measure.dirac 1 := by
      simp [ProbabilityTheory.cond]
    simp only [F, hcond, Measure.convolutionPower_one]
    simp [Real.exp_pos]
  exact (hpos.trans_le (le_tsum F 1)).ne' h1

/-- Concrete negative witness: the constant family $t \mapsto \delta_1$ on $\mathbb{Z}$ fails to
be a convolution semigroup. -/
theorem not_isConvSemigroup_const_dirac_one_int :
    ¬ IsConvSemigroup (fun _ : ℝ≥0 ↦ Measure.dirac (1 : ℤ)) := by
  intro h
  have h0 := congrArg (fun μ : Measure ℤ ↦ μ {1}) h.zero
  simp at h0

/-- Existence of a family of probability measures on $\mathbb{Z}$ that is not a convolution
semigroup. -/
theorem exists_not_isConvSemigroup_int :
    ∃ P : ℝ≥0 → Measure ℤ, ¬ IsConvSemigroup P :=
  ⟨fun _ ↦ Measure.dirac (1 : ℤ), not_isConvSemigroup_const_dirac_one_int⟩

/-- Concrete nontriviality witness for the compound Poisson generator on $\mathbb{Z}$: at the parity
indicator, `compoundPoissonGenerator (Measure.dirac 1)` evaluates to $-1$. -/
theorem compoundPoissonGenerator_dirac_one_int_ne_zero :
    compoundPoissonGenerator (Measure.dirac (1 : ℤ)) (fun n : ℤ ↦ if Even n then (1 : ℝ) else 0) 0 =
      -1 := by
  have hmeas : Measurable fun z : ℤ ↦
      (if Even (0 + z) then (1 : ℝ) else 0) - (if Even (0 : ℤ) then (1 : ℝ) else 0) :=
    measurable_of_countable _
  rw [compoundPoissonGenerator_apply, integral_dirac' _ 1 hmeas.stronglyMeasurable]
  norm_num

/-- Concrete positive witness for `unitExpSeqLaw` and `poissonCountingProcess 1`: the probability
that the unit-rate counting process equals $1$ at time $t = 1$ is $e^{-1} > 0$. -/
theorem unitExpSeqLaw_poissonCountingProcess_one_eq_one :
    unitExpSeqLaw {ω | poissonCountingProcess 1 1 ω = 1} = ENNReal.ofReal (Real.exp (-1)) := by
  have hlaw := hasLaw_poissonCountingProcess 1 1
  have hpre : {ω | poissonCountingProcess 1 1 ω = 1} =
      (poissonCountingProcess 1 1) ⁻¹' {1} := rfl
  rw [hpre, ← Measure.map_apply (measurable_poissonCountingProcess 1 1) (measurableSet_singleton 1),
    hlaw.map_eq]
  simp [poissonMeasure_singleton]

end Witnesses

end ProbabilityTheory
