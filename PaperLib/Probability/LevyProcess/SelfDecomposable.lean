module

public import PaperLib.Analysis.Distribution.OneDimDistribution
public import PaperLib.Probability.LevyProcess.LevyKhintchineDecomp
public import PaperLib.Probability.LevyProcess.TemperedStable

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Probability.Distributions.Gamma.CharFun

/-!
# Self-Decomposable Distributions on $\mathbb{R}$ and Sato's $a$-Remainder Triplets

One-dimensional self-decomposable probability measures, $a$-remainder factorizations, the
unit-ball truncation Lévy–Khintchine bridge to `LevyTriplet 1`, Sato's general $a$-remainder
Lévy triplet theorem, and concrete positive and negative witnesses.

1. **$a$-remainders and self-decomposability** (`IsARemainder`, `IsSelfDecomposable`):
   characteristic-function characterization (`isARemainder_iff_charFun`), uniqueness of
   $a$-remainders under nonvanishing characteristic functions (`isARemainder_unique`,
   `isARemainder_unique_of_isInfinitelyDivisible`), closure under convolution
   (`isSelfDecomposable_conv`), scaling, shifts, and Dirac masses (`isSelfDecomposable_dirac`).
2. **One-dimensional unit-ball triplets & `LevyTriplet 1` bridge** (`IsSatoKFunction`,
   `satoLevyDensity`, `satoLevyMeasure`, `realUnitBallLevyIntegrand`, `realUnitBallCharExp`,
   `realUnitBallLevyMeasure`, `pureJumpLevyMeasure`): integrability, infinite divisibility,
   characteristic function formula `charFun_realUnitBallLevyMeasure`, finite-variation
   specialization `pureJumpLevyMeasure`, additivity, compound Poisson identification, and Dirac
   specialization.
3. **General $a$-remainder Lévy triplet theorem** (`aRemainderK`, `aRemainderLevyDensity`,
   `aRemainderLevyMeasure`, `aRemainderSigma`, `aRemainderDrift`): nonnegativity, Lévy measure
   preservation, `realUnitBallCharExp_aRemainder`, `isARemainder_realUnitBallLevyMeasure_sato`,
   `isSelfDecomposable_realUnitBallLevyMeasure_sato`, and the finite-variation zero-drift
   specialization `isARemainder_pureJumpLevyMeasure_sato`.
4. **Concrete positive and negative witnesses**: Gamma laws (`gammaMeasure c β`) are
   self-decomposable via `gammaSatoK`, exponential laws admit explicit Dirac–exponential mixture
   $a$-remainders (`isARemainder_gammaMeasure_one`), and the symmetric Bernoulli law on $\{0, 1\}$
   is not self-decomposable (`not_isSelfDecomposable_symmBernoulli`).

## Main declarations

* `ProbabilityTheory.IsARemainder`, `ProbabilityTheory.isARemainder_def`,
  `ProbabilityTheory.isARemainder_iff`, `ProbabilityTheory.IsARemainder.charFun_eq`,
  `ProbabilityTheory.isARemainder_iff_charFun`, `ProbabilityTheory.isARemainder_unique`,
  `ProbabilityTheory.isARemainder_unique_of_isInfinitelyDivisible`.
* `ProbabilityTheory.IsSelfDecomposable`, `ProbabilityTheory.isSelfDecomposable_def`,
  `ProbabilityTheory.isSelfDecomposable_iff`,
  `ProbabilityTheory.isSelfDecomposable_conv`, `ProbabilityTheory.isSelfDecomposable_dirac`.
* `ProbabilityTheory.satoLevyDensity`, `ProbabilityTheory.satoLevyMeasure`,
  `ProbabilityTheory.IsSatoKFunction`, `ProbabilityTheory.realUnitBallLevyIntegrand`,
  `ProbabilityTheory.realUnitBallCharExp`, `ProbabilityTheory.realUnitBallLevyMeasure`,
  `ProbabilityTheory.charFun_realUnitBallLevyMeasure`, `ProbabilityTheory.pureJumpLevyMeasure`,
  `ProbabilityTheory.charFun_pureJumpLevyMeasure`, `ProbabilityTheory.pureJumpLevyMeasure_add`,
  `ProbabilityTheory.pureJumpLevyMeasure_smul_eq_compoundPoisson`,
  `ProbabilityTheory.pureJumpLevyMeasure_dirac`.
* `ProbabilityTheory.aRemainderK`, `ProbabilityTheory.aRemainderLevyDensity`,
  `ProbabilityTheory.aRemainderLevyMeasure`, `ProbabilityTheory.aRemainderSigma`,
  `ProbabilityTheory.aRemainderDrift`, `ProbabilityTheory.realUnitBallCharExp_aRemainder`,
  `ProbabilityTheory.isARemainder_realUnitBallLevyMeasure_sato`,
  `ProbabilityTheory.isSelfDecomposable_realUnitBallLevyMeasure_sato`,
  `ProbabilityTheory.isARemainder_pureJumpLevyMeasure_sato`.
* `ProbabilityTheory.gammaSatoK`, `ProbabilityTheory.isSatoKFunction_gammaSatoK`,
  `ProbabilityTheory.isSelfDecomposable_gammaMeasure`,
  `ProbabilityTheory.isARemainder_gammaMeasure_one`,
  `ProbabilityTheory.not_isSelfDecomposable_symmBernoulli`.

## References

* Nicola Cufaro Petroni, Piergiacomo Sabino, *Tempered stable distributions and finite variation
  Ornstein-Uhlenbeck processes*, arXiv:2011.09147 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory Real RealInnerProductSpace Topology

namespace ProbabilityTheory

open PaperLib.ProbabilityTheory
  (gammaLevyDensity_of_nonpos gammaLevyDensity_of_pos gammaLevyMeasure gammaLevyMeasure_def
    isSubordinatorLevyMeasure_gammaLevyMeasure)

/-! ### One-dimensional self-decomposable laws and $a$-remainders -/

section SelfDecomposableDefs

/-- A probability measure `μa` on `ℝ` is an **$a$-remainder** of a probability measure `μ` if
`μ = (μ.map (a * ·)) ∗ μa`. -/
def IsARemainder (μ μa : Measure ℝ) (a : ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ IsProbabilityMeasure μa ∧ μ = (μ.map (a * ·)) ∗ μa

/-- Definitional unfolding of `ProbabilityTheory.IsARemainder`. -/
theorem isARemainder_def (μ μa : Measure ℝ) (a : ℝ) :
    IsARemainder μ μa a ↔
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure μa ∧ μ = (μ.map (a * ·)) ∗ μa := Iff.rfl

@[simp, grind =]
theorem isARemainder_iff (μ μa : Measure ℝ) (a : ℝ) :
    IsARemainder μ μa a ↔
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure μa ∧ μ = (μ.map (a * ·)) ∗ μa := Iff.rfl

/-- If `μa` is an $a$-remainder of `μ`, then `μ` is a probability measure. -/
theorem IsARemainder.isProbabilityMeasure {μ μa : Measure ℝ} {a : ℝ}
    (h : IsARemainder μ μa a) : IsProbabilityMeasure μ := h.1

/-- If `μa` is an $a$-remainder of `μ`, then `μa` is a probability measure. -/
theorem IsARemainder.isProbabilityMeasure_remainder {μ μa : Measure ℝ} {a : ℝ}
    (h : IsARemainder μ μa a) : IsProbabilityMeasure μa := h.2.1

/-- The defining convolution factorization `μ = (μ.map (a * ·)) ∗ μa`. -/
theorem IsARemainder.eq_conv {μ μa : Measure ℝ} {a : ℝ}
    (h : IsARemainder μ μa a) : μ = (μ.map (a * ·)) ∗ μa := h.2.2

/-- Characteristic-function factorization for an $a$-remainder:
`charFun μ u = charFun μ (a * u) * charFun μa u`. -/
theorem IsARemainder.charFun_eq {μ μa : Measure ℝ} {a : ℝ} (h : IsARemainder μ μa a) (u : ℝ) :
    charFun μ u = charFun μ (a * u) * charFun μa u := by
  let := h.isProbabilityMeasure
  let := h.isProbabilityMeasure_remainder
  let : IsProbabilityMeasure (μ.map (a * ·)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_const_mul a).aemeasurable).mpr inferInstance
  conv_lhs => rw [h.eq_conv]
  rw [charFun_conv, charFun_map_mul]

/-- Characterization of `IsARemainder` via characteristic functions for probability measures. -/
theorem isARemainder_iff_charFun {μ μa : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure μa] (a : ℝ) :
    IsARemainder μ μa a ↔ ∀ u : ℝ, charFun μ u = charFun μ (a * u) * charFun μa u := by
  refine ⟨fun h u ↦ h.charFun_eq u, fun h ↦ ⟨inferInstance, inferInstance, ?_⟩⟩
  let : IsProbabilityMeasure (μ.map (a * ·)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_const_mul a).aemeasurable).mpr inferInstance
  refine Measure.ext_of_charFun (funext fun u ↦ ?_)
  rw [charFun_conv, charFun_map_mul, h u]

/-- Uniqueness of the $a$-remainder when the characteristic function of `μ` never vanishes. -/
theorem isARemainder_unique {μ μ₁ μ₂ : Measure ℝ} (hne : ∀ u : ℝ, charFun μ u ≠ 0)
    {a : ℝ} (h₁ : IsARemainder μ μ₁ a) (h₂ : IsARemainder μ μ₂ a) : μ₁ = μ₂ := by
  let := h₁.isProbabilityMeasure_remainder
  let := h₂.isProbabilityMeasure_remainder
  refine Measure.ext_of_charFun (funext fun u ↦ ?_)
  have h12 : charFun μ (a * u) * charFun μ₁ u = charFun μ (a * u) * charFun μ₂ u := by
    rw [← h₁.charFun_eq u, ← h₂.charFun_eq u]
  exact mul_left_cancel₀ (hne (a * u)) h12

/-- Convolution preserves $a$-remainders. -/
theorem IsARemainder.conv {μ₁ μ₂ ν₁ ν₂ : Measure ℝ} {a : ℝ}
    (h₁ : IsARemainder μ₁ ν₁ a) (h₂ : IsARemainder μ₂ ν₂ a) :
    IsARemainder (μ₁ ∗ μ₂) (ν₁ ∗ ν₂) a := by
  let := h₁.isProbabilityMeasure
  let := h₁.isProbabilityMeasure_remainder
  let := h₂.isProbabilityMeasure
  let := h₂.isProbabilityMeasure_remainder
  rw [isARemainder_iff_charFun]
  intro u
  rw [charFun_conv, charFun_conv, charFun_conv, h₁.charFun_eq u, h₂.charFun_eq u]
  ring

/-- Rescaling a measure and its $a$-remainder by a real constant preserves the $a$-remainder
relation. -/
theorem IsARemainder.map_const_mul {μ μa : Measure ℝ} {a : ℝ} (h : IsARemainder μ μa a)
    (c : ℝ) : IsARemainder (μ.map (c * ·)) (μa.map (c * ·)) a := by
  let := h.isProbabilityMeasure
  let := h.isProbabilityMeasure_remainder
  let : IsProbabilityMeasure (μ.map (c * ·)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_const_mul c).aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure (μa.map (c * ·)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_const_mul c).aemeasurable).mpr inferInstance
  rw [isARemainder_iff_charFun]
  intro u
  rw [charFun_map_mul, charFun_map_mul, charFun_map_mul,
    show c * (a * u) = a * (c * u) by ring, h.charFun_eq]

/-- Every Dirac mass `Measure.dirac c` has explicit $a$-remainder `Measure.dirac ((1 - a) * c)`. -/
theorem isARemainder_dirac (c a : ℝ) :
    IsARemainder (Measure.dirac c) (Measure.dirac ((1 - a) * c)) a := by
  rw [isARemainder_iff_charFun]
  intro u
  rw [charFun_dirac, charFun_dirac, charFun_dirac, ← Complex.exp_add]
  congr 1
  simp only [RCLike.inner_apply, conj_trivial]
  push_cast
  ring

/-- A probability measure `μ` on `ℝ` is **self-decomposable** (class $L$) if for every
`a ∈ (0, 1)` it admits an $a$-remainder `μa`. -/
def IsSelfDecomposable (μ : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ a : ℝ, 0 < a → a < 1 → ∃ μa : Measure ℝ, IsARemainder μ μa a

/-- Definitional unfolding of `ProbabilityTheory.IsSelfDecomposable`. -/
theorem isSelfDecomposable_def (μ : Measure ℝ) :
    IsSelfDecomposable μ ↔
      IsProbabilityMeasure μ ∧
        ∀ a : ℝ, 0 < a → a < 1 → ∃ μa : Measure ℝ, IsARemainder μ μa a := Iff.rfl

@[simp, grind =]
theorem isSelfDecomposable_iff (μ : Measure ℝ) :
    IsSelfDecomposable μ ↔
      IsProbabilityMeasure μ ∧
        ∀ a : ℝ, 0 < a → a < 1 → ∃ μa : Measure ℝ, IsARemainder μ μa a := Iff.rfl

/-- Every self-decomposable measure is a probability measure. -/
theorem IsSelfDecomposable.isProbabilityMeasure {μ : Measure ℝ}
    (h : IsSelfDecomposable μ) : IsProbabilityMeasure μ := h.1

/-- Existence of an $a$-remainder for any `a ∈ (0, 1)`. -/
theorem IsSelfDecomposable.exists_aRemainder {μ : Measure ℝ} (h : IsSelfDecomposable μ)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) : ∃ μa : Measure ℝ, IsARemainder μ μa a := h.2 a ha0 ha1

/-- The convolution of two self-decomposable probability measures is self-decomposable. -/
theorem isSelfDecomposable_conv {μ₁ μ₂ : Measure ℝ}
    (h₁ : IsSelfDecomposable μ₁) (h₂ : IsSelfDecomposable μ₂) :
    IsSelfDecomposable (μ₁ ∗ μ₂) := by
  let := h₁.isProbabilityMeasure
  let := h₂.isProbabilityMeasure
  refine ⟨inferInstance, fun a ha0 ha1 ↦ ?_⟩
  obtain ⟨ν₁, hν₁⟩ := h₁.exists_aRemainder ha0 ha1
  obtain ⟨ν₂, hν₂⟩ := h₂.exists_aRemainder ha0 ha1
  exact ⟨ν₁ ∗ ν₂, hν₁.conv hν₂⟩

/-- Every Dirac mass on `ℝ` is self-decomposable. -/
theorem isSelfDecomposable_dirac (c : ℝ) : IsSelfDecomposable (Measure.dirac c) :=
  ⟨inferInstance, fun a _ _ ↦ ⟨Measure.dirac ((1 - a) * c), isARemainder_dirac c a⟩⟩

/-- Scaling a self-decomposable measure by a real constant preserves self-decomposability. -/
theorem IsSelfDecomposable.map_const_mul {μ : Measure ℝ} (h : IsSelfDecomposable μ) (c : ℝ) :
    IsSelfDecomposable (μ.map (c * ·)) := by
  let := h.isProbabilityMeasure
  refine ⟨(Measure.isProbabilityMeasure_map_iff (measurable_const_mul c).aemeasurable).mpr
    inferInstance, fun a ha0 ha1 ↦ ?_⟩
  obtain ⟨μa, hμa⟩ := h.exists_aRemainder ha0 ha1
  exact ⟨μa.map (c * ·), hμa.map_const_mul c⟩

/-- Translating a self-decomposable measure by a deterministic constant preserves
self-decomposability. -/
theorem IsSelfDecomposable.add_const {μ : Measure ℝ} (h : IsSelfDecomposable μ) (c : ℝ) :
    IsSelfDecomposable (μ.map (· + c)) := by
  let := h.isProbabilityMeasure
  rw [← Measure.conv_dirac]
  exact isSelfDecomposable_conv h (isSelfDecomposable_dirac c)

end SelfDecomposableDefs

/-! ### Real unit-ball Lévy–Khintchine triplets and bridge to `LevyTriplet 1` -/

section RealUnitBallTriplet

private lemma inner_finOneEquivReal_symm (x y : ℝ) :
    ⟪EuclideanSpace.finOneEquivReal.symm x, EuclideanSpace.finOneEquivReal.symm y⟫ = x * y := by
  rw [PiLp.inner_apply]
  simp [mul_comm]

private lemma inner_symm_finOneEquivReal (z : EuclideanSpace ℝ (Fin 1)) (u : ℝ) :
    ⟪z, EuclideanSpace.finOneEquivReal.symm u⟫ = EuclideanSpace.finOneEquivReal z * u := by
  rw [PiLp.inner_apply]
  simp [mul_comm]

/-- Nonvanishing of the characteristic function of any infinitely divisible measure on `ℝ`. -/
theorem IsInfinitelyDivisible.charFun_ne_zero_real {μ : Measure ℝ}
    (hμ : IsInfinitelyDivisible μ) (u : ℝ) : charFun μ u ≠ 0 := by
  have h1 : IsInfinitelyDivisible (μ.map EuclideanSpace.finOneEquivReal.symm) :=
    hμ.map EuclideanSpace.finOneEquivReal.symm.toLinearMap.toAddMonoidHom
      EuclideanSpace.finOneEquivReal.symm.continuous.measurable
  have hne := h1.charFun_ne_zero (EuclideanSpace.finOneEquivReal.symm u)
  intro h0
  apply hne
  rw [charFun_apply,
    integral_map EuclideanSpace.finOneEquivReal.symm.continuous.measurable.aemeasurable
      (by fun_prop)]
  have heq : (∫ x, Complex.exp ((⟪EuclideanSpace.finOneEquivReal.symm x,
      EuclideanSpace.finOneEquivReal.symm u⟫ : ℂ) * Complex.I) ∂μ) = charFun μ u := by
    rw [charFun_apply_real]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [inner_finOneEquivReal_symm]
    congr 2; push_cast; ring
  rwa [heq]

/-- Uniqueness of the $a$-remainder of an infinitely divisible measure on `ℝ`. -/
theorem isARemainder_unique_of_isInfinitelyDivisible {μ μ₁ μ₂ : Measure ℝ}
    (hid : IsInfinitelyDivisible μ) {a : ℝ}
    (h₁ : IsARemainder μ μ₁ a) (h₂ : IsARemainder μ μ₂ a) : μ₁ = μ₂ :=
  isARemainder_unique hid.charFun_ne_zero_real h₁ h₂

/-- Sato's canonical Lévy density `k x / |x|` associated with a $k$-function `k : ℝ → ℝ`. -/
def satoLevyDensity (k : ℝ → ℝ) (x : ℝ) : ℝ := k x / |x|

/-- Definitional unfolding of `ProbabilityTheory.satoLevyDensity`. -/
theorem satoLevyDensity_def (k : ℝ → ℝ) (x : ℝ) :
    satoLevyDensity k x = k x / |x| := rfl

@[simp, grind =]
theorem satoLevyDensity_zero (k : ℝ → ℝ) : satoLevyDensity k 0 = 0 := by
  simp [satoLevyDensity_def]

/-- Nonnegativity of `satoLevyDensity k` whenever `k` is nonnegative. -/
theorem satoLevyDensity_nonneg {k : ℝ → ℝ} (hk : ∀ x, 0 ≤ k x) (x : ℝ) :
    0 ≤ satoLevyDensity k x :=
  div_nonneg (hk x) (abs_nonneg x)

/-- Measurability of `satoLevyDensity k` when `k` is measurable. -/
@[fun_prop]
theorem measurable_satoLevyDensity {k : ℝ → ℝ} (hk : Measurable k) :
    Measurable (satoLevyDensity k) :=
  hk.div continuous_abs.measurable

/-- Sato's Lévy measure `volume.withDensity (fun x ↦ ENNReal.ofReal (k x / |x|))` on `ℝ`. -/
def satoLevyMeasure (k : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (satoLevyDensity k x)

/-- Definitional unfolding of `ProbabilityTheory.satoLevyMeasure`. -/
theorem satoLevyMeasure_def (k : ℝ → ℝ) :
    satoLevyMeasure k = volume.withDensity fun x ↦ ENNReal.ofReal (satoLevyDensity k x) := rfl

/-- Every `satoLevyMeasure k` is `σ`-finite. -/
instance instSigmaFiniteSatoLevyMeasure (k : ℝ → ℝ) : SigmaFinite (satoLevyMeasure k) :=
  SigmaFinite.withDensity_of_ne_top' fun _ ↦ ENNReal.ofReal_ne_top

/-- A function `k : ℝ → ℝ` is a **Sato $k$-function** if it is measurable, nonnegative, vanishes
at `0`, is increasing on `(-∞, 0)` and decreasing on `(0, ∞)`, and induces a Lévy measure
`k x / |x| dx`. -/
def IsSatoKFunction (k : ℝ → ℝ) : Prop :=
  Measurable k ∧ (∀ x, 0 ≤ k x) ∧ k 0 = 0 ∧ MonotoneOn k (Set.Iio 0) ∧
    AntitoneOn k (Set.Ioi 0) ∧ IsLevyMeasure (satoLevyMeasure k)

/-- Definitional unfolding of `ProbabilityTheory.IsSatoKFunction`. -/
theorem isSatoKFunction_def (k : ℝ → ℝ) :
    IsSatoKFunction k ↔
      Measurable k ∧ (∀ x, 0 ≤ k x) ∧ k 0 = 0 ∧ MonotoneOn k (Set.Iio 0) ∧
        AntitoneOn k (Set.Ioi 0) ∧ IsLevyMeasure (satoLevyMeasure k) := Iff.rfl

@[simp, grind =]
theorem isSatoKFunction_iff (k : ℝ → ℝ) :
    IsSatoKFunction k ↔
      Measurable k ∧ (∀ x, 0 ≤ k x) ∧ k 0 = 0 ∧ MonotoneOn k (Set.Iio 0) ∧
        AntitoneOn k (Set.Ioi 0) ∧ IsLevyMeasure (satoLevyMeasure k) := Iff.rfl

theorem IsSatoKFunction.measurable {k : ℝ → ℝ} (hk : IsSatoKFunction k) : Measurable k := hk.1

theorem IsSatoKFunction.nonneg {k : ℝ → ℝ} (hk : IsSatoKFunction k) (x : ℝ) : 0 ≤ k x := hk.2.1 x

theorem IsSatoKFunction.zero {k : ℝ → ℝ} (hk : IsSatoKFunction k) : k 0 = 0 := hk.2.2.1

theorem IsSatoKFunction.monotoneOn_Iio {k : ℝ → ℝ} (hk : IsSatoKFunction k) :
    MonotoneOn k (Set.Iio 0) := hk.2.2.2.1

theorem IsSatoKFunction.antitoneOn_Ioi {k : ℝ → ℝ} (hk : IsSatoKFunction k) :
    AntitoneOn k (Set.Ioi 0) := hk.2.2.2.2.1

theorem IsSatoKFunction.isLevyMeasure {k : ℝ → ℝ} (hk : IsSatoKFunction k) :
    IsLevyMeasure (satoLevyMeasure k) := hk.2.2.2.2.2

/-- Unit-ball indicator-truncated 1D Lévy–Khintchine integrand
`exp (i u x) - 1 - if |x| ≤ 1 then i u x else 0`. -/
def realUnitBallLevyIntegrand (u x : ℝ) : ℂ :=
  Complex.exp (Complex.I * u * x) - 1 - if |x| ≤ 1 then Complex.I * u * x else 0

/-- Definitional unfolding of `ProbabilityTheory.realUnitBallLevyIntegrand`. -/
theorem realUnitBallLevyIntegrand_def (u x : ℝ) :
    realUnitBallLevyIntegrand u x =
      Complex.exp (Complex.I * u * x) - 1 - if |x| ≤ 1 then Complex.I * u * x else 0 := rfl

@[simp, grind =]
theorem realUnitBallLevyIntegrand_zero_left (x : ℝ) : realUnitBallLevyIntegrand 0 x = 0 := by
  simp [realUnitBallLevyIntegrand_def]

@[simp, grind =]
theorem realUnitBallLevyIntegrand_zero_right (u : ℝ) : realUnitBallLevyIntegrand u 0 = 0 := by
  simp [realUnitBallLevyIntegrand_def]

private lemma norm_cexp_I_mul_sub_one_sub_le (θ : ℝ) :
    ‖Complex.exp (Complex.I * θ) - 1 - Complex.I * θ‖ ≤ θ ^ 2 := by
  have h1 : 1 - Real.cos θ ≤ θ ^ 2 / 2 := by
    have hcos := Real.cos_two_mul' (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at hcos
    have h2 : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]
    have hs := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x := θ / 2)) 2
    rw [sq_abs, sq_abs] at hs
    nlinarith
  have h2 : |Real.sin θ - θ| ≤ θ ^ 2 / 2 := by
    have hnonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ t - Real.sin t ∧ t - Real.sin t ≤ t ^ 2 / 2 := by
      intro t ht
      refine ⟨sub_nonneg.mpr (Real.sin_le ht), ?_⟩
      let g : ℝ → ℝ := fun s ↦ s ^ 2 / 2 - (s - Real.sin s)
      have hderiv (s : ℝ) : HasDerivAt g (s - (1 - Real.cos s)) s :=
        (by simpa using (hasDerivAt_pow 2 s).div_const (2 : ℝ) :
          HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) s s).sub
          ((hasDerivAt_id s).sub (Real.hasDerivAt_sin s))
      have hmono : MonotoneOn g (Set.Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (by fun_prop : Continuous g).continuousOn
        (fun s _ ↦ (hderiv s).differentiableAt.differentiableWithinAt) fun s hs ↦ by
          rw [(hderiv s).deriv]
          have hs0 : 0 ≤ s := interior_subset hs
          have hcos := Real.cos_two_mul' (s / 2)
          rw [show 2 * (s / 2) = s by ring] at hcos
          have hsin_sq : 1 - Real.cos s = 2 * Real.sin (s / 2) ^ 2 := by
            nlinarith [Real.sin_sq_add_cos_sq (s / 2)]
          have hsin_le : |Real.sin (s / 2)| ≤ s / 2 :=
            Real.abs_sin_le_abs.trans_eq (abs_of_nonneg (by linarith))
          nlinarith [Real.abs_sin_le_one (s / 2), sq_abs (Real.sin (s / 2)),
            abs_nonneg (Real.sin (s / 2))]
      have hg0 := hmono (Set.mem_Ici.mpr le_rfl) ht ht
      simp only [g, zero_pow two_ne_zero, zero_div, Real.sin_zero, sub_zero] at hg0
      linarith
    rcases le_total 0 θ with hθ | hθ
    · obtain ⟨ha, hb⟩ := hnonneg θ hθ
      rwa [abs_sub_comm, abs_of_nonneg ha]
    · obtain ⟨ha, hb⟩ := hnonneg (-θ) (neg_nonneg.mpr hθ)
      rw [show |Real.sin θ - θ| = |-θ - Real.sin (-θ)| by
        rw [Real.sin_neg]; congr 1; ring, abs_of_nonneg ha]
      simpa using hb
  have htri := Complex.norm_le_abs_re_add_abs_im (Complex.exp (Complex.I * θ) - 1 - Complex.I * θ)
  have hre : (Complex.exp (Complex.I * θ) - 1 - Complex.I * θ).re = Real.cos θ - 1 := by
    rw [Complex.sub_re, Complex.sub_re, mul_comm, Complex.exp_ofReal_mul_I_re]
    simp
  have him : (Complex.exp (Complex.I * θ) - 1 - Complex.I * θ).im = Real.sin θ - θ := by
    rw [Complex.sub_im, Complex.sub_im, mul_comm, Complex.exp_ofReal_mul_I_im]
    simp
  rw [hre, him, abs_sub_comm (Real.cos θ) 1, abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one θ))]
    at htri
  linarith

/-- Uniform domination bound for `realUnitBallLevyIntegrand`. -/
theorem norm_realUnitBallLevyIntegrand_le (u x : ℝ) :
    ‖realUnitBallLevyIntegrand u x‖ ≤ (2 + u ^ 2) * min (1 : ℝ) (x ^ 2) := by
  by_cases hx : |x| ≤ 1
  · have hsq : x ^ 2 ≤ 1 := by rw [← sq_abs x]; nlinarith [abs_nonneg x]
    rw [min_eq_right hsq, realUnitBallLevyIntegrand_def, ite_eq_left hx,
      show Complex.I * (u : ℂ) * (x : ℂ) = Complex.I * ((u * x : ℝ) : ℂ) by push_cast; ring]
    calc ‖Complex.exp (Complex.I * ((u * x : ℝ) : ℂ)) - 1 - Complex.I * ((u * x : ℝ) : ℂ)‖
        ≤ (u * x) ^ 2 := norm_cexp_I_mul_sub_one_sub_le (u * x)
      _ = u ^ 2 * x ^ 2 := by ring
      _ ≤ (2 + u ^ 2) * x ^ 2 := by nlinarith [sq_nonneg x]
  · have hgt : 1 < |x| := not_le.mp hx
    have hsq : 1 ≤ x ^ 2 := by rw [← sq_abs x]; nlinarith [abs_nonneg x]
    rw [min_eq_left hsq, mul_one, realUnitBallLevyIntegrand_def, ite_eq_right hx, sub_zero]
    have hexp : ‖Complex.exp (Complex.I * (u : ℂ) * (x : ℂ))‖ = 1 := by
      rw [show Complex.I * (u : ℂ) * (x : ℂ) = ((u * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    calc ‖Complex.exp (Complex.I * (u : ℂ) * (x : ℂ)) - 1‖
        ≤ ‖Complex.exp (Complex.I * (u : ℂ) * (x : ℂ))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [hexp, norm_one]; norm_num
      _ ≤ 2 + u ^ 2 := by linarith [sq_nonneg u]

/-- For every Lévy measure `ν` on `ℝ` and frequency `u : ℝ`, `realUnitBallLevyIntegrand u` is
`ν`-integrable. -/
theorem integrable_realUnitBallLevyIntegrand {ν : Measure ℝ} (hν : IsLevyMeasure ν) (u : ℝ) :
    Integrable (realUnitBallLevyIntegrand u) ν := by
  have hmeas : Measurable (realUnitBallLevyIntegrand u) := by
    unfold realUnitBallLevyIntegrand
    exact ((Complex.continuous_exp.measurable.comp (by fun_prop)).sub measurable_const).sub
      (Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
        (by fun_prop) measurable_const)
  refine (hν.integrable_min_one_norm_sq.const_mul (2 + u ^ 2)).mono' hmeas.aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  simpa only [Real.norm_eq_abs, sq_abs] using norm_realUnitBallLevyIntegrand_le u x

/-- One-dimensional unit-ball Lévy–Khintchine characteristic exponent
`i γ u - (1 / 2) σ² u² + ∫ (exp (i u x) - 1 - i u x 1_{|x|≤1}) dν(x)`. -/
def realUnitBallCharExp (γ σ : ℝ) (ν : Measure ℝ) (u : ℝ) : ℂ :=
  Complex.I * γ * u - ((1 / 2 : ℝ) * σ ^ 2 * u ^ 2 : ℝ) +
    ∫ x, realUnitBallLevyIntegrand u x ∂ν

/-- Definitional unfolding of `ProbabilityTheory.realUnitBallCharExp`. -/
theorem realUnitBallCharExp_def (γ σ : ℝ) (ν : Measure ℝ) (u : ℝ) :
    realUnitBallCharExp γ σ ν u =
      Complex.I * γ * u - ((1 / 2 : ℝ) * σ ^ 2 * u ^ 2 : ℝ) +
        ∫ x, realUnitBallLevyIntegrand u x ∂ν := rfl

@[simp, grind =]
theorem realUnitBallCharExp_zero (γ σ : ℝ) (ν : Measure ℝ) :
    realUnitBallCharExp γ σ ν 0 = 0 := by
  simp [realUnitBallCharExp_def]

/-- Pushing a real Lévy measure forward along `EuclideanSpace.finOneEquivReal.symm` yields a
`LevyTriplet 1` Lévy measure. -/
theorem isLevyMeasure_map_finOneEquivReal_symm {ν : Measure ℝ} (hν : IsLevyMeasure ν) :
    IsLevyMeasure (ν.map EuclideanSpace.finOneEquivReal.symm) := by
  refine ⟨?_, ?_⟩
  · rw [Measure.map_apply EuclideanSpace.finOneEquivReal.symm.continuous.measurable
      (measurableSet_singleton 0)]
    have hpre : EuclideanSpace.finOneEquivReal.symm ⁻¹' ({0} : Set (EuclideanSpace ℝ (Fin 1))) =
        {0} := by
      ext x; simp
    rw [hpre, hν.measure_singleton_zero]
  · rw [lintegral_map (by fun_prop) EuclideanSpace.finOneEquivReal.symm.continuous.measurable]
    simpa [EuclideanSpace.finOneEquivReal.symm.norm_map, Real.norm_eq_abs, sq_abs] using hν.2

private lemma integrable_smooth_sub_unitBall {ν : Measure ℝ} (hν : IsLevyMeasure ν) :
    Integrable (fun x : ℝ ↦ x / (1 + x ^ 2) - if |x| ≤ 1 then x else 0) ν := by
  have hmeas : Measurable fun x : ℝ ↦ x / (1 + x ^ 2) - if |x| ≤ 1 then x else 0 :=
    (by fun_prop : Measurable fun x : ℝ ↦ x / (1 + x ^ 2)).sub
      (Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
        measurable_id measurable_const)
  refine hν.integrable_min_one_norm_sq.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  have hden : 0 < 1 + x ^ 2 := by positivity
  simp only [Real.norm_eq_abs, sq_abs]
  by_cases hx : |x| ≤ 1
  · have hsq : x ^ 2 ≤ 1 := by rw [← sq_abs x]; nlinarith [abs_nonneg x]
    rw [ite_eq_left hx, min_eq_right (by simpa [sq_abs] using hsq),
      show x / (1 + x ^ 2) - x = -(x ^ 3 / (1 + x ^ 2)) by field_simp [hden.ne']; ring,
      abs_neg, abs_div, abs_of_pos hden, show |x ^ 3| = |x| * x ^ 2 by
        rw [abs_pow, pow_succ', sq_abs]]
    calc |x| * x ^ 2 / (1 + x ^ 2) ≤ |x| * x ^ 2 :=
          div_le_self (mul_nonneg (abs_nonneg x) (sq_nonneg x)) (by linarith [sq_nonneg x])
      _ ≤ 1 * x ^ 2 := mul_le_mul_of_nonneg_right hx (sq_nonneg x)
      _ = x ^ 2 := one_mul _
  · have hgt : 1 < |x| := not_le.mp hx
    have hsq : 1 ≤ x ^ 2 := by rw [← sq_abs x]; nlinarith [abs_nonneg x]
    rw [ite_eq_right hx, sub_zero, min_eq_left (by simpa [sq_abs] using hsq),
      abs_div, abs_of_pos hden, div_le_one hden]
    nlinarith [sq_nonneg (|x| - 1), sq_abs x]

/-- Canonical `LevyTriplet 1` corresponding to a 1D unit-ball triplet `(γ, σ, ν)`. -/
def realLevyTriplet (γ σ : ℝ) (ν : Measure ℝ) (hν : IsLevyMeasure ν) : LevyTriplet 1 where
  drift := EuclideanSpace.finOneEquivReal.symm
    (γ + ∫ x, (x / (1 + x ^ 2) - if |x| ≤ 1 then x else 0) ∂ν)
  cov := (σ ^ 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  cov_posSemidef := Matrix.PosSemidef.one.smul (sq_nonneg σ)
  levyMeasure := ν.map EuclideanSpace.finOneEquivReal.symm
  isLevyMeasure := isLevyMeasure_map_finOneEquivReal_symm hν

/-- Canonical infinitely divisible probability measure on `ℝ` associated with the unit-ball
truncation triplet `(γ, σ, ν)`, constructed via `LevyTriplet 1` and `levyKhintchineSemigroup`. -/
def realUnitBallLevyMeasure (γ σ : ℝ) (ν : Measure ℝ) (hν : IsLevyMeasure ν) : Measure ℝ :=
  (levyKhintchineSemigroup (realLevyTriplet γ σ ν hν) 1).map EuclideanSpace.finOneEquivReal

/-- Definitional unfolding of `ProbabilityTheory.realUnitBallLevyMeasure`. -/
theorem realUnitBallLevyMeasure_def (γ σ : ℝ) (ν : Measure ℝ) (hν : IsLevyMeasure ν) :
    realUnitBallLevyMeasure γ σ ν hν =
      (levyKhintchineSemigroup (realLevyTriplet γ σ ν hν) 1).map EuclideanSpace.finOneEquivReal :=
  rfl

/-- Every `realUnitBallLevyMeasure` is a probability measure. -/
instance instIsProbabilityMeasureRealUnitBallLevyMeasure (γ σ : ℝ) (ν : Measure ℝ)
    (hν : IsLevyMeasure ν) :
    IsProbabilityMeasure (realUnitBallLevyMeasure γ σ ν hν) := by
  rw [realUnitBallLevyMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff
    EuclideanSpace.finOneEquivReal.continuous.measurable.aemeasurable).mpr inferInstance

/-- Every `realUnitBallLevyMeasure` is infinitely divisible on `ℝ`. -/
theorem isInfinitelyDivisible_realUnitBallLevyMeasure (γ σ : ℝ) (ν : Measure ℝ)
    (hν : IsLevyMeasure ν) :
    IsInfinitelyDivisible (realUnitBallLevyMeasure γ σ ν hν) := by
  rw [realUnitBallLevyMeasure_def]
  exact (isInfinitelyDivisible_levyKhintchineSemigroup (realLevyTriplet γ σ ν hν) 1).map
    EuclideanSpace.finOneEquivReal.toLinearMap.toAddMonoidHom
    EuclideanSpace.finOneEquivReal.continuous.measurable

/-- Characteristic function of `realUnitBallLevyMeasure`:
`charFun (realUnitBallLevyMeasure γ σ ν hν) u = exp (realUnitBallCharExp γ σ ν u)`. -/
theorem charFun_realUnitBallLevyMeasure (γ σ : ℝ) (ν : Measure ℝ) (hν : IsLevyMeasure ν) (u : ℝ) :
    charFun (realUnitBallLevyMeasure γ σ ν hν) u = Complex.exp (realUnitBallCharExp γ σ ν u) := by
  rw [realUnitBallLevyMeasure_def, charFun_apply_real,
    integral_map EuclideanSpace.finOneEquivReal.continuous.measurable.aemeasurable (by fun_prop)]
  have hchar : (∫ z : EuclideanSpace ℝ (Fin 1),
      Complex.exp ((u : ℂ) * (EuclideanSpace.finOneEquivReal z : ℂ) * Complex.I)
        ∂(levyKhintchineSemigroup (realLevyTriplet γ σ ν hν) 1)) =
      charFun (levyKhintchineSemigroup (realLevyTriplet γ σ ν hν) 1)
        (EuclideanSpace.finOneEquivReal.symm u) := by
    rw [charFun_apply]
    congr 1; ext z
    rw [inner_symm_finOneEquivReal]
    congr 2; push_cast; ring
  rw [hchar, charFun_levyKhintchineSemigroup, NNReal.coe_one, Complex.ofReal_one, one_mul,
    levyKhintchineExponent_def]
  congr 1
  simp only [realLevyTriplet]
  have hinner :
      (⟪EuclideanSpace.finOneEquivReal.symm
          (γ + ∫ x, (x / (1 + x ^ 2) - if |x| ≤ 1 then x else 0) ∂ν),
          EuclideanSpace.finOneEquivReal.symm u⟫ : ℂ) * Complex.I =
        Complex.I * (γ : ℂ) * u +
          ((∫ x, (x / (1 + x ^ 2) - if |x| ≤ 1 then x else 0) ∂ν : ℝ) : ℂ) *
            (Complex.I * u) := by
    rw [inner_finOneEquivReal_symm]; push_cast; ring
  have hquad : (EuclideanSpace.finOneEquivReal.symm u).ofLp ⬝ᵥ
      ((σ ^ 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).mulVec
        (EuclideanSpace.finOneEquivReal.symm u).ofLp =
      σ ^ 2 * u ^ 2 := by
    rw [dotProduct, Fin.sum_univ_one, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply,
      smul_eq_mul]
    have hu0 : (EuclideanSpace.finOneEquivReal.symm u).ofLp 0 = u := by
      change EuclideanSpace.finOneEquivReal (EuclideanSpace.finOneEquivReal.symm u) = u
      simp
    rw [hu0]
    ring
  have hint_diff : Integrable (fun x : ℝ ↦
      ((x / (1 + x ^ 2) - if |x| ≤ 1 then x else 0 : ℝ) : ℂ) * (Complex.I * u)) ν :=
    (integrable_smooth_sub_unitBall hν).ofReal.mul_const (Complex.I * u)
  have hcont_k : Continuous (levyKhintchineKernel (EuclideanSpace.finOneEquivReal.symm u)) := by
    rw [show levyKhintchineKernel (EuclideanSpace.finOneEquivReal.symm u) = fun z ↦
        Complex.exp ((⟪z, EuclideanSpace.finOneEquivReal.symm u⟫ : ℂ) * Complex.I) - 1 -
          (((⟪z, EuclideanSpace.finOneEquivReal.symm u⟫ / (1 + ‖z‖ ^ 2) : ℝ) : ℂ) * Complex.I) from
      funext (levyKhintchineKernel_def (EuclideanSpace.finOneEquivReal.symm u))]
    fun_prop (disch := intro z; exact (by positivity : (0 : ℝ) < 1 + ‖z‖ ^ 2).ne')
  have hint_kern : Integrable
      (fun x : ℝ ↦ levyKhintchineKernel (EuclideanSpace.finOneEquivReal.symm u)
        (EuclideanSpace.finOneEquivReal.symm x)) ν :=
    (integrable_map_measure hcont_k.aestronglyMeasurable
      EuclideanSpace.finOneEquivReal.symm.continuous.measurable.aemeasurable).mp
      (integrable_levyKhintchineKernel (isLevyMeasure_map_finOneEquivReal_symm hν)
        (EuclideanSpace.finOneEquivReal.symm u))
  have hjump : (∫ z, levyKhintchineKernel (EuclideanSpace.finOneEquivReal.symm u) z
        ∂(ν.map EuclideanSpace.finOneEquivReal.symm)) =
      ∫ x, levyKhintchineKernel (EuclideanSpace.finOneEquivReal.symm u)
        (EuclideanSpace.finOneEquivReal.symm x) ∂ν :=
    integral_map EuclideanSpace.finOneEquivReal.symm.continuous.measurable.aemeasurable
      hcont_k.aestronglyMeasurable
  have hcomb : ((∫ x, (x / (1 + x ^ 2) - if |x| ≤ 1 then x else 0) ∂ν : ℝ) : ℂ) *
      (Complex.I * u) +
      ∫ x, levyKhintchineKernel (EuclideanSpace.finOneEquivReal.symm u)
        (EuclideanSpace.finOneEquivReal.symm x) ∂ν =
      ∫ x, realUnitBallLevyIntegrand u x ∂ν := by
    rw [← integral_complex_ofReal, ← integral_mul_const, ← integral_add hint_diff hint_kern]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [levyKhintchineKernel_def, realUnitBallLevyIntegrand_def, inner_finOneEquivReal_symm,
      EuclideanSpace.finOneEquivReal.symm.norm_map, Real.norm_eq_abs, sq_abs,
      show ((x * u : ℝ) : ℂ) * Complex.I = Complex.I * u * x by push_cast; ring]
    by_cases hx : |x| ≤ 1
    · rw [ite_eq_left hx, ite_eq_left hx]; push_cast; ring
    · rw [ite_eq_right hx, ite_eq_right hx]; push_cast; ring
  rw [hinner, hquad, hjump, realUnitBallCharExp_def]
  have hhalf : ((1 / 2 * (σ ^ 2 * u ^ 2) : ℝ) : ℂ) =
      ((1 / 2 * σ ^ 2 * u ^ 2 : ℝ) : ℂ) := by ring_nf
  rw [hhalf]
  linear_combination hcomb

private lemma integrable_trunc_id_of_isFiniteVariation {ν : Measure ℝ}
    (hν : IsFiniteVariationLevyMeasure ν) :
    Integrable (fun x : ℝ ↦ if |x| ≤ 1 then x else 0) ν := by
  have hmeas : Measurable fun x : ℝ ↦ if |x| ≤ 1 then x else 0 :=
    Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
      measurable_id measurable_const
  have hmin : Integrable (fun x : ℝ ↦ min |x| 1) ν :=
    ⟨by fun_prop, (lintegral_mono fun x ↦ by
      rw [Real.eNorm_eq_ofReal (le_min (abs_nonneg x) zero_le_one), Real.norm_eq_abs]).trans_lt
      hν.2⟩
  refine hmin.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  by_cases hx : |x| ≤ 1
  · simp [hx]
  · simp [hx, le_min (abs_nonneg x) zero_le_one]

/-- Finite-variation specialization: when `σ = 0` and `IsFiniteVariationLevyMeasure ν`, adjusting
the drift by `∫ x in Icc (-1) 1, x ∂ν` produces the pure-jump characteristic function
`pureJumpCharFun ν γ₀ 1 u`. -/
theorem realUnitBallLevyMeasure_eq_of_isFiniteVariation (γ₀ : ℝ) {ν : Measure ℝ}
    (hν : IsFiniteVariationLevyMeasure ν) (u : ℝ) :
    charFun (realUnitBallLevyMeasure (γ₀ + ∫ x in Set.Icc (-1) 1, x ∂ν) 0 ν hν.1) u =
      pureJumpCharFun ν γ₀ 1 u := by
  rw [charFun_realUnitBallLevyMeasure, pureJumpCharFun_def, pureJumpCharExp_def,
    realUnitBallCharExp_def]
  congr 1
  have hIcc : (∫ x in Set.Icc (-1) 1, x ∂ν) = ∫ x, (if |x| ≤ 1 then x else 0) ∂ν := by
    rw [← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    by_cases hx : |x| ≤ 1
    · rw [Set.indicator_of_mem (abs_le.mp hx), ite_eq_left hx]
    · rw [Set.indicator_of_notMem (mt abs_le.mpr hx), ite_eq_right hx]
  have hint1 : Integrable (fun x : ℝ ↦ Complex.exp (Complex.I * u * x) - 1) ν :=
    integrable_cexp_sub_one_of_isFiniteVariation hν u
  have hint2 : Integrable (fun x : ℝ ↦ if |x| ≤ 1 then Complex.I * u * x else 0) ν := by
    have h2' : Integrable (fun x : ℝ ↦ Complex.I * u * ((if |x| ≤ 1 then x else 0 : ℝ) : ℂ)) ν :=
      (integrable_trunc_id_of_isFiniteVariation hν).ofReal.const_mul (Complex.I * u)
    refine h2'.congr (ae_of_all _ fun x ↦ ?_)
    by_cases hx : |x| ≤ 1 <;> simp [hx]
  have hsub : (∫ x, realUnitBallLevyIntegrand u x ∂ν) =
      (∫ x, (Complex.exp (Complex.I * u * x) - 1) ∂ν) -
        Complex.I * u * ((∫ x, (if |x| ≤ 1 then x else 0) ∂ν : ℝ) : ℂ) := by
    rw [show (fun x : ℝ ↦ realUnitBallLevyIntegrand u x) = fun x : ℝ ↦
        (Complex.exp (Complex.I * u * x) - 1) - (if |x| ≤ 1 then Complex.I * u * x else 0) from
      funext (realUnitBallLevyIntegrand_def u), integral_sub hint1 hint2]
    congr 1
    rw [← integral_complex_ofReal, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    by_cases hx : |x| ≤ 1 <;> simp [hx]
  rw [hsub, hIcc]
  push_cast; ring

/-- Canonical pure-jump infinitely divisible law on `ℝ` with drift `γ₀` and finite-variation Lévy
measure `ν`. -/
def pureJumpLevyMeasure (γ₀ : ℝ) (ν : Measure ℝ) (hν : IsFiniteVariationLevyMeasure ν) :
    Measure ℝ :=
  realUnitBallLevyMeasure (γ₀ + ∫ x in Set.Icc (-1) 1, x ∂ν) 0 ν hν.1

/-- Definitional unfolding of `ProbabilityTheory.pureJumpLevyMeasure`. -/
theorem pureJumpLevyMeasure_def (γ₀ : ℝ) (ν : Measure ℝ) (hν : IsFiniteVariationLevyMeasure ν) :
    pureJumpLevyMeasure γ₀ ν hν =
      realUnitBallLevyMeasure (γ₀ + ∫ x in Set.Icc (-1) 1, x ∂ν) 0 ν hν.1 := rfl

/-- Every `pureJumpLevyMeasure` is a probability measure. -/
instance instIsProbabilityMeasurePureJumpLevyMeasure (γ₀ : ℝ) (ν : Measure ℝ)
    (hν : IsFiniteVariationLevyMeasure ν) :
    IsProbabilityMeasure (pureJumpLevyMeasure γ₀ ν hν) := by
  rw [pureJumpLevyMeasure_def]
  infer_instance

/-- Every `pureJumpLevyMeasure` is infinitely divisible. -/
theorem isInfinitelyDivisible_pureJumpLevyMeasure (γ₀ : ℝ) (ν : Measure ℝ)
    (hν : IsFiniteVariationLevyMeasure ν) :
    IsInfinitelyDivisible (pureJumpLevyMeasure γ₀ ν hν) := by
  rw [pureJumpLevyMeasure_def]
  exact isInfinitelyDivisible_realUnitBallLevyMeasure _ _ _ _

/-- Characteristic function of `pureJumpLevyMeasure`:
`charFun (pureJumpLevyMeasure γ₀ ν hν) u = pureJumpCharFun ν γ₀ 1 u`. -/
theorem charFun_pureJumpLevyMeasure (γ₀ : ℝ) (ν : Measure ℝ)
    (hν : IsFiniteVariationLevyMeasure ν) (u : ℝ) :
    charFun (pureJumpLevyMeasure γ₀ ν hν) u = pureJumpCharFun ν γ₀ 1 u := by
  rw [pureJumpLevyMeasure_def]
  exact realUnitBallLevyMeasure_eq_of_isFiniteVariation γ₀ hν u

/-- Superposition of finite-variation Lévy measures corresponds to convolution of their
`pureJumpLevyMeasure` laws. -/
theorem pureJumpLevyMeasure_add {γ₁ γ₂ : ℝ} {ν₁ ν₂ : Measure ℝ}
    (h₁ : IsFiniteVariationLevyMeasure ν₁) (h₂ : IsFiniteVariationLevyMeasure ν₂) :
    pureJumpLevyMeasure (γ₁ + γ₂) (ν₁ + ν₂) (isFiniteVariationLevyMeasure_add h₁ h₂) =
      pureJumpLevyMeasure γ₁ ν₁ h₁ ∗ pureJumpLevyMeasure γ₂ ν₂ h₂ := by
  refine Measure.ext_of_charFun (funext fun u ↦ ?_)
  rw [charFun_conv, charFun_pureJumpLevyMeasure, charFun_pureJumpLevyMeasure,
    charFun_pureJumpLevyMeasure, pureJumpCharFun_def, pureJumpCharFun_def, pureJumpCharFun_def,
    Complex.ofReal_one, one_mul, one_mul, one_mul, pureJumpCharExp_add h₁ h₂, Complex.exp_add]

/-- Bridge between `pureJumpLevyMeasure` and `TauCeti.Probability.compoundPoissonMeasure` for
finite jump intensities. -/
theorem pureJumpLevyMeasure_smul_eq_compoundPoisson {lam : ℝ} (hlam : 0 ≤ lam) (μJ : Measure ℝ)
    [IsProbabilityMeasure μJ] (h0 : μJ {0} = 0) :
    pureJumpLevyMeasure 0 (ENNReal.ofReal lam • μJ) (isFiniteVariationLevyMeasure_smul h0) =
      TauCeti.Probability.compoundPoissonMeasure (Real.toNNReal lam) μJ := by
  refine Measure.ext_of_charFun (funext fun u ↦ ?_)
  rw [charFun_pureJumpLevyMeasure,
    ← one_mul lam, ← pureJumpCharFun_eq_charFun_compoundPoissonMeasure hlam zero_le_one μJ u,
    one_mul]

/-- The pure-jump law with zero Lévy measure and drift `γ₀` is the Dirac mass at `γ₀`. -/
theorem pureJumpLevyMeasure_dirac (γ₀ : ℝ) :
    pureJumpLevyMeasure γ₀ 0 isFiniteVariationLevyMeasure_zero = Measure.dirac γ₀ := by
  refine Measure.ext_of_charFun (funext fun u ↦ ?_)
  rw [charFun_pureJumpLevyMeasure, pureJumpCharFun_def, pureJumpCharExp_zero_measure,
    charFun_dirac]
  simp only [RCLike.inner_apply, conj_trivial]
  congr 1; push_cast; ring

end RealUnitBallTriplet

/-! ### General $a$-remainder Lévy triplet theorem -/

section ARemainderTriplet

/-- Difference of Sato $k$-functions `k x - k (x / a)`. -/
def aRemainderK (k : ℝ → ℝ) (a x : ℝ) : ℝ := k x - k (x / a)

/-- Definitional unfolding of `ProbabilityTheory.aRemainderK`. -/
theorem aRemainderK_def (k : ℝ → ℝ) (a x : ℝ) : aRemainderK k a x = k x - k (x / a) := rfl

@[simp, grind =]
theorem aRemainderK_zero (k : ℝ → ℝ) (a : ℝ) (hk0 : k 0 = 0) : aRemainderK k a 0 = 0 := by
  simp [aRemainderK_def, hk0]

/-- Sato $a$-remainder Lévy density `(k x - k (x / a)) / |x|`. -/
def aRemainderLevyDensity (k : ℝ → ℝ) (a x : ℝ) : ℝ := (k x - k (x / a)) / |x|

/-- Definitional unfolding of `ProbabilityTheory.aRemainderLevyDensity`. -/
theorem aRemainderLevyDensity_def (k : ℝ → ℝ) (a x : ℝ) :
    aRemainderLevyDensity k a x = (k x - k (x / a)) / |x| := rfl

@[simp, grind =]
theorem aRemainderLevyDensity_zero (k : ℝ → ℝ) (a : ℝ) : aRemainderLevyDensity k a 0 = 0 := by
  simp [aRemainderLevyDensity_def]

/-- Measurability of `aRemainderLevyDensity k a` when `k` is measurable. -/
@[fun_prop]
theorem measurable_aRemainderLevyDensity {k : ℝ → ℝ} (hk : Measurable k) (a : ℝ) :
    Measurable (aRemainderLevyDensity k a) :=
  ((hk.sub (hk.comp (measurable_id.div_const a))).div continuous_abs.measurable)

/-- Sato $a$-remainder Lévy measure
`volume.withDensity (fun x ↦ ENNReal.ofReal (aRemainderLevyDensity k a x))`. -/
def aRemainderLevyMeasure (k : ℝ → ℝ) (a : ℝ) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (aRemainderLevyDensity k a x)

/-- Definitional unfolding of `ProbabilityTheory.aRemainderLevyMeasure`. -/
theorem aRemainderLevyMeasure_def (k : ℝ → ℝ) (a : ℝ) :
    aRemainderLevyMeasure k a =
      volume.withDensity fun x ↦ ENNReal.ofReal (aRemainderLevyDensity k a x) := rfl

/-- Every `aRemainderLevyMeasure k a` is `σ`-finite. -/
instance instSigmaFiniteARemainderLevyMeasure (k : ℝ → ℝ) (a : ℝ) :
    SigmaFinite (aRemainderLevyMeasure k a) :=
  SigmaFinite.withDensity_of_ne_top' fun _ ↦ ENNReal.ofReal_ne_top

/-- Gaussian scale of the $a$-remainder: `σ * √(1 - a²)`. -/
def aRemainderSigma (σ a : ℝ) : ℝ := σ * Real.sqrt (1 - a ^ 2)

/-- Definitional unfolding of `ProbabilityTheory.aRemainderSigma`. -/
theorem aRemainderSigma_def (σ a : ℝ) :
    aRemainderSigma σ a = σ * Real.sqrt (1 - a ^ 2) := rfl

/-- Unit-ball drift of the $a$-remainder:
`γ (1 - a) - a ∫ sign(x) (1_{|x|≤1/a} - 1_{|x|≤1}) k(x) dx`. -/
def aRemainderDrift (γ : ℝ) (k : ℝ → ℝ) (a : ℝ) : ℝ :=
  γ * (1 - a) -
    a * ∫ x, Real.sign x * ((if |x| ≤ 1 / a then (1 : ℝ) else 0) -
      (if |x| ≤ 1 then (1 : ℝ) else 0)) * k x

/-- Definitional unfolding of `ProbabilityTheory.aRemainderDrift`. -/
theorem aRemainderDrift_def (γ : ℝ) (k : ℝ → ℝ) (a : ℝ) :
    aRemainderDrift γ k a = γ * (1 - a) -
      a * ∫ x, Real.sign x * ((if |x| ≤ 1 / a then (1 : ℝ) else 0) -
        (if |x| ≤ 1 then (1 : ℝ) else 0)) * k x := rfl

/-- Nonnegativity of `aRemainderLevyDensity k a x` for every Sato $k$-function `k` and
`a ∈ (0, 1)`. -/
theorem aRemainderLevyDensity_nonneg {k : ℝ → ℝ} (hk : IsSatoKFunction k) {a : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1) (x : ℝ) : 0 ≤ aRemainderLevyDensity k a x := by
  rw [aRemainderLevyDensity_def]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hxa : x / a < x := by
      rw [div_lt_iff₀ ha0]; nlinarith
    have hk_le : k (x / a) ≤ k x :=
      hk.monotoneOn_Iio (div_neg_of_neg_of_pos hx ha0) hx hxa.le
    exact div_nonneg (sub_nonneg.mpr hk_le) (abs_nonneg x)
  · simp
  · have hax : x < x / a := by
      rw [lt_div_iff₀ ha0]; nlinarith
    have hk_le : k (x / a) ≤ k x :=
      hk.antitoneOn_Ioi hx (div_pos hx ha0) hax.le
    exact div_nonneg (sub_nonneg.mpr hk_le) (abs_nonneg x)

/-- Decomposition
`aRemainderLevyDensity k a x = satoLevyDensity k x - satoLevyDensity k (x / a) / a` for `a > 0`.
-/
theorem aRemainderLevyDensity_eq_sub (k : ℝ → ℝ) {a : ℝ} (ha0 : 0 < a) (x : ℝ) :
    aRemainderLevyDensity k a x = satoLevyDensity k x - satoLevyDensity k (x / a) / a := by
  rw [aRemainderLevyDensity_def, satoLevyDensity_def, satoLevyDensity_def, abs_div,
    abs_of_pos ha0]
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have ha' : a ≠ 0 := ha0.ne'
    have hax : |x| ≠ 0 := abs_ne_zero.mpr hx
    field_simp [ha', hax]

private lemma aRemainderLevyMeasure_le_sato {k : ℝ → ℝ} (hk : IsSatoKFunction k) (a : ℝ) :
    aRemainderLevyMeasure k a ≤ satoLevyMeasure k := by
  rw [aRemainderLevyMeasure_def, satoLevyMeasure_def]
  refine Measure.le_iff.mpr fun s hs ↦ ?_
  rw [withDensity_apply _ hs, withDensity_apply _ hs]
  refine setLIntegral_mono_ae' hs (ae_of_all _ fun x _ ↦ ENNReal.ofReal_le_ofReal ?_)
  rw [aRemainderLevyDensity_def, satoLevyDensity_def]
  exact div_le_div_of_nonneg_right (sub_le_self _ (hk.nonneg _)) (abs_nonneg x)

/-- For every Sato $k$-function `k` and `a : ℝ`, `aRemainderLevyMeasure k a` is a Lévy measure. -/
theorem isLevyMeasure_aRemainderLevyMeasure {k : ℝ → ℝ} (hk : IsSatoKFunction k) (a : ℝ) :
    IsLevyMeasure (aRemainderLevyMeasure k a) :=
  have hle := aRemainderLevyMeasure_le_sato hk a
  ⟨le_antisymm ((hle _).trans_eq hk.isLevyMeasure.1) bot_le,
    (lintegral_mono' hle le_rfl).trans_lt hk.isLevyMeasure.2⟩

private lemma map_satoLevyMeasure_mul {k : ℝ → ℝ} (hk : IsSatoKFunction k)
    {a : ℝ} (ha0 : 0 < a) :
    (satoLevyMeasure k).map (a * ·) =
      volume.withDensity fun x ↦ ENNReal.ofReal (satoLevyDensity k (x / a) / a) := by
  ext s hs
  rw [Measure.map_apply (measurable_const_mul a) hs, satoLevyMeasure_def,
    withDensity_apply _ (measurable_const_mul a hs), withDensity_apply _ hs]
  have hm : Measurable fun y : ℝ ↦ ENNReal.ofReal (satoLevyDensity k (y / a)) :=
    ((measurable_satoLevyDensity hk.measurable).comp (measurable_id.div_const a)).ennreal_ofReal
  have heq : ∫⁻ x in (a * ·) ⁻¹' s, ENNReal.ofReal (satoLevyDensity k x) =
      ∫⁻ x in (a * ·) ⁻¹' s, ENNReal.ofReal (satoLevyDensity k (a * x / a)) :=
    setLIntegral_congr_fun (measurable_const_mul a hs) fun x _ ↦ by
      rw [mul_div_cancel_left₀ _ ha0.ne']
  rw [heq, ← setLIntegral_map hs hm (measurable_const_mul a), Real.map_volume_mul_left ha0.ne',
    setLIntegral_smul_measure, smul_eq_mul, abs_of_pos (inv_pos.mpr ha0),
    ← lintegral_const_mul _ hm]
  refine setLIntegral_congr_fun hs fun y _ ↦ ?_
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr ha0.le), mul_comm a⁻¹, ← div_eq_mul_inv]

private lemma satoLevyMeasure_eq_aRemainder_add_map {k : ℝ → ℝ} (hk : IsSatoKFunction k)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    satoLevyMeasure k = aRemainderLevyMeasure k a + (satoLevyMeasure k).map (a * ·) := by
  rw [map_satoLevyMeasure_mul hk ha0, aRemainderLevyMeasure_def, satoLevyMeasure_def,
    ← withDensity_add_left (measurable_aRemainderLevyDensity hk.measurable a).ennreal_ofReal]
  refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [← ENNReal.ofReal_add (aRemainderLevyDensity_nonneg hk ha0 ha1 x)
    (div_nonneg (satoLevyDensity_nonneg hk.nonneg _) ha0.le),
    aRemainderLevyDensity_eq_sub k ha0 x, sub_add_cancel]

private lemma isLevyMeasure_satoLevyMeasure_map {k : ℝ → ℝ} (hk : IsSatoKFunction k)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    IsLevyMeasure ((satoLevyMeasure k).map (a * ·)) := by
  have hle : (satoLevyMeasure k).map (a * ·) ≤ satoLevyMeasure k := by
    conv_rhs => rw [satoLevyMeasure_eq_aRemainder_add_map hk ha0 ha1]
    exact Measure.le_add_left le_rfl
  exact ⟨le_antisymm ((hle _).trans_eq hk.isLevyMeasure.1) bot_le,
    (lintegral_mono' hle le_rfl).trans_lt hk.isLevyMeasure.2⟩

private lemma integrable_annulus_sato {k : ℝ → ℝ} (hk : IsSatoKFunction k)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    Integrable (fun x : ℝ ↦
      ((if |x| ≤ 1 / a then (1 : ℝ) else 0) - (if |x| ≤ 1 then (1 : ℝ) else 0)) * x)
      (satoLevyMeasure k) := by
  have hfin : IsFiniteMeasure ((satoLevyMeasure k).restrict {x : ℝ | (1 : ℝ) ≤ ‖x‖}) :=
    hk.isLevyMeasure.isFiniteMeasure_restrict_norm_ge zero_lt_one
  have hmeas : Measurable fun x : ℝ ↦
      ((if |x| ≤ 1 / a then (1 : ℝ) else 0) - (if |x| ≤ 1 then (1 : ℝ) else 0)) * x :=
    ((Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
      measurable_const measurable_const).sub
      (Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
        measurable_const measurable_const)).mul measurable_id
  have hbd : IntegrableOn (fun x : ℝ ↦
      ((if |x| ≤ 1 / a then (1 : ℝ) else 0) - (if |x| ≤ 1 then (1 : ℝ) else 0)) * x)
      {x : ℝ | (1 : ℝ) ≤ ‖x‖} (satoLevyMeasure k) := by
    refine Integrable.of_bound hmeas.aestronglyMeasurable (1 / a) ?_
    filter_upwards [ae_restrict_mem (isClosed_le continuous_const continuous_norm).measurableSet]
      with x _
    rw [Real.norm_eq_abs, abs_mul]
    by_cases h1 : |x| ≤ 1
    · have h1a : |x| ≤ 1 / a := h1.trans (one_le_one_div ha0 ha1.le)
      rw [ite_eq_left h1, ite_eq_left h1a, sub_self, abs_zero, zero_mul]
      exact (div_pos one_pos ha0).le
    · by_cases h1a : |x| ≤ 1 / a
      · rw [ite_eq_right h1, ite_eq_left h1a, sub_zero, abs_one, one_mul]
        exact h1a
      · rw [ite_eq_right h1, ite_eq_right h1a, sub_self, abs_zero, zero_mul]
        exact (div_pos one_pos ha0).le
  have hzero : IntegrableOn (fun x : ℝ ↦
      ((if |x| ≤ 1 / a then (1 : ℝ) else 0) - (if |x| ≤ 1 then (1 : ℝ) else 0)) * x)
      {x : ℝ | (1 : ℝ) ≤ ‖x‖}ᶜ (satoLevyMeasure k) := by
    refine integrableOn_zero.congr_fun (fun x hx ↦ ?_)
      (isClosed_le continuous_const continuous_norm).measurableSet.compl
    have hx1 : |x| ≤ 1 := (not_le.mp hx).le
    have h1a : |x| ≤ 1 / a := hx1.trans (one_le_one_div ha0 ha1.le)
    rw [ite_eq_left hx1, ite_eq_left h1a, sub_self, zero_mul]
  rw [← integrableOn_univ, ← Set.union_compl_self {x : ℝ | (1 : ℝ) ≤ ‖x‖}]
  exact hbd.union hzero

/-- **General $a$-remainder Lévy triplet identity** (Sato):
`realUnitBallCharExp γ σ (satoLevyMeasure k) u -
  realUnitBallCharExp γ σ (satoLevyMeasure k) (a * u)`
equals
`realUnitBallCharExp (aRemainderDrift γ k a) (aRemainderSigma σ a) (aRemainderLevyMeasure k a) u`.
-/
theorem realUnitBallCharExp_aRemainder {k : ℝ → ℝ} (hk : IsSatoKFunction k) (γ σ : ℝ)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (u : ℝ) :
    realUnitBallCharExp γ σ (satoLevyMeasure k) u -
        realUnitBallCharExp γ σ (satoLevyMeasure k) (a * u) =
      realUnitBallCharExp (aRemainderDrift γ k a) (aRemainderSigma σ a)
        (aRemainderLevyMeasure k a) u := by
  have hν_a : IsLevyMeasure (aRemainderLevyMeasure k a) :=
    isLevyMeasure_aRemainderLevyMeasure hk a
  have hν_map : IsLevyMeasure ((satoLevyMeasure k).map (a * ·)) :=
    isLevyMeasure_satoLevyMeasure_map hk ha0 ha1
  have hsplit : (∫ x, realUnitBallLevyIntegrand u x ∂(satoLevyMeasure k)) =
      (∫ x, realUnitBallLevyIntegrand u x ∂(aRemainderLevyMeasure k a)) +
        ∫ x, realUnitBallLevyIntegrand u x ∂((satoLevyMeasure k).map (a * ·)) := by
    conv_lhs => rw [satoLevyMeasure_eq_aRemainder_add_map hk ha0 ha1]
    exact integral_add_measure (integrable_realUnitBallLevyIntegrand hν_a u)
      (integrable_realUnitBallLevyIntegrand hν_map u)
  have hmap_int : (∫ x, realUnitBallLevyIntegrand u x ∂((satoLevyMeasure k).map (a * ·))) =
      ∫ x, realUnitBallLevyIntegrand u (a * x) ∂(satoLevyMeasure k) := by
    refine integral_map (measurable_const_mul a).aemeasurable ?_
    have hint_u := integrable_realUnitBallLevyIntegrand hν_map u
    exact hint_u.aestronglyMeasurable
  have hint_ax : Integrable (fun x : ℝ ↦ realUnitBallLevyIntegrand u (a * x))
      (satoLevyMeasure k) :=
    (integrable_map_measure (integrable_realUnitBallLevyIntegrand hν_map u).aestronglyMeasurable
      (measurable_const_mul a).aemeasurable).mp (integrable_realUnitBallLevyIntegrand hν_map u)
  have hdiff_int : (∫ x, realUnitBallLevyIntegrand u (a * x) ∂(satoLevyMeasure k)) -
      (∫ x, realUnitBallLevyIntegrand (a * u) x ∂(satoLevyMeasure k)) =
      -(Complex.I * (a : ℂ) * u *
        ((∫ x, ((if |x| ≤ 1 / a then (1 : ℝ) else 0) -
          (if |x| ≤ 1 then (1 : ℝ) else 0)) * x ∂(satoLevyMeasure k) : ℝ) : ℂ)) := by
    rw [← integral_sub hint_ax (integrable_realUnitBallLevyIntegrand hk.isLevyMeasure (a * u)),
      ← integral_complex_ofReal, ← integral_const_mul, ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [realUnitBallLevyIntegrand_def, realUnitBallLevyIntegrand_def]
    have hle : |a * x| ≤ 1 ↔ |x| ≤ 1 / a := by
      rw [abs_mul, abs_of_pos ha0, le_div_iff₀' ha0]
    rw [show Complex.I * (u : ℂ) * ((a * x : ℝ) : ℂ) =
      Complex.I * ((a * u : ℝ) : ℂ) * x by push_cast; ring]
    by_cases h1 : |x| ≤ 1 <;> by_cases h1a : |x| ≤ 1 / a
    · rw [ite_eq_left (hle.mpr h1a), ite_eq_left h1, ite_eq_left h1a, ite_eq_left h1]
      push_cast; ring
    · rw [ite_eq_right (mt hle.mp h1a), ite_eq_left h1, ite_eq_right h1a, ite_eq_left h1]
      push_cast; ring
    · rw [ite_eq_left (hle.mpr h1a), ite_eq_right h1, ite_eq_left h1a, ite_eq_right h1]
      push_cast; ring
    · rw [ite_eq_right (mt hle.mp h1a), ite_eq_right h1, ite_eq_right h1a, ite_eq_right h1]
      push_cast; ring
  have hann : (∫ x, ((if |x| ≤ 1 / a then (1 : ℝ) else 0) -
        (if |x| ≤ 1 then (1 : ℝ) else 0)) * x ∂(satoLevyMeasure k)) =
      ∫ x, Real.sign x * ((if |x| ≤ 1 / a then (1 : ℝ) else 0) -
        (if |x| ≤ 1 then (1 : ℝ) else 0)) * k x := by
    rw [satoLevyMeasure_def, integral_withDensity_eq_integral_toReal_smul
      (measurable_satoLevyDensity hk.measurable).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (satoLevyDensity_nonneg hk.nonneg x), smul_eq_mul,
      satoLevyDensity_def]
    have hsign : Real.sign x = x / |x| := by
      rcases lt_trichotomy x 0 with hx | rfl | hx
      · rw [Real.sign_of_neg hx, abs_of_neg hx, div_neg_eq_neg_div, div_self hx.ne]
      · simp
      · rw [Real.sign_of_pos hx, abs_of_pos hx, div_self hx.ne']
    rw [hsign]; ring
  have hsig : aRemainderSigma σ a ^ 2 = σ ^ 2 * (1 - a ^ 2) := by
    rw [aRemainderSigma_def, mul_pow, Real.sq_sqrt (by nlinarith)]
  rw [realUnitBallCharExp_def, realUnitBallCharExp_def, realUnitBallCharExp_def,
    hsplit, hmap_int, aRemainderDrift_def, hsig]
  have hcomb := congrArg (· + (∫ x, realUnitBallLevyIntegrand u x ∂(aRemainderLevyMeasure k a)))
    hdiff_int
  rw [hann] at hcomb
  push_cast at hcomb ⊢
  linear_combination hcomb

/-- **General $a$-remainder Lévy triplet theorem**: the $a$-remainder of `realUnitBallLevyMeasure`
for a Sato $k$-function `k` is `realUnitBallLevyMeasure (aRemainderDrift γ k a)
(aRemainderSigma σ a) (aRemainderLevyMeasure k a) ...`. -/
theorem isARemainder_realUnitBallLevyMeasure_sato {k : ℝ → ℝ} (hk : IsSatoKFunction k) (γ σ : ℝ)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    IsARemainder (realUnitBallLevyMeasure γ σ (satoLevyMeasure k) hk.isLevyMeasure)
      (realUnitBallLevyMeasure (aRemainderDrift γ k a) (aRemainderSigma σ a)
        (aRemainderLevyMeasure k a) (isLevyMeasure_aRemainderLevyMeasure hk a)) a := by
  rw [isARemainder_iff_charFun]
  intro u
  rw [charFun_realUnitBallLevyMeasure, charFun_realUnitBallLevyMeasure,
    charFun_realUnitBallLevyMeasure, ← Complex.exp_add,
    ← realUnitBallCharExp_aRemainder hk γ σ ha0 ha1 u]
  congr 1; ring

/-- Every `realUnitBallLevyMeasure` induced by a Sato $k$-function is self-decomposable. -/
theorem isSelfDecomposable_realUnitBallLevyMeasure_sato {k : ℝ → ℝ} (hk : IsSatoKFunction k)
    (γ σ : ℝ) :
    IsSelfDecomposable (realUnitBallLevyMeasure γ σ (satoLevyMeasure k) hk.isLevyMeasure) :=
  ⟨inferInstance, fun _ ha0 ha1 ↦ ⟨_, isARemainder_realUnitBallLevyMeasure_sato hk γ σ ha0 ha1⟩⟩

/-- If `satoLevyMeasure k` has finite variation, then so does `aRemainderLevyMeasure k a` for
every `a : ℝ`. -/
theorem isFiniteVariationLevyMeasure_aRemainderLevyMeasure {k : ℝ → ℝ} (hk : IsSatoKFunction k)
    (hfv : IsFiniteVariationLevyMeasure (satoLevyMeasure k)) (a : ℝ) :
    IsFiniteVariationLevyMeasure (aRemainderLevyMeasure k a) :=
  ⟨isLevyMeasure_aRemainderLevyMeasure hk a,
    (lintegral_mono' (aRemainderLevyMeasure_le_sato hk a) le_rfl).trans_lt hfv.2⟩

/-- **Finite-variation zero-drift $a$-remainder theorem**: for a Sato $k$-function of finite
variation, the $a$-remainder of `pureJumpLevyMeasure 0 (satoLevyMeasure k) hfv` is
`pureJumpLevyMeasure 0 (aRemainderLevyMeasure k a) ...`. -/
theorem isARemainder_pureJumpLevyMeasure_sato {k : ℝ → ℝ} (hk : IsSatoKFunction k)
    (hfv : IsFiniteVariationLevyMeasure (satoLevyMeasure k)) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    IsARemainder (pureJumpLevyMeasure 0 (satoLevyMeasure k) hfv)
      (pureJumpLevyMeasure 0 (aRemainderLevyMeasure k a)
        (isFiniteVariationLevyMeasure_aRemainderLevyMeasure hk hfv a)) a := by
  have hfv_a := isFiniteVariationLevyMeasure_aRemainderLevyMeasure hk hfv a
  have hfv_map : IsFiniteVariationLevyMeasure ((satoLevyMeasure k).map (a * ·)) := by
    have hle : (satoLevyMeasure k).map (a * ·) ≤ satoLevyMeasure k := by
      conv_rhs => rw [satoLevyMeasure_eq_aRemainder_add_map hk ha0 ha1]
      exact Measure.le_add_left le_rfl
    exact ⟨isLevyMeasure_satoLevyMeasure_map hk ha0 ha1,
      (lintegral_mono' hle le_rfl).trans_lt hfv.2⟩
  rw [isARemainder_iff_charFun]
  intro u
  rw [charFun_pureJumpLevyMeasure, charFun_pureJumpLevyMeasure, charFun_pureJumpLevyMeasure,
    pureJumpCharFun_def, pureJumpCharFun_def, pureJumpCharFun_def, Complex.ofReal_one,
    one_mul, one_mul, one_mul, ← Complex.exp_add]
  congr 1
  simp only [pureJumpCharExp_def, Complex.ofReal_zero, mul_zero, zero_mul, zero_add]
  have hint_a := integrable_cexp_sub_one_of_isFiniteVariation hfv_a u
  have hint_map := integrable_cexp_sub_one_of_isFiniteVariation hfv_map u
  have hsplit : (∫ x, (Complex.exp (Complex.I * u * x) - 1) ∂(satoLevyMeasure k)) =
      (∫ x, (Complex.exp (Complex.I * u * x) - 1) ∂(aRemainderLevyMeasure k a)) +
        ∫ x, (Complex.exp (Complex.I * u * x) - 1) ∂((satoLevyMeasure k).map (a * ·)) := by
    conv_lhs => rw [satoLevyMeasure_eq_aRemainder_add_map hk ha0 ha1]
    exact integral_add_measure hint_a hint_map
  have hmap_int : (∫ x, (Complex.exp (Complex.I * u * x) - 1) ∂((satoLevyMeasure k).map (a * ·))) =
      ∫ x, (Complex.exp (Complex.I * (a * u) * x) - 1) ∂(satoLevyMeasure k) := by
    rw [integral_map (measurable_const_mul a).aemeasurable hint_map.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    congr 2; push_cast; ring
  rw [hsplit, hmap_int, add_comm]
  congr 2
  ext x
  push_cast
  ring_nf

/-- Self-decomposability of `pureJumpLevyMeasure 0 (satoLevyMeasure k) hfv` for any
finite-variation Sato $k$-function `k`. -/
theorem isSelfDecomposable_pureJumpLevyMeasure_sato {k : ℝ → ℝ} (hk : IsSatoKFunction k)
    (hfv : IsFiniteVariationLevyMeasure (satoLevyMeasure k)) :
    IsSelfDecomposable (pureJumpLevyMeasure 0 (satoLevyMeasure k) hfv) :=
  ⟨inferInstance, fun _ ha0 ha1 ↦ ⟨_, isARemainder_pureJumpLevyMeasure_sato hk hfv ha0 ha1⟩⟩

end ARemainderTriplet

/-! ### Concrete positive and negative witnesses -/

section Witnesses

/-- Sato $k$-function for the Gamma distribution `gammaMeasure c β`:
`c * exp (-(β * x))` for `x > 0` and `0` for `x ≤ 0`. -/
def gammaSatoK (c β x : ℝ) : ℝ := if 0 < x then c * Real.exp (-(β * x)) else 0

/-- Definitional unfolding of `ProbabilityTheory.gammaSatoK`. -/
theorem gammaSatoK_def (c β x : ℝ) :
    gammaSatoK c β x = if 0 < x then c * Real.exp (-(β * x)) else 0 := rfl

@[simp, grind =]
theorem gammaSatoK_of_pos {c β x : ℝ} (hx : 0 < x) :
    gammaSatoK c β x = c * Real.exp (-(β * x)) := ite_eq_left hx

@[simp, grind =]
theorem gammaSatoK_of_nonpos {c β x : ℝ} (hx : x ≤ 0) : gammaSatoK c β x = 0 :=
  ite_eq_right (not_lt.mpr hx)

private lemma satoLevyMeasure_gammaSatoK_eq {c β : ℝ} (hc : 0 < c) (hβ : 0 < β) :
    satoLevyMeasure (gammaSatoK c β) = gammaLevyMeasure c β⁻¹ := by
  rw [satoLevyMeasure_def, gammaLevyMeasure_def]
  refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  congr 1
  by_cases hx : 0 < x
  · rw [satoLevyDensity_def, gammaSatoK_of_pos hx, abs_of_pos hx,
      gammaLevyDensity_of_pos hc (inv_pos.mpr hβ) hx, div_inv_eq_mul, mul_comm x β]
    ring
  · rw [satoLevyDensity_def, gammaSatoK_of_nonpos (not_lt.mp hx), zero_div,
      gammaLevyDensity_of_nonpos (not_lt.mp hx)]

/-- For `c > 0` and `β > 0`, `gammaSatoK c β` is a Sato $k$-function. -/
theorem isSatoKFunction_gammaSatoK {c β : ℝ} (hc : 0 < c) (hβ : 0 < β) :
    IsSatoKFunction (gammaSatoK c β) := by
  have hsub := isSubordinatorLevyMeasure_gammaLevyMeasure hc (inv_pos.mpr hβ)
  refine ⟨Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const, fun x ↦ ?_,
    gammaSatoK_of_nonpos le_rfl, fun x hx y hy hxy ↦ ?_, fun x hx y hy hxy ↦ ?_, ?_⟩
  · by_cases hx : 0 < x
    · rw [gammaSatoK_of_pos hx]; positivity
    · rw [gammaSatoK_of_nonpos (not_lt.mp hx)]
  · rw [gammaSatoK_of_nonpos (Set.mem_Iio.mp hx).le,
      gammaSatoK_of_nonpos (Set.mem_Iio.mp hy).le]
  · rw [gammaSatoK_of_pos hx, gammaSatoK_of_pos hy]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hc.le
  · rw [satoLevyMeasure_gammaSatoK_eq hc hβ]
    exact hsub.1.1

/-- For `c > 0` and `β > 0`, `satoLevyMeasure (gammaSatoK c β)` is a finite-variation Lévy
measure. -/
theorem isFiniteVariationLevyMeasure_sato_gammaSatoK {c β : ℝ} (hc : 0 < c) (hβ : 0 < β) :
    IsFiniteVariationLevyMeasure (satoLevyMeasure (gammaSatoK c β)) := by
  rw [satoLevyMeasure_gammaSatoK_eq hc hβ]
  exact (isSubordinatorLevyMeasure_iff_finiteVariation.mp
    (isSubordinatorLevyMeasure_gammaLevyMeasure hc (inv_pos.mpr hβ))).2

private lemma integral_cexp_sub_one_gammaSatoK {c β : ℝ} (hc : 0 < c) (hβ : 0 < β) (u : ℝ) :
    ∫ x, (Complex.exp (Complex.I * u * x) - 1) ∂(satoLevyMeasure (gammaSatoK c β)) =
      -(c : ℂ) * Complex.log (1 - Complex.I * u / β) := by
  have hne : ∀ v : ℝ, (β : ℂ) - Complex.I * v ≠ 0 := fun v h ↦ by
    have hre := congrArg Complex.re h
    simp at hre
    linarith
  have hinner (v : ℝ) :
      ∫ x in Set.Ioi (0 : ℝ),
        ((Real.exp (-(β * x)) : ℝ) : ℂ) * Complex.exp (Complex.I * v * x) =
        ((β : ℂ) - Complex.I * v)⁻¹ := by
    have hcf := TauCeti.Probability.charFun_gammaMeasure (a := 1) (r := β) one_pos hβ v
    rw [charFun_apply_real, TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi one_pos hβ]
      at hcf
    simp only [Real.Gamma_one, div_one, sub_self, Real.rpow_zero, mul_one, Real.rpow_one,
      Complex.real_smul, Complex.ofReal_one, Complex.cpow_neg_one] at hcf
    have hpull : (∫ x in Set.Ioi (0 : ℝ),
        (β : ℂ) * ((Real.exp (-(β * x)) : ℝ) : ℂ) *
          Complex.exp ((v : ℂ) * x * Complex.I)) =
        (β : ℂ) * ∫ x in Set.Ioi (0 : ℝ),
          ((Real.exp (-(β * x)) : ℝ) : ℂ) * Complex.exp (Complex.I * v * x) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      rw [show (v : ℂ) * x * Complex.I = Complex.I * v * x by ring, mul_assoc]
    have hcf' : (β : ℂ) * ∫ x in Set.Ioi (0 : ℝ),
        ((Real.exp (-(β * x)) : ℝ) : ℂ) * Complex.exp (Complex.I * v * x) =
        (1 - Complex.I * v / β)⁻¹ := by
      rw [← hpull]
      convert hcf using 2
      ext x
      rw [Complex.ofReal_mul]
    have hβc : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
    have h1 := congrArg ((β : ℂ)⁻¹ * ·) hcf'
    rw [← mul_assoc, inv_mul_cancel₀ hβc, one_mul] at h1
    rw [h1, ← mul_inv, mul_sub, mul_one, mul_div_cancel₀ _ hβc]
  have hprod_int (a b : ℝ) :
      Integrable (uncurry fun x v : ℝ ↦ (Complex.I * (c : ℂ)) *
        (((Real.exp (-(β * x)) : ℝ) : ℂ) * Complex.exp (Complex.I * v * x)))
        ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioc a b))) := by
    have hx_int : IntegrableOn (fun x : ℝ ↦ c * Real.exp (-(β * x))) (Set.Ioi 0) :=
      ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hβ) 0).congr_fun
        (fun _ _ ↦ by ring_nf) measurableSet_Ioi).const_mul c
    have hm : Measurable (uncurry fun x v : ℝ ↦ (Complex.I * (c : ℂ)) *
        (((Real.exp (-(β * x)) : ℝ) : ℂ) * Complex.exp (Complex.I * v * x))) :=
      by fun_prop
    refine (hx_int.mul_prod (integrableOn_const (hs := measure_Ioc_lt_top.ne) :
      IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioc a b))).mono' hm.aestronglyMeasurable ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioc)] with ⟨x, v⟩ _
    dsimp only [uncurry]
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hc, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      show Complex.I * (v : ℂ) * (x : ℂ) = ((v * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, mul_one]
  have hint_iter :
      ∫ x, (Complex.exp (Complex.I * u * x) - 1) ∂(satoLevyMeasure (gammaSatoK c β)) =
        ∫ x in Set.Ioi (0 : ℝ), ∫ v in (0 : ℝ)..u, (Complex.I * (c : ℂ)) *
          (((Real.exp (-(β * x)) : ℝ) : ℂ) * Complex.exp (Complex.I * v * x)) := by
    rw [satoLevyMeasure_def, integral_withDensity_eq_integral_toReal_smul
        (measurable_satoLevyDensity (isSatoKFunction_gammaSatoK hc hβ).measurable).ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioi (0 : ℝ)) fun x hx ↦ by
        rw [satoLevyDensity_def, gammaSatoK_of_nonpos (not_lt.mp hx), zero_div,
          ENNReal.ofReal_zero, ENNReal.toReal_zero, zero_smul]]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hxk : 0 ≤ satoLevyDensity (gammaSatoK c β) x :=
      satoLevyDensity_nonneg (isSatoKFunction_gammaSatoK hc hβ).nonneg x
    rw [ENNReal.toReal_ofReal hxk, satoLevyDensity_def, gammaSatoK_of_pos hx, abs_of_pos hx,
      Complex.real_smul]
    have hftc_v : ∫ v in (0 : ℝ)..u,
        Complex.I * (x : ℂ) * Complex.exp (Complex.I * v * x) =
        Complex.exp (Complex.I * u * x) - 1 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun w : ℝ ↦ Complex.exp (Complex.I * w * x))
        (fun v _ ↦ by
          simpa [mul_comm, mul_left_comm, mul_assoc] using
            (((Complex.ofRealCLM.hasDerivAt (x := v)).const_mul Complex.I).mul_const
              (x : ℂ)).cexp)
        ((by fun_prop : Continuous fun v : ℝ ↦ _).intervalIntegrable _ _)]
      simp
    rw [← hftc_v, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun v _ ↦ ?_
    have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hx)
    push_cast; field_simp [hxC]
  have hswap :
      (∫ x in Set.Ioi (0 : ℝ), ∫ v in (0 : ℝ)..u, (Complex.I * (c : ℂ)) *
          (((Real.exp (-(β * x)) : ℝ) : ℂ) * Complex.exp (Complex.I * v * x))) =
        ∫ v in (0 : ℝ)..u, ∫ x in Set.Ioi (0 : ℝ), (Complex.I * (c : ℂ)) *
          (((Real.exp (-(β * x)) : ℝ) : ℂ) * Complex.exp (Complex.I * v * x)) := by
    rcases le_total 0 u with hu | hu
    · rw [intervalIntegral.integral_of_le hu,
        setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ intervalIntegral.integral_of_le hu]
      exact integral_integral_swap (hprod_int 0 u)
    · rw [intervalIntegral.integral_of_ge hu,
        setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ intervalIntegral.integral_of_ge hu,
        integral_neg]
      exact congrArg Neg.neg (integral_integral_swap (hprod_int u 0))
  rw [hint_iter, hswap]
  have hev_v :
      (∫ v in (0 : ℝ)..u, ∫ x in Set.Ioi (0 : ℝ), (Complex.I * (c : ℂ)) *
          (((Real.exp (-(β * x)) : ℝ) : ℂ) * Complex.exp (Complex.I * v * x))) =
        ∫ v in (0 : ℝ)..u, Complex.I * (c : ℂ) * ((β : ℂ) - Complex.I * v)⁻¹ := by
    refine intervalIntegral.integral_congr fun v _ ↦ ?_
    rw [integral_const_mul, hinner v]
  rw [hev_v]
  have hβ_ne : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun w : ℝ ↦ -(c : ℂ) * Complex.log (1 - Complex.I * w / β))
    (f' := fun v : ℝ ↦ Complex.I * (c : ℂ) * ((β : ℂ) - Complex.I * v)⁻¹)
    (a := (0 : ℝ)) (b := u)
    (fun v _ ↦ by
      have hlin :
          HasDerivAt (fun w : ℝ ↦ (1 : ℂ) - Complex.I * (w : ℂ) / β) (-Complex.I / β) v := by
        simpa [neg_div] using (((Complex.ofRealCLM.hasDerivAt (x := v)).const_mul
          Complex.I).div_const (β : ℂ)).const_sub (1 : ℂ)
      have hcomp := ((Complex.hasDerivAt_log
        (Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [Complex.div_ofReal_re])))).scomp v
          hlin).const_mul (-(c : ℂ))
      simp only [Function.comp_def, smul_eq_mul] at hcomp
      convert hcomp using 1
      rw [show (1 : ℂ) - Complex.I * v / β = ((β : ℂ) - Complex.I * v) / β by
        field_simp [hβ_ne]]
      field_simp [hβ_ne, hne v])
    ((continuous_const.mul (Continuous.inv₀ (by fun_prop) hne)).intervalIntegrable _ _)
  rw [hftc]; simp

/-- Exact law identification: `pureJumpLevyMeasure 0 (satoLevyMeasure (gammaSatoK c β)) ...`
equals `gammaMeasure c β`. -/
theorem pureJumpLevyMeasure_gammaSatoK_eq_gammaMeasure {c β : ℝ} (hc : 0 < c) (hβ : 0 < β) :
    pureJumpLevyMeasure 0 (satoLevyMeasure (gammaSatoK c β))
        (isFiniteVariationLevyMeasure_sato_gammaSatoK hc hβ) =
      gammaMeasure c β := by
  have hprob : IsProbabilityMeasure (gammaMeasure c β) := isProbabilityMeasure_gammaMeasure hc hβ
  refine Measure.ext_of_charFun (funext fun u ↦ ?_)
  rw [charFun_pureJumpLevyMeasure, pureJumpCharFun_def, pureJumpCharExp_def,
    TauCeti.Probability.charFun_gammaMeasure hc hβ u, integral_cexp_sub_one_gammaSatoK hc hβ u]
  have hre : 0 < (1 - Complex.I * (u : ℂ) / β).re := by simp [Complex.div_ofReal_re]
  have hne : (1 - Complex.I * (u : ℂ) / β) ≠ 0 := fun h ↦ by simp [h] at hre
  rw [Complex.cpow_def_of_ne_zero hne]
  congr 1; push_cast; ring

/-- **Positive witness**: every Gamma distribution `gammaMeasure c β` (`c > 0`, `β > 0`) is
self-decomposable. -/
theorem isSelfDecomposable_gammaMeasure {c β : ℝ} (hc : 0 < c) (hβ : 0 < β) :
    IsSelfDecomposable (gammaMeasure c β) := by
  rw [← pureJumpLevyMeasure_gammaSatoK_eq_gammaMeasure hc hβ]
  exact isSelfDecomposable_pureJumpLevyMeasure_sato (isSatoKFunction_gammaSatoK hc hβ)
    (isFiniteVariationLevyMeasure_sato_gammaSatoK hc hβ)

/-- Explicit $a$-remainder for the exponential distribution `gammaMeasure 1 β`:
`a • δ_0 + (1 - a) • gammaMeasure 1 β`. -/
theorem isARemainder_gammaMeasure_one {β a : ℝ} (hβ : 0 < β) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    IsARemainder (gammaMeasure 1 β)
      (ENNReal.ofReal a • Measure.dirac 0 + ENNReal.ofReal (1 - a) • gammaMeasure 1 β) a := by
  have hprobγ : IsProbabilityMeasure (gammaMeasure 1 β) :=
    isProbabilityMeasure_gammaMeasure one_pos hβ
  let μa : Measure ℝ :=
    ENNReal.ofReal a • Measure.dirac 0 + ENNReal.ofReal (1 - a) • gammaMeasure 1 β
  have hprob_a : IsProbabilityMeasure μa := ⟨by
    simp only [μa, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    rw [← ENNReal.ofReal_add ha0 (sub_nonneg.mpr ha1), add_sub_cancel, ENNReal.ofReal_one]⟩
  rw [isARemainder_iff_charFun]
  intro u
  have hf1 : IsFiniteMeasure (ENNReal.ofReal a • Measure.dirac (0 : ℝ)) :=
    ⟨by simp [ENNReal.ofReal_lt_top]⟩
  have hf2 : IsFiniteMeasure (ENNReal.ofReal (1 - a) • gammaMeasure 1 β) :=
    ⟨by simp [ENNReal.ofReal_lt_top]⟩
  have hint : ∀ (m : Measure ℝ) [IsFiniteMeasure m],
      Integrable (fun x : ℝ ↦ Complex.exp ((u : ℂ) * x * Complex.I)) m := fun m _ ↦
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x ↦ by
      rw [show (u : ℂ) * (x : ℂ) * Complex.I = ((u * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I])
  have hchar_a : charFun μa u = (a : ℂ) + ((1 - a : ℝ) : ℂ) * charFun (gammaMeasure 1 β) u := by
    rw [show μa = ENNReal.ofReal a • Measure.dirac 0 +
        ENNReal.ofReal (1 - a) • gammaMeasure 1 β from rfl,
      charFun_apply_real, integral_add_measure (hint _) (hint _),
      integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal ha0, ENNReal.toReal_ofReal (sub_nonneg.mpr ha1),
      Complex.real_smul, Complex.real_smul, integral_dirac, ← charFun_apply_real]
    simp
  rw [hchar_a, TauCeti.Probability.charFun_gammaMeasure one_pos hβ u,
    TauCeti.Probability.charFun_gammaMeasure one_pos hβ (a * u)]
  simp only [Complex.ofReal_one, Complex.cpow_neg_one]
  have hne1 : (1 - Complex.I * (u : ℂ) / β) ≠ 0 := fun h ↦ by
    have hre := congrArg Complex.re h
    simp [Complex.div_ofReal_re] at hre
  have hne2 : (1 - Complex.I * ((a * u : ℝ) : ℂ) / β) ≠ 0 := fun h ↦ by
    have hre := congrArg Complex.re h
    simp [Complex.div_ofReal_re] at hre
  have hnum : (a : ℂ) * (1 - Complex.I * (u : ℂ) / β) + ((1 - a : ℝ) : ℂ) =
      1 - Complex.I * ((a * u : ℝ) : ℂ) / β := by
    push_cast; ring
  calc (1 - Complex.I * (u : ℂ) / β)⁻¹
      = (1 - Complex.I * ((a * u : ℝ) : ℂ) / β)⁻¹ *
          ((1 - Complex.I * ((a * u : ℝ) : ℂ) / β) * (1 - Complex.I * (u : ℂ) / β)⁻¹) := by
          rw [← mul_assoc, inv_mul_cancel₀ hne2, one_mul]
    _ = (1 - Complex.I * ((a * u : ℝ) : ℂ) / β)⁻¹ *
          ((a : ℂ) + ((1 - a : ℝ) : ℂ) * (1 - Complex.I * (u : ℂ) / β)⁻¹) := by
          rw [← hnum, add_mul, mul_assoc, mul_inv_cancel₀ hne1, mul_one]

/-- **Negative witness**: the symmetric Bernoulli law `(1/2) δ_0 + (1/2) δ_1` on `ℝ` is not
self-decomposable. -/
theorem not_isSelfDecomposable_symmBernoulli :
    ¬ IsSelfDecomposable
      ((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac 1) := by
  intro h
  set μ : Measure ℝ :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac 1
  have h1 : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ)) := ⟨by simp⟩
  have h2 : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)) := ⟨by simp⟩
  have hint : ∀ (m : Measure ℝ) [IsFiniteMeasure m] (u : ℝ),
      Integrable (fun x : ℝ ↦ Complex.exp ((u : ℂ) * x * Complex.I)) m := fun m _ u ↦
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x ↦ by
      rw [show (u : ℂ) * (x : ℂ) * Complex.I = ((u * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I])
  have hchar (u : ℝ) :
      charFun μ u = (1 / 2 : ℂ) * (1 + Complex.exp ((u : ℂ) * Complex.I)) := by
    rw [show μ = (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1 from rfl,
      charFun_apply_real, integral_add_measure (hint _ u) (hint _ u),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, Complex.real_smul,
      Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_zero,
      mul_zero, zero_mul, Complex.exp_zero, mul_one]
    ring
  obtain ⟨μa, hμa⟩ := h.exists_aRemainder (a := 1 / 2) (by norm_num) (by norm_num)
  have h2pi := hμa.charFun_eq (2 * Real.pi)
  have hpi : charFun μ ((1 / 2 : ℝ) * (2 * Real.pi)) = 0 := by
    rw [show (1 / 2 : ℝ) * (2 * Real.pi) = Real.pi by ring, hchar Real.pi,
      Complex.exp_pi_mul_I]
    norm_num
  have h1_val : charFun μ (2 * Real.pi) = 1 := by
    rw [hchar (2 * Real.pi), Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.exp_two_pi_mul_I]
    norm_num
  rw [hpi, zero_mul, h1_val] at h2pi
  exact one_ne_zero h2pi

end Witnesses

end ProbabilityTheory
