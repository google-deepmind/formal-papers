module

public import TauCeti.Probability.PointProcess.Poisson.Basic
public import TauCeti.Probability.PointProcess.Poisson.Construction

import PaperLib.Probability.PointProcess.KingmanCharacteristic
import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import TauCeti.Probability.PointProcess.Poisson.Independence
import TauCeti.Probability.PointProcess.Poisson.Laplace
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization

/-!
# Esscher Exponential Tilting, Void Conditioning, and Tilted Campbell Calculus

Develops exponential tilting (Esscher transformation) for Poisson random measures across extended
potentials `g : X → ℝ≥0∞` (unifying Kingman potentials with void conditioning `P[|{ω | N ω A = 0}]`)
and all-sign set-count tilts `a ∈ ℝ` without `[SigmaFinite Λ]`, with tilted Campbell–Laplace
calculus, disjoint set-count factorization, and an upward rate-shift witness at `a = -log 2`.

## Main declarations

- `ProbabilityTheory.potentialTiltedIntensity`, `ProbabilityTheory.potentialTiltedWeight`,
  `ProbabilityTheory.potentialTiltedMeasure`: extended nonnegative potential tilting.
- `ProbabilityTheory.poissonTiltedIntensity`, `ProbabilityTheory.poissonTiltedDensity`,
  `ProbabilityTheory.poissonTiltedProb`, `ProbabilityTheory.integrable_poissonTiltedIntensity_iff`,
  `ProbabilityTheory.ae_poissonTiltedProb_iff`: all-sign set-count tilting and `L¹`/null invariance.
- `TauCeti.Probability.IsPoissonRandomMeasure.potentialTilted`,
  `TauCeti.Probability.IsPoissonRandomMeasure.potentialTilted_ofReal`,
  `TauCeti.Probability.IsPoissonRandomMeasure.potentialTiltedMeasure_indicator_top_eq_cond`,
  `TauCeti.Probability.IsPoissonRandomMeasure.cond_void`: potential and void-conditioning closure.
- `TauCeti.Probability.IsPoissonRandomMeasure.integral_exp_neg_mul_measureReal`,
  `TauCeti.Probability.IsPoissonRandomMeasure.poissonTilted`,
  `TauCeti.Probability.IsPoissonRandomMeasure.complex_campbell_poissonTiltedProb_eq`,
  `TauCeti.Probability.IsPoissonRandomMeasure.integral_poissonTiltedProb_exp_neg_disjoint_finset`,
  `TauCeti.Probability.upward_rate_shift_witness_real`: all-sign Esscher closure, tilted Campbell
  calculus, disjoint set-count factorization, and strict upward rate-shift witness on `ℝ`.
-/

public section
noncomputable section
open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

section DisjointIndicators
/-- Pointwise decomposition `1 - exp(-∑ θ_i 1_{B_i}) = ∑ (1 - exp(-θ_i)) 1_{B_i}` for pairwise
disjoint `(B_i)_{i ∈ s}` and real `θ_i`. -/
theorem one_sub_exp_neg_sum_indicator_disjoint {X ι : Type*} (s : Finset ι)
    {B : ι → Set X} (hB_disj : (s : Set ι).PairwiseDisjoint B) (θ : ι → ℝ) (x : X) :
    1 - Real.exp (- ∑ i ∈ s, θ i * (B i).indicator 1 x) =
      ∑ i ∈ s, (B i).indicator (fun _ ↦ 1 - Real.exp (-θ i)) x := by
  by_cases hx : ∃ i ∈ s, x ∈ B i
  · obtain ⟨i₀, hi₀, hxi₀⟩ := hx
    have hnot (j : ι) (hj : j ∈ s) (hne : j ≠ i₀) : x ∉ B j :=
      Disjoint.notMem_of_mem_left (hB_disj hi₀ hj hne.symm) hxi₀
    rw [Finset.sum_eq_single i₀ (fun j hj hne ↦ by simp [hnot j hj hne]) (fun h ↦ (h hi₀).elim),
      Finset.sum_eq_single i₀ (fun j hj hne ↦ by simp [hnot j hj hne]) (fun h ↦ (h hi₀).elim)]
    simp [hxi₀]
  · push Not at hx
    rw [Finset.sum_eq_zero fun i hi ↦ by simp [hx i hi],
      Finset.sum_eq_zero fun i hi ↦ by simp [hx i hi]]; simp
end DisjointIndicators

section PotentialTiltingDefs
variable {Ω X : Type*} [MeasurableSpace X]
/-- Potential-tilted intensity measure `Λ^{\langle g \rangle}` with density `x ↦ exp(-g x)`. -/
def potentialTiltedIntensity (Λ : Measure X) (g : X → ℝ≥0∞) : Measure X :=
  Λ.withDensity (fun x ↦ (ENNReal.expNeg (g x) : ℝ≥0∞))

/-- Defining equation for `ProbabilityTheory.potentialTiltedIntensity`. -/
theorem potentialTiltedIntensity_def (Λ : Measure X) (g : X → ℝ≥0∞) :
    potentialTiltedIntensity Λ g = Λ.withDensity (fun x ↦ (ENNReal.expNeg (g x) : ℝ≥0∞)) := (rfl)

/-- Set evaluation of `potentialTiltedIntensity Λ g` on a measurable set `B`. -/
@[simp, grind =] theorem potentialTiltedIntensity_apply (Λ : Measure X) (g : X → ℝ≥0∞) {B : Set X}
    (hB : MeasurableSet B) :
    potentialTiltedIntensity Λ g B = ∫⁻ x in B, (ENNReal.expNeg (g x) : ℝ≥0∞) ∂Λ :=
  withDensity_apply _ hB

/-- Zero potential leaves the intensity measure `Λ` unchanged. -/
@[simp, grind =] theorem potentialTiltedIntensity_zero (Λ : Measure X) :
    potentialTiltedIntensity Λ 0 = Λ := by ext B hB; simp [hB]

/-- Potential tilting preserves the zero intensity measure. -/
@[simp, grind =] theorem potentialTiltedIntensity_zero_measure (g : X → ℝ≥0∞) :
    potentialTiltedIntensity (0 : Measure X) g = 0 := by simp [potentialTiltedIntensity_def]

/-- Lebesgue integration against `potentialTiltedIntensity Λ g` for measurable `g, f : X → ℝ≥0∞`. -/
theorem lintegral_potentialTiltedIntensity (Λ : Measure X) {g f : X → ℝ≥0∞}
    (hg : Measurable g) (hf : Measurable f) :
    ∫⁻ x, f x ∂potentialTiltedIntensity Λ g = ∫⁻ x, (ENNReal.expNeg (g x) : ℝ≥0∞) * f x ∂Λ :=
  lintegral_withDensity_eq_lintegral_mul Λ
    (measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp hg)) hf

/-- Potential-tilted likelihood weight `W_g(ω)`, equal to
`exp(∫⁻ (1 - exp(-g)) ∂Λ) * exp(-∫⁻ g ∂N ω)` when `∫⁻ (1 - exp(-g)) ∂Λ ≠ ⊤`, and `0` otherwise. -/
def potentialTiltedWeight (N : Ω → Measure X) (Λ : Measure X) (g : X → ℝ≥0∞) (ω : Ω) : ℝ≥0∞ :=
  if (∫⁻ x, (1 - (ENNReal.expNeg (g x) : ℝ≥0∞)) ∂Λ) = ⊤ then 0
  else ENNReal.ofReal (Real.exp (∫⁻ x, (1 - (ENNReal.expNeg (g x) : ℝ≥0∞)) ∂Λ).toReal) *
    (ENNReal.expNeg (∫⁻ x, g x ∂N ω) : ℝ≥0∞)

/-- Defining equation for `ProbabilityTheory.potentialTiltedWeight`. -/
theorem potentialTiltedWeight_def (N : Ω → Measure X) (Λ : Measure X) (g : X → ℝ≥0∞) :
    potentialTiltedWeight N Λ g = fun ω ↦
      if (∫⁻ x, (1 - (ENNReal.expNeg (g x) : ℝ≥0∞)) ∂Λ) = ⊤ then 0
      else ENNReal.ofReal (Real.exp (∫⁻ x, (1 - (ENNReal.expNeg (g x) : ℝ≥0∞)) ∂Λ).toReal) *
        (ENNReal.expNeg (∫⁻ x, g x ∂N ω) : ℝ≥0∞) := (rfl)

/-- Pointwise evaluation of `potentialTiltedWeight N Λ g` at `ω : Ω`. -/
@[simp, grind =] theorem potentialTiltedWeight_apply (N : Ω → Measure X) (Λ : Measure X)
    (g : X → ℝ≥0∞) (ω : Ω) :
    potentialTiltedWeight N Λ g ω =
      if (∫⁻ x, (1 - (ENNReal.expNeg (g x) : ℝ≥0∞)) ∂Λ) = ⊤ then 0
      else ENNReal.ofReal (Real.exp (∫⁻ x, (1 - (ENNReal.expNeg (g x) : ℝ≥0∞)) ∂Λ).toReal) *
        (ENNReal.expNeg (∫⁻ x, g x ∂N ω) : ℝ≥0∞) := (rfl)

/-- Explicit evaluation of `potentialTiltedWeight` when the normalization integral is finite. -/
theorem potentialTiltedWeight_of_ne_top (N : Ω → Measure X) {Λ : Measure X} {g : X → ℝ≥0∞}
    (hg_fin : (∫⁻ x, (1 - (ENNReal.expNeg (g x) : ℝ≥0∞)) ∂Λ) ≠ ⊤) (ω : Ω) :
    potentialTiltedWeight N Λ g ω =
      ENNReal.ofReal (Real.exp (∫⁻ x, (1 - (ENNReal.expNeg (g x) : ℝ≥0∞)) ∂Λ).toReal) *
        (ENNReal.expNeg (∫⁻ x, g x ∂N ω) : ℝ≥0∞) := by
  rw [potentialTiltedWeight_apply, ite_eq_right_iff.mpr fun h ↦ False.elim (hg_fin h)]

/-- Explicit evaluation of `potentialTiltedWeight` when the normalization integral is infinite. -/
theorem potentialTiltedWeight_of_eq_top (N : Ω → Measure X) {Λ : Measure X} {g : X → ℝ≥0∞}
    (hg_top : (∫⁻ x, (1 - (ENNReal.expNeg (g x) : ℝ≥0∞)) ∂Λ) = ⊤) (ω : Ω) :
    potentialTiltedWeight N Λ g ω = 0 := by simp [hg_top]

/-- Zero potential gives constant likelihood weight `1`. -/
@[simp, grind =] theorem potentialTiltedWeight_zero (N : Ω → Measure X) (Λ : Measure X) :
    potentialTiltedWeight N Λ 0 = 1 := by ext ω; simp

/-- Void-conditioning specialization of `potentialTiltedWeight` at `A.indicator (fun _ ↦ ⊤)`. -/
theorem potentialTiltedWeight_indicator_top (N : Ω → Measure X) (Λ : Measure X)
    {A : Set X} (hA : MeasurableSet A) (hA_fin : Λ A ≠ ⊤) (ω : Ω) :
    potentialTiltedWeight N Λ (A.indicator fun _ ↦ (⊤ : ℝ≥0∞)) ω =
      {ω' | N ω' A = 0}.indicator (fun _ ↦ ENNReal.ofReal (Real.exp (Λ.real A))) ω := by
  have h1 : (fun x ↦ 1 - (ENNReal.expNeg (A.indicator (fun _ ↦ (⊤ : ℝ≥0∞)) x) : ℝ≥0∞)) =
      A.indicator 1 := by ext x; by_cases hx : x ∈ A <;> simp [hx]
  rw [potentialTiltedWeight_apply, h1, lintegral_indicator_one hA,
    ite_eq_right_iff.mpr fun h ↦ False.elim (hA_fin h), lintegral_indicator_const hA,
    ← measureReal_def]
  by_cases h0 : N ω A = 0 <;> simp [h0]

/-- Tilting `Λ` by `A.indicator (fun _ ↦ ⊤)` restricts `Λ` to `Aᶜ`. -/
theorem potentialTiltedIntensity_indicator_top (Λ : Measure X) {A : Set X} (hA : MeasurableSet A) :
    potentialTiltedIntensity Λ (A.indicator fun _ ↦ (⊤ : ℝ≥0∞)) = Λ.restrict Aᶜ := by
  rw [potentialTiltedIntensity_def, ← withDensity_indicator_one hA.compl]
  congr 1; ext x; by_cases hx : x ∈ A <;> simp [hx]
end PotentialTiltingDefs

section PotentialTiltingMeasure
variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
/-- Measurability of `potentialTiltedWeight N Λ g` when `N` and `g` are measurable. -/
@[fun_prop] theorem measurable_potentialTiltedWeight {N : Ω → Measure X} (hN : Measurable N)
    (Λ : Measure X) {g : X → ℝ≥0∞} (hg : Measurable g) :
    Measurable (potentialTiltedWeight N Λ g) := by
  by_cases htop : (∫⁻ x, (1 - (ENNReal.expNeg (g x) : ℝ≥0∞)) ∂Λ) = ⊤
  · exact funext (potentialTiltedWeight_of_eq_top N htop) ▸ measurable_const
  · exact funext (potentialTiltedWeight_of_ne_top N htop) ▸
      measurable_const.mul (Measure.measurable_expNeg_lintegral hN hg)

/-- Potential-tilted sample-space measure `P.withDensity (potentialTiltedWeight N Λ g)`. -/
def potentialTiltedMeasure (P : Measure Ω) (N : Ω → Measure X) (Λ : Measure X)
    (g : X → ℝ≥0∞) : Measure Ω := P.withDensity (potentialTiltedWeight N Λ g)

/-- Defining equation for `ProbabilityTheory.potentialTiltedMeasure`. -/
theorem potentialTiltedMeasure_def (P : Measure Ω) (N : Ω → Measure X) (Λ : Measure X)
    (g : X → ℝ≥0∞) :
    potentialTiltedMeasure P N Λ g = P.withDensity (potentialTiltedWeight N Λ g) := (rfl)

/-- Set evaluation of `potentialTiltedMeasure P N Λ g` on a measurable event `E`. -/
@[simp, grind =] theorem potentialTiltedMeasure_apply (P : Measure Ω) (N : Ω → Measure X)
    (Λ : Measure X) (g : X → ℝ≥0∞) {E : Set Ω} (hE : MeasurableSet E) :
    potentialTiltedMeasure P N Λ g E = ∫⁻ ω in E, potentialTiltedWeight N Λ g ω ∂P :=
  withDensity_apply _ hE

/-- Zero potential leaves the sample-space measure `P` unchanged. -/
@[simp, grind =] theorem potentialTiltedMeasure_zero (P : Measure Ω) (N : Ω → Measure X)
    (Λ : Measure X) : potentialTiltedMeasure P N Λ 0 = P := by ext E hE; simp [hE]

/-- Potential tilting preserves the zero sample-space measure. -/
@[simp, grind =] theorem potentialTiltedMeasure_zero_measure (N : Ω → Measure X) (Λ : Measure X)
    (g : X → ℝ≥0∞) : potentialTiltedMeasure (0 : Measure Ω) N Λ g = 0 := by
  simp [potentialTiltedMeasure_def]

/-- Void-conditioning specialization of `potentialTiltedMeasure` as a scaled restriction. -/
theorem potentialTiltedMeasure_indicator_top_eq_smul_restrict
    (P : Measure Ω) {N : Ω → Measure X} (hN : Measurable N) (Λ : Measure X)
    {A : Set X} (hA : MeasurableSet A) (hA_fin : Λ A ≠ ⊤) :
    potentialTiltedMeasure P N Λ (A.indicator fun _ ↦ (⊤ : ℝ≥0∞)) =
      ENNReal.ofReal (Real.exp (Λ.real A)) • P.restrict {ω | N ω A = 0} := by
  have hvoid : MeasurableSet {ω | N ω A = 0} :=
    measurableSet_eq_fun ((Measure.measurable_coe hA).comp hN) measurable_const
  have hw : potentialTiltedWeight N Λ (A.indicator fun _ ↦ (⊤ : ℝ≥0∞)) =
      ENNReal.ofReal (Real.exp (Λ.real A)) • ({ω | N ω A = 0}.indicator 1) := by
    ext ω; rw [potentialTiltedWeight_indicator_top N Λ hA hA_fin ω]
    by_cases h0 : N ω A = 0 <;> simp [h0]
  rw [potentialTiltedMeasure_def, hw, withDensity_smul _ (measurable_one.indicator hvoid),
    withDensity_indicator_one hvoid]
end PotentialTiltingMeasure

section SetCountTiltingDefs
variable {Ω X : Type*} [MeasurableSpace X]
/-- Set-tilted intensity measure `Λ^{a, A}` with density `x ↦ exp(-a * 1_A(x))` for any `a : ℝ`. -/
def poissonTiltedIntensity (Λ : Measure X) (a : ℝ) (A : Set X) : Measure X :=
  Λ.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-a * A.indicator 1 x)))

/-- Defining equation for `ProbabilityTheory.poissonTiltedIntensity`. -/
theorem poissonTiltedIntensity_def (Λ : Measure X) (a : ℝ) (A : Set X) :
    poissonTiltedIntensity Λ a A =
      Λ.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-a * A.indicator 1 x))) := (rfl)

/-- Set evaluation of `poissonTiltedIntensity Λ a A` on a measurable set `B`. -/
@[simp, grind =] theorem poissonTiltedIntensity_apply (Λ : Measure X) (a : ℝ) (A : Set X)
    {B : Set X} (hB : MeasurableSet B) : poissonTiltedIntensity Λ a A B =
      ∫⁻ x in B, ENNReal.ofReal (Real.exp (-a * A.indicator 1 x)) ∂Λ := withDensity_apply _ hB

/-- Zero tilt parameter `a = 0` leaves the intensity measure `Λ` unchanged. -/
@[simp, grind =] theorem poissonTiltedIntensity_zero (Λ : Measure X) (A : Set X) :
    poissonTiltedIntensity Λ 0 A = Λ := by ext B hB; simp [hB]

/-- Tilting on the empty window `∅` leaves the intensity measure `Λ` unchanged. -/
@[simp, grind =] theorem poissonTiltedIntensity_empty (Λ : Measure X) (a : ℝ) :
    poissonTiltedIntensity Λ a ∅ = Λ := by ext B hB; simp [hB]

/-- Set-tilted Radon–Nikodym density
`Z_{a, A}(ω) = exp((∫ x, (1 - exp(-(a * 1_A(x)))) ∂Λ) - a * (N ω).real A)` on `Ω`. -/
def poissonTiltedDensity (N : Ω → Measure X) (Λ : Measure X) (a : ℝ) (A : Set X) (ω : Ω) : ℝ :=
  Real.exp ((∫ x, (1 - Real.exp (-(a * A.indicator 1 x))) ∂Λ) - a * (N ω).real A)

/-- Defining equation for `ProbabilityTheory.poissonTiltedDensity`. -/
theorem poissonTiltedDensity_def (N : Ω → Measure X) (Λ : Measure X) (a : ℝ) (A : Set X) :
    poissonTiltedDensity N Λ a A = fun ω ↦
      Real.exp ((∫ x, (1 - Real.exp (-(a * A.indicator 1 x))) ∂Λ) - a * (N ω).real A) := (rfl)

/-- Pointwise evaluation of `poissonTiltedDensity N Λ a A` at `ω : Ω`. -/
@[simp, grind =] theorem poissonTiltedDensity_apply (N : Ω → Measure X) (Λ : Measure X) (a : ℝ)
    (A : Set X) (ω : Ω) : poissonTiltedDensity N Λ a A ω =
      Real.exp ((∫ x, (1 - Real.exp (-(a * A.indicator 1 x))) ∂Λ) - a * (N ω).real A) := (rfl)

/-- `poissonTiltedDensity N Λ a A ω` is strictly positive for all `ω : Ω` and all `a : ℝ`. -/
theorem poissonTiltedDensity_pos (N : Ω → Measure X) (Λ : Measure X) (a : ℝ) (A : Set X) (ω : Ω) :
    0 < poissonTiltedDensity N Λ a A ω := Real.exp_pos _

/-- Zero tilt parameter `a = 0` gives constant Radon–Nikodym density `1`. -/
@[simp, grind =] theorem poissonTiltedDensity_zero (N : Ω → Measure X) (Λ : Measure X) (A : Set X) :
    poissonTiltedDensity N Λ 0 A = 1 := by ext ω; simp

/-- Tilting on the empty window `∅` gives constant Radon–Nikodym density `1`. -/
@[simp, grind =] theorem poissonTiltedDensity_empty (N : Ω → Measure X) (Λ : Measure X) (a : ℝ) :
    poissonTiltedDensity N Λ a ∅ = 1 := by ext ω; simp

/-- Explicit evaluation of `poissonTiltedDensity` on measurable `A` via `(1 - exp(-a)) * Λ.real A`
(representing the convergent normalization integral when `Λ A ≠ ⊤`). -/
theorem poissonTiltedDensity_eq_of_lt_top (N : Ω → Measure X) {Λ : Measure X} (a : ℝ)
    {A : Set X} (hA : MeasurableSet A) (ω : Ω) :
    poissonTiltedDensity N Λ a A ω =
      Real.exp ((1 - Real.exp (-a)) * Λ.real A - a * (N ω).real A) := by
  have hpt : (fun x ↦ 1 - Real.exp (-(a * A.indicator 1 x))) =
      A.indicator (fun _ ↦ 1 - Real.exp (-a)) := by ext x; by_cases hx : x ∈ A <;> simp [hx]
  rw [poissonTiltedDensity_apply, hpt, integral_indicator_const _ hA, smul_eq_mul, mul_comm]

/-- Bochner integration against `poissonTiltedIntensity Λ a A` for `a : ℝ` and measurable `A`. -/
theorem integral_poissonTiltedIntensity {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Λ : Measure X) (a : ℝ) {A : Set X} (hA : MeasurableSet A) (f : X → E) :
    ∫ x, f x ∂poissonTiltedIntensity Λ a A = ∫ x, Real.exp (-a * A.indicator 1 x) • f x ∂Λ := by
  have hmeas : Measurable fun x ↦ ENNReal.ofReal (Real.exp (-a * A.indicator 1 x)) :=
    ((measurable_const.indicator hA).const_mul (-a)).exp.ennreal_ofReal
  rw [poissonTiltedIntensity_def,
    integral_withDensity_eq_integral_toReal_smul hmeas (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by
    dsimp only; rw [ENNReal.toReal_ofReal (Real.exp_nonneg _)])

/-- For **all** `a : ℝ` (both `a ≥ 0` and `a < 0`), `f : X → E` is integrable against
`poissonTiltedIntensity Λ a A` iff `Λ`-integrable. -/
theorem integrable_poissonTiltedIntensity_iff {E : Type*} [NormedAddCommGroup E]
    {Λ : Measure X} {a : ℝ} {A : Set X} (hA : MeasurableSet A) {f : X → E} :
    Integrable f (poissonTiltedIntensity Λ a A) ↔ Integrable f Λ := by
  have hd : Measurable fun x ↦ ENNReal.ofReal (Real.exp (-a * A.indicator 1 x)) :=
    ((measurable_const.indicator hA).const_mul (-a)).exp.ennreal_ofReal
  have hpos : ∀ᵐ x ∂Λ, ENNReal.ofReal (Real.exp (-a * A.indicator 1 x)) ≠ 0 :=
    ae_of_all _ fun _ ↦ (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have haesm :
      AEStronglyMeasurable f (poissonTiltedIntensity Λ a A) ↔ AEStronglyMeasurable f Λ := by
    rw [poissonTiltedIntensity_def]
    refine ⟨fun hf ↦ hf.mono_ac <| Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_,
      fun hf ↦ hf.mono_ac (withDensity_absolutelyContinuous _ _)⟩
    rw [withDensity_apply _ hs, lintegral_eq_zero_iff hd] at h0
    have hs0 := ((ae_restrict_iff' hs).mp h0).mp (hpos.mono fun x hx hsx hxs ↦ hx (hsx hxs))
    simpa only [ae_iff, not_imp, not_false_eq_true, and_true, ofPred_mem_eq] using hs0
  refine ⟨fun hf ↦ ?_, fun hf ↦ ?_⟩
  · have hfm := haesm.mp hf.aestronglyMeasurable
    have hn := (integrable_withDensity_iff hd
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)).mp (poissonTiltedIntensity_def Λ a A ▸ hf.norm)
    refine (integrable_norm_iff hfm).mp
      ((hn.const_mul (max (Real.exp a) 1)).mono' hfm.norm (ae_of_all _ fun x ↦ ?_))
    rw [Real.norm_of_nonneg (norm_nonneg _), ENNReal.toReal_ofReal (Real.exp_nonneg _)]
    by_cases hx : x ∈ A
    · simp only [hx, indicator_of_mem, Pi.one_apply, mul_one]
      calc ‖f x‖ = Real.exp a * (‖f x‖ * Real.exp (-a)) := by
            rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
        _ ≤ max (Real.exp a) 1 * (‖f x‖ * Real.exp (-a)) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · simp only [hx, not_false_eq_true, indicator_of_notMem, mul_zero, Real.exp_zero, mul_one]
      exact le_mul_of_one_le_left (norm_nonneg _) (le_max_right _ _)
  · have hfm := haesm.mpr hf.aestronglyMeasurable
    refine (integrable_norm_iff hfm).mp ?_
    rw [poissonTiltedIntensity_def,
      integrable_withDensity_iff hd (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine (hf.norm.const_mul (max (Real.exp (-a)) 1)).mono'
      (hf.aestronglyMeasurable.norm.mul hd.ennreal_toReal.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) ENNReal.toReal_nonneg),
      ENNReal.toReal_ofReal (Real.exp_nonneg _), mul_comm]
    exact mul_le_mul_of_nonneg_right (by by_cases hx : x ∈ A <;> simp [hx]) (norm_nonneg _)

/-- Finiteness of measurable sets is preserved in both directions by `poissonTiltedIntensity`. -/
theorem poissonTiltedIntensity_ne_top_iff {Λ : Measure X} {a : ℝ} {A B : Set X}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    poissonTiltedIntensity Λ a A B ≠ ⊤ ↔ Λ B ≠ ⊤ := by
  have h1 : Integrable (B.indicator fun _ : X ↦ (1 : ℝ)) (poissonTiltedIntensity Λ a A) ↔
      poissonTiltedIntensity Λ a A B ≠ ⊤ := by
    rw [integrable_indicator_iff hB, integrableOn_const_iff]; simp [lt_top_iff_ne_top]
  have h2 : Integrable (B.indicator fun _ : X ↦ (1 : ℝ)) Λ ↔ Λ B ≠ ⊤ := by
    rw [integrable_indicator_iff hB, integrableOn_const_iff]; simp [lt_top_iff_ne_top]
  exact h1.symm.trans ((integrable_poissonTiltedIntensity_iff hA).trans h2)
end SetCountTiltingDefs

section SetCountTiltingMeasure
variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
/-- Set-tilted sample-space measure `P^{a, A}` with density `poissonTiltedDensity N Λ a A`. -/
def poissonTiltedProb (P : Measure Ω) (N : Ω → Measure X) (Λ : Measure X)
    (a : ℝ) (A : Set X) : Measure Ω :=
  P.withDensity (fun ω ↦ ENNReal.ofReal (poissonTiltedDensity N Λ a A ω))

/-- Defining equation for `ProbabilityTheory.poissonTiltedProb`. -/
theorem poissonTiltedProb_def (P : Measure Ω) (N : Ω → Measure X) (Λ : Measure X)
    (a : ℝ) (A : Set X) : poissonTiltedProb P N Λ a A =
      P.withDensity (fun ω ↦ ENNReal.ofReal (poissonTiltedDensity N Λ a A ω)) := (rfl)

/-- Set evaluation of `poissonTiltedProb P N Λ a A` on a measurable event `E`. -/
@[simp, grind =] theorem poissonTiltedProb_apply (P : Measure Ω) (N : Ω → Measure X) (Λ : Measure X)
    (a : ℝ) (A : Set X) {E : Set Ω} (hE : MeasurableSet E) : poissonTiltedProb P N Λ a A E =
      ∫⁻ ω in E, ENNReal.ofReal (poissonTiltedDensity N Λ a A ω) ∂P := withDensity_apply _ hE

/-- Zero tilt parameter `a = 0` leaves the sample-space measure `P` unchanged. -/
@[simp, grind =] theorem poissonTiltedProb_zero (P : Measure Ω) (N : Ω → Measure X) (Λ : Measure X)
    (A : Set X) : poissonTiltedProb P N Λ 0 A = P := by ext E hE; simp [hE]

/-- Tilting on the empty window `∅` leaves the sample-space measure `P` unchanged. -/
@[simp, grind =] theorem poissonTiltedProb_empty (P : Measure Ω) (N : Ω → Measure X) (Λ : Measure X)
    (a : ℝ) : poissonTiltedProb P N Λ a ∅ = P := by ext E hE; simp [hE]

/-- Measurability of `poissonTiltedDensity N Λ a A` whenever `ω ↦ (N ω).real A` is measurable. -/
@[fun_prop] theorem measurable_poissonTiltedDensity {N : Ω → Measure X} {Λ : Measure X} {a : ℝ}
    {A : Set X} (hA_meas : Measurable fun ω ↦ (N ω).real A) :
    Measurable (poissonTiltedDensity N Λ a A) := (measurable_const.sub (hA_meas.const_mul a)).exp

/-- Mutual absolute continuity of `poissonTiltedProb P N Λ a A` and `P` for all `a : ℝ`. -/
theorem ae_poissonTiltedProb_iff {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X}
    {a : ℝ} {A : Set X} (hA_meas : Measurable fun ω ↦ (N ω).real A) {p : Ω → Prop} :
    (∀ᵐ ω ∂poissonTiltedProb P N Λ a A, p ω) ↔ ∀ᵐ ω ∂P, p ω := by
  rw [poissonTiltedProb_def,
    ae_withDensity_iff (measurable_poissonTiltedDensity hA_meas).ennreal_ofReal]
  exact eventually_congr (ae_of_all _ fun ω ↦ by
    have hne := (ENNReal.ofReal_pos.mpr (poissonTiltedDensity_pos N Λ a A ω)).ne'
    exact ⟨fun h ↦ h hne, fun h _ ↦ h⟩)
end SetCountTiltingMeasure

end ProbabilityTheory

namespace TauCeti.Probability

section PotentialTiltingClosure
variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X}
private lemma one_sub_expNeg_add (a b : ℝ≥0∞) :
    1 - (ENNReal.expNeg (a + b) : ℝ≥0∞) = (1 - (ENNReal.expNeg a : ℝ≥0∞)) +
      (ENNReal.expNeg a : ℝ≥0∞) * (1 - (ENNReal.expNeg b : ℝ≥0∞)) := by
  have ha1 := ENNReal.expNeg_le_one a; have hb1 := ENNReal.expNeg_le_one b
  have hab := mul_le_of_le_one_right (bot_le : 0 ≤ ENNReal.expNeg a) hb1
  rw [ENNReal.expNeg_add, ← ENNReal.coe_one, ← ENNReal.coe_sub, ← ENNReal.coe_sub,
    ← ENNReal.coe_sub, ← ENNReal.coe_mul, ← ENNReal.coe_add]
  exact congrArg ENNReal.ofNNReal <| NNReal.eq <| by
    simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_sub ha1, NNReal.coe_sub hb1,
      NNReal.coe_sub (hab.trans ha1), NNReal.coe_one]; ring

private lemma ofReal_exp_real_mul_expNeg (x : ℝ≥0) :
    ENNReal.ofReal (Real.exp x) * ((Real.exp (-(x : ℝ))).toNNReal : ℝ≥0∞) = 1 := by
  change ((Real.exp x).toNNReal : ℝ≥0∞) * ((Real.exp (-(x : ℝ))).toNNReal : ℝ≥0∞) = 1
  rw [← ENNReal.coe_mul, ← Real.toNNReal_mul (Real.exp_nonneg _), ← Real.exp_add,
    add_neg_cancel, Real.exp_zero, Real.toNNReal_one, ENNReal.coe_one]

private lemma ofReal_exp_toReal_mul_expNeg_add {c r : ℝ≥0∞} (hc : c ≠ ⊤) :
    ENNReal.ofReal (Real.exp c.toReal) * (ENNReal.expNeg (c + r) : ℝ≥0∞) =
      (ENNReal.expNeg r : ℝ≥0∞) := by
  lift c to ℝ≥0 using hc
  rw [ENNReal.expNeg_add, ENNReal.coe_mul, ← mul_assoc, ENNReal.coe_toReal, ENNReal.expNeg_coe,
    ofReal_exp_real_mul_expNeg, one_mul]

/-- **Laplace functional of an extended potential-tilted Poisson random measure** (without
`[SigmaFinite Λ]`): when `∫⁻ x, (1 - expNeg (g x)) ∂Λ ≠ ⊤`, the Laplace functional of `N` under
`potentialTiltedMeasure P N Λ g` matches that of `potentialTiltedIntensity Λ g`. -/
theorem IsPoissonRandomMeasure.laplaceFunctional_potentialTiltedMeasure
    (h : IsPoissonRandomMeasure P N Λ) {g : X → ℝ≥0∞} (hg : Measurable g)
    (hg_fin : (∫⁻ x, (1 - (ENNReal.expNeg (g x) : ℝ≥0∞)) ∂Λ) ≠ ⊤)
    {f : X → ℝ≥0∞} (hf : Measurable f) :
    (potentialTiltedMeasure P N Λ g).laplaceFunctional N f =
      (ENNReal.expNeg (∫⁻ x, 1 - (ENNReal.expNeg (f x) : ℝ≥0∞)
        ∂potentialTiltedIntensity Λ g) : ℝ≥0∞) := by
  rw [Measure.laplaceFunctional_def, potentialTiltedMeasure_def,
    lintegral_withDensity_eq_lintegral_mul P (measurable_potentialTiltedWeight h.measurable Λ hg)
      (Measure.measurable_expNeg_lintegral h.measurable hf)]
  have hpt (ω : Ω) :
      (potentialTiltedWeight N Λ g * fun ω' ↦ (ENNReal.expNeg (∫⁻ x, f x ∂N ω') : ℝ≥0∞)) ω =
        ENNReal.ofReal (Real.exp (∫⁻ x, (1 - (ENNReal.expNeg (g x) : ℝ≥0∞)) ∂Λ).toReal) *
          (ENNReal.expNeg (∫⁻ x, (g + f) x ∂N ω) : ℝ≥0∞) := by
    dsimp only [Pi.mul_apply, Pi.add_apply]
    rw [potentialTiltedWeight_of_ne_top N hg_fin ω, lintegral_add_left hg, ENNReal.expNeg_add,
      ENNReal.coe_mul, mul_assoc]
  simp_rw [hpt]
  rw [lintegral_const_mul _ (Measure.measurable_expNeg_lintegral h.measurable (hg.add hf)),
    ← Measure.laplaceFunctional_def, h.laplaceFunctional_eq_expNeg (hg.add hf)]
  have hm1 : Measurable fun x ↦ 1 - (ENNReal.expNeg (g x) : ℝ≥0∞) := by fun_prop
  have hm2 : Measurable fun x ↦ 1 - (ENNReal.expNeg (f x) : ℝ≥0∞) := by fun_prop
  simp_rw [Pi.add_apply, one_sub_expNeg_add]
  rw [lintegral_add_left hm1, ← lintegral_potentialTiltedIntensity Λ hg hm2]
  exact ofReal_exp_toReal_mul_expNeg_add hg_fin

/-- Under `∫⁻ x, (1 - expNeg (g x)) ∂Λ ≠ ⊤`, `potentialTiltedMeasure P N Λ g` is a probability
measure on `Ω`. -/
theorem IsPoissonRandomMeasure.isProbabilityMeasure_potentialTiltedMeasure
    (h : IsPoissonRandomMeasure P N Λ) {g : X → ℝ≥0∞} (hg : Measurable g)
    (hg_fin : (∫⁻ x, (1 - (ENNReal.expNeg (g x) : ℝ≥0∞)) ∂Λ) ≠ ⊤) :
    IsProbabilityMeasure (potentialTiltedMeasure P N Λ g) := by
  constructor
  rw [← Measure.laplaceFunctional_zero_test (potentialTiltedMeasure P N Λ g) N,
    h.laplaceFunctional_potentialTiltedMeasure hg hg_fin (f := 0) measurable_const]; simp

/-- **Closure of Poisson random measures under extended nonnegative potential tilting** (without
`[SigmaFinite Λ]`): if `g : X → ℝ≥0∞` is measurable and `∫⁻ x, (1 - expNeg (g x)) ∂Λ ≠ ⊤`, then `N`
under `potentialTiltedMeasure P N Λ g` is Poisson with intensity `potentialTiltedIntensity Λ g`. -/
theorem IsPoissonRandomMeasure.potentialTilted
    (h : IsPoissonRandomMeasure P N Λ) {g : X → ℝ≥0∞} (hg : Measurable g)
    (hg_fin : (∫⁻ x, (1 - (ENNReal.expNeg (g x) : ℝ≥0∞)) ∂Λ) ≠ ⊤) :
    IsPoissonRandomMeasure (potentialTiltedMeasure P N Λ g) N (potentialTiltedIntensity Λ g) :=
  isPoissonRandomMeasure_of_laplaceFunctional h.measurable
    fun _ hf ↦ h.laplaceFunctional_potentialTiltedMeasure hg hg_fin hf

private lemma lintegral_one_sub_expNeg_ofReal_ne_top {φ : X → ℝ} (hφ : Measurable φ)
    (hφ0 : ∀ x, 0 ≤ φ x) (hφ_int : Integrable (fun x ↦ min ‖φ x‖ 1) Λ) :
    (∫⁻ x, (1 - (ENNReal.expNeg (ENNReal.ofReal (φ x)) : ℝ≥0∞)) ∂Λ) ≠ ⊤ := by
  have hint := integrable_one_sub_exp_neg_of_integrable_min hφ hφ0
    (by simpa only [Real.norm_eq_abs] using hφ_int)
  have hlt := (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x ↦
    Real.one_sub_exp_neg_nonneg (hφ0 x))).mp hint.hasFiniteIntegral
  refine ne_of_lt (lt_of_eq_of_lt (lintegral_congr fun x ↦ ?_) hlt)
  change 1 - (ENNReal.expNeg (Real.toNNReal (φ x) : ℝ≥0∞) : ℝ≥0∞) = _
  rw [ENNReal.expNeg_coe, ENNReal.ofReal_sub _ (Real.exp_nonneg _), ENNReal.ofReal_one]
  simp [Real.coe_toNNReal (φ x) (hφ0 x), ENNReal.ofReal]

/-- **Kingman-potential specialization (probability measure)** under `0 ≤ φ x` and
`Integrable (fun x ↦ min ‖φ x‖ 1) Λ`. -/
theorem IsPoissonRandomMeasure.isProbabilityMeasure_potentialTiltedMeasure_ofReal
    (h : IsPoissonRandomMeasure P N Λ) {φ : X → ℝ} (hφ : Measurable φ)
    (hφ0 : ∀ x, 0 ≤ φ x) (hφ_int : Integrable (fun x ↦ min ‖φ x‖ 1) Λ) :
    IsProbabilityMeasure (potentialTiltedMeasure P N Λ (fun x ↦ ENNReal.ofReal (φ x))) :=
  h.isProbabilityMeasure_potentialTiltedMeasure hφ.ennreal_ofReal
    (lintegral_one_sub_expNeg_ofReal_ne_top hφ hφ0 hφ_int)

/-- **Kingman-potential specialization (Poisson closure)**: tilting by `x ↦ ENNReal.ofReal (φ x)`
under `0 ≤ φ x` and `Integrable (fun x ↦ min ‖φ x‖ 1) Λ` yields intensity `e^{-φ(x)} Λ(dx)`. -/
theorem IsPoissonRandomMeasure.potentialTilted_ofReal
    (h : IsPoissonRandomMeasure P N Λ) {φ : X → ℝ} (hφ : Measurable φ)
    (hφ0 : ∀ x, 0 ≤ φ x) (hφ_int : Integrable (fun x ↦ min ‖φ x‖ 1) Λ) :
    IsPoissonRandomMeasure
      (potentialTiltedMeasure P N Λ (fun x ↦ ENNReal.ofReal (φ x))) N
      (Λ.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-φ x)))) := by
  have htilt := h.potentialTilted hφ.ennreal_ofReal
    (lintegral_one_sub_expNeg_ofReal_ne_top hφ hφ0 hφ_int)
  have hInt : potentialTiltedIntensity Λ (fun x ↦ ENNReal.ofReal (φ x)) =
      Λ.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-φ x))) := by
    rw [potentialTiltedIntensity_def]; congr 1; ext x
    change (ENNReal.expNeg (Real.toNNReal (φ x) : ℝ≥0∞) : ℝ≥0∞) = _
    rw [ENNReal.expNeg_coe, Real.coe_toNNReal (φ x) (hφ0 x), ENNReal.ofReal]
  exact hInt ▸ htilt

/-- Void event probability `P {ω | N ω A = 0} = ENNReal.expNeg (Λ A)` for measurable `A`. -/
theorem IsPoissonRandomMeasure.measure_void_eq_expNeg
    (h : IsPoissonRandomMeasure P N Λ) {A : Set X} (hA : MeasurableSet A) :
    P {ω | N ω A = 0} = (ENNReal.expNeg (Λ A) : ℝ≥0∞) := by
  rw [← Measure.voidProb_def, h.voidProb_eq hA]

/-- **Identification of `∞`-indicator tilting with conditional probability `P[|{ω | N ω A = 0}]`**
when `A` is measurable with `Λ A ≠ ⊤`. -/
theorem IsPoissonRandomMeasure.potentialTiltedMeasure_indicator_top_eq_cond
    (h : IsPoissonRandomMeasure P N Λ) {A : Set X} (hA : MeasurableSet A) (hA_fin : Λ A ≠ ⊤) :
    potentialTiltedMeasure P N Λ (A.indicator fun _ ↦ (⊤ : ℝ≥0∞)) = P[|{ω | N ω A = 0}] := by
  rw [potentialTiltedMeasure_indicator_top_eq_smul_restrict P h.measurable Λ hA hA_fin,
    ProbabilityTheory.cond, h.measure_void_eq_expNeg hA]
  congr 1; refine ENNReal.eq_inv_of_mul_eq_one_left ?_
  rw [measureReal_def, ← ENNReal.coe_toNNReal_eq_toReal,
    (ENNReal.coe_toNNReal hA_fin).symm, ENNReal.expNeg_coe]
  exact ofReal_exp_real_mul_expNeg (Λ A).toNNReal

/-- For any measurable `A` with `Λ A ≠ ⊤`, `P[|{ω | N ω A = 0}]` is a probability measure. -/
theorem IsPoissonRandomMeasure.isProbabilityMeasure_cond_void
    (h : IsPoissonRandomMeasure P N Λ) {A : Set X} (hA : MeasurableSet A) (hA_fin : Λ A ≠ ⊤) :
    IsProbabilityMeasure (P[|{ω | N ω A = 0}]) := by
  let := h.isProbabilityMeasure
  exact cond_isProbabilityMeasure ((h.measure_void_eq_expNeg hA).symm ▸
    ENNReal.coe_ne_zero.mpr (ENNReal.expNeg_eq_zero_iff.not.mpr hA_fin))

/-- **Closure of Poisson random measures under void conditioning** (without `[SigmaFinite Λ]`):
conditioning `P` on `{ω | N ω A = 0}` when `Λ A ≠ ⊤` yields intensity `Λ.restrict Aᶜ`. -/
theorem IsPoissonRandomMeasure.cond_void
    (h : IsPoissonRandomMeasure P N Λ) {A : Set X} (hA : MeasurableSet A) (hA_fin : Λ A ≠ ⊤) :
    IsPoissonRandomMeasure (P[|{ω | N ω A = 0}]) N (Λ.restrict Aᶜ) := by
  have h1 : (fun x ↦ 1 - (ENNReal.expNeg (A.indicator (fun _ ↦ (⊤ : ℝ≥0∞)) x) : ℝ≥0∞)) =
      A.indicator 1 := by ext x; by_cases hx : x ∈ A <;> simp [hx]
  have htilt := h.potentialTilted (measurable_const.indicator hA)
    (by rwa [h1, lintegral_indicator_one hA])
  rwa [h.potentialTiltedMeasure_indicator_top_eq_cond hA hA_fin,
    potentialTiltedIntensity_indicator_top Λ hA] at htilt
end PotentialTiltingClosure

section SetCountTiltingClosure
variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X}
private lemma measurable_exp_neg_mass_mul_expNeg (a : ℝ) {f : X → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun ξ : Measure X ↦
      ENNReal.ofReal (Real.exp (-a * ξ.real univ)) * (ENNReal.expNeg (∫⁻ x, f x ∂ξ) : ℝ≥0∞) :=
  (((ENNReal.measurable_toReal.comp
    (Measure.measurable_coe (MeasurableSet.univ : MeasurableSet (univ : Set X)))).const_mul
    (-a)).exp.ennreal_ofReal).mul (Measure.measurable_expNeg_lintegral measurable_id hf)

private lemma lintegral_exp_neg_mass_finitePoissonLaw
    (r : ℝ≥0) (Q : Measure X) [IsProbabilityMeasure Q] (a : ℝ) {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ξ, ENNReal.ofReal (Real.exp (-a * ξ.real univ)) *
        (ENNReal.expNeg (∫⁻ x, f x ∂ξ) : ℝ≥0∞) ∂finitePoissonLaw r Q =
      ENNReal.ofReal (Real.exp (-(1 - Real.exp (-a)) * (r : ℝ))) *
        (ENNReal.expNeg (∫⁻ x, ENNReal.ofReal (Real.exp (-a)) *
          (1 - (ENNReal.expNeg (f x) : ℝ≥0∞)) ∂((r : ℝ≥0∞) • Q)) : ℝ≥0∞) := by
  have hm : Measurable fun x ↦ (ENNReal.expNeg (f x) : ℝ≥0∞) := by fun_prop
  rw [lintegral_finitePoissonLaw r Q (measurable_exp_neg_mass_mul_expNeg a hf)]
  have hdirac (n : ℕ) (x : ℕ → X) :
      ENNReal.ofReal (Real.exp (-a * (∑ i ∈ Finset.range n, Measure.dirac (x i)).real univ)) *
        (ENNReal.expNeg (∫⁻ y, f y ∂(∑ i ∈ Finset.range n, Measure.dirac (x i))) : ℝ≥0∞) =
      ENNReal.ofReal ((Real.exp (-a)) ^ n) *
        ∏ i ∈ Finset.range n, (ENNReal.expNeg (f (x i)) : ℝ≥0∞) := by
    rw [show (∑ i ∈ Finset.range n, Measure.dirac (x i)).real univ = (n : ℝ) by
        simp [measureReal_def],
      ← Real.exp_natCast_mul, mul_comm (n : ℝ)
          (-a), lintegral_finsetSum_measure, ENNReal.expNeg_sum,
      ENNReal.ofNNReal_finsetProd]
    exact congrArg _ (Finset.prod_congr rfl fun i _ ↦ by rw [lintegral_dirac' _ hf])
  simp_rw [hdirac]
  let b := ∫⁻ y, (ENNReal.expNeg (f y) : ℝ≥0∞) ∂Q
  have hb : b ≤ 1 := by
    simpa [b] using lintegral_mono (μ := Q)
      (fun y ↦ ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one (f y)))
  have hprod (n : ℕ) : ∫⁻ x : ℕ → X, ENNReal.ofReal ((Real.exp (-a)) ^ n) *
      (∏ i ∈ Finset.range n, (ENNReal.expNeg (f (x i)) : ℝ≥0∞))
      ∂Measure.infinitePi (fun _ : ℕ ↦ Q) = ENNReal.ofReal ((Real.exp (-a) * b.toReal) ^ n) := by
    have hprod_meas : Measurable fun x : ℕ → X ↦
        ∏ i ∈ Finset.range n, (ENNReal.expNeg (f (x i)) : ℝ≥0∞) :=
      Finset.measurable_fun_prod (Finset.range n) fun i _ ↦ hm.comp (measurable_pi_apply (a := i))
    have hpi_prod : ∫⁻ x : ℕ → X, ∏ i ∈ Finset.range n, (ENNReal.expNeg (f (x i)) : ℝ≥0∞)
        ∂Measure.infinitePi (fun _ : ℕ ↦ Q) = b ^ n := by
      rw [lintegral_prod_eq_prod_lintegral_of_indepFun (Finset.range n) _
        (iIndepFun_infinitePi (fun _ ↦ hm)) (fun i ↦ hm.comp (measurable_pi_apply i))]
      simp only [(measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Q) _).lintegral_comp hm,
        Finset.prod_const, Finset.card_range, b]
    rw [lintegral_const_mul _ hprod_meas, hpi_prod, mul_pow,
      ENNReal.ofReal_mul (pow_nonneg (Real.exp_nonneg _) n),
      ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hb)]
  simp_rw [hprod]
  rw [lintegral_ofReal_poissonMeasure
    (fun n ↦ pow_nonneg (mul_nonneg (Real.exp_nonneg _) ENNReal.toReal_nonneg) n) r
    (hasSum_pow_poissonMeasure r (Real.exp (-a) * b.toReal))]
  have hsub : ∫⁻ x, (1 - (ENNReal.expNeg (f x) : ℝ≥0∞)) ∂Q = 1 - b := by
    rw [lintegral_sub (by fun_prop) (ne_top_of_le_ne_top ENNReal.one_ne_top hb)
      (Eventually.of_forall fun x ↦ ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one (f x)))]
    simp [b]
  rw [lintegral_const_mul _ (by fun_prop), lintegral_smul_measure, hsub, smul_eq_mul]
  have hfin : ENNReal.ofReal (Real.exp (-a)) * ((r : ℝ≥0∞) * (1 - b)) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self))
  rw [← ENNReal.coe_toNNReal hfin, ENNReal.expNeg_coe]
  change ENNReal.ofReal _ = ((Real.exp _).toNNReal : ℝ≥0∞) * ((Real.exp _).toNNReal : ℝ≥0∞)
  rw [← ENNReal.coe_mul, ← Real.toNNReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  change ENNReal.ofReal _ = ENNReal.ofReal _
  congr 2
  rw [ENNReal.coe_toNNReal_eq_toReal, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.exp_nonneg _), ENNReal.toReal_mul, ENNReal.coe_toReal,
    ENNReal.toReal_sub_of_le hb ENNReal.one_ne_top, ENNReal.toReal_one]; ring

private lemma lintegral_exp_neg_measureReal_restrict
    (h : IsPoissonRandomMeasure P N Λ) (a : ℝ) {A : Set X} (hA : MeasurableSet A)
    (hA_fin : Λ A ≠ ⊤) {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (-a * (N ω).real A)) *
        (ENNReal.expNeg (∫⁻ x in A, f x ∂N ω) : ℝ≥0∞) ∂P =
      ENNReal.ofReal (Real.exp (-(1 - Real.exp (-a)) * Λ.real A)) *
        (ENNReal.expNeg (∫⁻ x in A, ENNReal.ofReal (Real.exp (-a)) *
          (1 - (ENNReal.expNeg (f x) : ℝ≥0∞)) ∂Λ) : ℝ≥0∞) := by
  let μ := Λ.restrict A
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hA_fin
  have hlaw : P.map (fun ω ↦ (N ω).restrict A) = μ.finitePoissonLawOf := by
    have hid := (h.restrict hA).map_eq (isPoissonRandomMeasure_of_laplaceFunctional
      measurable_id fun _ hg ↦ Measure.laplaceFunctional_finitePoissonLawOf _ hg)
    rwa [Measure.map_id] at hid
  have hmap :=
    lintegral_map (measurable_exp_neg_mass_mul_expNeg a hf) (h.restrict hA).measurable (μ := P)
  have hfin_eq : ∫⁻ ξ, ENNReal.ofReal (Real.exp (-a * ξ.real univ)) *
      (ENNReal.expNeg (∫⁻ x, f x ∂ξ) : ℝ≥0∞) ∂μ.finitePoissonLawOf =
      ENNReal.ofReal (Real.exp (-(1 - Real.exp (-a)) * μ.real univ)) *
        (ENNReal.expNeg (∫⁻ x, ENNReal.ofReal (Real.exp (-a)) *
          (1 - (ENNReal.expNeg (f x) : ℝ≥0∞)) ∂μ) : ℝ≥0∞) := by
    by_cases hμ : μ = 0
    · rw [hμ, Measure.finitePoissonLawOf_zero,
        lintegral_dirac' _ (measurable_exp_neg_mass_mul_expNeg a hf)]; simp
    · let : NeZero μ := ⟨hμ⟩
      rw [Measure.finitePoissonLawOf_def, lintegral_exp_neg_mass_finitePoissonLaw _ _ a hf,
        show ((μ univ).toNNReal : ℝ≥0∞) • ((μ univ)⁻¹ • μ) = μ by
          rw [ENNReal.coe_toNNReal (measure_ne_top μ univ), smul_smul,
            ENNReal.mul_inv_cancel (NeZero.ne (μ univ)) (measure_ne_top μ univ), one_smul],
        measureReal_def, ENNReal.coe_toNNReal_eq_toReal]
  rw [hlaw, hfin_eq] at hmap
  have heq : (fun ω ↦ ENNReal.ofReal (Real.exp (-a * ((N ω).restrict A).real univ)) *
      (ENNReal.expNeg (∫⁻ x in A, f x ∂N ω) : ℝ≥0∞)) =
      fun ω ↦ ENNReal.ofReal (Real.exp (-a * (N ω).real A)) *
        (ENNReal.expNeg (∫⁻ x in A, f x ∂N ω) : ℝ≥0∞) := by ext ω; simp [measureReal_def]
  rw [← heq]
  simpa only [μ, measureReal_def, Measure.restrict_apply MeasurableSet.univ, univ_inter]
    using hmap.symm

/-- Measurability of `ω ↦ (N ω).real B` for any Poisson random measure `N` and measurable `B`. -/
theorem IsPoissonRandomMeasure.measurable_measureReal
    (h : IsPoissonRandomMeasure P N Λ) {B : Set X} (hB : MeasurableSet B) :
    Measurable fun ω ↦ (N ω).real B :=
  ENNReal.measurable_toReal.comp ((Measure.measurable_coe hB).comp h.measurable)

/-- **All-sign exponential moment of a finite-intensity set count**: for **all** `a : ℝ` (both
`a ≥ 0` and `a < 0`) and measurable `A` with `Λ A ≠ ⊤`, `ω ↦ exp(-a * (N ω).real A)` is
`P`-integrable. -/
theorem IsPoissonRandomMeasure.integrable_exp_neg_mul_measureReal
    (h : IsPoissonRandomMeasure P N Λ) (a : ℝ) {A : Set X}
    (hA : MeasurableSet A) (hA_fin : Λ A ≠ ⊤) :
    Integrable (fun ω ↦ Real.exp (-a * (N ω).real A)) P := by
  refine ⟨(((h.measurable_measureReal hA).const_mul (-a)).exp).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ Real.exp_nonneg _)).mpr ?_⟩
  have hlin :=
    lintegral_exp_neg_measureReal_restrict h a hA hA_fin (f := fun _ ↦ 0) measurable_const
  simp only [lintegral_const, zero_mul, ENNReal.expNeg_zero, ENNReal.coe_one, mul_one, tsub_self,
    mul_zero] at hlin
  exact hlin ▸ ENNReal.ofReal_lt_top

/-- **All-sign moment-generating / Laplace transform of a finite-intensity set count**: for **all**
`a : ℝ` (both `a ≥ 0` and `a < 0`) and measurable `A` with `Λ A ≠ ⊤`,
`∫ ω, exp(-a * (N ω).real A) ∂P = exp(-(1 - exp(-a)) * Λ.real A)`. -/
theorem IsPoissonRandomMeasure.integral_exp_neg_mul_measureReal
    (h : IsPoissonRandomMeasure P N Λ) (a : ℝ) {A : Set X}
    (hA : MeasurableSet A) (hA_fin : Λ A ≠ ⊤) :
    ∫ ω, Real.exp (-a * (N ω).real A) ∂P = Real.exp (-(1 - Real.exp (-a)) * Λ.real A) := by
  have hint := h.integrable_exp_neg_mul_measureReal a hA hA_fin
  have hlin :=
    lintegral_exp_neg_measureReal_restrict h a hA hA_fin (f := fun _ ↦ 0) measurable_const
  simp only [lintegral_const, zero_mul, ENNReal.expNeg_zero, ENNReal.coe_one, mul_one, tsub_self,
    mul_zero,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ Real.exp_nonneg _)] at hlin
  have htr := congrArg ENNReal.toReal hlin
  rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Real.exp_nonneg _),
    ENNReal.toReal_ofReal (Real.exp_nonneg _)] at htr

/-- Integrability of `poissonTiltedDensity N Λ a A` under `P` for all `a : ℝ` when `Λ A ≠ ⊤`. -/
theorem IsPoissonRandomMeasure.integrable_poissonTiltedDensity
    (h : IsPoissonRandomMeasure P N Λ) (a : ℝ) {A : Set X}
    (hA : MeasurableSet A) (hA_fin : Λ A ≠ ⊤) :
    Integrable (poissonTiltedDensity N Λ a A) P := by
  have heq : poissonTiltedDensity N Λ a A =
      fun ω ↦ Real.exp ((1 - Real.exp (-a)) * Λ.real A) * Real.exp (-a * (N ω).real A) := by
    ext ω; rw [poissonTiltedDensity_eq_of_lt_top N a hA ω, sub_eq_add_neg, Real.exp_add, neg_mul]
  exact heq ▸ (h.integrable_exp_neg_mul_measureReal a hA hA_fin).const_mul _

/-- **Normalization of the all-sign set-tilted Radon–Nikodym density**: for **all** `a : ℝ` and
measurable `A` with `Λ A ≠ ⊤`, `∫ ω, poissonTiltedDensity N Λ a A ω ∂P = 1`. -/
theorem IsPoissonRandomMeasure.integral_poissonTiltedDensity_eq_one
    (h : IsPoissonRandomMeasure P N Λ) (a : ℝ) {A : Set X}
    (hA : MeasurableSet A) (hA_fin : Λ A ≠ ⊤) :
    ∫ ω, poissonTiltedDensity N Λ a A ω ∂P = 1 := by
  have heq : poissonTiltedDensity N Λ a A =
      fun ω ↦ Real.exp ((1 - Real.exp (-a)) * Λ.real A) * Real.exp (-a * (N ω).real A) := by
    ext ω; rw [poissonTiltedDensity_eq_of_lt_top N a hA ω, sub_eq_add_neg, Real.exp_add, neg_mul]
  rw [heq, integral_const_mul, h.integral_exp_neg_mul_measureReal a hA hA_fin, ← Real.exp_add,
    show (1 - Real.exp (-a)) * Λ.real A + -(1 - Real.exp (-a)) * Λ.real A = 0 by ring,
    Real.exp_zero]

/-- For **all** `a : ℝ` and measurable `A` with `Λ A ≠ ⊤`, `poissonTiltedProb P N Λ a A` is a
probability measure on `Ω`. -/
theorem IsPoissonRandomMeasure.isProbabilityMeasure_poissonTiltedProb
    (h : IsPoissonRandomMeasure P N Λ) (a : ℝ) {A : Set X}
    (hA : MeasurableSet A) (hA_fin : Λ A ≠ ⊤) :
    IsProbabilityMeasure (poissonTiltedProb P N Λ a A) := by
  constructor
  rw [poissonTiltedProb_apply _ _ _ _ _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (h.integrable_poissonTiltedDensity a hA hA_fin)
      (ae_of_all _ fun ω ↦ (poissonTiltedDensity_pos N Λ a A ω).le),
    h.integral_poissonTiltedDensity_eq_one a hA hA_fin, ENNReal.ofReal_one]

/-- Mutual absolute continuity of `poissonTiltedProb P N Λ a A` and `P` for all `a : ℝ`. -/
theorem IsPoissonRandomMeasure.ae_poissonTiltedProb_iff
    (h : IsPoissonRandomMeasure P N Λ) (a : ℝ) {A : Set X} (hA : MeasurableSet A) {p : Ω → Prop} :
    (∀ᵐ ω ∂poissonTiltedProb P N Λ a A, p ω) ↔ ∀ᵐ ω ∂P, p ω :=
  ProbabilityTheory.ae_poissonTiltedProb_iff (h.measurable_measureReal hA)

/-- Bochner integration under `poissonTiltedProb P N Λ a A` for any `a : ℝ` and measurable `A`. -/
theorem IsPoissonRandomMeasure.integral_poissonTiltedProb
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : IsPoissonRandomMeasure P N Λ) (a : ℝ) {A : Set X} (hA : MeasurableSet A) (Φ : Ω → E) :
    ∫ ω, Φ ω ∂poissonTiltedProb P N Λ a A = ∫ ω, poissonTiltedDensity N Λ a A ω • Φ ω ∂P := by
  have hmeas := (measurable_poissonTiltedDensity
    (h.measurable_measureReal hA) (Λ := Λ) (a := a)).ennreal_ofReal
  rw [poissonTiltedProb_def,
    integral_withDensity_eq_integral_toReal_smul hmeas (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun ω ↦ by
    dsimp only; rw [ENNReal.toReal_ofReal (poissonTiltedDensity_pos N Λ a A ω).le])

/-- **Laplace functional of an all-sign set-tilted Poisson random measure** (without
`[SigmaFinite Λ]`): for **all** `a : ℝ`, measurable `A` with `Λ A ≠ ⊤`, and measurable
`f : X → ℝ≥0∞`, `(poissonTiltedProb P N Λ a A).laplaceFunctional N f` matches that of
`poissonTiltedIntensity Λ a A`. -/
theorem IsPoissonRandomMeasure.laplaceFunctional_poissonTiltedProb
    (h : IsPoissonRandomMeasure P N Λ) (a : ℝ) {A : Set X}
    (hA : MeasurableSet A) (hA_fin : Λ A ≠ ⊤) {f : X → ℝ≥0∞} (hf : Measurable f) :
    (poissonTiltedProb P N Λ a A).laplaceFunctional N f =
      (ENNReal.expNeg (∫⁻ x, 1 - (ENNReal.expNeg (f x) : ℝ≥0∞)
        ∂poissonTiltedIntensity Λ a A) : ℝ≥0∞) := by
  let := h.isProbabilityMeasure
  have hd_meas := (measurable_poissonTiltedDensity
    (h.measurable_measureReal hA) (Λ := Λ) (a := a)).ennreal_ofReal
  rw [Measure.laplaceFunctional_def, poissonTiltedProb_def,
    lintegral_withDensity_eq_lintegral_mul P hd_meas
      (Measure.measurable_expNeg_lintegral h.measurable hf)]
  let c : ℝ := (1 - Real.exp (-a)) * Λ.real A
  let φ : Measure X → ℝ≥0∞ := fun ξ ↦
    ENNReal.ofReal (Real.exp (-a * ξ.real univ)) * (ENNReal.expNeg (∫⁻ x, f x ∂ξ) : ℝ≥0∞)
  let ψ : Measure X → ℝ≥0∞ := fun ξ ↦ (ENNReal.expNeg (∫⁻ x, f x ∂ξ) : ℝ≥0∞)
  have hφ_meas : Measurable φ := measurable_exp_neg_mass_mul_expNeg a hf
  have hψ_meas : Measurable ψ := Measure.measurable_expNeg_lintegral measurable_id hf
  let U : Ω → ℝ≥0∞ := fun ω ↦ φ ((N ω).restrict A)
  let V : Ω → ℝ≥0∞ := fun ω ↦ ψ ((N ω).restrict Aᶜ)
  have hU_meas : Measurable U := hφ_meas.comp (h.restrict hA).measurable
  have hV_meas : Measurable V := hψ_meas.comp (h.restrict hA.compl).measurable
  have hind : IndepFun U V P :=
    (h.indepFun_restrict hA hA.compl disjoint_compl_right).comp hφ_meas hψ_meas
  have hsplit_ω (ω : Ω) :
      ((fun ω' ↦ ENNReal.ofReal (poissonTiltedDensity N Λ a A ω')) *
        fun ω' ↦ (ENNReal.expNeg (∫⁻ x, f x ∂N ω') : ℝ≥0∞)) ω =
      ENNReal.ofReal (Real.exp c) * ((U * V) ω) := by
    dsimp only [Pi.mul_apply, U, V, φ, ψ, c]
    rw [show ((N ω).restrict A).real univ = (N ω).real A by simp [measureReal_def],
      poissonTiltedDensity_eq_of_lt_top N a hA ω, sub_eq_add_neg, Real.exp_add, neg_mul,
      ENNReal.ofReal_mul (Real.exp_nonneg _), ← lintegral_add_compl f hA, ENNReal.expNeg_add,
      ENNReal.coe_mul]; ring
  simp_rw [hsplit_ω]
  rw [lintegral_const_mul _ (hU_meas.mul hV_meas),
    lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun hU_meas hV_meas hind]
  have hU_eq : ∫⁻ ω, U ω ∂P = ENNReal.ofReal (Real.exp (-c)) *
      (ENNReal.expNeg (∫⁻ x in A, ENNReal.ofReal (Real.exp (-a)) *
        (1 - (ENNReal.expNeg (f x) : ℝ≥0∞)) ∂Λ) : ℝ≥0∞) := by
    rw [show U = fun ω ↦ ENNReal.ofReal (Real.exp (-a * (N ω).real A)) *
        (ENNReal.expNeg (∫⁻ x in A, f x ∂N ω) : ℝ≥0∞) by ext ω; simp [U, φ, measureReal_def]]
    simpa only [c, neg_mul] using lintegral_exp_neg_measureReal_restrict h a hA hA_fin hf
  have hV_eq : ∫⁻ ω, V ω ∂P =
      (ENNReal.expNeg (∫⁻ x in Aᶜ, 1 - (ENNReal.expNeg (f x) : ℝ≥0∞) ∂Λ) : ℝ≥0∞) := by
    simpa only [Measure.laplaceFunctional_def, V, ψ] using
      (h.restrict hA.compl).laplaceFunctional_eq_expNeg hf
  rw [hU_eq, hV_eq, ← mul_assoc, ← mul_assoc,
    ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, add_neg_cancel, Real.exp_zero,
    ENNReal.ofReal_one, one_mul, ← ENNReal.coe_mul, ← ENNReal.expNeg_add]
  congr 2
  have hd_int : Measurable fun x ↦ ENNReal.ofReal (Real.exp (-a * A.indicator 1 x)) :=
    ((measurable_const.indicator hA).const_mul (-a)).exp.ennreal_ofReal
  have h1_meas : Measurable fun x ↦ 1 - (ENNReal.expNeg (f x) : ℝ≥0∞) :=
    measurable_const.sub (measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp hf))
  rw [poissonTiltedIntensity_def, lintegral_withDensity_eq_lintegral_mul Λ hd_int h1_meas]
  symm; rw [← lintegral_add_compl _ hA]
  exact congrArg₂ (· + ·)
    (setLIntegral_congr_fun hA fun x hx ↦ by simp [Pi.mul_apply, hx])
    (setLIntegral_congr_fun hA.compl fun x (hx : x ∉ A) ↦ by simp [Pi.mul_apply, hx])

/-- **Closure of Poisson random measures under all-sign finite-window set-count tilting** (without
`[SigmaFinite Λ]`): for **all** `a : ℝ` (allowing both `a ≥ 0` and `a < 0`) and measurable `A` with
`Λ A ≠ ⊤`, `N` under `poissonTiltedProb P N Λ a A` is Poisson with intensity
`poissonTiltedIntensity Λ a A`. -/
theorem IsPoissonRandomMeasure.poissonTilted
    (h : IsPoissonRandomMeasure P N Λ) (a : ℝ) {A : Set X}
    (hA : MeasurableSet A) (hA_fin : Λ A ≠ ⊤) :
    IsPoissonRandomMeasure (poissonTiltedProb P N Λ a A) N (poissonTiltedIntensity Λ a A) :=
  isPoissonRandomMeasure_of_laplaceFunctional h.measurable
    fun _ hf ↦ h.laplaceFunctional_poissonTiltedProb a hA hA_fin hf

/-- **Tilted right-half-plane complex Campbell formula** across **all** `a : ℝ` under `Λ A ≠ ⊤`,
`0 ≤ (F x).re`, and `Integrable (fun x ↦ min ‖F x‖ 1) Λ`. -/
theorem IsPoissonRandomMeasure.complex_campbell_poissonTiltedProb_eq
    (h : IsPoissonRandomMeasure P N Λ) (a : ℝ) {A : Set X}
    (hA : MeasurableSet A) (hA_fin : Λ A ≠ ⊤) {F : X → ℂ}
    (hF : Measurable F) (hF_re : ∀ x, 0 ≤ (F x).re)
    (hF_int : Integrable (fun x ↦ min ‖F x‖ 1) Λ) :
    ∫ ω, Complex.exp (- ∫ x, F x ∂N ω) ∂poissonTiltedProb P N Λ a A =
      Complex.exp (∫ x, (Complex.exp (-F x) - 1) ∂poissonTiltedIntensity Λ a A) :=
  (h.poissonTilted a hA hA_fin).complex_campbell_eq hF hF_re
    ((integrable_poissonTiltedIntensity_iff hA).mpr hF_int)

/-- Explicit `Λ`-integral form of `complex_campbell_poissonTiltedProb_eq` matching
`exp(∫ exp(-a * 1_A(x)) * (exp(-F x) - 1) ∂Λ)` for **all** `a : ℝ`. -/
theorem IsPoissonRandomMeasure.complex_campbell_poissonTiltedProb_exp_eq
    (h : IsPoissonRandomMeasure P N Λ) (a : ℝ) {A : Set X}
    (hA : MeasurableSet A) (hA_fin : Λ A ≠ ⊤) {F : X → ℂ}
    (hF : Measurable F) (hF_re : ∀ x, 0 ≤ (F x).re)
    (hF_int : Integrable (fun x ↦ min ‖F x‖ 1) Λ) :
    ∫ ω, Complex.exp (- ∫ x, F x ∂N ω) ∂poissonTiltedProb P N Λ a A =
      Complex.exp (∫ x, (Real.exp (-a * A.indicator 1 x) : ℂ) * (Complex.exp (-F x) - 1) ∂Λ) := by
  rw [h.complex_campbell_poissonTiltedProb_eq a hA hA_fin hF hF_re hF_int,
    integral_poissonTiltedIntensity Λ a hA]
  simp_rw [Complex.real_smul]

/-- **Tilted real Bochner Laplace functional** for **all** `a : ℝ` and nonnegative measurable `f`
with `Integrable (fun x ↦ min |f x| 1) Λ`. -/
theorem IsPoissonRandomMeasure.laplace_poissonTiltedProb_eq_neg
    (h : IsPoissonRandomMeasure P N Λ) (a : ℝ) {A : Set X}
    (hA : MeasurableSet A) (hA_fin : Λ A ≠ ⊤) {f : X → ℝ}
    (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) (hf_int : Integrable (fun x ↦ min |f x| 1) Λ) :
    ∫ ω, Real.exp (- ∫ x, f x ∂N ω) ∂poissonTiltedProb P N Λ a A =
      Real.exp (- ∫ x, (1 - Real.exp (-f x)) ∂poissonTiltedIntensity Λ a A) :=
  (h.poissonTilted a hA hA_fin).laplace_eq_neg hf hf0
    ((integrable_poissonTiltedIntensity_iff hA).mpr hf_int)

/-- **Tilted characteristic functional** for **all** `a : ℝ`, `t : ℝ`, and measurable `f : X → ℝ`
with `Integrable (fun x ↦ min |f x| 1) Λ`. -/
theorem IsPoissonRandomMeasure.charFun_integral_poissonTiltedProb_eq
    (h : IsPoissonRandomMeasure P N Λ) (a : ℝ) {A : Set X}
    (hA : MeasurableSet A) (hA_fin : Λ A ≠ ⊤) {f : X → ℝ}
    (hf : Measurable f) (hf_int : Integrable (fun x ↦ min |f x| 1) Λ) (t : ℝ) :
    ∫ ω, Complex.exp (Complex.I * (t : ℂ) * ((∫ x, f x ∂N ω : ℝ) : ℂ))
        ∂poissonTiltedProb P N Λ a A =
      Complex.exp (∫ x, (Complex.exp (Complex.I * (t : ℂ) * (f x : ℂ)) - 1)
        ∂poissonTiltedIntensity Λ a A) :=
  (h.poissonTilted a hA hA_fin).charFun_integral_eq hf
    ((integrable_poissonTiltedIntensity_iff hA).mpr hf_int) t

/-- Unit-frequency (`t = 1`) tilted characteristic functional across **all** `a : ℝ`. -/
theorem IsPoissonRandomMeasure.real_campbell_poissonTiltedProb_eq
    (h : IsPoissonRandomMeasure P N Λ) (a : ℝ) {A : Set X}
    (hA : MeasurableSet A) (hA_fin : Λ A ≠ ⊤) {f : X → ℝ}
    (hf : Measurable f) (hf_int : Integrable (fun x ↦ min |f x| 1) Λ) :
    ∫ ω, Complex.exp (Complex.I * ((∫ x, f x ∂N ω : ℝ) : ℂ)) ∂poissonTiltedProb P N Λ a A =
      Complex.exp (∫ x, (Complex.exp (Complex.I * (f x : ℂ)) - 1)
        ∂poissonTiltedIntensity Λ a A) :=
  (h.poissonTilted a hA hA_fin).real_campbell_eq hf
    ((integrable_poissonTiltedIntensity_iff hA).mpr hf_int)

/-- **Pairwise-disjoint set-count Laplace product formula** for any Poisson random measure and
nonnegative coefficients `t_j ≥ 0`. -/
theorem IsPoissonRandomMeasure.integral_exp_neg_sum_measureReal_disjoint_prod {ι : Type*}
    (h : IsPoissonRandomMeasure P N Λ) (s : Finset ι) {B : ι → Set X}
    (hB_meas : ∀ j ∈ s, MeasurableSet (B j)) (hB_disj : (s : Set ι).PairwiseDisjoint B)
    (hB_fin : ∀ j ∈ s, Λ (B j) ≠ ⊤) {t : ι → ℝ} (ht : ∀ j ∈ s, 0 ≤ t j) :
    ∫ ω, Real.exp (- ∑ j ∈ s, t j * (N ω).real (B j)) ∂P =
      ∏ j ∈ s, Real.exp (-(1 - Real.exp (-t j)) * Λ.real (B j)) := by
  have hc_re : ∀ x, 0 ≤ (∑ j ∈ s, (t j : ℂ) * (B j).indicator 1 x).re := fun x ↦ by
    rw [Complex.re_sum]
    exact Finset.sum_nonneg fun j hj ↦ by by_cases hx : x ∈ B j <;> simp [hx, ht j hj]
  have hcamp := h.complex_campbell_finset_indicator_eq s hB_meas
    (fun j hj ↦ (hB_fin j hj).lt_top) hc_re
  have hlhs : (fun ω ↦ Complex.exp (- ∑ j ∈ s, (t j : ℂ) * ((N ω).real (B j) : ℂ))) =
      fun ω ↦ ((Real.exp (- ∑ j ∈ s, t j * (N ω).real (B j)) : ℝ) : ℂ) := by
    ext ω; rw [Complex.ofReal_exp]; congr 1; push_cast; rfl
  have hpt : (fun x ↦ Complex.exp (- ∑ j ∈ s, (t j : ℂ) * (B j).indicator 1 x) - 1) =
      fun x ↦ ((-(∑ j ∈ s, (B j).indicator (fun _ ↦ 1 - Real.exp (-t j)) x) : ℝ) : ℂ) := by
    ext x
    have hsum : (- ∑ j ∈ s, (t j : ℂ) * (B j).indicator 1 x) =
        ((- ∑ j ∈ s, t j * (B j).indicator 1 x : ℝ) : ℂ) := by
      push_cast; refine congrArg Neg.neg (Finset.sum_congr rfl fun j _ ↦ ?_)
      by_cases hx : x ∈ B j <;> simp [hx]
    rw [hsum, ← Complex.ofReal_exp, ← one_sub_exp_neg_sum_indicator_disjoint s hB_disj t x]
    push_cast; ring
  rw [hlhs, integral_complex_ofReal, hpt, integral_complex_ofReal, ← Complex.ofReal_exp,
    integral_neg, integral_finsetSum s fun j hj ↦
      (integrable_indicator_iff (hB_meas j hj)).mpr (integrableOn_const (hB_fin j hj)),
    ← Finset.sum_neg_distrib, Real.exp_sum] at hcamp
  refine (Complex.ofReal_injective hcamp).trans (Finset.prod_congr rfl fun j hj ↦ ?_)
  rw [integral_indicator_const _ (hB_meas j hj), smul_eq_mul]; congr 1; ring

/-- **Pairwise-disjoint set-count Laplace factorization into marginal expectations**. -/
theorem IsPoissonRandomMeasure.integral_exp_neg_sum_measureReal_disjoint {ι : Type*}
    (h : IsPoissonRandomMeasure P N Λ) (s : Finset ι) {B : ι → Set X}
    (hB_meas : ∀ j ∈ s, MeasurableSet (B j)) (hB_disj : (s : Set ι).PairwiseDisjoint B)
    (hB_fin : ∀ j ∈ s, Λ (B j) ≠ ⊤) {t : ι → ℝ} (ht : ∀ j ∈ s, 0 ≤ t j) :
    ∫ ω, Real.exp (- ∑ j ∈ s, t j * (N ω).real (B j)) ∂P =
      ∏ j ∈ s, ∫ ω, Real.exp (-t j * (N ω).real (B j)) ∂P := by
  rw [h.integral_exp_neg_sum_measureReal_disjoint_prod s hB_meas hB_disj hB_fin ht]
  exact Finset.prod_congr rfl fun j hj ↦
    (h.integral_exp_neg_mul_measureReal (t j) (hB_meas j hj) (hB_fin j hj)).symm

/-- **Tilted pairwise-disjoint set-count Laplace factorization** across **all** `a : ℝ` when
`Λ A ≠ ⊤`, `(B_j)_{j ∈ s}` are pairwise disjoint measurable sets with `Λ (B_j) ≠ ⊤`, and
`t_j ≥ 0`. -/
theorem IsPoissonRandomMeasure.integral_poissonTiltedProb_exp_neg_disjoint_finset {ι : Type*}
    (h : IsPoissonRandomMeasure P N Λ) (a : ℝ) {A : Set X}
    (hA : MeasurableSet A) (hA_fin : Λ A ≠ ⊤) (s : Finset ι) {B : ι → Set X}
    (hB_meas : ∀ j ∈ s, MeasurableSet (B j)) (hB_disj : (s : Set ι).PairwiseDisjoint B)
    (hB_fin : ∀ j ∈ s, Λ (B j) ≠ ⊤) {t : ι → ℝ} (ht : ∀ j ∈ s, 0 ≤ t j) :
    ∫ ω, Real.exp (- ∑ j ∈ s, t j * (N ω).real (B j)) ∂poissonTiltedProb P N Λ a A =
      ∏ j ∈ s, Real.exp (-(1 - Real.exp (-t j)) *
        (poissonTiltedIntensity Λ a A).real (B j)) :=
  (h.poissonTilted a hA hA_fin).integral_exp_neg_sum_measureReal_disjoint_prod s hB_meas hB_disj
    (fun j hj ↦ (poissonTiltedIntensity_ne_top_iff hA (hB_meas j hj)).mpr (hB_fin j hj)) ht
end SetCountTiltingClosure

section UpwardRateShiftWitness
/-- On `ℝ` with Lebesgue intensity `volume`, canonical Poisson law `volume.poissonLaw`, window
`Icc 0 1`, and negative tilt `a = -Real.log 2 < 0`, the tilted measure is a probability measure. -/
theorem isProbabilityMeasure_poissonTiltedProb_neg_log_two_Icc :
    IsProbabilityMeasure
      (poissonTiltedProb (volume : Measure ℝ).poissonLaw id (volume : Measure ℝ)
        (-Real.log 2) (Icc 0 1)) :=
  (isPoissonRandomMeasure_poissonLaw (volume : Measure ℝ)).isProbabilityMeasure_poissonTiltedProb
    (-Real.log 2) measurableSet_Icc measure_Icc_lt_top.ne

/-- Under the upward tilt `a = -Real.log 2 < 0` on `Icc (0 : ℝ) 1`, `id` on `Measure ℝ` is a
Poisson random measure with intensity `poissonTiltedIntensity volume (-Real.log 2) (Icc 0 1)`. -/
theorem isPoissonRandomMeasure_poissonTiltedProb_neg_log_two_Icc :
    IsPoissonRandomMeasure
      (poissonTiltedProb (volume : Measure ℝ).poissonLaw id (volume : Measure ℝ)
        (-Real.log 2) (Icc 0 1))
      id (poissonTiltedIntensity (volume : Measure ℝ) (-Real.log 2) (Icc 0 1)) :=
  (isPoissonRandomMeasure_poissonLaw (volume : Measure ℝ)).poissonTilted
    (-Real.log 2) measurableSet_Icc measure_Icc_lt_top.ne

private lemma integral_measureReal_eq_of_id_poisson {P : Measure (Measure ℝ)} {Λ : Measure ℝ}
    (hpois : IsPoissonRandomMeasure P id Λ) {A : Set ℝ} (hA : MeasurableSet A)
    (hA_fin : Λ A ≠ ⊤) : ∫ μ : Measure ℝ, μ.real A ∂P = Λ.real A := by
  let g : ℝ → ℝ := A.indicator 1
  have hg : Measurable g := measurable_const.indicator hA
  have hint : Integrable g Λ := (integrable_indicator_iff hA).mpr (integrableOn_const hA_fin)
  have h1 : (fun μ : Measure ℝ ↦ μ.real A) = fun μ ↦ ∫ x, g x ∂id μ := by
    ext μ; exact (integral_indicator_one hA).symm
  rw [h1, hpois.integral_integral_eq hg hint, integral_indicator_one hA]

/-- Under the untilted unit-rate Poisson law `(volume : Measure ℝ).poissonLaw`, the expected count
on `Icc (0 : ℝ) 1` equals `1`. -/
theorem integral_measureReal_Icc_poissonLaw :
    ∫ μ : Measure ℝ, μ.real (Icc 0 1) ∂(volume : Measure ℝ).poissonLaw = 1 := by
  rw [integral_measureReal_eq_of_id_poisson (isPoissonRandomMeasure_poissonLaw (volume : Measure ℝ))
    measurableSet_Icc measure_Icc_lt_top.ne]
  simp [Real.volume_real_Icc_of_le zero_le_one]

/-- Under the negative tilt `a = -Real.log 2 < 0` on `Icc (0 : ℝ) 1`, the expected count on
`Icc (0 : ℝ) 1` doubles strictly to `2`. -/
theorem integral_measureReal_Icc_poissonTiltedProb_neg_log_two :
    ∫ μ : Measure ℝ, μ.real (Icc 0 1)
      ∂poissonTiltedProb (volume : Measure ℝ).poissonLaw id (volume : Measure ℝ)
        (-Real.log 2) (Icc 0 1) = 2 := by
  have hmass : poissonTiltedIntensity (volume : Measure ℝ) (-Real.log 2) (Icc 0 1) (Icc 0 1) =
      2 := by
    rw [poissonTiltedIntensity_apply _ _ _ measurableSet_Icc,
      setLIntegral_congr_fun measurableSet_Icc fun x hx ↦ by
        rw [indicator_of_mem hx, Pi.one_apply, mul_one, neg_neg, Real.exp_log zero_lt_two,
          ENNReal.ofReal_ofNat],
      setLIntegral_const, Real.volume_Icc]
    norm_num
  rw [integral_measureReal_eq_of_id_poisson isPoissonRandomMeasure_poissonTiltedProb_neg_log_two_Icc
    measurableSet_Icc (hmass ▸ ENNReal.ofNat_ne_top), measureReal_def, hmass]
  norm_num

/-- Combined **strict upward rate-shift witness** on `(ℝ, ℬ(ℝ))` at `a = -Real.log 2 < 0` on
`A = Icc 0 1`: the tilted law is a probability measure under which `id` is a Poisson random measure
whose expected count on `[0, 1]` equals `2 ≠ 1`. -/
theorem upward_rate_shift_witness_real :
    -Real.log 2 < 0 ∧
      IsProbabilityMeasure
        (poissonTiltedProb (volume : Measure ℝ).poissonLaw id (volume : Measure ℝ)
          (-Real.log 2) (Icc 0 1)) ∧
      IsPoissonRandomMeasure
        (poissonTiltedProb (volume : Measure ℝ).poissonLaw id (volume : Measure ℝ)
          (-Real.log 2) (Icc 0 1))
        id (poissonTiltedIntensity (volume : Measure ℝ) (-Real.log 2) (Icc 0 1)) ∧
      ∫ μ : Measure ℝ, μ.real (Icc 0 1)
        ∂poissonTiltedProb (volume : Measure ℝ).poissonLaw id (volume : Measure ℝ)
          (-Real.log 2) (Icc 0 1) = 2 ∧
      ∫ μ : Measure ℝ, μ.real (Icc 0 1) ∂(volume : Measure ℝ).poissonLaw = 1 :=
  ⟨neg_lt_zero.mpr (Real.log_pos one_lt_two),
    isProbabilityMeasure_poissonTiltedProb_neg_log_two_Icc,
    isPoissonRandomMeasure_poissonTiltedProb_neg_log_two_Icc,
    integral_measureReal_Icc_poissonTiltedProb_neg_log_two,
    integral_measureReal_Icc_poissonLaw⟩
end UpwardRateShiftWitness

end TauCeti.Probability
