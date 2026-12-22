module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sigmoid

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Sigmoidal Activation Kernels and Discrete Moments

Foundational definitions and analytic properties of sigmoidal activation functions,
Costarelli–Spigler regular sigmoidal functions, centered sigmoidal activation kernels and their
tensor-product multivariate extensions, telescoping partition-of-unity and tail bounds, discrete
absolute moments, and concrete realizations for the logistic sigmoid and normalized hyperbolic
tangent.

## Main definitions

* `PaperLib.NumericalAnalysis.IsSigmoidal`, `PaperLib.NumericalAnalysis.isSigmoidal_def`,
  `PaperLib.NumericalAnalysis.isSigmoidal_iff`: measurable sigmoidal activation predicate with
  limits `0` at `-∞` and `1` at `+∞`.
* `PaperLib.NumericalAnalysis.IsRegularSigmoidal`: Costarelli–Spigler regularity class for monotone
  `C^2` sigmoidal activations concave on `[0, ∞)` with symmetric half-shift oddness and
  polynomial tail decay `O(|x|^(-β))` (`β > 1`).
* `PaperLib.NumericalAnalysis.sigmoidalKernel`, `PaperLib.NumericalAnalysis.sigmoidalKernel_def`,
  `PaperLib.NumericalAnalysis.sigmoidalKernel_apply`: centered activation kernel
  `x ↦ (σ (x + 1) - σ (x - 1)) / 2`.
* `PaperLib.NumericalAnalysis.multiSigmoidalKernel`,
  `PaperLib.NumericalAnalysis.multiSigmoidalKernel_def`,
  `PaperLib.NumericalAnalysis.multiSigmoidalKernel_apply`: multivariate tensor-product kernel.
* `PaperLib.NumericalAnalysis.HasFiniteDiscreteMoment`,
  `PaperLib.NumericalAnalysis.hasFiniteDiscreteMoment_def`,
  `PaperLib.NumericalAnalysis.hasFiniteDiscreteMoment_iff`,
  `PaperLib.NumericalAnalysis.sigmoidalDiscreteMoment`,
  `PaperLib.NumericalAnalysis.sigmoidalDiscreteMoment_def`: discrete absolute moment and finiteness
  predicate.

## Main results

* Derived helpers on regular sigmoidal activations:
  `PaperLib.NumericalAnalysis.IsRegularSigmoidal.continuous`,
  `PaperLib.NumericalAnalysis.IsRegularSigmoidal.measurable`,
  `PaperLib.NumericalAnalysis.IsRegularSigmoidal.isSigmoidal`,
  `PaperLib.NumericalAnalysis.IsRegularSigmoidal.apply_zero`,
  `PaperLib.NumericalAnalysis.IsRegularSigmoidal.apply_neg`,
  `PaperLib.NumericalAnalysis.IsRegularSigmoidal.nonneg`,
  `PaperLib.NumericalAnalysis.IsRegularSigmoidal.le_one`, and
  `PaperLib.NumericalAnalysis.IsRegularSigmoidal.one_sub_isBigO_atTop`.
* Costarelli–Spigler kernel properties: `PaperLib.NumericalAnalysis.continuous_sigmoidalKernel`,
  `PaperLib.NumericalAnalysis.sigmoidalKernel_nonneg`,
  `PaperLib.NumericalAnalysis.sigmoidalKernel_even`,
  `PaperLib.NumericalAnalysis.sigmoidalKernel_antitoneOn_nonneg`,
  `PaperLib.NumericalAnalysis.sigmoidalKernel_monotoneOn_nonpos`,
  `PaperLib.NumericalAnalysis.sigmoidalKernel_le_zero`,
  `PaperLib.NumericalAnalysis.sigmoidalKernel_isBigO_atBot`,
  `PaperLib.NumericalAnalysis.sigmoidalKernel_isBigO_atTop`,
  `PaperLib.NumericalAnalysis.hasSum_sigmoidalKernel_sub_int`,
  `PaperLib.NumericalAnalysis.tsum_sigmoidalKernel_sub_int_eq_one`,
  `PaperLib.NumericalAnalysis.sigmoidalKernel_one_pos`,
  `PaperLib.NumericalAnalysis.sum_range_sigmoidalKernel_ge`,
  `PaperLib.NumericalAnalysis.sum_range_sigmoidalKernel_le_one`, and
  `PaperLib.NumericalAnalysis.sum_range_filter_dist_sigmoidalKernel_le`.
* Multivariate kernel bounds: `PaperLib.NumericalAnalysis.multiSigmoidalKernel_nonneg`,
  `PaperLib.NumericalAnalysis.continuous_multiSigmoidalKernel`,
  `PaperLib.NumericalAnalysis.sum_univ_multiSigmoidalKernel_ge`, and
  `PaperLib.NumericalAnalysis.sum_univ_multiSigmoidalKernel_le_one`.
* Discrete moment bounds and finiteness:
  `PaperLib.NumericalAnalysis.sigmoidalDiscreteMoment_nonneg`,
  `PaperLib.NumericalAnalysis.tsum_le_sigmoidalDiscreteMoment`,
  `PaperLib.NumericalAnalysis.sum_range_mul_le_sigmoidalDiscreteMoment`, and
  `PaperLib.NumericalAnalysis.hasFiniteDiscreteMoment_sigmoidalKernel_of_lt`.
* Concrete instances and witnesses: `PaperLib.NumericalAnalysis.isRegularSigmoidal_sigmoid`,
  `PaperLib.NumericalAnalysis.hasFiniteDiscreteMoment_sigmoidalKernel_sigmoid`,
  `PaperLib.NumericalAnalysis.halfTanhAddOne_eq_sigmoid`,
  `PaperLib.NumericalAnalysis.isRegularSigmoidal_half_tanh_add_one`,
  `PaperLib.NumericalAnalysis.hasFiniteDiscreteMoment_sigmoidalKernel_half_tanh_add_one`, and
  `PaperLib.NumericalAnalysis.not_isSigmoidal_tanh`.

## References

* D. Costarelli and R. Spigler, *Approximation results for neural network operators activated by
  sigmoidal functions*, Neural Networks **44** (2013), 101–106, DOI
  `10.1016/j.neunet.2013.03.015`.
* D. Costarelli and R. Spigler, *Multivariate neural network operators with sigmoidal activation
  functions*, Neural Networks **48** (2013), 72–77, DOI `10.1016/j.neunet.2013.07.009`.
* D. Costarelli and R. Spigler, *Convergence of a family of neural network operators of the
  Kantorovich type*, Journal of Approximation Theory **185** (2014), 80–90, DOI
  `10.1016/j.jat.2014.06.004`.
* Nitin Bartwal, A. Sathish Kumar, *Approximation by Neural Network operators in $L^p$ spaces
  associated with an arbitrary measure*, arXiv:2509.09377 (2025) (source licensed under CC BY
  4.0).
-/

public section

open scoped BigOperators Topology

namespace PaperLib.NumericalAnalysis

/-! ### Sigmoidal and Regular Sigmoidal Activations -/

section SigmoidalDefs

/-- A measurable activation function `σ : ℝ → ℝ` is sigmoidal if it tends to `0` at `-∞` and
to `1` at `+∞`. -/
def IsSigmoidal (σ : ℝ → ℝ) : Prop :=
  Measurable σ ∧ Filter.Tendsto σ Filter.atBot (𝓝 0) ∧ Filter.Tendsto σ Filter.atTop (𝓝 1)

lemma isSigmoidal_def (σ : ℝ → ℝ) :
    IsSigmoidal σ =
      (Measurable σ ∧ Filter.Tendsto σ Filter.atBot (𝓝 0) ∧
        Filter.Tendsto σ Filter.atTop (𝓝 1)) := by
  rfl

@[grind =]
lemma isSigmoidal_iff {σ : ℝ → ℝ} :
    IsSigmoidal σ ↔
      Measurable σ ∧ Filter.Tendsto σ Filter.atBot (𝓝 0) ∧
        Filter.Tendsto σ Filter.atTop (𝓝 1) :=
  Iff.rfl

/-- Measurability of a sigmoidal function. -/
lemma IsSigmoidal.measurable {σ : ℝ → ℝ} (h : IsSigmoidal σ) : Measurable σ :=
  h.1

/-- Left limit `0` at `-∞` of a sigmoidal function. -/
lemma IsSigmoidal.tendsto_bot {σ : ℝ → ℝ} (h : IsSigmoidal σ) :
    Filter.Tendsto σ Filter.atBot (𝓝 0) :=
  h.2.1

/-- Right limit `1` at `+∞` of a sigmoidal function. -/
lemma IsSigmoidal.tendsto_top {σ : ℝ → ℝ} (h : IsSigmoidal σ) :
    Filter.Tendsto σ Filter.atTop (𝓝 1) :=
  h.2.2

/-- Any monotone sigmoidal function is globally nonnegative. -/
lemma IsSigmoidal.nonneg_of_monotone {σ : ℝ → ℝ} (hmono : Monotone σ) (hsig : IsSigmoidal σ)
    (x : ℝ) : 0 ≤ σ x :=
  hmono.le_of_tendsto hsig.tendsto_bot x

/-- Any monotone sigmoidal function is globally bounded above by `1`. -/
lemma IsSigmoidal.le_one_of_monotone {σ : ℝ → ℝ} (hmono : Monotone σ) (hsig : IsSigmoidal σ)
    (x : ℝ) : σ x ≤ 1 :=
  hmono.ge_of_tendsto hsig.tendsto_top x

/-- Regularity assumptions for a Costarelli–Spigler sigmoidal activation function `σ : ℝ → ℝ`. -/
class IsRegularSigmoidal (σ : ℝ → ℝ) : Prop where
  /-- Nondecreasing monotonicity on `ℝ`. -/
  monotone : Monotone σ
  /-- Left asymptotic limit `0` at `-∞`. -/
  tendsto_bot : Filter.Tendsto σ Filter.atBot (𝓝 0)
  /-- Right asymptotic limit `1` at `+∞`. -/
  tendsto_top : Filter.Tendsto σ Filter.atTop (𝓝 1)
  /-- Symmetry about `(0, 1 / 2)`: `σ (-x) - 1 / 2 = -(σ x - 1 / 2)`. -/
  odd_sub_half : Function.Odd (fun x ↦ σ x - 1 / 2)
  /-- Twice continuous differentiability on `ℝ`. -/
  contDiff : ContDiff ℝ 2 σ
  /-- Concavity on `[0, ∞)`. -/
  concaveOn_nonneg : ConcaveOn ℝ (Set.Ici 0) σ
  /-- Super-linear polynomial decay `σ x = O(|x| ^ (-β))` (`β > 1`) as `x → -∞`. -/
  decay_atBot : ∃ β : ℝ, 1 < β ∧ σ =O[Filter.atBot] fun x ↦ |x| ^ (-β)

namespace IsRegularSigmoidal

variable {σ : ℝ → ℝ} [IsRegularSigmoidal σ]

/-- Continuity of a regular sigmoidal function. -/
theorem continuous : Continuous σ :=
  (IsRegularSigmoidal.contDiff (σ := σ)).continuous

/-- Measurability of a regular sigmoidal function. -/
theorem measurable : Measurable σ :=
  (IsRegularSigmoidal.continuous (σ := σ)).measurable

/-- Every regular sigmoidal function is sigmoidal. -/
theorem isSigmoidal : IsSigmoidal σ :=
  ⟨IsRegularSigmoidal.measurable, IsRegularSigmoidal.tendsto_bot, IsRegularSigmoidal.tendsto_top⟩

/-- Center value `σ 0 = 1 / 2` for a regular sigmoidal function. -/
theorem apply_zero : σ 0 = 1 / 2 := by
  have h := IsRegularSigmoidal.odd_sub_half (σ := σ) 0
  simp only [neg_zero] at h
  linarith

/-- Reflection identity `σ (-x) = 1 - σ x` for a regular sigmoidal function. -/
theorem apply_neg (x : ℝ) : σ (-x) = 1 - σ x := by
  have h := IsRegularSigmoidal.odd_sub_half (σ := σ) x
  linarith

/-- Nonnegativity `0 ≤ σ x` for a regular sigmoidal function. -/
theorem nonneg (x : ℝ) : 0 ≤ σ x :=
  IsRegularSigmoidal.monotone.le_of_tendsto IsRegularSigmoidal.tendsto_bot x

/-- Upper bound `σ x ≤ 1` for a regular sigmoidal function. -/
theorem le_one (x : ℝ) : σ x ≤ 1 :=
  IsRegularSigmoidal.monotone.ge_of_tendsto IsRegularSigmoidal.tendsto_top x

/-- Right-tail decay `(1 - σ x) = O(|x| ^ (-β))` at `+∞` transferred from a given left-tail decay
bound `σ =O[Filter.atBot] (|·| ^ (-β))`. -/
theorem one_sub_isBigO_atTop_of {β : ℝ} (hdecay : σ =O[Filter.atBot] fun x ↦ |x| ^ (-β)) :
    (fun x ↦ 1 - σ x) =O[Filter.atTop] fun x ↦ |x| ^ (-β) := by
  refine (hdecay.comp_tendsto Filter.tendsto_neg_atTop_atBot).congr (fun x ↦ ?_) (fun x ↦ ?_)
  · dsimp only [Function.comp_apply]
    exact IsRegularSigmoidal.apply_neg (σ := σ) x
  · simp [abs_neg]

/-- Existence of `β > 1` with `(1 - σ x) = O(|x| ^ (-β))` as `x → +∞`. -/
theorem one_sub_isBigO_atTop :
    ∃ β : ℝ, 1 < β ∧ (fun x ↦ 1 - σ x) =O[Filter.atTop] fun x ↦ |x| ^ (-β) := by
  obtain ⟨β, hβ, hdecay⟩ := IsRegularSigmoidal.decay_atBot (σ := σ)
  exact ⟨β, hβ, IsRegularSigmoidal.one_sub_isBigO_atTop_of (σ := σ) hdecay⟩

end IsRegularSigmoidal

end SigmoidalDefs

/-! ### Univariate Sigmoidal Kernel and Costarelli–Spigler Properties -/

section UnivariateKernel

/-- Centered sigmoidal activation kernel `φ_σ(x) = (σ (x + 1) - σ (x - 1)) / 2`. -/
noncomputable def sigmoidalKernel (σ : ℝ → ℝ) (x : ℝ) : ℝ :=
  (σ (x + 1) - σ (x - 1)) / 2

lemma sigmoidalKernel_def (σ : ℝ → ℝ) :
    sigmoidalKernel σ = fun x ↦ (σ (x + 1) - σ (x - 1)) / 2 := by
  rfl

@[grind =]
lemma sigmoidalKernel_apply (σ : ℝ → ℝ) (x : ℝ) :
    sigmoidalKernel σ x = (σ (x + 1) - σ (x - 1)) / 2 := by
  rfl

/-- Continuity of `sigmoidalKernel σ` when `σ` is continuous. -/
@[fun_prop]
theorem continuous_sigmoidalKernel {σ : ℝ → ℝ} (hσ : Continuous σ) :
    Continuous (sigmoidalKernel σ) :=
  ((hσ.comp (continuous_id.add continuous_const)).sub
    (hσ.comp (continuous_id.sub continuous_const))).div_const 2

/-- Nonnegativity of `sigmoidalKernel σ` for any monotone `σ`. -/
theorem sigmoidalKernel_nonneg_of_monotone {σ : ℝ → ℝ} (hσ : Monotone σ) (x : ℝ) :
    0 ≤ sigmoidalKernel σ x := by
  rw [sigmoidalKernel_apply]
  exact div_nonneg (sub_nonneg.mpr (hσ (by linarith))) zero_le_two

/-- Nonnegativity of `sigmoidalKernel σ` for a regular sigmoidal function `σ`. -/
theorem sigmoidalKernel_nonneg {σ : ℝ → ℝ} [IsRegularSigmoidal σ] (x : ℝ) :
    0 ≤ sigmoidalKernel σ x :=
  sigmoidalKernel_nonneg_of_monotone IsRegularSigmoidal.monotone x

/-- Evenness `sigmoidalKernel σ (-x) = sigmoidalKernel σ x` for a regular sigmoidal `σ`. -/
theorem sigmoidalKernel_even {σ : ℝ → ℝ} [IsRegularSigmoidal σ] (x : ℝ) :
    sigmoidalKernel σ (-x) = sigmoidalKernel σ x := by
  rw [sigmoidalKernel_apply, sigmoidalKernel_apply]
  have h1 : -x + 1 = -(x - 1) := by ring
  have h2 : -x - 1 = -(x + 1) := by ring
  rw [h1, h2, IsRegularSigmoidal.apply_neg (σ := σ), IsRegularSigmoidal.apply_neg (σ := σ)]
  ring

private lemma concaveOn_add_le_add_of_sum_eq {f : ℝ → ℝ} {s : Set ℝ} (hf : ConcaveOn ℝ s f)
    {u₁ u₂ v₁ v₂ : ℝ} (hu₁ : u₁ ∈ s) (hv₁ : v₁ ∈ s) (h₁ : u₁ ≤ u₂) (h₂ : u₂ ≤ v₁)
    (hsum : u₁ + v₁ = u₂ + v₂) : f u₁ + f v₁ ≤ f u₂ + f v₂ := by
  rcases eq_or_lt_of_le (h₁.trans h₂) with heq | hlt
  · have hu : u₁ = u₂ := le_antisymm h₁ (h₂.trans_eq heq.symm)
    have hv : v₁ = v₂ := by linarith
    rw [hu, hv]
  · have hden : 0 < v₁ - u₁ := sub_pos.mpr hlt
    let t : ℝ := (u₂ - u₁) / (v₁ - u₁)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr h₁) hden.le
    have h1t0 : 0 ≤ 1 - t := by
      have : 1 - t = (v₁ - u₂) / (v₁ - u₁) := by dsimp [t]; field_simp; ring
      rw [this]
      exact div_nonneg (sub_nonneg.mpr h₂) hden.le
    have hsum_t : (1 - t) + t = 1 := by ring
    have hc1 := hf.2 hu₁ hv₁ h1t0 ht0 hsum_t
    have hc2 := hf.2 hu₁ hv₁ ht0 h1t0 (by ring)
    have hx1 : (1 - t) • u₁ + t • v₁ = u₂ := by
      change (1 - t) * u₁ + t * v₁ = u₂
      dsimp [t]
      field_simp
      ring
    have hx2 : t • u₁ + (1 - t) • v₁ = v₂ := by
      change t * u₁ + (1 - t) * v₁ = v₂
      have hv₂ : v₂ = u₁ + v₁ - u₂ := by linarith
      rw [hv₂]
      dsimp [t]
      field_simp
      ring
    rw [hx1, smul_eq_mul, smul_eq_mul] at hc1
    rw [hx2, smul_eq_mul, smul_eq_mul] at hc2
    linarith

private lemma sigmoidalKernel_antitone_one_le {σ : ℝ → ℝ} [IsRegularSigmoidal σ]
    {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    sigmoidalKernel σ y ≤ sigmoidalKernel σ x := by
  have hconc : ConcaveOn ℝ (Set.Ici 0) σ := IsRegularSigmoidal.concaveOn_nonneg
  have hsum := concaveOn_add_le_add_of_sum_eq hconc
    (by change (0 : ℝ) ≤ x - 1; linarith) (by change (0 : ℝ) ≤ y + 1; linarith)
    (by linarith : x - 1 ≤ y - 1) (by linarith : y - 1 ≤ y + 1)
    (by ring : (x - 1) + (y + 1) = (y - 1) + (x + 1))
  rw [sigmoidalKernel_apply, sigmoidalKernel_apply]
  linarith

private lemma sigmoidalKernel_antitone_zero_one {σ : ℝ → ℝ} [IsRegularSigmoidal σ]
    {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ 1) (hxy : x ≤ y) :
    sigmoidalKernel σ y ≤ sigmoidalKernel σ x := by
  have hconc : ConcaveOn ℝ (Set.Ici 0) σ := IsRegularSigmoidal.concaveOn_nonneg
  have hsum := concaveOn_add_le_add_of_sum_eq hconc
    (by change (0 : ℝ) ≤ 1 - y; linarith) (by change (0 : ℝ) ≤ y + 1; linarith)
    (by linarith : 1 - y ≤ 1 - x) (by linarith : 1 - x ≤ y + 1)
    (by ring : (1 - y) + (y + 1) = (1 - x) + (x + 1))
  rw [sigmoidalKernel_apply, sigmoidalKernel_apply]
  have hx1 : x - 1 = -(1 - x) := by ring
  have hy1 : y - 1 = -(1 - y) := by ring
  rw [hx1, hy1, IsRegularSigmoidal.apply_neg (σ := σ), IsRegularSigmoidal.apply_neg (σ := σ)]
  linarith

/-- On `[0, ∞)`, `sigmoidalKernel σ` is antitone (nonincreasing) for any regular sigmoidal `σ`. -/
theorem sigmoidalKernel_antitoneOn_nonneg {σ : ℝ → ℝ} [IsRegularSigmoidal σ] :
    AntitoneOn (sigmoidalKernel σ) (Set.Ici 0) := by
  intro x hx y hy hxy
  change (0 : ℝ) ≤ x at hx
  change (0 : ℝ) ≤ y at hy
  rcases le_or_gt 1 x with hx1 | hx1
  · exact sigmoidalKernel_antitone_one_le hx1 hxy
  · rcases le_or_gt y 1 with hy1 | hy1
    · exact sigmoidalKernel_antitone_zero_one hx hy1 hxy
    · exact (sigmoidalKernel_antitone_one_le le_rfl hy1.le).trans
        (sigmoidalKernel_antitone_zero_one hx le_rfl hx1.le)

/-- On `(-∞, 0]`, `sigmoidalKernel σ` is monotone (nondecreasing) for any regular sigmoidal
`σ`. -/
theorem sigmoidalKernel_monotoneOn_nonpos {σ : ℝ → ℝ} [IsRegularSigmoidal σ] :
    MonotoneOn (sigmoidalKernel σ) (Set.Iic 0) := by
  intro x hx y hy hxy
  change x ≤ (0 : ℝ) at hx
  change y ≤ (0 : ℝ) at hy
  rw [← sigmoidalKernel_even x, ← sigmoidalKernel_even y]
  exact sigmoidalKernel_antitoneOn_nonneg (by change (0 : ℝ) ≤ -y; linarith)
    (by change (0 : ℝ) ≤ -x; linarith) (neg_le_neg hxy)

/-- Global maximum bound `sigmoidalKernel σ x ≤ sigmoidalKernel σ 0`. -/
theorem sigmoidalKernel_le_zero {σ : ℝ → ℝ} [IsRegularSigmoidal σ] (x : ℝ) :
    sigmoidalKernel σ x ≤ sigmoidalKernel σ 0 := by
  rcases le_total 0 x with hx | hx
  · exact sigmoidalKernel_antitoneOn_nonneg (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  · exact sigmoidalKernel_monotoneOn_nonpos (Set.mem_Iic.mpr hx) (Set.mem_Iic.mpr le_rfl) hx

/-- Left-tail polynomial decay of `sigmoidalKernel σ` given `0 ≤ β` and
`σ =O[Filter.atBot] (|·| ^ (-β))`. -/
theorem sigmoidalKernel_isBigO_atBot_of {σ : ℝ → ℝ} [IsRegularSigmoidal σ] {β : ℝ} (hβ : 0 ≤ β)
    (hdecay : σ =O[Filter.atBot] fun x ↦ |x| ^ (-β)) :
    sigmoidalKernel σ =O[Filter.atBot] fun x ↦ |x| ^ (-β) := by
  have h1 : sigmoidalKernel σ =O[Filter.atBot] fun x ↦ σ (x + 1) := by
    refine Asymptotics.IsBigO.of_bound (1 / 2) (Filter.Eventually.of_forall fun x ↦ ?_)
    have hkn : 0 ≤ sigmoidalKernel σ x := sigmoidalKernel_nonneg x
    have hsn : 0 ≤ σ (x - 1) := IsRegularSigmoidal.nonneg (x - 1)
    have hs1 : 0 ≤ σ (x + 1) := IsRegularSigmoidal.nonneg (x + 1)
    rw [Real.norm_of_nonneg hkn, Real.norm_of_nonneg hs1, sigmoidalKernel_apply]
    linarith
  have h2 : (fun x ↦ σ (x + 1)) =O[Filter.atBot] fun x ↦ |x + 1| ^ (-β) :=
    hdecay.comp_tendsto (Filter.tendsto_atBot_add_const_right _ 1 Filter.tendsto_id)
  have h3 : (fun x : ℝ ↦ |x + 1| ^ (-β)) =O[Filter.atBot] fun x ↦ |x| ^ (-β) := by
    refine Asymptotics.IsBigO.of_bound (2 ^ β) ?_
    filter_upwards [Filter.eventually_le_atBot (-2 : ℝ)] with x hx
    have hax : |x| = -x := abs_of_nonpos (by linarith)
    have hax1 : |x + 1| = -(x + 1) := abs_of_nonpos (by linarith)
    have hhalf : |x| / 2 ≤ |x + 1| := by linarith
    have hpos : 0 < |x| / 2 := by linarith
    have hrpow : |x + 1| ^ (-β) ≤ (|x| / 2) ^ (-β) :=
      Real.rpow_le_rpow_of_nonpos hpos hhalf (neg_nonpos.mpr hβ)
    have hdiv : (|x| / 2) ^ (-β) = 2 ^ β * |x| ^ (-β) := by
      rw [Real.div_rpow (abs_nonneg x) zero_le_two, Real.rpow_neg zero_le_two, div_inv_eq_mul,
        mul_comm]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    linarith
  exact h1.trans (h2.trans h3)

/-- Right-tail polynomial decay of `sigmoidalKernel σ` given `0 ≤ β` and
`σ =O[Filter.atBot] (|·| ^ (-β))`. -/
theorem sigmoidalKernel_isBigO_atTop_of {σ : ℝ → ℝ} [IsRegularSigmoidal σ] {β : ℝ} (hβ : 0 ≤ β)
    (hdecay : σ =O[Filter.atBot] fun x ↦ |x| ^ (-β)) :
    sigmoidalKernel σ =O[Filter.atTop] fun x ↦ |x| ^ (-β) := by
  have h := (sigmoidalKernel_isBigO_atBot_of hβ hdecay).comp_tendsto
    Filter.tendsto_neg_atTop_atBot
  refine h.congr (fun x ↦ sigmoidalKernel_even x) (fun x ↦ ?_)
  simp [abs_neg]

/-- Existence of `β > 1` with `sigmoidalKernel σ = O(|x| ^ (-β))` as `x → -∞`. -/
theorem sigmoidalKernel_isBigO_atBot {σ : ℝ → ℝ} [IsRegularSigmoidal σ] :
    ∃ β : ℝ, 1 < β ∧ sigmoidalKernel σ =O[Filter.atBot] fun x ↦ |x| ^ (-β) := by
  obtain ⟨β, hβ, hdecay⟩ := IsRegularSigmoidal.decay_atBot (σ := σ)
  exact ⟨β, hβ, sigmoidalKernel_isBigO_atBot_of (by linarith) hdecay⟩

/-- Existence of `β > 1` with `sigmoidalKernel σ = O(|x| ^ (-β))` as `x → +∞`. -/
theorem sigmoidalKernel_isBigO_atTop {σ : ℝ → ℝ} [IsRegularSigmoidal σ] :
    ∃ β : ℝ, 1 < β ∧ sigmoidalKernel σ =O[Filter.atTop] fun x ↦ |x| ^ (-β) := by
  obtain ⟨β, hβ, hdecay⟩ := IsRegularSigmoidal.decay_atBot (σ := σ)
  exact ⟨β, hβ, sigmoidalKernel_isBigO_atTop_of (by linarith) hdecay⟩

private lemma sum_Icc_sub_shift (a : ℤ → ℝ) {p q : ℤ} (hpq : p ≤ q) :
    ∑ k ∈ Finset.Icc p q, (a (k - 1) - a (k + 1)) =
      (a (p - 1) + a p) - (a q + a (q + 1)) := by
  obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hpq)
  have hq : q = p + d := by omega
  subst hq
  induction d with
  | zero => simp; ring
  | succ d ih =>
    have hcast : p + ((d + 1 : ℕ) : ℤ) = p + (d : ℤ) + 1 := by push_cast; ring
    have hinsert :
        Finset.Icc p (p + (d : ℤ) + 1) =
          insert (p + (d : ℤ) + 1) (Finset.Icc p (p + (d : ℤ))) := by
      ext k
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have hmem : p + (d : ℤ) + 1 ∉ Finset.Icc p (p + (d : ℤ)) := by
      simp only [Finset.mem_Icc]
      omega
    have hle' : p ≤ p + (d : ℤ) := by omega
    rw [hcast, hinsert, Finset.sum_insert hmem, ih hle' (by omega)]
    have hstep : p + (d : ℤ) + 1 - 1 = p + (d : ℤ) := by ring
    rw [hstep]
    ring

private lemma sum_Icc_sigmoidalKernel_sub (σ : ℝ → ℝ) (x : ℝ) {p q : ℤ} (hpq : p ≤ q) :
    ∑ k ∈ Finset.Icc p q, sigmoidalKernel σ (x - k) =
      ((σ (x - p + 1) + σ (x - p)) - (σ (x - q) + σ (x - q - 1))) / 2 := by
  let a : ℤ → ℝ := fun j ↦ σ (x - j)
  have hterm (k : ℤ) : sigmoidalKernel σ (x - k) = (a (k - 1) - a (k + 1)) / 2 := by
    rw [sigmoidalKernel_apply]
    simp only [a, Int.cast_sub, Int.cast_add, Int.cast_one]
    ring_nf
  simp_rw [hterm, ← Finset.sum_div, sum_Icc_sub_shift a hpq]
  simp only [a, Int.cast_sub, Int.cast_add, Int.cast_one]
  ring_nf

/-- Integer-translate partition of unity `∑' k : ℤ, sigmoidalKernel σ (x - k) = 1` (as `HasSum`)
for any monotone sigmoidal function `σ`. -/
theorem hasSum_sigmoidalKernel_sub_int {σ : ℝ → ℝ} (hmono : Monotone σ) (hsig : IsSigmoidal σ)
    (x : ℝ) : HasSum (fun k : ℤ ↦ sigmoidalKernel σ (x - k)) 1 := by
  let f : ℤ → ℝ := fun k ↦ sigmoidalKernel σ (x - k)
  have hf_nonneg : 0 ≤ f := fun k ↦ sigmoidalKernel_nonneg_of_monotone hmono (x - k)
  have hle_one (N : ℕ) :
      ∑ k ∈ Finset.Icc (-(N : ℤ)) N, f k ≤ 1 := by
    rw [sum_Icc_sigmoidalKernel_sub σ x (by omega)]
    have h1 := hsig.le_one_of_monotone hmono (x - (-(N : ℤ) : ℤ) + 1)
    have h2 := hsig.le_one_of_monotone hmono (x - (-(N : ℤ) : ℤ))
    have h3 := hsig.nonneg_of_monotone hmono (x - (N : ℤ))
    have h4 := hsig.nonneg_of_monotone hmono (x - (N : ℤ) - 1)
    linarith
  have hsum_le (u : Finset ℤ) : ∑ k ∈ u, f k ≤ 1 := by
    let N : ℕ := u.sup Int.natAbs
    have hsub : u ⊆ Finset.Icc (-(N : ℤ)) N := by
      intro k hk
      have hle : k.natAbs ≤ N := Finset.le_sup (f := Int.natAbs) hk
      rw [Finset.mem_Icc]
      omega
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ hf_nonneg k).trans (hle_one N)
  have hsumm : Summable f := summable_of_sum_le hf_nonneg hsum_le
  have htend_fin :
      Filter.Tendsto (fun N : ℕ ↦ Finset.Icc (-(N : ℤ)) N) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro u
    refine ⟨u.sup Int.natAbs, fun N hN k hk ↦ ?_⟩
    have hle : k.natAbs ≤ u.sup Int.natAbs := Finset.le_sup (f := Int.natAbs) hk
    rw [Finset.mem_Icc]
    omega
  have htend_tsum :
      Filter.Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) N, f k) Filter.atTop
        (𝓝 (∑' k : ℤ, f k)) :=
    hsumm.hasSum.comp htend_fin
  have htend_one :
      Filter.Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) N, f k) Filter.atTop (𝓝 1) := by
    have heq (N : ℕ) :
        ∑ k ∈ Finset.Icc (-(N : ℤ)) N, f k =
          ((σ (x + N + 1) + σ (x + N)) - (σ (x - N) + σ (x - N - 1))) / 2 := by
      rw [sum_Icc_sigmoidalKernel_sub σ x (by omega)]
      simp only [Int.cast_neg, Int.cast_natCast, sub_neg_eq_add]
    simp_rw [heq]
    have ht_add (c : ℝ) :
        Filter.Tendsto (fun N : ℕ ↦ x + (N : ℝ) + c) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right _ c
        (Filter.tendsto_atTop_add_const_left _ x tendsto_natCast_atTop_atTop)
    have ht_sub (c : ℝ) :
        Filter.Tendsto (fun N : ℕ ↦ x - (N : ℝ) - c) Filter.atTop Filter.atBot := by
      have hneg : Filter.Tendsto (fun N : ℕ ↦ -(N : ℝ)) Filter.atTop Filter.atBot :=
        Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
      have hsub : Filter.Tendsto (fun N : ℕ ↦ x + -(N : ℝ)) Filter.atTop Filter.atBot :=
        Filter.tendsto_atBot_add_const_left _ x hneg
      have hsub' : Filter.Tendsto (fun N : ℕ ↦ x - (N : ℝ)) Filter.atTop Filter.atBot := by
        simpa only [← sub_eq_add_neg] using hsub
      exact Filter.tendsto_atBot_add_const_right _ (-c) hsub'
    have ht1 : Filter.Tendsto (fun N : ℕ ↦ σ (x + N + 1)) Filter.atTop (𝓝 1) :=
      hsig.tendsto_top.comp (ht_add 1)
    have ht2 : Filter.Tendsto (fun N : ℕ ↦ σ (x + N)) Filter.atTop (𝓝 1) :=
      (hsig.tendsto_top.comp (ht_add 0)).congr (fun N ↦ by simp [add_zero])
    have ht3 : Filter.Tendsto (fun N : ℕ ↦ σ (x - N)) Filter.atTop (𝓝 0) :=
      (hsig.tendsto_bot.comp (ht_sub 0)).congr (fun N ↦ by simp [sub_zero])
    have ht4 : Filter.Tendsto (fun N : ℕ ↦ σ (x - N - 1)) Filter.atTop (𝓝 0) :=
      hsig.tendsto_bot.comp (ht_sub 1)
    have hlim := (((ht1.add ht2).sub (ht3.add ht4)).div_const 2)
    simpa using hlim
  have htsum_eq : ∑' k : ℤ, f k = 1 := tendsto_nhds_unique htend_tsum htend_one
  exact htsum_eq ▸ hsumm.hasSum

/-- Integer-translate partition of unity `(∑' k : ℤ, sigmoidalKernel σ (x - k)) = 1`. -/
theorem tsum_sigmoidalKernel_sub_int_eq_one {σ : ℝ → ℝ} (hmono : Monotone σ)
    (hsig : IsSigmoidal σ) (x : ℝ) :
    (∑' k : ℤ, sigmoidalKernel σ (x - k)) = 1 :=
  (hasSum_sigmoidalKernel_sub_int hmono hsig x).tsum_eq

/-- Strict positivity `0 < sigmoidalKernel σ 1` for every regular sigmoidal function `σ`. -/
theorem sigmoidalKernel_one_pos {σ : ℝ → ℝ} [IsRegularSigmoidal σ] :
    0 < sigmoidalKernel σ 1 := by
  by_contra hle
  push Not at hle
  have h1_zero : sigmoidalKernel σ 1 = 0 := le_antisymm hle (sigmoidalKernel_nonneg 1)
  have h_all (k : ℤ) (hk : k ≠ 0) : sigmoidalKernel σ (0 - k) = 0 := by
    have hk_abs : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
    have hnonneg : 0 ≤ sigmoidalKernel σ (0 - k) := sigmoidalKernel_nonneg (0 - k)
    have hle1 : sigmoidalKernel σ (0 - k) ≤ sigmoidalKernel σ 1 := by
      have heq : sigmoidalKernel σ (0 - k) = sigmoidalKernel σ |(k : ℝ)| := by
        rw [zero_sub, sigmoidalKernel_even]
        rcases le_total (0 : ℝ) k with hk0 | hk0
        · rw [abs_of_nonneg hk0]
        · rw [abs_of_nonpos hk0, sigmoidalKernel_even]
      rw [heq]
      exact sigmoidalKernel_antitoneOn_nonneg (Set.mem_Ici.mpr zero_le_one)
        (Set.mem_Ici.mpr (zero_le_one.trans hk_abs)) hk_abs
    linarith [h1_zero]
  have hs0 : HasSum (fun k : ℤ ↦ sigmoidalKernel σ (0 - k)) (sigmoidalKernel σ 0) := by
    convert hasSum_single (0 : ℤ) fun k hk ↦ h_all k hk using 1
    simp
  have hs1 : HasSum (fun k : ℤ ↦ sigmoidalKernel σ (0 - k)) 1 :=
    hasSum_sigmoidalKernel_sub_int IsRegularSigmoidal.monotone IsRegularSigmoidal.isSigmoidal 0
  have hzero_eq_one : sigmoidalKernel σ 0 = 1 := hs0.unique hs1
  rw [sigmoidalKernel_apply, zero_add, zero_sub,
    IsRegularSigmoidal.apply_neg (σ := σ)] at hzero_eq_one
  have hle1 : σ 1 ≤ 1 := IsRegularSigmoidal.le_one 1
  linarith

/-- Lower bound `sigmoidalKernel σ 1 ≤ ∑ k ∈ Finset.range (n + 1), sigmoidalKernel σ (n * x - k)`
valid for all `n : ℕ` (including `n = 0`) and all `x ∈ [0, 1]`. -/
theorem sum_range_sigmoidalKernel_ge {σ : ℝ → ℝ} [IsRegularSigmoidal σ] (n : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc 0 1) :
    sigmoidalKernel σ 1 ≤
      ∑ k ∈ Finset.range (n + 1), sigmoidalKernel σ ((n : ℝ) * x - k) := by
  let k₀ : ℕ := ⌊(n : ℝ) * x⌋₊
  have hnx0 : 0 ≤ (n : ℝ) * x := mul_nonneg n.cast_nonneg hx.1
  have hnxn : (n : ℝ) * x ≤ n := mul_le_of_le_one_right n.cast_nonneg hx.2
  have hk₀_mem : k₀ ∈ Finset.range (n + 1) := by
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (Nat.floor_le_of_le hnxn)
  have hdiff0 : 0 ≤ (n : ℝ) * x - k₀ := sub_nonneg.mpr (Nat.floor_le hnx0)
  have hdiff1 : (n : ℝ) * x - k₀ ≤ 1 := by
    have hlt := Nat.lt_floor_add_one ((n : ℝ) * x)
    linarith
  have hk1 : sigmoidalKernel σ 1 ≤ sigmoidalKernel σ ((n : ℝ) * x - k₀) :=
    sigmoidalKernel_antitoneOn_nonneg (Set.mem_Ici.mpr hdiff0)
      (Set.mem_Ici.mpr zero_le_one) hdiff1
  exact hk1.trans <| Finset.single_le_sum
    (fun (k : ℕ) _ ↦ sigmoidalKernel_nonneg ((n : ℝ) * x - (k : ℝ))) hk₀_mem

/-- Upper bound `∑ k ∈ Finset.range (n + 1), sigmoidalKernel σ (n * x - k) ≤ 1` for any monotone
sigmoidal function `σ`. -/
theorem sum_range_sigmoidalKernel_le_one_of_monotone {σ : ℝ → ℝ} (hmono : Monotone σ)
    (hsig : IsSigmoidal σ) (n : ℕ) (x : ℝ) :
    ∑ k ∈ Finset.range (n + 1), sigmoidalKernel σ ((n : ℝ) * x - k) ≤ 1 := by
  have hs := hasSum_sigmoidalKernel_sub_int hmono hsig ((n : ℝ) * x)
  have hsum_eq :
      ∑ k ∈ Finset.range (n + 1), sigmoidalKernel σ ((n : ℝ) * x - k) =
        ∑ j ∈ (Finset.range (n + 1)).image (Nat.cast : ℕ → ℤ),
          sigmoidalKernel σ ((n : ℝ) * x - j) := by
    symm
    exact Finset.sum_image (f := fun j : ℤ ↦ sigmoidalKernel σ ((n : ℝ) * x - j))
      (fun a _ b _ hab ↦ Int.ofNat.inj hab)
  rw [hsum_eq, ← hs.tsum_eq]
  exact hs.summable.sum_le_tsum _ (fun k _ ↦ sigmoidalKernel_nonneg_of_monotone hmono _)

/-- Upper bound `∑ k ∈ Finset.range (n + 1), sigmoidalKernel σ (n * x - k) ≤ 1` for a regular
sigmoidal function `σ`. -/
theorem sum_range_sigmoidalKernel_le_one {σ : ℝ → ℝ} [IsRegularSigmoidal σ] (n : ℕ) (x : ℝ) :
    ∑ k ∈ Finset.range (n + 1), sigmoidalKernel σ ((n : ℝ) * x - k) ≤ 1 :=
  sum_range_sigmoidalKernel_le_one_of_monotone
    IsRegularSigmoidal.monotone IsRegularSigmoidal.isSigmoidal n x

/-- Telescoping tail bound on `{k ≤ n | δ ≤ |x - k / n|}` for monotone sigmoidal `σ`. -/
theorem sum_range_filter_dist_sigmoidalKernel_le {σ : ℝ → ℝ} (hmono : Monotone σ)
    (hsig : IsSigmoidal σ) {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) {x : ℝ}
    (hx : x ∈ Set.Icc 0 1) :
    ∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ ↦ δ ≤ |x - (k : ℝ) / n|),
        sigmoidalKernel σ ((n : ℝ) * x - k) ≤
      (1 - σ ((n : ℝ) * δ - 1)) + σ (-((n : ℝ) * δ) + 1) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let L : Finset ℕ := (Finset.range (n + 1)).filter fun k : ℕ ↦ (k : ℝ) ≤ (n : ℝ) * x - (n : ℝ) * δ
  let R : Finset ℕ := (Finset.range (n + 1)).filter fun k : ℕ ↦ (n : ℝ) * x + (n : ℝ) * δ ≤ (k : ℝ)
  have hfilter_eq :
      (Finset.range (n + 1)).filter (fun k : ℕ ↦ δ ≤ |x - (k : ℝ) / n|) = L ∪ R := by
    ext k
    simp only [L, R, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    have hmul_eq : (n : ℝ) * |x - (k : ℝ) / n| = |(n : ℝ) * x - k| := by
      calc
        (n : ℝ) * |x - (k : ℝ) / n| = |(n : ℝ)| * |x - (k : ℝ) / n| := by
          rw [abs_of_pos hn_pos]
        _ = |(n : ℝ) * (x - (k : ℝ) / n)| := (abs_mul _ _).symm
        _ = |(n : ℝ) * x - k| := by
          congr 1
          field_simp
    have hdist_iff : δ ≤ |x - (k : ℝ) / n| ↔ (n : ℝ) * δ ≤ |(n : ℝ) * x - k| := by
      rw [← hmul_eq]
      exact (mul_le_mul_iff_right₀ hn_pos).symm
    rw [hdist_iff, le_abs]
    constructor
    · rintro ⟨hk, h1 | h1⟩
      · left; exact ⟨hk, by linarith⟩
      · right; exact ⟨hk, by linarith⟩
    · rintro (⟨hk, h1⟩ | ⟨hk, h1⟩)
      · exact ⟨hk, Or.inl (by linarith)⟩
      · exact ⟨hk, Or.inr (by linarith)⟩
  have hdisj : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro k hkL hkR
    simp only [L, R, Finset.mem_filter] at hkL hkR
    have : (0 : ℝ) < (n : ℝ) * δ := mul_pos hn_pos hδ
    linarith
  have hL_le : ∑ k ∈ L, sigmoidalKernel σ ((n : ℝ) * x - k) ≤ 1 - σ ((n : ℝ) * δ - 1) := by
    by_cases hnonneg : (n : ℝ) * x - (n : ℝ) * δ < 0
    · have hL_empty : L = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro k hk
        simp only [L, Finset.mem_filter] at hk
        linarith [Nat.cast_nonneg (α := ℝ) k]
      rw [hL_empty, Finset.sum_empty]
      linarith [hsig.le_one_of_monotone hmono ((n : ℝ) * δ - 1)]
    · push Not at hnonneg
      let m : ℕ := ⌊(n : ℝ) * x - (n : ℝ) * δ⌋₊
      have hm_le_n : m ≤ n := by
        refine Nat.floor_le_of_le ?_
        have h1 : (n : ℝ) * x ≤ n := mul_le_of_le_one_right n.cast_nonneg hx.2
        have h2 : 0 ≤ (n : ℝ) * δ := mul_nonneg n.cast_nonneg hδ.le
        linarith
      have hL_eq : L = Finset.range (m + 1) := by
        ext k
        simp only [L, Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨_, hk⟩
          exact Nat.lt_succ_of_le (Nat.le_floor hk)
        · intro hk
          have hk_le_m : k ≤ m := Nat.lt_succ_iff.mp hk
          refine ⟨Nat.lt_succ_of_le (hk_le_m.trans hm_le_n), ?_⟩
          exact (Nat.cast_le.mpr hk_le_m).trans (Nat.floor_le hnonneg)
      have hL_Icc :
          ∑ k ∈ L, sigmoidalKernel σ ((n : ℝ) * x - k) =
            ∑ k ∈ Finset.Icc (0 : ℤ) m, sigmoidalKernel σ ((n : ℝ) * x - k) := by
        have hIcc : (Finset.range (m + 1)).image (Nat.cast : ℕ → ℤ) = Finset.Icc (0 : ℤ) m := by
          ext j
          simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
          constructor
          · rintro ⟨k, hk, rfl⟩
            omega
          · rintro ⟨hj0, hjm⟩
            refine ⟨j.toNat, ?_, Int.toNat_of_nonneg hj0⟩
            omega
        rw [hL_eq, ← hIcc]
        exact (Finset.sum_image (f := fun j : ℤ ↦ sigmoidalKernel σ ((n : ℝ) * x - j))
          (fun a _ b _ hab ↦ Int.ofNat.inj hab)).symm
      rw [hL_Icc, sum_Icc_sigmoidalKernel_sub σ ((n : ℝ) * x) (by omega)]
      have h1 : σ ((n : ℝ) * x - ((0 : ℤ) : ℝ) + 1) ≤ 1 :=
        hsig.le_one_of_monotone hmono _
      have h2 : σ ((n : ℝ) * x - ((0 : ℤ) : ℝ)) ≤ 1 :=
        hsig.le_one_of_monotone hmono _
      have hm_le : (m : ℝ) ≤ (n : ℝ) * x - (n : ℝ) * δ := Nat.floor_le hnonneg
      have h3 : σ ((n : ℝ) * δ - 1) ≤ σ ((n : ℝ) * x - (m : ℝ)) :=
        hmono (by linarith)
      have h4 : σ ((n : ℝ) * δ - 1) ≤ σ ((n : ℝ) * x - (m : ℝ) - 1) :=
        hmono (by linarith)
      simp only [Int.cast_zero, Int.cast_natCast] at h1 h2 ⊢
      linarith
  have hR_le : ∑ k ∈ R, sigmoidalKernel σ ((n : ℝ) * x - k) ≤ σ (-((n : ℝ) * δ) + 1) := by
    by_cases hgt : (n : ℝ) < (n : ℝ) * x + (n : ℝ) * δ
    · have hR_empty : R = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro k hk
        simp only [R, Finset.mem_filter, Finset.mem_range] at hk
        have hkn : (k : ℝ) ≤ n := Nat.cast_le.mpr (Nat.lt_succ_iff.mp hk.1)
        linarith
      rw [hR_empty, Finset.sum_empty]
      exact hsig.nonneg_of_monotone hmono (-((n : ℝ) * δ) + 1)
    · push Not at hgt
      let m : ℕ := ⌈(n : ℝ) * x + (n : ℝ) * δ⌉₊
      have hm_le_n : m ≤ n := Nat.ceil_le.mpr hgt
      have hR_eq : R = Finset.Icc m n := by
        ext k
        simp only [R, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
        constructor
        · rintro ⟨hk1, hk2⟩
          exact ⟨Nat.ceil_le.mpr hk2, Nat.lt_succ_iff.mp hk1⟩
        · rintro ⟨hk1, hk2⟩
          refine ⟨Nat.lt_succ_of_le hk2, ?_⟩
          exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hk1)
      have hR_Icc :
          ∑ k ∈ R, sigmoidalKernel σ ((n : ℝ) * x - k) =
            ∑ k ∈ Finset.Icc (m : ℤ) n, sigmoidalKernel σ ((n : ℝ) * x - k) := by
        have hIcc : (Finset.Icc m n).image (Nat.cast : ℕ → ℤ) = Finset.Icc (m : ℤ) n := by
          ext j
          simp only [Finset.mem_image, Finset.mem_Icc]
          constructor
          · rintro ⟨k, hk, rfl⟩
            omega
          · rintro ⟨hjm, hjn⟩
            refine ⟨j.toNat, ?_, Int.toNat_of_nonneg (by omega)⟩
            omega
        rw [hR_eq, ← hIcc]
        exact (Finset.sum_image (f := fun j : ℤ ↦ sigmoidalKernel σ ((n : ℝ) * x - j))
          (fun a _ b _ hab ↦ Int.ofNat.inj hab)).symm
      rw [hR_Icc, sum_Icc_sigmoidalKernel_sub σ ((n : ℝ) * x) (by exact_mod_cast hm_le_n)]
      have h1 : 0 ≤ σ ((n : ℝ) * x - ((n : ℤ) : ℝ)) :=
        hsig.nonneg_of_monotone hmono _
      have h2 : 0 ≤ σ ((n : ℝ) * x - ((n : ℤ) : ℝ) - 1) :=
        hsig.nonneg_of_monotone hmono _
      have hm_ge : (n : ℝ) * x + (n : ℝ) * δ ≤ m := Nat.le_ceil _
      have h3 : σ ((n : ℝ) * x - (m : ℝ) + 1) ≤ σ (-((n : ℝ) * δ) + 1) :=
        hmono (by linarith)
      have h4 : σ ((n : ℝ) * x - (m : ℝ)) ≤ σ (-((n : ℝ) * δ) + 1) :=
        hmono (by linarith)
      simp only [Int.cast_natCast] at h1 h2 ⊢
      linarith
  rw [hfilter_eq, Finset.sum_union hdisj]
  exact add_le_add hL_le hR_le

end UnivariateKernel

/-! ### Multivariate Tensor-Product Sigmoidal Kernel -/

section MultivariateKernel

/-- Tensor-product multivariate sigmoidal kernel `Φ_σ(x) = ∏ i, sigmoidalKernel σ (x i)`. -/
noncomputable def multiSigmoidalKernel (σ : ℝ → ℝ) {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  ∏ i : Fin d, sigmoidalKernel σ (x i)

lemma multiSigmoidalKernel_def (σ : ℝ → ℝ) (d : ℕ) :
    multiSigmoidalKernel σ (d := d) = fun x ↦ ∏ i : Fin d, sigmoidalKernel σ (x i) := by
  rfl

@[grind =]
lemma multiSigmoidalKernel_apply (σ : ℝ → ℝ) {d : ℕ} (x : Fin d → ℝ) :
    multiSigmoidalKernel σ x = ∏ i : Fin d, sigmoidalKernel σ (x i) := by
  rfl

/-- Nonnegativity of `multiSigmoidalKernel σ` for any regular sigmoidal `σ`. -/
theorem multiSigmoidalKernel_nonneg {σ : ℝ → ℝ} [IsRegularSigmoidal σ] {d : ℕ}
    (x : Fin d → ℝ) : 0 ≤ multiSigmoidalKernel σ x :=
  Finset.prod_nonneg fun i _ ↦ sigmoidalKernel_nonneg (x i)

/-- Continuity of `multiSigmoidalKernel σ` when `σ` is continuous. -/
@[fun_prop]
theorem continuous_multiSigmoidalKernel {σ : ℝ → ℝ} (hσ : Continuous σ) {d : ℕ} :
    Continuous (multiSigmoidalKernel σ (d := d)) := by
  simp only [multiSigmoidalKernel_def]
  exact continuous_finsetProd _ fun i _ ↦ (continuous_sigmoidalKernel hσ).comp (continuous_apply i)

private lemma sum_pi_multiSigmoidalKernel (σ : ℝ → ℝ) (d n : ℕ) (x : Fin d → ℝ) :
    ∑ k : Fin d → Fin (n + 1),
        multiSigmoidalKernel σ (fun i ↦ (n : ℝ) * x i - (k i : ℕ)) =
      ∏ i : Fin d, ∑ j ∈ Finset.range (n + 1), sigmoidalKernel σ ((n : ℝ) * x i - j) := by
  simp_rw [multiSigmoidalKernel_apply]
  rw [← Fintype.prod_sum (fun i (j : Fin (n + 1)) ↦
    sigmoidalKernel σ ((n : ℝ) * x i - (j : ℕ)))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact Fin.sum_univ_eq_sum_range (fun j ↦ sigmoidalKernel σ ((n : ℝ) * x i - j)) n.succ

/-- Lower bound `(sigmoidalKernel σ 1) ^ d ≤ ∑ k, multiSigmoidalKernel σ (n * x - k)` on `[0, 1]^d`
for all `n : ℕ` (including `n = 0`). -/
theorem sum_univ_multiSigmoidalKernel_ge {σ : ℝ → ℝ} [IsRegularSigmoidal σ] {d : ℕ} (n : ℕ)
    {x : Fin d → ℝ} (hx : x ∈ Set.pi Set.univ fun _ ↦ Set.Icc 0 1) :
    (sigmoidalKernel σ 1) ^ d ≤
      ∑ k : Fin d → Fin (n + 1), multiSigmoidalKernel σ (fun i ↦ (n : ℝ) * x i - (k i : ℕ)) := by
  rw [sum_pi_multiSigmoidalKernel]
  have hconst : (sigmoidalKernel σ 1) ^ d = ∏ _i : Fin d, sigmoidalKernel σ 1 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hconst]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ sigmoidalKernel_nonneg 1) fun i _ ↦ ?_
  exact sum_range_sigmoidalKernel_ge n (hx i (Set.mem_univ i))

/-- Upper bound `∑ k, multiSigmoidalKernel σ (n * x - k) ≤ 1` for all `n : ℕ` and `x : Fin d → ℝ`.
-/
theorem sum_univ_multiSigmoidalKernel_le_one {σ : ℝ → ℝ} [IsRegularSigmoidal σ] {d : ℕ} (n : ℕ)
    (x : Fin d → ℝ) :
    ∑ k : Fin d → Fin (n + 1), multiSigmoidalKernel σ (fun i ↦ (n : ℝ) * x i - (k i : ℕ)) ≤ 1 := by
  rw [sum_pi_multiSigmoidalKernel]
  refine Finset.prod_le_one₀ (fun i _ ↦ ?_) (fun i _ ↦ sum_range_sigmoidalKernel_le_one n (x i))
  exact Finset.sum_nonneg fun (j : ℕ) _ ↦ sigmoidalKernel_nonneg _

end MultivariateKernel

/-! ### Discrete Absolute Moments -/

section DiscreteMoments

/-- Predicate asserting that the `r`-th discrete absolute moment series
`∑' k : ℤ, |x - k| ^ r * |φ (x - k)|` is summable for every `x : ℝ` and uniformly bounded over
`x ∈ ℝ`. -/
def HasFiniteDiscreteMoment (φ : ℝ → ℝ) (r : ℝ) : Prop :=
  (∀ x : ℝ, Summable fun k : ℤ ↦ |x - (k : ℝ)| ^ r * |φ (x - k)|) ∧
    BddAbove (Set.range fun x : ℝ ↦ ∑' k : ℤ, |x - (k : ℝ)| ^ r * |φ (x - k)|)

lemma hasFiniteDiscreteMoment_def (φ : ℝ → ℝ) (r : ℝ) :
    HasFiniteDiscreteMoment φ r =
      ((∀ x : ℝ, Summable fun k : ℤ ↦ |x - (k : ℝ)| ^ r * |φ (x - k)|) ∧
        BddAbove (Set.range fun x : ℝ ↦ ∑' k : ℤ, |x - (k : ℝ)| ^ r * |φ (x - k)|)) := by
  rfl

@[grind =]
lemma hasFiniteDiscreteMoment_iff {φ : ℝ → ℝ} {r : ℝ} :
    HasFiniteDiscreteMoment φ r ↔
      (∀ x : ℝ, Summable fun k : ℤ ↦ |x - (k : ℝ)| ^ r * |φ (x - k)|) ∧
        BddAbove (Set.range fun x : ℝ ↦ ∑' k : ℤ, |x - (k : ℝ)| ^ r * |φ (x - k)|) :=
  Iff.rfl

/-- Summability of the discrete moment series at any `x : ℝ`. -/
lemma HasFiniteDiscreteMoment.summable {φ : ℝ → ℝ} {r : ℝ} (h : HasFiniteDiscreteMoment φ r)
    (x : ℝ) : Summable fun k : ℤ ↦ |x - (k : ℝ)| ^ r * |φ (x - k)| :=
  h.1 x

/-- Uniform upper-boundedness of the discrete moment series over `x ∈ ℝ`. -/
lemma HasFiniteDiscreteMoment.bddAbove {φ : ℝ → ℝ} {r : ℝ} (h : HasFiniteDiscreteMoment φ r) :
    BddAbove (Set.range fun x : ℝ ↦ ∑' k : ℤ, |x - (k : ℝ)| ^ r * |φ (x - k)|) :=
  h.2

/-- Discrete absolute `r`-th moment `m_r(φ) = sup_{x ∈ ℝ} ∑' k : ℤ, |x - k| ^ r * |φ (x - k)|`.
-/
noncomputable def sigmoidalDiscreteMoment (φ : ℝ → ℝ) (r : ℝ) : ℝ :=
  sSup (Set.range fun x : ℝ ↦ ∑' k : ℤ, |x - (k : ℝ)| ^ r * |φ (x - k)|)

lemma sigmoidalDiscreteMoment_def (φ : ℝ → ℝ) (r : ℝ) :
    sigmoidalDiscreteMoment φ r =
      sSup (Set.range fun x : ℝ ↦ ∑' k : ℤ, |x - (k : ℝ)| ^ r * |φ (x - k)|) := by
  rfl

/-- Nonnegativity of `sigmoidalDiscreteMoment φ r` for every `φ` and `r`. -/
theorem sigmoidalDiscreteMoment_nonneg (φ : ℝ → ℝ) (r : ℝ) :
    0 ≤ sigmoidalDiscreteMoment φ r := by
  rw [sigmoidalDiscreteMoment_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨x, rfl⟩
  exact tsum_nonneg fun k ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) r) (abs_nonneg _)

/-- Every shifted discrete moment sum is bounded above by `sigmoidalDiscreteMoment φ r`. -/
theorem tsum_le_sigmoidalDiscreteMoment {φ : ℝ → ℝ} {r : ℝ} (hφ : HasFiniteDiscreteMoment φ r)
    (x : ℝ) :
    (∑' k : ℤ, |x - (k : ℝ)| ^ r * |φ (x - k)|) ≤ sigmoidalDiscreteMoment φ r := by
  rw [sigmoidalDiscreteMoment_def]
  exact le_csSup hφ.bddAbove (Set.mem_range_self x)

/-- Finite-grid moment bound
`∑ k ≤ n, |n * x - k| ^ r * φ (n * x - k) ≤ sigmoidalDiscreteMoment φ r` for nonnegative `φ`
with finite `r`-th discrete moment. -/
theorem sum_range_mul_le_sigmoidalDiscreteMoment {φ : ℝ → ℝ} {r : ℝ}
    (hφ : HasFiniteDiscreteMoment φ r) (hφ₀ : ∀ y : ℝ, 0 ≤ φ y) (n : ℕ) (x : ℝ) :
    ∑ k ∈ Finset.range (n + 1), |(n : ℝ) * x - (k : ℝ)| ^ r * φ ((n : ℝ) * x - k) ≤
      sigmoidalDiscreteMoment φ r := by
  have hsum_eq :
      ∑ k ∈ Finset.range (n + 1), |(n : ℝ) * x - (k : ℝ)| ^ r * φ ((n : ℝ) * x - k) =
        ∑ j ∈ (Finset.range (n + 1)).image (Nat.cast : ℕ → ℤ),
          |(n : ℝ) * x - (j : ℝ)| ^ r * |φ ((n : ℝ) * x - j)| := by
    symm
    refine (Finset.sum_image (f := fun j : ℤ ↦ |(n : ℝ) * x - (j : ℝ)| ^ r * |φ ((n : ℝ) * x - j)|)
      (fun a _ b _ hab ↦ Int.ofNat.inj hab)).trans ?_
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change |(n : ℝ) * x - ((k : ℤ) : ℝ)| ^ r * |φ ((n : ℝ) * x - ((k : ℤ) : ℝ))| =
      |(n : ℝ) * x - (k : ℝ)| ^ r * φ ((n : ℝ) * x - (k : ℝ))
    rw [Int.cast_natCast, abs_of_nonneg (hφ₀ _)]
  rw [hsum_eq]
  have hle_tsum := (hφ.summable ((n : ℝ) * x)).sum_le_tsum
    ((Finset.range (n + 1)).image (Nat.cast : ℕ → ℤ))
    (fun k _ ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) r) (abs_nonneg _))
  exact hle_tsum.trans (tsum_le_sigmoidalDiscreteMoment hφ ((n : ℝ) * x))

private lemma sigmoidalKernel_rpow_mul_le_tail_bound {σ : ℝ → ℝ} [IsRegularSigmoidal σ]
    {β r C₁ R₀ : ℝ} {M : ℕ} (hC₁ : 0 ≤ C₁) (hr₀ : 0 ≤ r) (hp0 : 0 ≤ β - r) (hM2 : 2 ≤ M)
    (hMR : max R₀ 1 + 1 ≤ (M : ℝ))
    (hR₀ : ∀ b : ℝ, R₀ ≤ b → ‖sigmoidalKernel σ b‖ ≤ C₁ * ‖|b| ^ (-β)‖)
    {x₀ : ℝ} (hx₀0 : 0 ≤ x₀) (hx₀1 : x₀ < 1) (j : ℤ) :
    |x₀ - (j : ℝ)| ^ r * |sigmoidalKernel σ (x₀ - j)| ≤
      (if j ∈ Finset.Icc (-(M : ℤ)) M then (1 + (M : ℝ)) ^ r * sigmoidalKernel σ 0 else 0) +
        C₁ * 2 ^ (β - r) * |(j : ℝ)| ^ (-(β - r)) := by
  have hkn : 0 ≤ sigmoidalKernel σ (x₀ - j) := sigmoidalKernel_nonneg (x₀ - j)
  rw [abs_of_nonneg hkn]
  by_cases hj : j ∈ Finset.Icc (-(M : ℤ)) M
  · have hj_abs : |(j : ℝ)| ≤ M := by
      rw [Finset.mem_Icc] at hj
      rw [abs_le]
      exact ⟨by exact_mod_cast hj.1, by exact_mod_cast hj.2⟩
    have hdiff_le : |x₀ - (j : ℝ)| ≤ 1 + (M : ℝ) := by
      have htri : |x₀ - (j : ℝ)| ≤ |x₀| + |(j : ℝ)| := abs_sub x₀ (j : ℝ)
      have hx₀_abs : |x₀| ≤ 1 := by rw [abs_of_nonneg hx₀0]; exact hx₀1.le
      linarith
    have hrpow : |x₀ - (j : ℝ)| ^ r ≤ (1 + (M : ℝ)) ^ r :=
      Real.rpow_le_rpow (abs_nonneg _) hdiff_le hr₀
    have hkle : sigmoidalKernel σ (x₀ - j) ≤ sigmoidalKernel σ 0 :=
      sigmoidalKernel_le_zero (x₀ - j)
    have hprod :
        |x₀ - (j : ℝ)| ^ r * sigmoidalKernel σ (x₀ - j) ≤
          (1 + (M : ℝ)) ^ r * sigmoidalKernel σ 0 :=
      mul_le_mul hrpow hkle hkn (Real.rpow_nonneg (by positivity) r)
    have htail : 0 ≤ C₁ * 2 ^ (β - r) * |(j : ℝ)| ^ (-(β - r)) :=
      mul_nonneg (mul_nonneg hC₁ (Real.rpow_nonneg zero_le_two (β - r)))
        (Real.rpow_nonneg (abs_nonneg _) (-(β - r)))
    simp only [hj, ↓reduceIte]
    exact (le_add_of_nonneg_right htail).trans' hprod
  · have hj_gt : (M : ℝ) < |(j : ℝ)| := by
      rw [Finset.mem_Icc] at hj
      by_contra hle
      push Not at hle
      rw [abs_le] at hle
      exact hj ⟨by exact_mod_cast hle.1, by exact_mod_cast hle.2⟩
    have hdiff_ge_sub : |(j : ℝ)| - 1 ≤ |x₀ - (j : ℝ)| := by
      have hx₀_abs : |x₀| ≤ 1 := by rw [abs_of_nonneg hx₀0]; exact hx₀1.le
      have hrev : |(j : ℝ)| - |x₀| ≤ |x₀ - (j : ℝ)| := by
        have := abs_sub_abs_le_abs_sub (j : ℝ) x₀
        rw [abs_sub_comm] at this
        exact this
      linarith
    have hR1 : (1 : ℝ) ≤ max R₀ 1 := le_max_right R₀ 1
    have hdiff_ge_R : max R₀ 1 ≤ |x₀ - (j : ℝ)| := by linarith
    have hdiff_pos : 0 < |x₀ - (j : ℝ)| := lt_of_lt_of_le zero_lt_one (hR1.trans hdiff_ge_R)
    have hdiff_ge_half : |(j : ℝ)| / 2 ≤ |x₀ - (j : ℝ)| := by
      have hM2_real : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
      linarith [hM2_real]
    have hR₀_le : R₀ ≤ |x₀ - (j : ℝ)| := (le_max_left R₀ 1).trans hdiff_ge_R
    have hker_abs : sigmoidalKernel σ (x₀ - j) = sigmoidalKernel σ |x₀ - (j : ℝ)| := by
      rcases le_total 0 (x₀ - j) with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, sigmoidalKernel_even]
    have hker_le : sigmoidalKernel σ (x₀ - j) ≤ C₁ * |x₀ - (j : ℝ)| ^ (-β) := by
      rw [hker_abs]
      have hb := hR₀ |x₀ - (j : ℝ)| hR₀_le
      rw [Real.norm_of_nonneg (sigmoidalKernel_nonneg _),
        Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), abs_abs] at hb
      exact hb
    have hmul_le :
        |x₀ - (j : ℝ)| ^ r * sigmoidalKernel σ (x₀ - j) ≤
          C₁ * |x₀ - (j : ℝ)| ^ (-(β - r)) := by
      calc
        |x₀ - (j : ℝ)| ^ r * sigmoidalKernel σ (x₀ - j)
            ≤ |x₀ - (j : ℝ)| ^ r * (C₁ * |x₀ - (j : ℝ)| ^ (-β)) :=
          mul_le_mul_of_nonneg_left hker_le (Real.rpow_nonneg (abs_nonneg _) r)
        _ = C₁ * (|x₀ - (j : ℝ)| ^ r * |x₀ - (j : ℝ)| ^ (-β)) := by ring
        _ = C₁ * |x₀ - (j : ℝ)| ^ (-(β - r)) := by
          rw [← Real.rpow_add hdiff_pos]
          congr 2
          ring
    have hj_half_pos : 0 < |(j : ℝ)| / 2 := by
      have hM2_real : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
      linarith [hM2_real]
    have hrpow_le : |x₀ - (j : ℝ)| ^ (-(β - r)) ≤ (|(j : ℝ)| / 2) ^ (-(β - r)) :=
      Real.rpow_le_rpow_of_nonpos hj_half_pos hdiff_ge_half (neg_nonpos.mpr hp0)
    have hrpow_eq : (|(j : ℝ)| / 2) ^ (-(β - r)) = 2 ^ (β - r) * |(j : ℝ)| ^ (-(β - r)) := by
      rw [Real.div_rpow (abs_nonneg _) zero_le_two, Real.rpow_neg zero_le_two, div_inv_eq_mul,
        mul_comm]
    have hfinal :
        C₁ * |x₀ - (j : ℝ)| ^ (-(β - r)) ≤ C₁ * 2 ^ (β - r) * |(j : ℝ)| ^ (-(β - r)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hrpow_le.trans_eq hrpow_eq) hC₁
    simp only [hj, ↓reduceIte, zero_add]
    exact hmul_le.trans hfinal

/-- Finiteness of the `r`-th discrete moment of `sigmoidalKernel σ` whenever `σ` has polynomial
tail decay `O(|x| ^ (-β))` with `1 < β` and `0 ≤ r < β - 1`. -/
theorem hasFiniteDiscreteMoment_sigmoidalKernel_of_lt {σ : ℝ → ℝ} [IsRegularSigmoidal σ]
    {β r : ℝ} (hβ : 1 < β) (hdecay : σ =O[Filter.atBot] fun x ↦ |x| ^ (-β))
    (hr₀ : 0 ≤ r) (hr : r < β - 1) :
    HasFiniteDiscreteMoment (sigmoidalKernel σ) r := by
  have hker := sigmoidalKernel_isBigO_atTop_of (zero_le_one.trans hβ.le) hdecay
  obtain ⟨C, hC⟩ := hker.bound
  let C₁ : ℝ := max C 0
  have hC₁ : 0 ≤ C₁ := le_max_right C 0
  rw [Filter.eventually_atTop] at hC
  obtain ⟨R₀, hR₀⟩ := hC
  have hR₀' : ∀ b : ℝ, R₀ ≤ b → ‖sigmoidalKernel σ b‖ ≤ C₁ * ‖|b| ^ (-β)‖ := fun b hb ↦
    (hR₀ b hb).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg _))
  let M : ℕ := max (Nat.ceil (max R₀ 1) + 1) 2
  have hM2 : 2 ≤ M := le_max_right _ 2
  have hMR : max R₀ 1 + 1 ≤ (M : ℝ) := by
    have h1 : Nat.ceil (max R₀ 1) + 1 ≤ M := le_max_left _ 2
    have h2 : max R₀ 1 ≤ (Nat.ceil (max R₀ 1) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil (max R₀ 1) + 1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast h1
    linarith
  have hp1 : 1 < β - r := by linarith
  have hp0 : 0 ≤ β - r := zero_le_one.trans hp1.le
  let g : ℤ → ℝ := fun j ↦
    (if j ∈ Finset.Icc (-(M : ℤ)) M then (1 + (M : ℝ)) ^ r * sigmoidalKernel σ 0 else 0) +
      C₁ * 2 ^ (β - r) * |(j : ℝ)| ^ (-(β - r))
  have hg_sum : Summable g := by
    have hs1 : Summable fun j : ℤ ↦
        if j ∈ Finset.Icc (-(M : ℤ)) M then (1 + (M : ℝ)) ^ r * sigmoidalKernel σ 0 else 0 := by
      refine summable_of_ne_finset_zero (s := Finset.Icc (-(M : ℤ)) M) fun j hj ↦ ?_
      simp [hj]
    have hs2 : Summable fun j : ℤ ↦ C₁ * 2 ^ (β - r) * |(j : ℝ)| ^ (-(β - r)) :=
      (Real.summable_abs_int_rpow hp1).mul_left (C₁ * 2 ^ (β - r))
    exact hs1.add hs2
  have hshift (x : ℝ) :
      Summable (fun k : ℤ ↦ |x - (k : ℝ)| ^ r * |sigmoidalKernel σ (x - k)|) ∧
        (∑' k : ℤ, |x - (k : ℝ)| ^ r * |sigmoidalKernel σ (x - k)|) ≤ ∑' j : ℤ, g j := by
    let m : ℤ := ⌊x⌋
    let x₀ : ℝ := Int.fract x
    have hx_eq (k : ℤ) : x - (k : ℝ) = x₀ - ((k - m : ℤ) : ℝ) := by
      have hm : (m : ℝ) + x₀ = x := Int.floor_add_fract x
      simp only [Int.cast_sub]
      linarith
    have hle_k (k : ℤ) :
        |x - (k : ℝ)| ^ r * |sigmoidalKernel σ (x - k)| ≤ g (k - m) := by
      rw [hx_eq k]
      exact sigmoidalKernel_rpow_mul_le_tail_bound hC₁ hr₀ hp0 hM2 hMR hR₀'
        (Int.fract_nonneg x) (Int.fract_lt_one x) (k - m)
    have hsum_g : Summable (fun k : ℤ ↦ g (k - m)) :=
      (Equiv.subRight m).summable_iff.mpr hg_sum
    have hsum_x : Summable fun k : ℤ ↦ |x - (k : ℝ)| ^ r * |sigmoidalKernel σ (x - k)| :=
      Summable.of_nonneg_of_le
        (fun k ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) r) (abs_nonneg _))
        hle_k hsum_g
    have htsum_le :
        (∑' k : ℤ, |x - (k : ℝ)| ^ r * |sigmoidalKernel σ (x - k)|) ≤ ∑' j : ℤ, g j := by
      calc
        ∑' k : ℤ, |x - (k : ℝ)| ^ r * |sigmoidalKernel σ (x - k)|
            ≤ ∑' k : ℤ, g (k - m) := hsum_x.tsum_le_tsum hle_k hsum_g
        _ = ∑' j : ℤ, g j := (Equiv.subRight m).tsum_eq g
    exact ⟨hsum_x, htsum_le⟩
  refine ⟨fun x ↦ (hshift x).1, ⟨∑' j : ℤ, g j, ?_⟩⟩
  rintro _ ⟨x, rfl⟩
  exact (hshift x).2

end DiscreteMoments

/-! ### Concrete Instances and Witnesses -/

section ConcreteWitnesses

/-- Polynomial decay `Real.sigmoid x = O(|x| ^ (-β))` as `x → -∞` for every real exponent `β`. -/
theorem sigmoid_isBigO_atBot (β : ℝ) :
    Real.sigmoid =O[Filter.atBot] fun x ↦ |x| ^ (-β) := by
  have h1 : Real.sigmoid =O[Filter.atBot] Real.exp := by
    refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [one_mul, Real.norm_of_nonneg (Real.sigmoid_nonneg x),
      Real.norm_of_nonneg (Real.exp_pos x).le, Real.sigmoid_def]
    have hexp_pos : 0 < Real.exp (-x) := Real.exp_pos (-x)
    have hle : Real.exp (-x) ≤ 1 + Real.exp (-x) := by linarith
    calc
      (1 + Real.exp (-x))⁻¹ ≤ (Real.exp (-x))⁻¹ := inv_anti₀ hexp_pos hle
      _ = Real.exp x := by rw [Real.exp_neg, inv_inv]
  have h2 : Real.exp =O[Filter.atBot] fun x ↦ (-x) ^ (-β) := by
    have h0 := (isLittleO_exp_neg_mul_rpow_atTop zero_lt_one (-β)).isBigO.comp_tendsto
      Filter.tendsto_neg_atBot_atTop
    refine h0.congr (fun x ↦ ?_) (fun _ ↦ rfl)
    simp
  have h3 : (fun x : ℝ ↦ (-x) ^ (-β)) =O[Filter.atBot] fun x ↦ |x| ^ (-β) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [Filter.eventually_le_atBot (0 : ℝ)] with x hx
    rw [one_mul, abs_of_nonpos hx]
  exact h1.trans (h2.trans h3)

/-- The logistic sigmoid `Real.sigmoid` satisfies Costarelli–Spigler regularity. -/
theorem isRegularSigmoidal_sigmoid : IsRegularSigmoidal Real.sigmoid where
  monotone := Real.sigmoid_monotone
  tendsto_bot := Real.tendsto_sigmoid_atBot
  tendsto_top := Real.tendsto_sigmoid_atTop
  odd_sub_half x := by
    dsimp only
    rw [Real.sigmoid_neg]
    ring
  contDiff := contDiff_sigmoid.of_le le_top
  concaveOn_nonneg := by
    refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Ici 0) continuous_sigmoid.continuousOn
      (f' := fun x ↦ Real.sigmoid x * (1 - Real.sigmoid x))
      (f'' := fun x ↦ Real.sigmoid x * (1 - Real.sigmoid x) * (1 - 2 * Real.sigmoid x))
      (fun x _ ↦ (Real.hasDerivAt_sigmoid x).hasDerivWithinAt) ?_ ?_
    · intro x _
      have hd := (Real.hasDerivAt_sigmoid x).mul
        ((hasDerivAt_const x (1 : ℝ)).sub (Real.hasDerivAt_sigmoid x))
      have hd' :
          HasDerivAt (fun y ↦ Real.sigmoid y * (1 - Real.sigmoid y))
            (Real.sigmoid x * (1 - Real.sigmoid x) * (1 - 2 * Real.sigmoid x)) x := by
        convert hd using 1
        simp only [Pi.sub_apply]
        ring
      exact hd'.hasDerivWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hs0 : 0 < Real.sigmoid x := Real.sigmoid_pos x
      have hs1 : 0 < 1 - Real.sigmoid x := sub_pos.mpr (Real.sigmoid_lt_one x)
      have hhalf : 1 / 2 ≤ Real.sigmoid x := by
        simpa only [Real.sigmoid_zero, one_div] using
          Real.sigmoid_monotone (Set.mem_Ioi.mp hx).le
      have h12 : 1 - 2 * Real.sigmoid x ≤ 0 := by linarith
      exact mul_nonpos_of_nonneg_of_nonpos (mul_pos hs0 hs1).le h12
  decay_atBot := ⟨2, one_lt_two, sigmoid_isBigO_atBot 2⟩

/-- Canonical typeclass instance `IsRegularSigmoidal Real.sigmoid`. -/
instance instIsRegularSigmoidalSigmoid : IsRegularSigmoidal Real.sigmoid :=
  isRegularSigmoidal_sigmoid

/-- The logistic sigmoid kernel has finite `r`-th discrete absolute moment for all `r ≥ 0`. -/
theorem hasFiniteDiscreteMoment_sigmoidalKernel_sigmoid {r : ℝ} (hr : 0 ≤ r) :
    HasFiniteDiscreteMoment (sigmoidalKernel Real.sigmoid) r :=
  hasFiniteDiscreteMoment_sigmoidalKernel_of_lt (by linarith : 1 < r + 2)
    (sigmoid_isBigO_atBot (r + 2)) hr (by linarith)

/-- Exact identity relating the normalized hyperbolic tangent and the logistic sigmoid:
`(Real.tanh x + 1) / 2 = Real.sigmoid (2 * x)`. -/
theorem halfTanhAddOne_eq_sigmoid (x : ℝ) :
    (Real.tanh x + 1) / 2 = Real.sigmoid (2 * x) := by
  rw [Real.tanh_eq, Real.sigmoid_def]
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  have hneg2 : Real.exp (-(2 * x)) = Real.exp (-x) / Real.exp x := by
    rw [← Real.exp_sub]
    congr 1
    ring
  rw [hneg2]
  have hsum : Real.exp x + Real.exp (-x) ≠ 0 :=
    (add_pos hexp_pos (Real.exp_pos (-x))).ne'
  field_simp
  ring

/-- The normalized hyperbolic tangent `x ↦ (Real.tanh x + 1) / 2` satisfies Costarelli–Spigler
regularity. -/
theorem isRegularSigmoidal_half_tanh_add_one :
    IsRegularSigmoidal (fun x ↦ (Real.tanh x + 1) / 2) where
  monotone _ _ hxy := by
    dsimp only
    have h := Real.tanh_strictMono.monotone hxy
    gcongr
  tendsto_bot := by
    have h := (Real.tendsto_tanh_atBot.add_const (1 : ℝ)).div_const (2 : ℝ)
    simpa using h
  tendsto_top := by
    have h := (Real.tendsto_tanh_atTop.add_const (1 : ℝ)).div_const (2 : ℝ)
    simpa using h
  odd_sub_half x := by
    dsimp only
    rw [Real.tanh_neg]
    ring
  contDiff := ((Real.contDiff_tanh.add contDiff_const).div_const 2).of_le le_top
  concaveOn_nonneg := by
    have heq : (fun x ↦ (Real.tanh x + 1) / 2) = fun x ↦ Real.sigmoid (2 * x) :=
      funext halfTanhAddOne_eq_sigmoid
    rw [heq]
    refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
    change (0 : ℝ) ≤ x at hx
    change (0 : ℝ) ≤ y at hy
    have hc := isRegularSigmoidal_sigmoid.concaveOn_nonneg.2
      (by change (0 : ℝ) ≤ 2 * x; linarith) (by change (0 : ℝ) ≤ 2 * y; linarith) ha hb hab
    simpa only [smul_eq_mul, show a * (2 * x) + b * (2 * y) = 2 * (a * x + b * y) by ring] using hc
  decay_atBot := by
    refine ⟨2, one_lt_two, ?_⟩
    have h1 : (fun x ↦ (Real.tanh x + 1) / 2) =O[Filter.atBot] fun x ↦ Real.exp (2 * x) := by
      refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun x ↦ ?_)
      have hnn : 0 ≤ (Real.tanh x + 1) / 2 := by
        linarith [Real.neg_one_lt_tanh x]
      have hle : (Real.tanh x + 1) / 2 ≤ Real.exp (2 * x) := by
        have h := Real.one_add_tanh_le x
        linarith
      rw [one_mul, Real.norm_of_nonneg hnn, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact hle
    have h2 : (fun x ↦ Real.exp (2 * x)) =O[Filter.atBot] fun x ↦ |x| ^ (-(2 : ℝ)) := by
      have h0 := (isLittleO_exp_neg_mul_rpow_atTop zero_lt_two (-2)).isBigO.comp_tendsto
        Filter.tendsto_neg_atBot_atTop
      have h0' : (fun x ↦ Real.exp (2 * x)) =O[Filter.atBot] fun x ↦ (-x) ^ (-(2 : ℝ)) := by
        refine h0.congr (fun x ↦ ?_) (fun _ ↦ rfl)
        simp [mul_neg]
      refine h0'.trans (Asymptotics.IsBigO.of_bound 1 ?_)
      filter_upwards [Filter.eventually_le_atBot (0 : ℝ)] with x hx
      rw [one_mul, abs_of_nonpos hx]
    exact h1.trans h2

/-- Canonical typeclass instance `IsRegularSigmoidal (fun x ↦ (Real.tanh x + 1) / 2)`. -/
instance instIsRegularSigmoidalHalfTanhAddOne :
    IsRegularSigmoidal (fun x ↦ (Real.tanh x + 1) / 2) :=
  isRegularSigmoidal_half_tanh_add_one

/-- The normalized hyperbolic tangent kernel has finite `r`-th discrete absolute moment for all
`r ≥ 0`. -/
theorem hasFiniteDiscreteMoment_sigmoidalKernel_half_tanh_add_one {r : ℝ} (hr : 0 ≤ r) :
    HasFiniteDiscreteMoment (sigmoidalKernel fun x ↦ (Real.tanh x + 1) / 2) r := by
  have heq : (fun x ↦ (Real.tanh x + 1) / 2) = fun x ↦ Real.sigmoid (2 * x) :=
    funext halfTanhAddOne_eq_sigmoid
  have hdecay : (fun x ↦ (Real.tanh x + 1) / 2) =O[Filter.atBot] fun x ↦ |x| ^ (-(r + 2)) := by
    rw [heq]
    have hs := (sigmoid_isBigO_atBot (r + 2)).comp_tendsto
      (Filter.tendsto_id.const_mul_atBot zero_lt_two)
    refine hs.trans (Asymptotics.IsBigO.of_bound (2 ^ (-(r + 2))) ?_)
    refine Filter.Eventually.of_forall fun x ↦ ?_
    have hx_abs : |2 * x| = 2 * |x| := by
      rw [abs_mul, abs_of_pos zero_lt_two]
    dsimp only [Function.comp_apply, id_eq]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), hx_abs,
      Real.mul_rpow zero_le_two (abs_nonneg x)]
  exact hasFiniteDiscreteMoment_sigmoidalKernel_of_lt (by linarith : 1 < r + 2)
    hdecay hr (by linarith)

/-- Negative witness: the unshifted hyperbolic tangent `Real.tanh` is not sigmoidal, since its
limit at `-∞` is `-1` rather than `0`. -/
theorem not_isSigmoidal_tanh : ¬ IsSigmoidal Real.tanh := by
  intro h
  have h01 : (0 : ℝ) = -1 := tendsto_nhds_unique h.tendsto_bot Real.tendsto_tanh_atBot
  norm_num at h01

end ConcreteWitnesses

end PaperLib.NumericalAnalysis
