module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.StrongLaw

import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import TauCeti.Probability.StrongLaw

/-!
# Carathéodory Integrands and the Uniform Strong Law of Large Numbers

We develop the Carathéodory Uniform Strong Law of Large Numbers (Jennrich 1969, Theorem 2;
Tauchen 1985, Lemma 1; Shapiro–Dentcheva–Ruszczyński 2021, Theorem 9.60) on compact and locally
compact second-countable pseudometric parameter spaces.

A function `v : E → Θ → ℝ` is Carathéodory on `s : Set Θ` if `x ↦ v x θ` is measurable for every
`θ ∈ s` and `θ ↦ v x θ` is continuous on `s` for every `x : E`. When `K ⊆ Θ` is compact in a
pseudometric space, separability of the compact subspace `↥K` (and of its open metric balls)
guarantees that the minimal supremum envelope `Δ_K(x) = sup_{θ ∈ K} |v(x, θ)|` and the local
oscillation moduli `osc_{K, τ, r}(x) = sup_{θ ∈ K ∩ B(τ, r)} |v(x, θ) - v(x, τ)|` are
automatically measurable in `x` without any separability assumption on the ambient space `Θ` and
without requiring measurability of a user-supplied majorant `Δ : E → ℝ`. Combining dominated
expectation continuity, vanishing expected local oscillation, finite open ball coverings, and
Etemadi's pairwise-independent strong law of large numbers yields almost-sure uniform convergence
on `K`, and compact exhaustion extends uniform convergence simultaneously across all compact
subsets of any locally compact second-countable parameter space or locally closed domain.

## Main declarations

- `PaperLib.ProbabilityTheory.IsCaratheodory`, `PaperLib.ProbabilityTheory.IsCaratheodoryOn`,
  `PaperLib.ProbabilityTheory.isCaratheodory_subtype_iff`,
  `PaperLib.ProbabilityTheory.IsCaratheodoryOn.log`:
  global and set-restricted Carathéodory integrands, subspace equivalence, and algebraic,
  continuous-composition, and strictly positive log-likelihood permanence.
- `PaperLib.ProbabilityTheory.compactEnvelope`, `PaperLib.ProbabilityTheory.compactOscillation`,
  `PaperLib.ProbabilityTheory.IsCaratheodoryOn.measurable_compactEnvelope`,
  `PaperLib.ProbabilityTheory.IsCaratheodoryOn.measurable_compactOscillation`,
  `PaperLib.ProbabilityTheory.IsCaratheodoryOn.integrable_compactEnvelope_comp`,
  `PaperLib.ProbabilityTheory.IsCaratheodoryOn.continuousOn_integral_comp`,
  `PaperLib.ProbabilityTheory.IsCaratheodoryOn.tendsto_integral_compactOscillation_one_div_add_one`:
  minimal compact supremum envelopes, local oscillation moduli, automatic measurability, and
  dominated expectation continuity.
- `PaperLib.ProbabilityTheory.uniform_strong_law_ae_compact`,
  `PaperLib.ProbabilityTheory.tendsto_sSup_abs_empMean_sub_integral_ae_compact`,
  `PaperLib.ProbabilityTheory.iIndepFun.uniform_strong_law_ae_compact`,
  `PaperLib.ProbabilityTheory.uniform_strong_law_ae_infinitePi_compact`:
  compact Carathéodory Uniform Strong Law of Large Numbers under Etemadi pairwise independence,
  `sSup`-discrepancy form, `iIndepFun` wrapper, and canonical `Measure.infinitePi` specialization.
- `PaperLib.ProbabilityTheory.IsCaratheodory.continuous_integral_comp_of_forall_isCompact`,
  `PaperLib.ProbabilityTheory.uniform_strong_law_ae_forall_isCompact`,
  `PaperLib.ProbabilityTheory.tendsto_sSup_abs_empMean_sub_integral_ae_forall_isCompact`,
  `PaperLib.ProbabilityTheory.uniform_strong_law_ae_forall_isCompact_subset`,
  `PaperLib.ProbabilityTheory.uniform_strong_law_ae_forall_isCompact_of_isLocallyClosed`:
  simultaneous compact-uniform strong law on locally compact second-countable spaces and locally
  closed parameter domains via `CompactExhaustion.choice`.
- `PaperLib.ProbabilityTheory.cuspCaratheodoryIntegrand`,
  `PaperLib.ProbabilityTheory.not_lipschitzOnWith_cuspCaratheodoryIntegrand_zero`,
  `PaperLib.ProbabilityTheory.tendsto_sSup_cuspCaratheodoryIntegrand_ae_unitInterval`,
  `PaperLib.ProbabilityTheory.singularQuotientIntegrand`,
  `PaperLib.ProbabilityTheory.not_exists_integrable_envelope_singularQuotientIntegrand`,
  `PaperLib.ProbabilityTheory.tendsto_empMean_singularQuotientIntegrand_one_atTop`,
  `PaperLib.ProbabilityTheory.not_tendstoUniformlyOn_univ_linearIntegrand_ae_unitInterval`:
  non-Lipschitz cusp witness and sharpness counterexamples for envelope integrability and
  compactness.
-/

public section
noncomputable section

open Filter MeasureTheory Set Metric ProbabilityTheory
open scoped Topology ENNReal NNReal ProbabilityTheory Function

namespace PaperLib.ProbabilityTheory

/-! ### 1. Carathéodory Integrands -/

section Caratheodory

variable {E Θ : Type*} [MeasurableSpace E] [TopologicalSpace Θ]

/-- A real-valued function `v : E → Θ → ℝ` is a **Carathéodory integrand** if `x ↦ v x θ` is
measurable for every `θ : Θ` and `θ ↦ v x θ` is continuous for every `x : E`. -/
def IsCaratheodory (v : E → Θ → ℝ) : Prop :=
  (∀ θ : Θ, Measurable (fun x ↦ v x θ)) ∧ ∀ x : E, Continuous (v x)

lemma isCaratheodory_def (v : E → Θ → ℝ) :
    IsCaratheodory v = ((∀ θ : Θ, Measurable (fun x ↦ v x θ)) ∧ ∀ x : E, Continuous (v x)) := by
  rfl

@[grind =]
theorem isCaratheodory_iff {v : E → Θ → ℝ} :
    IsCaratheodory v ↔ (∀ θ : Θ, Measurable (fun x ↦ v x θ)) ∧ ∀ x : E, Continuous (v x) :=
  Iff.rfl

/-- A real-valued function `v : E → Θ → ℝ` is a **Carathéodory integrand on `s : Set Θ`** if
`x ↦ v x θ` is measurable for every `θ ∈ s` and `θ ↦ v x θ` is continuous on `s` for every
`x : E`. -/
def IsCaratheodoryOn (s : Set Θ) (v : E → Θ → ℝ) : Prop :=
  (∀ θ ∈ s, Measurable (fun x ↦ v x θ)) ∧ ∀ x : E, ContinuousOn (v x) s

lemma isCaratheodoryOn_def (s : Set Θ) (v : E → Θ → ℝ) :
    IsCaratheodoryOn s v =
      ((∀ θ ∈ s, Measurable (fun x ↦ v x θ)) ∧ ∀ x : E, ContinuousOn (v x) s) := by
  rfl

@[grind =]
theorem isCaratheodoryOn_iff {s : Set Θ} {v : E → Θ → ℝ} :
    IsCaratheodoryOn s v ↔
      (∀ θ ∈ s, Measurable (fun x ↦ v x θ)) ∧ ∀ x : E, ContinuousOn (v x) s :=
  Iff.rfl

/-- On `Set.univ`, `IsCaratheodoryOn` agrees with `IsCaratheodory`. -/
@[grind =]
theorem isCaratheodoryOn_univ_iff {v : E → Θ → ℝ} :
    IsCaratheodoryOn univ v ↔ IsCaratheodory v := by
  simp [isCaratheodoryOn_iff, isCaratheodory_iff, continuousOn_univ]

/-- Global Carathéodory regularity restricts to `IsCaratheodoryOn` on every subset `s : Set Θ`. -/
theorem IsCaratheodory.isCaratheodoryOn {v : E → Θ → ℝ} (hv : IsCaratheodory v) (s : Set Θ) :
    IsCaratheodoryOn s v :=
  ⟨fun θ _ ↦ hv.1 θ, fun x ↦ (hv.2 x).continuousOn⟩

/-- Monotonicity of `IsCaratheodoryOn` with respect to the parameter set. -/
theorem IsCaratheodoryOn.mono {s t : Set Θ} {v : E → Θ → ℝ} (hv : IsCaratheodoryOn t v)
    (hst : s ⊆ t) : IsCaratheodoryOn s v :=
  ⟨fun θ hθ ↦ hv.1 θ (hst hθ), fun x ↦ (hv.2 x).mono hst⟩

/-- Subtype equivalence: `v` is Carathéodory on `s : Set Θ` if and only if its restriction to the
subspace `↥s` is globally Carathéodory. -/
theorem isCaratheodory_subtype_iff {s : Set Θ} {v : E → Θ → ℝ} :
    IsCaratheodory (fun x (θ : ↥s) ↦ v x θ) ↔ IsCaratheodoryOn s v := by
  simp only [isCaratheodory_iff, isCaratheodoryOn_iff, Subtype.forall,
    continuousOn_iff_continuous_domRestrict]
  rfl

/-- Sample-variable measurability of a global Carathéodory integrand at any parameter `θ`. -/
theorem IsCaratheodory.measurable_fst {v : E → Θ → ℝ} (hv : IsCaratheodory v) (θ : Θ) :
    Measurable (fun x ↦ v x θ) :=
  hv.1 θ

/-- Parameter-variable continuity of a global Carathéodory integrand at any sample point `x`. -/
theorem IsCaratheodory.continuous_snd {v : E → Θ → ℝ} (hv : IsCaratheodory v) (x : E) :
    Continuous (v x) :=
  hv.2 x

/-- Sample-variable measurability of a set-restricted Carathéodory integrand at `θ ∈ s`. -/
theorem IsCaratheodoryOn.measurable_fst {s : Set Θ} {v : E → Θ → ℝ}
    (hv : IsCaratheodoryOn s v) {θ : Θ} (hθ : θ ∈ s) :
    Measurable (fun x ↦ v x θ) :=
  hv.1 θ hθ

/-- Parameter-variable continuity on `s` of a set-restricted Carathéodory integrand at `x`. -/
theorem IsCaratheodoryOn.continuousOn_snd {s : Set Θ} {v : E → Θ → ℝ}
    (hv : IsCaratheodoryOn s v) (x : E) :
    ContinuousOn (v x) s :=
  hv.2 x

/-- Constant integrands are Carathéodory. -/
theorem isCaratheodory_const (c : ℝ) : IsCaratheodory (fun (_ : E) (_ : Θ) ↦ c) :=
  ⟨fun _ ↦ measurable_const, fun _ ↦ continuous_const⟩

/-- Constant integrands are Carathéodory on any subset `s`. -/
theorem isCaratheodoryOn_const (s : Set Θ) (c : ℝ) :
    IsCaratheodoryOn s (fun (_ : E) (_ : Θ) ↦ c) :=
  (isCaratheodory_const c).isCaratheodoryOn s

/-- Parameter-independent measurable functions are Carathéodory. -/
theorem isCaratheodory_of_measurable {g : E → ℝ} (hg : Measurable g) :
    IsCaratheodory (fun x (_ : Θ) ↦ g x) :=
  ⟨fun _ ↦ hg, fun _ ↦ continuous_const⟩

/-- Parameter-independent measurable functions are Carathéodory on any subset `s`. -/
theorem isCaratheodoryOn_of_measurable (s : Set Θ) {g : E → ℝ} (hg : Measurable g) :
    IsCaratheodoryOn s (fun x (_ : Θ) ↦ g x) :=
  (isCaratheodory_of_measurable hg).isCaratheodoryOn s

/-- Sample-independent continuous functions are Carathéodory. -/
theorem isCaratheodory_of_continuous {h : Θ → ℝ} (hh : Continuous h) :
    IsCaratheodory (fun (_ : E) θ ↦ h θ) :=
  ⟨fun _ ↦ measurable_const, fun _ ↦ hh⟩

/-- Sample-independent functions continuous on `s` are Carathéodory on `s`. -/
theorem isCaratheodoryOn_of_continuousOn {s : Set Θ} {h : Θ → ℝ} (hh : ContinuousOn h s) :
    IsCaratheodoryOn s (fun (_ : E) θ ↦ h θ) :=
  ⟨fun _ _ ↦ measurable_const, fun _ ↦ hh⟩

/-- Post-composition of a set-wise Carathéodory integrand with a continuous function `φ : ℝ → ℝ`
remains Carathéodory on `s`. -/
theorem IsCaratheodoryOn.comp_continuous {s : Set Θ} {v : E → Θ → ℝ}
    (hv : IsCaratheodoryOn s v) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    IsCaratheodoryOn s (fun x θ ↦ φ (v x θ)) :=
  ⟨fun θ hθ ↦ hφ.measurable.comp (hv.1 θ hθ), fun x ↦ hφ.comp_continuousOn (hv.2 x)⟩

/-- Post-composition of a Carathéodory integrand with a continuous function `φ : ℝ → ℝ` remains
Carathéodory. -/
theorem IsCaratheodory.comp_continuous {v : E → Θ → ℝ} (hv : IsCaratheodory v)
    {φ : ℝ → ℝ} (hφ : Continuous φ) :
    IsCaratheodory (fun x θ ↦ φ (v x θ)) :=
  isCaratheodoryOn_univ_iff.mp ((hv.isCaratheodoryOn univ).comp_continuous hφ)

/-- Pointwise sum of two integrands Carathéodory on `s` is Carathéodory on `s`. -/
theorem IsCaratheodoryOn.add {s : Set Θ} {u v : E → Θ → ℝ}
    (hu : IsCaratheodoryOn s u) (hv : IsCaratheodoryOn s v) :
    IsCaratheodoryOn s (fun x θ ↦ u x θ + v x θ) :=
  ⟨fun θ hθ ↦ (hu.1 θ hθ).add (hv.1 θ hθ), fun x ↦ (hu.2 x).add (hv.2 x)⟩

/-- Pointwise sum of two Carathéodory integrands is Carathéodory. -/
theorem IsCaratheodory.add {u v : E → Θ → ℝ} (hu : IsCaratheodory u) (hv : IsCaratheodory v) :
    IsCaratheodory (fun x θ ↦ u x θ + v x θ) :=
  isCaratheodoryOn_univ_iff.mp ((hu.isCaratheodoryOn univ).add (hv.isCaratheodoryOn univ))

/-- Pointwise difference of two integrands Carathéodory on `s` is Carathéodory on `s`. -/
theorem IsCaratheodoryOn.sub {s : Set Θ} {u v : E → Θ → ℝ}
    (hu : IsCaratheodoryOn s u) (hv : IsCaratheodoryOn s v) :
    IsCaratheodoryOn s (fun x θ ↦ u x θ - v x θ) :=
  ⟨fun θ hθ ↦ (hu.1 θ hθ).sub (hv.1 θ hθ), fun x ↦ (hu.2 x).sub (hv.2 x)⟩

/-- Pointwise difference of two Carathéodory integrands is Carathéodory. -/
theorem IsCaratheodory.sub {u v : E → Θ → ℝ} (hu : IsCaratheodory u) (hv : IsCaratheodory v) :
    IsCaratheodory (fun x θ ↦ u x θ - v x θ) :=
  isCaratheodoryOn_univ_iff.mp ((hu.isCaratheodoryOn univ).sub (hv.isCaratheodoryOn univ))

/-- Pointwise negation preserves `IsCaratheodoryOn`. -/
theorem IsCaratheodoryOn.neg {s : Set Θ} {v : E → Θ → ℝ} (hv : IsCaratheodoryOn s v) :
    IsCaratheodoryOn s (fun x θ ↦ -v x θ) :=
  hv.comp_continuous continuous_neg

/-- Pointwise negation preserves `IsCaratheodory`. -/
theorem IsCaratheodory.neg {v : E → Θ → ℝ} (hv : IsCaratheodory v) :
    IsCaratheodory (fun x θ ↦ -v x θ) :=
  hv.comp_continuous continuous_neg

/-- Pointwise product of two integrands Carathéodory on `s` is Carathéodory on `s`. -/
theorem IsCaratheodoryOn.mul {s : Set Θ} {u v : E → Θ → ℝ}
    (hu : IsCaratheodoryOn s u) (hv : IsCaratheodoryOn s v) :
    IsCaratheodoryOn s (fun x θ ↦ u x θ * v x θ) :=
  ⟨fun θ hθ ↦ (hu.1 θ hθ).mul (hv.1 θ hθ), fun x ↦ (hu.2 x).mul (hv.2 x)⟩

/-- Pointwise product of two Carathéodory integrands is Carathéodory. -/
theorem IsCaratheodory.mul {u v : E → Θ → ℝ} (hu : IsCaratheodory u) (hv : IsCaratheodory v) :
    IsCaratheodory (fun x θ ↦ u x θ * v x θ) :=
  isCaratheodoryOn_univ_iff.mp ((hu.isCaratheodoryOn univ).mul (hv.isCaratheodoryOn univ))

/-- Scalar multiplication preserves `IsCaratheodoryOn`. -/
theorem IsCaratheodoryOn.const_mul {s : Set Θ} {v : E → Θ → ℝ}
    (hv : IsCaratheodoryOn s v) (c : ℝ) :
    IsCaratheodoryOn s (fun x θ ↦ c * v x θ) :=
  (isCaratheodoryOn_const s c).mul hv

/-- Scalar multiplication preserves `IsCaratheodory`. -/
theorem IsCaratheodory.const_mul {v : E → Θ → ℝ} (hv : IsCaratheodory v) (c : ℝ) :
    IsCaratheodory (fun x θ ↦ c * v x θ) :=
  (isCaratheodory_const c).mul hv

/-- Pointwise absolute value preserves `IsCaratheodoryOn`. -/
theorem IsCaratheodoryOn.abs {s : Set Θ} {v : E → Θ → ℝ} (hv : IsCaratheodoryOn s v) :
    IsCaratheodoryOn s (fun x θ ↦ |v x θ|) :=
  hv.comp_continuous continuous_abs

/-- Pointwise absolute value preserves `IsCaratheodory`. -/
theorem IsCaratheodory.abs {v : E → Θ → ℝ} (hv : IsCaratheodory v) :
    IsCaratheodory (fun x θ ↦ |v x θ|) :=
  hv.comp_continuous continuous_abs

/-- Pre-composition in the parameter variable with a map continuous on `t` carrying `t` into `s`
preserves `IsCaratheodoryOn`. -/
theorem IsCaratheodoryOn.comp_continuousOn_snd {Θ' : Type*} [TopologicalSpace Θ']
    {s : Set Θ} {t : Set Θ'} {v : E → Θ → ℝ} (hv : IsCaratheodoryOn s v)
    {ψ : Θ' → Θ} (hψ : ContinuousOn ψ t) (hmaps : MapsTo ψ t s) :
    IsCaratheodoryOn t (fun x θ' ↦ v x (ψ θ')) :=
  ⟨fun θ' hθ' ↦ hv.1 (ψ θ') (hmaps hθ'), fun x ↦ (hv.2 x).comp hψ hmaps⟩

/-- Pre-composition in the parameter variable with a continuous map preserves `IsCaratheodory`. -/
theorem IsCaratheodory.comp_continuous_snd {Θ' : Type*} [TopologicalSpace Θ']
    {v : E → Θ → ℝ} (hv : IsCaratheodory v) {ψ : Θ' → Θ} (hψ : Continuous ψ) :
    IsCaratheodory (fun x θ' ↦ v x (ψ θ')) :=
  ⟨fun θ' ↦ hv.1 (ψ θ'), fun x ↦ (hv.2 x).comp hψ⟩

/-- Logarithmic likelihood permanence: if `p` is Carathéodory on `s` and strictly positive on `s`
for every sample point `x`, then `(x, θ) ↦ Real.log (p x θ)` is Carathéodory on `s`. -/
theorem IsCaratheodoryOn.log {s : Set Θ} {p : E → Θ → ℝ} (hp : IsCaratheodoryOn s p)
    (hpos : ∀ x : E, ∀ θ ∈ s, 0 < p x θ) :
    IsCaratheodoryOn s (fun x θ ↦ Real.log (p x θ)) :=
  ⟨fun θ hθ ↦ (hp.1 θ hθ).log, fun x ↦ (hp.2 x).log fun θ hθ ↦ (hpos x θ hθ).ne'⟩

/-- Global logarithmic likelihood permanence for strictly positive Carathéodory integrands. -/
theorem IsCaratheodory.log {p : E → Θ → ℝ} (hp : IsCaratheodory p)
    (hpos : ∀ x : E, ∀ θ : Θ, 0 < p x θ) :
    IsCaratheodory (fun x θ ↦ Real.log (p x θ)) :=
  isCaratheodoryOn_univ_iff.mp ((hp.isCaratheodoryOn univ).log fun x θ _ ↦ hpos x θ)

end Caratheodory

/-! ### 2. Compact Envelopes, Expectation Continuity, and Oscillation Moduli -/

section EnvelopeDefs

variable {E Θ : Type*}

/-- Minimal supremum envelope `Δ_K(x) = sup_{θ ∈ K} |v(x, θ)|` on `K : Set Θ`, returning `0` when
`K` is empty so that `0 ≤ compactEnvelope K v x` holds unconditionally. -/
def compactEnvelope (K : Set Θ) (v : E → Θ → ℝ) (x : E) : ℝ :=
  sSup ((fun θ ↦ |v x θ|) '' K)

lemma compactEnvelope_def (K : Set Θ) (v : E → Θ → ℝ) (x : E) :
    compactEnvelope K v x = sSup ((fun θ ↦ |v x θ|) '' K) := by rfl

@[simp, grind =]
theorem compactEnvelope_apply (K : Set Θ) (v : E → Θ → ℝ) (x : E) :
    compactEnvelope K v x = sSup ((fun θ ↦ |v x θ|) '' K) := by rfl

/-- On the empty parameter set, `compactEnvelope` vanishes identically. -/
@[grind =]
theorem compactEnvelope_empty (v : E → Θ → ℝ) (x : E) :
    compactEnvelope (∅ : Set Θ) v x = 0 := by simp

/-- Minimality of `compactEnvelope K v`: any majorant `Δ` on a nonempty set `K` dominates
`compactEnvelope K v`. -/
theorem compactEnvelope_le_of_forall_le {K : Set Θ} {v : E → Θ → ℝ} {Δ : E → ℝ}
    (hKne : K.Nonempty) {x : E} (hΔ : ∀ θ ∈ K, |v x θ| ≤ Δ x) :
    compactEnvelope K v x ≤ Δ x := by
  refine csSup_le (hKne.image _) ?_
  rintro _ ⟨θ, hθ, rfl⟩
  exact hΔ θ hθ

end EnvelopeDefs

section OscillationDefs

variable {E Θ : Type*} [PseudoMetricSpace Θ]

/-- Local oscillation modulus `osc_{K, τ, r}(x) = sup_{θ ∈ K ∩ ball τ r} |v(x, θ) - v(x, τ)|`. -/
def compactOscillation (K : Set Θ) (v : E → Θ → ℝ) (τ : Θ) (r : ℝ) (x : E) : ℝ :=
  sSup ((fun θ ↦ |v x θ - v x τ|) '' (K ∩ ball τ r))

lemma compactOscillation_def (K : Set Θ) (v : E → Θ → ℝ) (τ : Θ) (r : ℝ) (x : E) :
    compactOscillation K v τ r x = sSup ((fun θ ↦ |v x θ - v x τ|) '' (K ∩ ball τ r)) := by rfl

@[simp, grind =]
theorem compactOscillation_apply (K : Set Θ) (v : E → Θ → ℝ) (τ : Θ) (r : ℝ) (x : E) :
    compactOscillation K v τ r x = sSup ((fun θ ↦ |v x θ - v x τ|) '' (K ∩ ball τ r)) := by rfl

private lemma exists_countable_subset_sSup_eq {s : Set Θ}
    (hs : TopologicalSpace.IsSeparable s) (hsne : s.Nonempty) :
    ∃ D ⊆ s, D.Countable ∧ D.Nonempty ∧
      ∀ {g : Θ → ℝ}, ContinuousOn g s → BddAbove (g '' s) → sSup (g '' s) = sSup (g '' D) := by
  obtain ⟨D, hDs, hDc, hDcl⟩ := hs.exists_countable_dense_subset
  have hDne : D.Nonempty := by
    by_contra hD0
    rw [not_nonempty_iff_eq_empty.mp hD0, closure_empty, subset_empty_iff] at hDcl
    exact hsne.ne_empty hDcl
  refine ⟨D, hDs, hDc, hDne, fun {g} hg hbdd ↦ ?_⟩
  have hsub : g '' D ⊆ g '' s := image_mono hDs
  refine le_antisymm ?_ (csSup_le_csSup hbdd (hDne.image g) hsub)
  refine csSup_le (hsne.image g) ?_
  rintro _ ⟨θ, hθs, rfl⟩
  exact isClosed_Iic.closure_subset_iff.mpr (fun _ hy ↦ le_csSup (hbdd.mono hsub) hy)
    (((hg θ hθs).mono hDs).mem_closure (hDcl hθs) (mapsTo_image g D))

end OscillationDefs

section Envelopes

variable {E Θ : Type*} [MeasurableSpace E] [PseudoMetricSpace Θ]

/-- On a compact set `K`, the fiber `{|v x θ| : θ ∈ K}` is bounded above for every `x`. -/
theorem IsCaratheodoryOn.bddAbove_abs_image {K : Set Θ} {v : E → Θ → ℝ}
    (hK : IsCompact K) (hv : IsCaratheodoryOn K v) (x : E) :
    BddAbove ((fun θ ↦ |v x θ|) '' K) :=
  (hK.image_of_continuousOn (hv.abs.continuousOn_snd x)).bddAbove

/-- Pointwise bound `|v x θ| ≤ compactEnvelope K v x` for `θ ∈ K` when `K` is compact. -/
theorem IsCaratheodoryOn.abs_le_compactEnvelope {K : Set Θ} {v : E → Θ → ℝ}
    (hK : IsCompact K) (hv : IsCaratheodoryOn K v) (x : E) {θ : Θ} (hθ : θ ∈ K) :
    |v x θ| ≤ compactEnvelope K v x :=
  le_csSup (hv.bddAbove_abs_image hK x) ⟨θ, hθ, rfl⟩

/-- Nonnegativity of `compactEnvelope K v x` on any compact set `K`. -/
theorem IsCaratheodoryOn.compactEnvelope_nonneg {K : Set Θ} {v : E → Θ → ℝ}
    (hK : IsCompact K) (hv : IsCaratheodoryOn K v) (x : E) :
    0 ≤ compactEnvelope K v x := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨θ₀, hθ₀⟩
  · simp
  · exact (abs_nonneg (v x θ₀)).trans (hv.abs_le_compactEnvelope hK x hθ₀)

/-- Measurability of the minimal compact supremum envelope `compactEnvelope K v`, proved without any
separability assumption on the ambient pseudometric space `Θ` by passing to a countable dense subset
of the compact subspace `K`. -/
theorem IsCaratheodoryOn.measurable_compactEnvelope {K : Set Θ} {v : E → Θ → ℝ}
    (hK : IsCompact K) (hv : IsCaratheodoryOn K v) :
    Measurable (compactEnvelope K v) := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · rw [show compactEnvelope (∅ : Set Θ) v = fun _ ↦ (0 : ℝ) from funext fun _ ↦ by simp]
    exact measurable_const
  obtain ⟨D, hDK, hDc, -, hsup⟩ := exists_countable_subset_sSup_eq hK.isSeparable hKne
  rw [show compactEnvelope K v = fun x ↦ sSup ((fun θ ↦ |v x θ|) '' D) from
    funext fun x ↦ hsup (hv.abs.continuousOn_snd x) (hv.bddAbove_abs_image hK x)]
  exact Measurable.sSup hDc fun θ hθ ↦ hv.abs.measurable_fst (hDK hθ)

/-- On `K ∩ ball τ r` with `τ ∈ K`, the oscillation image is bounded above by
`2 * compactEnvelope K v x`. -/
theorem IsCaratheodoryOn.bddAbove_oscillation_image {K : Set Θ} {v : E → Θ → ℝ}
    (hK : IsCompact K) (hv : IsCaratheodoryOn K v) {τ : Θ} (hτ : τ ∈ K) (r : ℝ) (x : E) :
    BddAbove ((fun θ ↦ |v x θ - v x τ|) '' (K ∩ ball τ r)) := by
  refine ⟨2 * compactEnvelope K v x, ?_⟩
  rintro _ ⟨θ, ⟨hθK, -⟩, rfl⟩
  exact (abs_sub _ _).trans ((add_le_add (hv.abs_le_compactEnvelope hK x hθK)
    (hv.abs_le_compactEnvelope hK x hτ)).trans_eq (two_mul _).symm)

/-- Pointwise oscillation bound `|v x θ - v x τ| ≤ compactOscillation K v τ r x` for
`θ ∈ K ∩ ball τ r`. -/
theorem IsCaratheodoryOn.abs_sub_le_compactOscillation {K : Set Θ} {v : E → Θ → ℝ}
    (hK : IsCompact K) (hv : IsCaratheodoryOn K v) {τ : Θ} (hτ : τ ∈ K) {r : ℝ}
    {θ : Θ} (hθ : θ ∈ K ∩ ball τ r) (x : E) :
    |v x θ - v x τ| ≤ compactOscillation K v τ r x :=
  le_csSup (hv.bddAbove_oscillation_image hK hτ r x) ⟨θ, hθ, rfl⟩

/-- Nonnegativity of `compactOscillation K v τ r x` for `τ ∈ K` and `0 < r`. -/
theorem IsCaratheodoryOn.compactOscillation_nonneg {K : Set Θ} {v : E → Θ → ℝ}
    (hK : IsCompact K) (hv : IsCaratheodoryOn K v) {τ : Θ} (hτ : τ ∈ K) {r : ℝ} (hr : 0 < r)
    (x : E) :
    0 ≤ compactOscillation K v τ r x :=
  by simpa using hv.abs_sub_le_compactOscillation hK hτ ⟨hτ, mem_ball_self hr⟩ x

/-- Upper bound `compactOscillation K v τ r x ≤ 2 * compactEnvelope K v x` for `τ ∈ K` and
`0 < r`. -/
theorem IsCaratheodoryOn.compactOscillation_le_two_mul_compactEnvelope {K : Set Θ}
    {v : E → Θ → ℝ} (hK : IsCompact K) (hv : IsCaratheodoryOn K v) {τ : Θ} (hτ : τ ∈ K)
    {r : ℝ} (hr : 0 < r) (x : E) :
    compactOscillation K v τ r x ≤ 2 * compactEnvelope K v x := by
  refine csSup_le (Set.Nonempty.image _ ⟨τ, hτ, mem_ball_self hr⟩) ?_
  rintro _ ⟨θ, ⟨hθK, -⟩, rfl⟩
  exact (abs_sub _ _).trans ((add_le_add (hv.abs_le_compactEnvelope hK x hθK)
    (hv.abs_le_compactEnvelope hK x hτ)).trans_eq (two_mul _).symm)

/-- Monotonicity of `compactOscillation K v τ r x` in the radius `0 < r₁ ≤ r₂`. -/
theorem IsCaratheodoryOn.compactOscillation_mono {K : Set Θ} {v : E → Θ → ℝ}
    (hK : IsCompact K) (hv : IsCaratheodoryOn K v) {τ : Θ} (hτ : τ ∈ K)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ ≤ r₂) (x : E) :
    compactOscillation K v τ r₁ x ≤ compactOscillation K v τ r₂ x :=
  csSup_le_csSup (hv.bddAbove_oscillation_image hK hτ r₂ x)
    (Set.Nonempty.image _ ⟨τ, hτ, mem_ball_self hr₁⟩)
    (image_mono (inter_subset_inter_right K (ball_subset_ball hr)))

/-- Measurability of `compactOscillation K v τ r` for `τ ∈ K` and `0 < r`, using separability of
the open subspace `K ∩ ball τ r` inside the compact pseudometric space `K`. -/
theorem IsCaratheodoryOn.measurable_compactOscillation {K : Set Θ} {v : E → Θ → ℝ}
    (hK : IsCompact K) (hv : IsCaratheodoryOn K v) {τ : Θ} (hτ : τ ∈ K) {r : ℝ} (hr : 0 < r) :
    Measurable (compactOscillation K v τ r) := by
  have _ : TopologicalSpace.SeparableSpace ↥K := hK.isSeparable.separableSpace
  have _ : SecondCountableTopology ↥K := UniformSpace.secondCountable_of_separable ↥K
  have hsepU : TopologicalSpace.IsSeparable (K ∩ ball τ r) := by
    simpa only [Subtype.image_preimage_coe] using
      (TopologicalSpace.IsSeparable.of_subtype (((↑) : ↥K → Θ) ⁻¹' ball τ r)).image
        continuous_subtypeVal
  obtain ⟨D, hDU, hDc, -, hsup⟩ :=
    exists_countable_subset_sSup_eq hsepU ⟨τ, hτ, mem_ball_self hr⟩
  have hdiff : IsCaratheodoryOn K (fun x θ ↦ |v x θ - v x τ|) :=
    (hv.sub (isCaratheodoryOn_of_measurable K (hv.measurable_fst hτ))).abs
  rw [show compactOscillation K v τ r = fun x ↦ sSup ((fun θ ↦ |v x θ - v x τ|) '' D) from
    funext fun x ↦ hsup ((hdiff.continuousOn_snd x).mono inter_subset_left)
      (hv.bddAbove_oscillation_image hK hτ r x)]
  exact Measurable.sSup hDc fun θ hθ ↦ hdiff.measurable_fst (hDU hθ).1

/-- Pointwise vanishing of the local oscillation modulus along `r_k = 1 / (k + 1)` at any
`τ ∈ K`. -/
theorem IsCaratheodoryOn.tendsto_compactOscillation_one_div_add_one {K : Set Θ}
    {v : E → Θ → ℝ} (hK : IsCompact K) (hv : IsCaratheodoryOn K v) {τ : Θ} (hτ : τ ∈ K)
    (x : E) :
    Tendsto (fun k : ℕ ↦ compactOscillation K v τ (1 / ((k : ℝ) + 1)) x) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.continuousWithinAt_iff.mp (hv.continuousOn_snd x τ hτ) (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  refine ⟨N, fun k hk ↦ ?_⟩
  have hrk_pos : 0 < 1 / ((k : ℝ) + 1) := Nat.one_div_pos_of_nat
  have hrk_lt : 1 / ((k : ℝ) + 1) < δ :=
    (one_div_le_one_div_of_le (Nat.cast_add_one_pos N)
      (by exact_mod_cast Nat.add_le_add_right hk 1)).trans_lt hN
  have hle : compactOscillation K v τ (1 / ((k : ℝ) + 1)) x ≤ ε / 2 := by
    refine csSup_le (Set.Nonempty.image _ ⟨τ, hτ, mem_ball_self hrk_pos⟩) ?_
    rintro _ ⟨θ, ⟨hθK, hθb⟩, rfl⟩
    exact (Real.dist_eq (v x θ) (v x τ) ▸ hball hθK ((mem_ball.mp hθb).trans hrk_lt)).le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hv.compactOscillation_nonneg hK hτ hrk_pos x)]
  exact hle.trans_lt (half_lt_self hε)

end Envelopes

section ExpectationContinuity

variable {Ω E Θ : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace E] [PseudoMetricSpace Θ]

/-- Integrability of the minimal compact envelope `ω ↦ compactEnvelope K v (X₀ ω)` from any
(not necessarily measurable) dominating envelope `Δ` with `Integrable (Δ ∘ X₀) P`. -/
theorem IsCaratheodoryOn.integrable_compactEnvelope_comp {X₀ : Ω → E} (hX₀ : AEMeasurable X₀ P)
    {K : Set Θ} (hK : IsCompact K) {v : E → Θ → ℝ} (hv : IsCaratheodoryOn K v)
    (hΔ : ∃ Δ : E → ℝ, Integrable (fun ω ↦ Δ (X₀ ω)) P ∧ ∀ x, ∀ θ ∈ K, |v x θ| ≤ Δ x) :
    Integrable (fun ω ↦ compactEnvelope K v (X₀ ω)) P := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp
  obtain ⟨Δ, hΔint, hΔle⟩ := hΔ
  refine hΔint.norm.mono'
    ((hv.measurable_compactEnvelope hK).comp_aemeasurable hX₀).aestronglyMeasurable ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hv.compactEnvelope_nonneg hK (X₀ ω))]
  exact (compactEnvelope_le_of_forall_le hKne (hΔle (X₀ ω))).trans (le_abs_self _)

/-- Pointwise integrability of `ω ↦ v (X₀ ω) θ` for every `θ ∈ K` under compact domination. -/
theorem IsCaratheodoryOn.integrable_eval_comp {X₀ : Ω → E} (hX₀ : AEMeasurable X₀ P)
    {K : Set Θ} (hK : IsCompact K) {v : E → Θ → ℝ} (hv : IsCaratheodoryOn K v)
    (hΔ : ∃ Δ : E → ℝ, Integrable (fun ω ↦ Δ (X₀ ω)) P ∧ ∀ x, ∀ θ ∈ K, |v x θ| ≤ Δ x)
    {θ : Θ} (hθ : θ ∈ K) :
    Integrable (fun ω ↦ v (X₀ ω) θ) P := by
  refine (hv.integrable_compactEnvelope_comp hX₀ hK hΔ).mono'
    ((hv.measurable_fst hθ).comp_aemeasurable hX₀).aestronglyMeasurable ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs]
  exact hv.abs_le_compactEnvelope hK (X₀ ω) hθ

/-- Continuity of the population expectation `θ ↦ ∫ ω, v (X₀ ω) θ ∂P` on a compact set `K`. -/
theorem IsCaratheodoryOn.continuousOn_integral_comp {X₀ : Ω → E} (hX₀ : AEMeasurable X₀ P)
    {K : Set Θ} (hK : IsCompact K) {v : E → Θ → ℝ} (hv : IsCaratheodoryOn K v)
    (hΔ : ∃ Δ : E → ℝ, Integrable (fun ω ↦ Δ (X₀ ω)) P ∧ ∀ x, ∀ θ ∈ K, |v x θ| ≤ Δ x) :
    ContinuousOn (fun θ ↦ ∫ ω, v (X₀ ω) θ ∂P) K := by
  refine continuousOn_of_dominated (bound := fun ω ↦ compactEnvelope K v (X₀ ω))
    (fun θ hθ ↦ ((hv.measurable_fst hθ).comp_aemeasurable hX₀).aestronglyMeasurable)
    (fun θ hθ ↦ Eventually.of_forall fun ω ↦ ?_)
    (hv.integrable_compactEnvelope_comp hX₀ hK hΔ)
    (Eventually.of_forall fun ω ↦ hv.continuousOn_snd (X₀ ω))
  rw [Real.norm_eq_abs]
  exact hv.abs_le_compactEnvelope hK (X₀ ω) hθ

/-- Integrability of the local oscillation modulus `ω ↦ compactOscillation K v τ r (X₀ ω)` for
`τ ∈ K` and `0 < r` under compact domination. -/
theorem IsCaratheodoryOn.integrable_compactOscillation_comp {X₀ : Ω → E} (hX₀ : AEMeasurable X₀ P)
    {K : Set Θ} (hK : IsCompact K) {v : E → Θ → ℝ} (hv : IsCaratheodoryOn K v)
    (hΔ : ∃ Δ : E → ℝ, Integrable (fun ω ↦ Δ (X₀ ω)) P ∧ ∀ x, ∀ θ ∈ K, |v x θ| ≤ Δ x)
    {τ : Θ} (hτ : τ ∈ K) {r : ℝ} (hr : 0 < r) :
    Integrable (fun ω ↦ compactOscillation K v τ r (X₀ ω)) P := by
  refine ((hv.integrable_compactEnvelope_comp hX₀ hK hΔ).const_mul 2).mono'
    ((hv.measurable_compactOscillation hK hτ hr).comp_aemeasurable hX₀).aestronglyMeasurable ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs, abs_of_nonneg (hv.compactOscillation_nonneg hK hτ hr (X₀ ω))]
  exact hv.compactOscillation_le_two_mul_compactEnvelope hK hτ hr (X₀ ω)

/-- Dominated convergence of the expected local oscillation along `r_k = 1 / (k + 1)` to `0`. -/
theorem IsCaratheodoryOn.tendsto_integral_compactOscillation_one_div_add_one {X₀ : Ω → E}
    (hX₀ : AEMeasurable X₀ P) {K : Set Θ} (hK : IsCompact K) {v : E → Θ → ℝ}
    (hv : IsCaratheodoryOn K v)
    (hΔ : ∃ Δ : E → ℝ, Integrable (fun ω ↦ Δ (X₀ ω)) P ∧ ∀ x, ∀ θ ∈ K, |v x θ| ≤ Δ x)
    {τ : Θ} (hτ : τ ∈ K) :
    Tendsto (fun k : ℕ ↦ ∫ ω, compactOscillation K v τ (1 / ((k : ℝ) + 1)) (X₀ ω) ∂P)
      atTop (𝓝 0) := by
  rw [← (integral_zero Ω ℝ : (∫ _ : Ω, (0 : ℝ) ∂P) = 0)]
  refine tendsto_integral_of_dominated_convergence
    (fun ω ↦ 2 * compactEnvelope K v (X₀ ω))
    (fun _ ↦ ((hv.measurable_compactOscillation hK hτ
      Nat.one_div_pos_of_nat).comp_aemeasurable hX₀).aestronglyMeasurable)
    ((hv.integrable_compactEnvelope_comp hX₀ hK hΔ).const_mul 2)
    (fun _ ↦ Eventually.of_forall fun ω ↦ ?_)
    (Eventually.of_forall fun ω ↦ hv.tendsto_compactOscillation_one_div_add_one hK hτ (X₀ ω))
  rw [Real.norm_eq_abs,
    abs_of_nonneg (hv.compactOscillation_nonneg hK hτ Nat.one_div_pos_of_nat (X₀ ω))]
  exact hv.compactOscillation_le_two_mul_compactEnvelope hK hτ Nat.one_div_pos_of_nat (X₀ ω)

end ExpectationContinuity

/-! ### 3. Compact Carathéodory Uniform Strong Law of Large Numbers -/

section CompactUSLLN

private lemma strong_law_ae_comp_real {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [MeasurableSpace E] {X : ℕ → Ω → E}
    (hindep : Pairwise (fun i j ↦ X i ⟂ᵢ[P] X j))
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {g : E → ℝ} (hg : Measurable g) (hint : Integrable (fun ω ↦ g (X 0 ω)) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g (X i ω))
      atTop (𝓝 (∫ ω', g (X 0 ω') ∂P)) := by
  filter_upwards [strong_law_ae_real (fun i ω ↦ g (X i ω)) hint
    (fun i j hij ↦ (hindep hij).comp hg hg) (fun i ↦ (hident i).comp hg)] with ω hω
  exact hω.congr fun _ ↦ div_eq_inv_mul _ _

/-- Deterministic bridge from `TendstoUniformlyOn` to convergence of the supremum discrepancy
`sSup ((fun θ ↦ |F n θ - f θ|) '' K) → 0` on a nonempty compact set `K` when `F n` and `f` are
continuous on `K`. -/
theorem tendsto_sSup_abs_sub_of_tendstoUniformlyOn {Θ : Type*} [PseudoMetricSpace Θ]
    {F : ℕ → Θ → ℝ} {f : Θ → ℝ} {K : Set Θ}
    (hK : IsCompact K) (hKne : K.Nonempty)
    (hF : ∀ n, ContinuousOn (F n) K) (hf : ContinuousOn f K)
    (hunif : TendstoUniformlyOn F f atTop K) :
    Tendsto (fun n : ℕ ↦ sSup ((fun θ ↦ |F n θ - f θ|) '' K)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ :=
    eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hunif (ε / 2) (half_pos hε))
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨θ₀, hθ₀⟩ := hKne
  have hbdd : BddAbove ((fun θ ↦ |F n θ - f θ|) '' K) :=
    (hK.image_of_continuousOn (((hF n).sub hf).abs)).bddAbove
  have hnonneg : 0 ≤ sSup ((fun θ ↦ |F n θ - f θ|) '' K) :=
    (abs_nonneg _).trans (le_csSup hbdd ⟨θ₀, hθ₀, rfl⟩)
  have hle : sSup ((fun θ ↦ |F n θ - f θ|) '' K) ≤ ε / 2 := by
    refine csSup_le (Set.Nonempty.image _ ⟨θ₀, hθ₀⟩) ?_
    rintro _ ⟨θ, hθK, rfl⟩
    have hlt := hN n hn θ hθK
    rw [Real.dist_eq, abs_sub_comm] at hlt
    exact hlt.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  exact hle.trans_lt (half_lt_self hε)

variable {Ω E Θ : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace E] [PseudoMetricSpace Θ]

/-- **Compact Carathéodory Uniform Strong Law of Large Numbers** (Jennrich 1969, Theorem 2;
Tauchen 1985, Lemma 1; Shapiro–Dentcheva–Ruszczyński 2021, Theorem 9.60): if `(X i)` are pairwise
independent, identically distributed `E`-valued random elements on a probability space `(Ω, P)`,
`K ⊆ Θ` is compact in a pseudometric space `Θ`, `v : E → Θ → ℝ` is Carathéodory on `K`, and there
exists a (not necessarily measurable) function `Δ : E → ℝ` with `Δ ∘ X 0` integrable and
`|v x θ| ≤ Δ x` for all `x : E` and `θ ∈ K`, then almost surely the empirical averages
`(n : ℝ)⁻¹ * ∑ i ∈ range n, v (X i ω) θ` converge uniformly on `K` to `∫ ω', v (X 0 ω') θ ∂P`. -/
theorem uniform_strong_law_ae_compact {X : ℕ → Ω → E} (hX : ∀ i, AEMeasurable (X i) P)
    (hindep : Pairwise (fun i j ↦ X i ⟂ᵢ[P] X j))
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {K : Set Θ} (hK : IsCompact K) {v : E → Θ → ℝ} (hv : IsCaratheodoryOn K v)
    (hΔ : ∃ Δ : E → ℝ, Integrable (fun ω ↦ Δ (X 0 ω)) P ∧ ∀ x, ∀ θ ∈ K, |v x θ| ≤ Δ x) :
    ∀ᵐ ω ∂P, TendstoUniformlyOn
      (fun (n : ℕ) θ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, v (X i ω) θ)
      (fun θ ↦ ∫ ω', v (X 0 ω') θ ∂P) atTop K := by
  have hX0 : AEMeasurable (X 0) P := hX 0
  rcases K.eq_empty_or_nonempty with rfl | _
  · exact Eventually.of_forall fun _ ↦ tendstoUniformlyOn_empty
  let mFun : Θ → ℝ := fun θ ↦ ∫ ω', v (X 0 ω') θ ∂P
  have hm_cont : ContinuousOn mFun K := hv.continuousOn_integral_comp hX0 hK hΔ
  have hcover_step (m : ℕ) :
      ∃ (F : Finset Θ) (r : Θ → ℝ), (↑F : Set Θ) ⊆ K ∧
        (∀ τ ∈ F, 0 < r τ) ∧ (K ⊆ ⋃ τ ∈ F, ball τ (r τ)) ∧
        (∀ τ ∈ F, ∀ θ ∈ K ∩ ball τ (r τ), |mFun θ - mFun τ| < 1 / ((m : ℝ) + 1) / 3) ∧
        (∀ τ ∈ F,
          ∫ ω', compactOscillation K v τ (r τ) (X 0 ω') ∂P < 1 / ((m : ℝ) + 1) / 3) := by
    have hε3 : 0 < 1 / ((m : ℝ) + 1) / 3 := by positivity
    have hlocal (τ : Θ) : ∃ r > 0,
        (τ ∈ K → ∀ θ ∈ K ∩ ball τ r, |mFun θ - mFun τ| < 1 / ((m : ℝ) + 1) / 3) ∧
        (τ ∈ K → ∫ ω', compactOscillation K v τ r (X 0 ω') ∂P < 1 / ((m : ℝ) + 1) / 3) := by
      by_cases hτ : τ ∈ K
      · obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.continuousWithinAt_iff.mp (hm_cont τ hτ) _ hε3
        obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp
          (hv.tendsto_integral_compactOscillation_one_div_add_one hX0 hK hΔ hτ) _ hε3
        have hrk_pos : 0 < 1 / ((k : ℝ) + 1) := Nat.one_div_pos_of_nat
        have hosc_k : ∫ ω', compactOscillation K v τ (1 / ((k : ℝ) + 1)) (X 0 ω') ∂P <
            1 / ((m : ℝ) + 1) / 3 := by
          have hdist := hk k le_rfl
          rw [Real.dist_eq, sub_zero] at hdist
          exact (le_abs_self _).trans_lt hdist
        let r₀ := min δ₁ (1 / ((k : ℝ) + 1))
        have hr₀_pos : 0 < r₀ := lt_min hδ₁ hrk_pos
        refine ⟨r₀, hr₀_pos, fun _ θ ⟨hθK, hθb⟩ ↦ ?_, fun _ ↦ ?_⟩
        · simpa [Real.dist_eq] using hball₁ hθK ((mem_ball.mp hθb).trans_le (min_le_left _ _))
        · exact (integral_mono
            (hv.integrable_compactOscillation_comp hX0 hK hΔ hτ hr₀_pos)
            (hv.integrable_compactOscillation_comp hX0 hK hΔ hτ hrk_pos)
            (fun ω' ↦ hv.compactOscillation_mono hK hτ hr₀_pos (min_le_right _ _)
              (X 0 ω'))).trans_lt hosc_k
      · exact ⟨1, zero_lt_one, fun h ↦ (hτ h).elim, fun h ↦ (hτ h).elim⟩
    choose r hr_pos hr_m hr_osc using hlocal
    obtain ⟨F, hFK, hFcover⟩ := hK.elim_nhds_subcover (fun τ ↦ ball τ (r τ))
      (fun τ _ ↦ ball_mem_nhds τ (hr_pos τ))
    exact ⟨F, r, hFK, fun τ _ ↦ hr_pos τ, hFcover,
      fun τ hτF ↦ hr_m τ (hFK τ hτF), fun τ hτF ↦ hr_osc τ (hFK τ hτF)⟩
  choose F r hFK hr_pos hFcover hr_m hr_osc using hcover_step
  have hae_step (m : ℕ) : ∀ᵐ ω ∂P, ∀ τ ∈ (F m : Set Θ),
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, v (X i ω) τ)
        atTop (𝓝 (mFun τ)) ∧
      Tendsto (fun n : ℕ ↦
        (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, compactOscillation K v τ (r m τ) (X i ω))
        atTop (𝓝 (∫ ω', compactOscillation K v τ (r m τ) (X 0 ω') ∂P)) := by
    rw [ae_ball_iff (F m).countable_toSet]
    intro τ hτF
    have hτFm : τ ∈ F m := Finset.mem_coe.mp hτF
    have hτK : τ ∈ K := hFK m hτF
    filter_upwards [strong_law_ae_comp_real hindep hident (hv.measurable_fst hτK)
        (hv.integrable_eval_comp hX0 hK hΔ hτK),
      strong_law_ae_comp_real hindep hident
        (hv.measurable_compactOscillation hK hτK (hr_pos m τ hτFm))
        (hv.integrable_compactOscillation_comp hX0 hK hΔ hτK (hr_pos m τ hτFm))]
      with ω h1 h2 using ⟨h1, h2⟩
  filter_upwards [ae_all_iff.mpr hae_step] with ω hω
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨m, hm_lt⟩ := exists_nat_one_div_lt hε
  have hε3 : 0 < 1 / ((m : ℝ) + 1) / 3 := by positivity
  have hfin_ev : ∀ τ ∈ F m, ∀ᶠ n : ℕ in atTop,
      |(n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, v (X i ω) τ) - mFun τ| < 1 / ((m : ℝ) + 1) / 3 ∧
      (n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, compactOscillation K v τ (r m τ) (X i ω)) <
        1 / ((m : ℝ) + 1) / 3 := by
    intro τ hτF
    obtain ⟨hv_lim, hosc_lim⟩ := hω m τ (Finset.mem_coe.mpr hτF)
    refine (?_ : ∀ᶠ n : ℕ in atTop, _).and (hosc_lim.eventually (gt_mem_nhds (hr_osc m τ hτF)))
    filter_upwards [Metric.tendsto_nhds.mp hv_lim _ hε3] with n hn
    simpa [Real.dist_eq] using hn
  filter_upwards [(eventually_all_finset (F m)).mpr hfin_ev] with n hn θ hθK
  obtain ⟨τ, hτF, hθball⟩ : ∃ τ ∈ F m, θ ∈ ball τ (r m τ) := by simpa using hFcover m hθK
  have hτK : τ ∈ K := hFK m (Finset.mem_coe.mpr hτF)
  obtain ⟨hmid, hosc_n⟩ := hn τ hτF
  have hn_nonneg : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
  let emp (θ' : Θ) : ℝ := (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, v (X i ω) θ'
  have hemp_diff : |emp θ - emp τ| < 1 / ((m : ℝ) + 1) / 3 := by
    refine (?_ : |emp θ - emp τ| ≤ _).trans_lt hosc_n
    dsimp only [emp]
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg hn_nonneg]
    exact mul_le_mul_of_nonneg_left
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
        hv.abs_sub_le_compactOscillation hK hτK ⟨hθK, hθball⟩ (X i ω))) hn_nonneg
  have hpop_diff : |mFun τ - mFun θ| < 1 / ((m : ℝ) + 1) / 3 := by
    rw [abs_sub_comm]
    exact hr_m m τ hτF θ ⟨hθK, hθball⟩
  rw [Real.dist_eq]
  calc
    |mFun θ - emp θ| = |(emp θ - emp τ) + (emp τ - mFun τ) + (mFun τ - mFun θ)| := by
      rw [abs_sub_comm]; ring_nf
    _ ≤ |emp θ - emp τ| + |emp τ - mFun τ| + |mFun τ - mFun θ| := abs_add_three _ _ _
    _ < 1 / ((m : ℝ) + 1) / 3 + 1 / ((m : ℝ) + 1) / 3 + 1 / ((m : ℝ) + 1) / 3 := by linarith
    _ = 1 / ((m : ℝ) + 1) := by ring
    _ < ε := hm_lt

/-- Supremum-discrepancy form of the Compact Carathéodory Uniform Strong Law of Large Numbers on a
nonempty compact parameter set `K`: almost surely,
`sup_{θ ∈ K} |n⁻¹ * ∑_{i < n} v(X_i(ω), θ) - 𝔼[v(X_0, θ)]| → 0`. -/
theorem tendsto_sSup_abs_empMean_sub_integral_ae_compact {X : ℕ → Ω → E}
    (hX : ∀ i, AEMeasurable (X i) P)
    (hindep : Pairwise (fun i j ↦ X i ⟂ᵢ[P] X j))
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {K : Set Θ} (hK : IsCompact K) (hKne : K.Nonempty)
    {v : E → Θ → ℝ} (hv : IsCaratheodoryOn K v)
    (hΔ : ∃ Δ : E → ℝ, Integrable (fun ω ↦ Δ (X 0 ω)) P ∧ ∀ x, ∀ θ ∈ K, |v x θ| ≤ Δ x) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ ↦ sSup ((fun θ ↦
        |(n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, v (X i ω) θ) -
          ∫ ω', v (X 0 ω') θ ∂P|) '' K))
      atTop (𝓝 0) := by
  have hm_cont : ContinuousOn (fun θ ↦ ∫ ω', v (X 0 ω') θ ∂P) K :=
    hv.continuousOn_integral_comp (hX 0) hK hΔ
  filter_upwards [uniform_strong_law_ae_compact hX hindep hident hK hv hΔ] with ω hunif
  refine tendsto_sSup_abs_sub_of_tendstoUniformlyOn hK hKne (fun n ↦ ?_) hm_cont hunif
  exact continuousOn_const.mul (continuousOn_finsetSum _ fun i _ ↦ hv.continuousOn_snd (X i ω))

/-- Convenience wrapper for the Compact Carathéodory Uniform Strong Law under mutual independence
(`iIndepFun`). -/
theorem iIndepFun.uniform_strong_law_ae_compact {X : ℕ → Ω → E}
    (hX : ∀ i, AEMeasurable (X i) P) (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {K : Set Θ} (hK : IsCompact K) {v : E → Θ → ℝ} (hv : IsCaratheodoryOn K v)
    (hΔ : ∃ Δ : E → ℝ, Integrable (fun ω ↦ Δ (X 0 ω)) P ∧ ∀ x, ∀ θ ∈ K, |v x θ| ≤ Δ x) :
    ∀ᵐ ω ∂P, TendstoUniformlyOn
      (fun (n : ℕ) θ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, v (X i ω) θ)
      (fun θ ↦ ∫ ω', v (X 0 ω') θ ∂P) atTop K :=
  PaperLib.ProbabilityTheory.uniform_strong_law_ae_compact hX
    (fun _ _ hij ↦ hindep.indepFun hij) hident hK hv hΔ

/-- Canonical product-measure (`Measure.infinitePi`) Compact Carathéodory Uniform Strong Law of
Large Numbers for coordinate projections under `Q^{⊗ ℕ}`. -/
theorem uniform_strong_law_ae_infinitePi_compact (Q : Measure E) [IsProbabilityMeasure Q]
    {K : Set Θ} (hK : IsCompact K) {v : E → Θ → ℝ} (hv : IsCaratheodoryOn K v)
    (hΔ : ∃ Δ : E → ℝ, Integrable Δ Q ∧ ∀ x, ∀ θ ∈ K, |v x θ| ≤ Δ x) :
    ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ ↦ Q), TendstoUniformlyOn
      (fun (n : ℕ) θ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, v (x i) θ)
      (fun θ ↦ ∫ y, v y θ ∂Q) atTop K := by
  let P₀ : Measure (ℕ → E) := Measure.infinitePi fun _ : ℕ ↦ Q
  have heval (i : ℕ) : MeasurePreserving (fun x : ℕ → E ↦ x i) P₀ Q :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Q) i
  have hX (i : ℕ) : AEMeasurable (fun x : ℕ → E ↦ x i) P₀ := (measurable_pi_apply i).aemeasurable
  have hindep : Pairwise (fun i j ↦ (fun x : ℕ → E ↦ x i) ⟂ᵢ[P₀] (fun x : ℕ → E ↦ x j)) :=
    fun _ _ hij ↦
      (iIndepFun_infinitePi (P := fun _ : ℕ ↦ Q) (X := fun _ ↦ id)
        (fun _ ↦ measurable_id)).indepFun hij
  have hident (i : ℕ) : IdentDistrib (fun x : ℕ → E ↦ x i) (fun x : ℕ → E ↦ x 0) P₀ P₀ :=
    ⟨hX i, hX 0, by rw [(heval i).map_eq, (heval 0).map_eq]⟩
  obtain ⟨Δ, hΔQ, hΔle⟩ := hΔ
  have huslln := uniform_strong_law_ae_compact hX hindep hident hK hv
    ⟨Δ, (heval 0).integrable_comp_of_integrable hΔQ, hΔle⟩
  filter_upwards [huslln] with x hx
  refine hx.congr_right fun θ hθK ↦ ?_
  have hv_meas : AEStronglyMeasurable (fun y ↦ v y θ) Q :=
    (hv.measurable_fst hθK).aestronglyMeasurable
  rw [← (heval 0).map_eq, integral_map (hX 0) (by rwa [(heval 0).map_eq])]

end CompactUSLLN

/-! ### 4. Simultaneous Compact-Uniform Strong Law on Locally Compact Second-Countable Spaces -/

section LocallyCompactUSLLN

variable {Ω E Θ : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace E] [PseudoMetricSpace Θ]

/-- Pointwise integrability of `ω ↦ v (X₀ ω) θ` under compact-subset domination. -/
theorem IsCaratheodory.integrable_eval_comp_of_forall_isCompact {X₀ : Ω → E}
    (hX₀ : AEMeasurable X₀ P) {v : E → Θ → ℝ} (hv : IsCaratheodory v)
    (hΔ : ∀ K : Set Θ, IsCompact K →
      ∃ Δ : E → ℝ, Integrable (fun ω ↦ Δ (X₀ ω)) P ∧ ∀ x, ∀ θ ∈ K, |v x θ| ≤ Δ x)
    (θ : Θ) :
    Integrable (fun ω ↦ v (X₀ ω) θ) P :=
  (hv.isCaratheodoryOn {θ}).integrable_eval_comp hX₀ isCompact_singleton
    (hΔ {θ} isCompact_singleton) (mem_singleton θ)

section GlobalExhaustion

variable [LocallyCompactSpace Θ] [SecondCountableTopology Θ]

/-- Global continuity of `θ ↦ ∫ ω, v (X₀ ω) θ ∂P` on a locally compact second-countable
pseudometric space under local compact domination. -/
theorem IsCaratheodory.continuous_integral_comp_of_forall_isCompact {X₀ : Ω → E}
    (hX₀ : AEMeasurable X₀ P) {v : E → Θ → ℝ} (hv : IsCaratheodory v)
    (hΔ : ∀ K : Set Θ, IsCompact K →
      ∃ Δ : E → ℝ, Integrable (fun ω ↦ Δ (X₀ ω)) P ∧ ∀ x, ∀ θ ∈ K, |v x θ| ≤ Δ x) :
    Continuous (fun θ ↦ ∫ ω, v (X₀ ω) θ ∂P) := by
  let L : CompactExhaustion Θ := CompactExhaustion.choice Θ
  refine continuous_iff_continuousAt.mpr fun θ ↦ ?_
  obtain ⟨q, hq⟩ := L.exists_mem_nhds θ
  exact ((hv.isCaratheodoryOn (L q)).continuousOn_integral_comp hX₀ (L.isCompact q)
    (hΔ (L q) (L.isCompact q))).continuousAt hq

/-- **Simultaneous Compact-Uniform Strong Law of Large Numbers**: on a locally compact
second-countable pseudometric space `Θ`, if `v` is Carathéodory and locally dominated on every
compact subset of `Θ`, then there exists a *single* `P`-almost-sure event on which the empirical
averages converge uniformly to the population expectation on *every* compact subset `K ⊆ Θ`
simultaneously. -/
theorem uniform_strong_law_ae_forall_isCompact {X : ℕ → Ω → E}
    (hX : ∀ i, AEMeasurable (X i) P)
    (hindep : Pairwise (fun i j ↦ X i ⟂ᵢ[P] X j))
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {v : E → Θ → ℝ} (hv : IsCaratheodory v)
    (hΔ : ∀ K : Set Θ, IsCompact K →
      ∃ Δ : E → ℝ, Integrable (fun ω ↦ Δ (X 0 ω)) P ∧ ∀ x, ∀ θ ∈ K, |v x θ| ≤ Δ x) :
    ∀ᵐ ω ∂P, ∀ K : Set Θ, IsCompact K → TendstoUniformlyOn
      (fun (n : ℕ) θ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, v (X i ω) θ)
      (fun θ ↦ ∫ ω', v (X 0 ω') θ ∂P) atTop K := by
  let L : CompactExhaustion Θ := CompactExhaustion.choice Θ
  filter_upwards [ae_all_iff.mpr fun q : ℕ ↦
    uniform_strong_law_ae_compact hX hindep hident (L.isCompact q)
      (hv.isCaratheodoryOn (L q)) (hΔ (L q) (L.isCompact q))] with ω hω K hK
  obtain ⟨q, hKq⟩ := L.exists_superset_of_isCompact hK
  exact (hω q).mono hKq

/-- Simultaneous `sSup`-discrepancy convergence across all nonempty compact subsets `K ⊆ Θ` on a
single `P`-almost-sure event. -/
theorem tendsto_sSup_abs_empMean_sub_integral_ae_forall_isCompact {X : ℕ → Ω → E}
    (hX : ∀ i, AEMeasurable (X i) P)
    (hindep : Pairwise (fun i j ↦ X i ⟂ᵢ[P] X j))
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {v : E → Θ → ℝ} (hv : IsCaratheodory v)
    (hΔ : ∀ K : Set Θ, IsCompact K →
      ∃ Δ : E → ℝ, Integrable (fun ω ↦ Δ (X 0 ω)) P ∧ ∀ x, ∀ θ ∈ K, |v x θ| ≤ Δ x) :
    ∀ᵐ ω ∂P, ∀ K : Set Θ, IsCompact K → K.Nonempty → Tendsto
      (fun n : ℕ ↦ sSup ((fun θ ↦
        |(n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, v (X i ω) θ) -
          ∫ ω', v (X 0 ω') θ ∂P|) '' K))
      atTop (𝓝 0) := by
  have hm_cont : Continuous (fun θ ↦ ∫ ω', v (X 0 ω') θ ∂P) :=
    hv.continuous_integral_comp_of_forall_isCompact (hX 0) hΔ
  filter_upwards [uniform_strong_law_ae_forall_isCompact hX hindep hident hv hΔ]
    with ω hω K hK hKne
  refine tendsto_sSup_abs_sub_of_tendstoUniformlyOn hK hKne (fun n ↦ ?_) hm_cont.continuousOn
    (hω K hK)
  exact continuousOn_const.mul
    (continuousOn_finsetSum _ fun i _ ↦ (hv.continuous_snd (X i ω)).continuousOn)

end GlobalExhaustion

/-- Set-restricted simultaneous compact-uniform strong law for any parameter subset `T : Set Θ`
whose subspace `↥T` is locally compact and second-countable. -/
theorem uniform_strong_law_ae_forall_isCompact_subset {X : ℕ → Ω → E}
    (hX : ∀ i, AEMeasurable (X i) P)
    (hindep : Pairwise (fun i j ↦ X i ⟂ᵢ[P] X j))
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {T : Set Θ} [LocallyCompactSpace ↥T] [SecondCountableTopology ↥T]
    {v : E → Θ → ℝ} (hv : IsCaratheodoryOn T v)
    (hΔ : ∀ K : Set Θ, IsCompact K → K ⊆ T →
      ∃ Δ : E → ℝ, Integrable (fun ω ↦ Δ (X 0 ω)) P ∧ ∀ x, ∀ θ ∈ K, |v x θ| ≤ Δ x) :
    ContinuousOn (fun θ ↦ ∫ ω', v (X 0 ω') θ ∂P) T ∧
      (∀ᵐ ω ∂P, ∀ K : Set Θ, IsCompact K → K ⊆ T → TendstoUniformlyOn
        (fun (n : ℕ) θ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, v (X i ω) θ)
        (fun θ ↦ ∫ ω', v (X 0 ω') θ ∂P) atTop K) := by
  have hvT : IsCaratheodory (fun x (θ : ↥T) ↦ v x θ) := isCaratheodory_subtype_iff.mpr hv
  have hΔT : ∀ K' : Set ↥T, IsCompact K' →
      ∃ Δ : E → ℝ, Integrable (fun ω ↦ Δ (X 0 ω)) P ∧ ∀ x, ∀ θ ∈ K', |v x θ| ≤ Δ x := by
    intro K' hK'
    obtain ⟨Δ, hΔint, hΔle⟩ :=
      hΔ (((↑) : ↥T → Θ) '' K') (hK'.image continuous_subtypeVal) (Subtype.coe_image_subset T K')
    exact ⟨Δ, hΔint, fun x θ hθ ↦ hΔle x θ ⟨θ, hθ, rfl⟩⟩
  refine ⟨continuousOn_iff_continuous_domRestrict.mpr
    (hvT.continuous_integral_comp_of_forall_isCompact (hX 0) hΔT), ?_⟩
  filter_upwards [uniform_strong_law_ae_forall_isCompact hX hindep hident hvT hΔT]
    with ω hω K hK hKT
  have hK' : IsCompact (((↑) : ↥T → Θ) ⁻¹' K) := Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
    (by rwa [Subtype.image_preimage_coe, inter_eq_self_of_subset_right hKT])
  have hunif' := hω (((↑) : ↥T → Θ) ⁻¹' K) hK'
  rw [Metric.tendstoUniformlyOn_iff] at hunif' ⊢
  intro ε hε
  filter_upwards [hunif' ε hε] with n hn θ hθK
  exact hn ⟨θ, hKT hθK⟩ hθK

/-- Simultaneous compact-uniform strong law on any locally closed subset `T ⊆ Θ` (in particular,
any open or closed domain in `EuclideanSpace ℝ (Fin p)`) of a locally compact second-countable
pseudometric space `Θ`. -/
theorem uniform_strong_law_ae_forall_isCompact_of_isLocallyClosed
    [LocallyCompactSpace Θ] [SecondCountableTopology Θ]
    {X : ℕ → Ω → E} (hX : ∀ i, AEMeasurable (X i) P)
    (hindep : Pairwise (fun i j ↦ X i ⟂ᵢ[P] X j))
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {T : Set Θ} (hT : IsLocallyClosed T)
    {v : E → Θ → ℝ} (hv : IsCaratheodoryOn T v)
    (hΔ : ∀ K : Set Θ, IsCompact K → K ⊆ T →
      ∃ Δ : E → ℝ, Integrable (fun ω ↦ Δ (X 0 ω)) P ∧ ∀ x, ∀ θ ∈ K, |v x θ| ≤ Δ x) :
    ContinuousOn (fun θ ↦ ∫ ω', v (X 0 ω') θ ∂P) T ∧
      (∀ᵐ ω ∂P, ∀ K : Set Θ, IsCompact K → K ⊆ T → TendstoUniformlyOn
        (fun (n : ℕ) θ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, v (X i ω) θ)
        (fun θ ↦ ∫ ω', v (X 0 ω') θ ∂P) atTop K) := by
  have _ : LocallyCompactSpace ↥T := hT.locallyCompactSpace
  exact uniform_strong_law_ae_forall_isCompact_subset hX hindep hident hv hΔ

end LocallyCompactUSLLN

/-! ### 5. Non-Lipschitz Positive Witness & Hypothesis-Sharpness Witnesses -/

section Witnesses

/-- Concrete non-Lipschitz Carathéodory integrand `v(x, θ) = √|x - θ|` on `ℝ × ℝ`. -/
def cuspCaratheodoryIntegrand (x θ : ℝ) : ℝ :=
  Real.sqrt |x - θ|

lemma cuspCaratheodoryIntegrand_def (x θ : ℝ) :
    cuspCaratheodoryIntegrand x θ = Real.sqrt |x - θ| := by rfl

@[simp, grind =]
theorem cuspCaratheodoryIntegrand_apply (x θ : ℝ) :
    cuspCaratheodoryIntegrand x θ = Real.sqrt |x - θ| := by rfl

/-- `cuspCaratheodoryIntegrand` is globally Carathéodory on `ℝ × ℝ`, hence Carathéodory on
`[0, 1]`. -/
theorem isCaratheodory_cuspCaratheodoryIntegrand : IsCaratheodory cuspCaratheodoryIntegrand :=
  ((isCaratheodory_of_measurable measurable_id).sub
    (isCaratheodory_of_continuous continuous_id)).abs.comp_continuous Real.continuous_sqrt

/-- `cuspCaratheodoryIntegrand` fails to be Lipschitz on `Icc (0 : ℝ) 1` at `x = 0` for any
Lipschitz constant `L : ℝ≥0`. -/
theorem not_lipschitzOnWith_cuspCaratheodoryIntegrand_zero (L : ℝ≥0) :
    ¬ LipschitzOnWith L (cuspCaratheodoryIntegrand 0) (Icc (0 : ℝ) 1) := by
  intro hLip
  let θ : ℝ := min 1 (1 / ((L : ℝ) + 1) ^ 2)
  have hL1 : 0 < (L : ℝ) + 1 := add_pos_of_nonneg_of_pos L.coe_nonneg zero_lt_one
  have hθ_pos : 0 < θ := lt_min zero_lt_one (by positivity)
  have hdist := hLip.dist_le_mul θ ⟨hθ_pos.le, min_le_left _ _⟩ 0 ⟨le_rfl, zero_le_one⟩
  simp only [cuspCaratheodoryIntegrand_apply, zero_sub, abs_neg, sub_self, abs_zero,
    Real.sqrt_zero, Real.dist_eq, sub_zero, abs_of_pos hθ_pos,
    abs_of_pos (Real.sqrt_pos.mpr hθ_pos)] at hdist
  have hsq : θ = Real.sqrt θ * Real.sqrt θ := (Real.mul_self_sqrt hθ_pos.le).symm
  have h1 : 1 ≤ (L : ℝ) * Real.sqrt θ := by
    refine le_of_mul_le_mul_right ?_ (Real.sqrt_pos.mpr hθ_pos)
    calc
      1 * Real.sqrt θ = Real.sqrt θ := one_mul _
      _ ≤ (L : ℝ) * θ := hdist
      _ = (L : ℝ) * (Real.sqrt θ * Real.sqrt θ) := by nth_rw 1 [hsq]
      _ = ((L : ℝ) * Real.sqrt θ) * Real.sqrt θ := (mul_assoc _ _ _).symm
  have hsqrt_le : Real.sqrt θ ≤ 1 / ((L : ℝ) + 1) := by
    calc
      Real.sqrt θ ≤ Real.sqrt (1 / ((L : ℝ) + 1) ^ 2) := Real.sqrt_le_sqrt (min_le_right _ _)
      _ = 1 / ((L : ℝ) + 1) := by rw [one_div, Real.sqrt_inv, Real.sqrt_sq hL1.le, one_div]
  have hlt : (L : ℝ) * Real.sqrt θ < 1 :=
    (mul_le_mul_of_nonneg_left hsqrt_le L.coe_nonneg).trans_lt
      (mul_one_div (L : ℝ) ((L : ℝ) + 1) ▸ (div_lt_one hL1).mpr (lt_add_one (L : ℝ)))
  exact hlt.not_ge h1

/-- Concrete positive witness: for independent uniform samples on `unitInterval`, the non-Lipschitz
Carathéodory integrand `(u, θ) ↦ √|u - θ|` satisfies the uniform strong law on `[0, 1]`. -/
theorem tendsto_sSup_cuspCaratheodoryIntegrand_ae_unitInterval :
    ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ ↦ (volume : Measure unitInterval)),
      Tendsto (fun n : ℕ ↦ sSup ((fun θ : ℝ ↦
        |(n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, cuspCaratheodoryIntegrand (x i : ℝ) θ) -
          ∫ u : unitInterval, cuspCaratheodoryIntegrand (u : ℝ) θ|) '' Icc (0 : ℝ) 1))
        atTop (𝓝 0) := by
  let Q : Measure unitInterval := volume
  let w : unitInterval → ℝ → ℝ := fun u θ ↦ cuspCaratheodoryIntegrand (u : ℝ) θ
  have hw : IsCaratheodory w :=
    ⟨fun θ ↦ (isCaratheodory_cuspCaratheodoryIntegrand.measurable_fst θ).comp
      measurable_subtypeVal,
     fun u ↦ isCaratheodory_cuspCaratheodoryIntegrand.continuous_snd (u : ℝ)⟩
  have hle_one : ∀ u : unitInterval, ∀ θ ∈ Icc (0 : ℝ) 1, |w u θ| ≤ 1 := fun u θ hθ ↦ by
    simp only [w, cuspCaratheodoryIntegrand_apply, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_one.mpr
      (abs_sub_le_iff.mpr ⟨by linarith [u.property.2, hθ.1], by linarith [u.property.1, hθ.2]⟩)
  have hcont_int : ContinuousOn (fun θ : ℝ ↦ ∫ u : unitInterval, w u θ) (Icc (0 : ℝ) 1) :=
    (hw.isCaratheodoryOn (Icc 0 1)).continuousOn_integral_comp
      (P := Q) measurable_id.aemeasurable isCompact_Icc ⟨fun _ ↦ 1, integrable_const 1, hle_one⟩
  filter_upwards [uniform_strong_law_ae_infinitePi_compact Q isCompact_Icc
    (hw.isCaratheodoryOn (Icc 0 1)) ⟨fun _ ↦ 1, integrable_const 1, hle_one⟩] with x hunif
  refine tendsto_sSup_abs_sub_of_tendstoUniformlyOn isCompact_Icc
    (nonempty_Icc.mpr zero_le_one) (fun n ↦ ?_) hcont_int hunif
  exact continuousOn_const.mul
    (continuousOn_finsetSum _ fun i _ ↦ (hw.continuous_snd (x i)).continuousOn)

/-- Singular Carathéodory integrand `v(x, θ) = θ / x` on `ℝ × ℝ` demonstrating necessity of an
integrable compact envelope under Lebesgue probability measure on `(0, 1)`. -/
def singularQuotientIntegrand (x θ : ℝ) : ℝ :=
  θ / x

lemma singularQuotientIntegrand_def (x θ : ℝ) :
    singularQuotientIntegrand x θ = θ / x := by rfl

@[simp, grind =]
theorem singularQuotientIntegrand_apply (x θ : ℝ) :
    singularQuotientIntegrand x θ = θ / x := by rfl

/-- `singularQuotientIntegrand` is globally Carathéodory on `ℝ × ℝ`. -/
theorem isCaratheodory_singularQuotientIntegrand : IsCaratheodory singularQuotientIntegrand :=
  ⟨fun _ ↦ measurable_const.div measurable_id, fun _ ↦ continuous_id.div_const _⟩

/-- Restricted Lebesgue measure `volume.restrict (Ioo (0 : ℝ) 1)` is a probability measure. -/
theorem isProbabilityMeasure_volume_restrict_Ioo_zero_one :
    IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]⟩

/-- Hypothesis-sharpness witness (envelope necessity): `singularQuotientIntegrand` is Carathéodory
on the compact interval `[0, 1]`, yet on the probability space `(ℝ, volume.restrict (Ioo 0 1))`
there exists *no* integrable dominating envelope `Δ` over `x ∈ Ioo (0 : ℝ) 1` and `θ ∈ [0, 1]`. -/
theorem not_exists_integrable_envelope_singularQuotientIntegrand :
    ¬ ∃ Δ : ℝ → ℝ,
      Integrable Δ (volume.restrict (Ioo (0 : ℝ) 1)) ∧
      ∀ x ∈ Ioo (0 : ℝ) 1, ∀ θ ∈ Icc (0 : ℝ) 1,
        |singularQuotientIntegrand x θ| ≤ Δ x := by
  rintro ⟨Δ, hΔint, hΔle⟩
  have hIoo : IntegrableOn (fun x : ℝ ↦ x⁻¹) (Ioo (0 : ℝ) 1) volume := by
    refine hΔint.norm.mono' measurable_inv.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have h1 := hΔle x hx 1 ⟨zero_le_one, le_rfl⟩
    simp only [singularQuotientIntegrand_apply, one_div, abs_inv, abs_of_pos hx.1] at h1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx.1)]
    exact h1.trans (le_abs_self _)
  have hintv : IntervalIntegrable (fun x : ℝ ↦ x⁻¹) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hIoo
  rcases (intervalIntegrable_inv_iff (a := (0 : ℝ)) (b := 1)).mp hintv with h01 | hmem
  · norm_num at h01
  · exact hmem (by simp)

/-- Divergence of the empirical averages of `singularQuotientIntegrand` at `θ = 1` under
independent uniform samples drawn from `volume.restrict (Ioo (0 : ℝ) 1)`. -/
theorem tendsto_empMean_singularQuotientIntegrand_one_atTop :
    ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ ↦ volume.restrict (Ioo (0 : ℝ) 1)),
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, singularQuotientIntegrand (x i) 1)
        atTop atTop := by
  let Q : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  have _ : IsProbabilityMeasure Q := isProbabilityMeasure_volume_restrict_Ioo_zero_one
  let P₀ : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ Q
  have heval (i : ℕ) : MeasurePreserving (fun x : ℕ → ℝ ↦ x i) P₀ Q :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Q) i
  let Y : ℕ → (ℕ → ℝ) → ℝ := fun i x ↦ singularQuotientIntegrand (x i) 1
  have hg : Measurable (fun u : ℝ ↦ singularQuotientIntegrand u 1) :=
    isCaratheodory_singularQuotientIntegrand.measurable_fst 1
  have hindep : Pairwise (fun i j ↦ Y i ⟂ᵢ[P₀] Y j) := fun i j hij ↦
    ((iIndepFun_infinitePi (P := fun _ : ℕ ↦ Q) (X := fun _ ↦ id)
      (fun _ ↦ measurable_id)).indepFun hij).comp hg hg
  have hident (i : ℕ) : IdentDistrib (Y i) (Y 0) P₀ P₀ :=
    (IdentDistrib.mk (measurable_pi_apply i).aemeasurable (measurable_pi_apply 0).aemeasurable
      (by rw [(heval i).map_eq, (heval 0).map_eq])).comp hg
  have hpos : 0 ≤ᵐ[P₀] Y 0 := by
    have hQ : ∀ᵐ u ∂Q, u ∈ Ioo (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo
    rw [← (heval 0).map_eq] at hQ
    filter_upwards [ae_of_ae_map (measurable_pi_apply 0).aemeasurable hQ] with x hx
    exact one_div_nonneg.mpr hx.1.le
  have htop : ∫⁻ x, ENNReal.ofReal (Y 0 x) ∂P₀ = ⊤ := by
    by_contra hlt_top
    have hint_Y0 : Integrable (Y 0) P₀ :=
      ⟨(hg.comp (measurable_pi_apply 0)).aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal hpos).mpr (lt_top_iff_ne_top.mpr hlt_top)⟩
    have hint_Q : Integrable (fun u : ℝ ↦ singularQuotientIntegrand u 1) Q := by
      rwa [← (heval 0).integrable_comp hg.aestronglyMeasurable]
    refine not_exists_integrable_envelope_singularQuotientIntegrand
      ⟨fun u ↦ singularQuotientIntegrand u 1, hint_Q, fun u hu θ hθ ↦ ?_⟩
    dsimp only
    rw [singularQuotientIntegrand_apply, singularQuotientIntegrand_apply, abs_div,
      abs_of_nonneg hθ.1, abs_of_pos hu.1]
    exact div_le_div_of_nonneg_right hθ.2 hu.1.le
  have hneg : ∫⁻ x, ENNReal.ofReal (-Y 0 x) ∂P₀ ≠ ⊤ := by
    rw [lintegral_congr_ae (hpos.mono fun x hx ↦
      ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr hx)), lintegral_zero]
    exact ENNReal.zero_ne_top
  filter_upwards [TauCeti.Probability.strong_law_ae_real_of_lintegral_eq_top Y hindep
    hident hneg htop] with x hx
  exact hx.congr fun _ ↦ div_eq_inv_mul _ _

/-- Hypothesis-sharpness witness (compactness necessity): on the noncompact parameter space `Θ = ℝ`,
the linear Carathéodory integrand `v(u, θ) = θ * u` is integrable for every fixed `θ` and locally
dominated on every compact subset of `ℝ`, yet for independent uniform samples on `unitInterval`
its empirical averages almost surely fail to converge uniformly on `univ : Set ℝ`. -/
theorem not_tendstoUniformlyOn_univ_linearIntegrand_ae_unitInterval :
    ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ ↦ (volume : Measure unitInterval)),
      ¬ TendstoUniformlyOn
        (fun (n : ℕ) (θ : ℝ) ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, θ * (x i : ℝ))
        (fun θ : ℝ ↦ ∫ u : unitInterval, θ * (u : ℝ)) atTop (univ : Set ℝ) := by
  let Q : Measure unitInterval := volume
  let P₀ : Measure (ℕ → unitInterval) := Measure.infinitePi fun _ : ℕ ↦ Q
  have heval (i : ℕ) : MeasurePreserving (fun x : ℕ → unitInterval ↦ x i) P₀ Q :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Q) i
  have hneq (k : ℕ) : ∀ᵐ x ∂P₀, x k ≠ x (k + 1) := by
    have hind : IndepFun (fun x : ℕ → unitInterval ↦ x k)
        (fun x : ℕ → unitInterval ↦ x (k + 1)) P₀ :=
      (iIndepFun_infinitePi (P := fun _ : ℕ ↦ Q) (X := fun _ ↦ id)
        (fun _ ↦ measurable_id)).indepFun (Nat.ne_of_lt (Nat.lt_succ_self k))
    have hpair_meas : Measurable (fun x : ℕ → unitInterval ↦ (x k, x (k + 1))) :=
      (measurable_pi_apply k).prodMk (measurable_pi_apply (k + 1))
    have hmap := hind.map_prod_eq_prod_map_map
      (measurable_pi_apply k).aemeasurable (measurable_pi_apply (k + 1)).aemeasurable
    rw [(heval k).map_eq, (heval (k + 1)).map_eq] at hmap
    let diag : Set (unitInterval × unitInterval) := {p | p.1 = p.2}
    have hdiag_meas : MeasurableSet diag := measurableSet_eq_fun measurable_fst measurable_snd
    rw [ae_iff, show {x : ℕ → unitInterval | ¬ x k ≠ x (k + 1)} =
        (fun x : ℕ → unitInterval ↦ (x k, x (k + 1))) ⁻¹' diag from by ext x; simp [diag],
      ← Measure.map_apply hpair_meas hdiag_meas, hmap, Measure.prod_apply hdiag_meas]
    simp [diag]
  filter_upwards [ae_all_iff.mpr hneq] with x hx hunif
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hunif 1 zero_lt_one)
  let m : ℕ := max N 1
  let m₀ : ℝ := ∫ u : unitInterval, (u : ℝ)
  let c (n : ℕ) : ℝ := ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (x i : ℝ)) - m₀
  have hc_zero (n : ℕ) (hn : N ≤ n) : c n = 0 := by
    by_contra hcn
    have hlt := hN n hn (c n)⁻¹ (mem_univ _)
    have hemp_eq :
        ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (c n)⁻¹ * (x i : ℝ)) -
          (∫ u : unitInterval, (c n)⁻¹ * (u : ℝ)) = (c n)⁻¹ * c n := by
      rw [← Finset.mul_sum, integral_const_mul]; ring
    rw [Real.dist_eq, abs_sub_comm, hemp_eq, inv_mul_cancel₀ hcn, abs_one] at hlt
    exact lt_irrefl (1 : ℝ) hlt
  have hsum_eq (n : ℕ) (hn1 : 1 ≤ n) (hc : c n = 0) :
      ∑ i ∈ Finset.range n, (x i : ℝ) = (n : ℝ) * m₀ := by
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [← sub_eq_zero.mp hc]
    field_simp [hn0]
  have hs0 := hsum_eq m (le_max_right _ _) (hc_zero m (le_max_left _ _))
  have hs1 := hsum_eq (m + 1) (by omega) (hc_zero (m + 1) ((le_max_left _ _).trans m.le_succ))
  have hs2 := hsum_eq (m + 2) (by omega)
    (hc_zero (m + 2) ((le_max_left _ _).trans (m.le_succ.trans (m + 1).le_succ)))
  have hx_m : (x m : ℝ) = m₀ := by
    rw [Finset.sum_range_succ, hs0] at hs1; push_cast at hs1; linarith
  have hx_m1 : (x (m + 1) : ℝ) = m₀ := by
    rw [Finset.sum_range_succ, hs1] at hs2; push_cast at hs2; linarith
  exact hx m (Subtype.ext (hx_m.trans hx_m1.symm))

end Witnesses

end PaperLib.ProbabilityTheory
