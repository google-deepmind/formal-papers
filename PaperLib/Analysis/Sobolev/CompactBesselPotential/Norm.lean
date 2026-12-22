module

public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.FunctionalSpaces.BesselPotentialSpace
public import TauCeti.Analysis.Sobolev.BesselPotential.Schwartz

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Analysis.Distribution.Sobolev
import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.L2Multiplier.Basic
import TauCeti.Analysis.Fourier.L2Multiplier.DilationLimit
import TauCeti.Analysis.Fourier.L2Multiplier.L1
import TauCeti.Analysis.Fourier.L2Multiplier.Operator
import TauCeti.Analysis.Fourier.L2Multiplier.SquareIntegrableSymbol
import TauCeti.Analysis.Fourier.MihlinHormander
import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Deriv

/-!
# Canonical `ℝ≥0∞`-Valued Bessel-Potential Norm and Imaginary Potentials

Defines the unbundled `ℝ≥0∞`-valued Bessel-potential norm `TemperedDistribution.besselPotentialNorm`
directly on `TemperedDistribution.besselPotential` and `eLpNorm` (including Plancherel equality,
monotonicity, and Hölder interpolation for `q = 2`), together with the imaginary Bessel potential
operator `J^{-iσ}` (`L²` isometry and linear-in-`σ` Mihlin–Hörmander `L^q` boundedness for
`1 < q < ∞`).

## Main declarations

* `TemperedDistribution.besselPotentialNorm`, `besselPotentialNorm_def`,
  `besselPotentialNorm_eq_of_besselPotential_eq`, `besselPotentialNorm_lt_top_iff`,
  `besselPotentialNorm_of_lt_one`, `besselPotentialNorm_congr_ae`,
  `besselPotentialNorm_fun_zero`, `besselPotentialNorm_order_zero`, `besselPotentialNorm_smul`,
  `besselPotentialNorm_neg`, `besselPotentialNorm_add_le`, `besselPotentialNorm_lp_eq_enorm`,
  `besselPotentialNorm_schwartzMap_eq`.
* `TemperedDistribution.besselPotentialNorm_two_eq_eLpNorm_fourier_of_integrable`,
  `besselPotentialNorm_two_schwartzMap_eq_eLpNorm_fourier`, `eLpNorm_fourier_two`,
  `besselPotentialNorm_two_mono`, `besselPotentialNorm_two_interp_le`.
* `TemperedDistribution.exists_bound_iteratedDeriv_of_compact`.
* `TemperedDistribution.imaginaryBesselSymbol`, `imaginaryBesselSymbol_def`,
  `imaginaryBesselSymbol_eq_cpow`, `norm_imaginaryBesselSymbol`, `imaginaryBesselSymbol_zero`,
  `imaginaryBesselSymbol_add`, `hasTemperateGrowth_imaginaryBesselSymbol`,
  `imaginaryBesselPotential`, `exists_norm_imaginaryBesselPotential_two`,
  `exists_norm_imaginaryBesselPotential_le`.
-/

public section

noncomputable section

open Filter FourierTransform MeasureTheory Metric Set TopologicalSpace
open scoped BesselPotentialSpace ContDiff ENNReal NNReal Real SchwartzMap Topology

namespace TemperedDistribution

/-! ### 1. Canonical `ℝ≥0∞`-valued Bessel-potential norm -/

section BesselPotentialNorm

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

private def besselRepSet (q : ℝ≥0∞) (β : ℝ) (f : E → F) : Set ℝ≥0∞ :=
  {r | ∃ (_ : Fact (1 ≤ q)) (u : 𝓢'(E, F)) (g : Lp F q (volume : Measure E)),
    LocallyIntegrable f volume ∧
    (∀ φ : 𝓢(E, ℂ), Integrable (fun x ↦ φ x • f x) volume ∧ u φ = ∫ x, φ x • f x) ∧
    besselPotential E F β u = (g : 𝓢'(E, F)) ∧ eLpNorm (g : E → F) q volume = r}

/-- Canonical `ℝ≥0∞`-valued Bessel-potential norm of `f : E → F` at exponent `q` and order `β`.
Equals `eLpNorm g q volume` when `1 ≤ q` and `f` represents a tempered distribution `u` with
`besselPotential E F β u = g ∈ L^q(E, F)`, and `⊤` otherwise. -/
def besselPotentialNorm (q : ℝ≥0∞) (β : ℝ) (f : E → F) : ℝ≥0∞ := sInf (besselRepSet q β f)

/-- Definitional formula for `TemperedDistribution.besselPotentialNorm`. -/
theorem besselPotentialNorm_def (q : ℝ≥0∞) (β : ℝ) (f : E → F) :
    besselPotentialNorm q β f =
      sInf {r : ℝ≥0∞ | ∃ (_ : Fact (1 ≤ q)) (u : 𝓢'(E, F)) (g : Lp F q (volume : Measure E)),
        LocallyIntegrable f volume ∧
        (∀ φ : 𝓢(E, ℂ), Integrable (fun x ↦ φ x • f x) volume ∧ u φ = ∫ x, φ x • f x) ∧
        besselPotential E F β u = (g : 𝓢'(E, F)) ∧ eLpNorm (g : E → F) q volume = r} := by rfl

private lemma lp_pairing_eq {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]
    (v : Lp F p (volume : Measure E)) {f : E → F} (hvf : v =ᵐ[volume] f) (φ : 𝓢(E, ℂ)) :
    Integrable (fun x ↦ φ x • f x) volume ∧ (v : 𝓢'(E, F)) φ = ∫ x, φ x • f x := by
  have hconj : (1 - p⁻¹)⁻¹.HolderConjugate p :=
    (ENNReal.HolderConjugate.inv_one_sub_inv' hp.out).symm
  have hφv : Integrable (fun x ↦ φ x • v x) volume :=
    memLp_one_iff_integrable.1 ((φ.memLp (1 - p⁻¹)⁻¹ hconj.ne_zero volume).smul (Lp.memLp v))
  have hae : (fun x ↦ φ x • v x) =ᵐ[volume] fun x ↦ φ x • f x := hvf.mono fun _ h ↦ by simp [h]
  exact ⟨hφv.congr hae, (Lp.toTemperedDistribution_apply v φ).trans (integral_congr_ae hae)⟩

private lemma lp_eq_of_toTemperedDistribution_eq {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {g g' : Lp F q (volume : Measure E)} (h : (g' : 𝓢'(E, F)) = (g : 𝓢'(E, F))) : g' = g :=
  LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := F) (μ := volume) (p := q))
    (by simpa [Lp.toTemperedDistributionCLM_apply] using h)

/-- If `f` represents `u : 𝓢'(E, F)` with `besselPotential E F β u = g ∈ L^q`, then
`besselPotentialNorm q β f = eLpNorm g q volume`. -/
theorem besselPotentialNorm_eq_of_besselPotential_eq {q : ℝ≥0∞} [hq : Fact (1 ≤ q)] {β : ℝ}
    {f : E → F} {u : 𝓢'(E, F)} {g : Lp F q (volume : Measure E)}
    (hloc : LocallyIntegrable f volume)
    (hu : ∀ φ : 𝓢(E, ℂ), Integrable (fun x ↦ φ x • f x) volume ∧ u φ = ∫ x, φ x • f x)
    (hg : besselPotential E F β u = (g : 𝓢'(E, F))) :
    besselPotentialNorm q β f = eLpNorm (g : E → F) q volume := by
  have hset : besselRepSet q β f = {eLpNorm (g : E → F) q volume} := by
    ext r; constructor
    · rintro ⟨_, u', g', -, hu', hg', rfl⟩
      have hu_eq : u' = u := by ext φ; rw [(hu' φ).2, (hu φ).2]
      simp [lp_eq_of_toTemperedDistribution_eq (by rw [← hg', hu_eq, hg] : (g' : 𝓢'(E, F)) = g)]
    · rintro rfl; exact ⟨hq, u, g, hloc, hu, hg, rfl⟩
  change sInf (besselRepSet q β f) = _; rw [hset, csInf_singleton]

/-- Characterization of finiteness of `besselPotentialNorm q β f`. -/
theorem besselPotentialNorm_lt_top_iff {q : ℝ≥0∞} {β : ℝ} {f : E → F} :
    besselPotentialNorm q β f < ⊤ ↔
      ∃ (_ : Fact (1 ≤ q)) (u : 𝓢'(E, F)) (g : Lp F q (volume : Measure E)),
        LocallyIntegrable f volume ∧
        (∀ φ : 𝓢(E, ℂ), Integrable (fun x ↦ φ x • f x) volume ∧ u φ = ∫ x, φ x • f x) ∧
        besselPotential E F β u = (g : 𝓢'(E, F)) := by
  constructor
  · intro hlt; by_contra hne
    have hempty : besselRepSet q β f = ∅ := by
      ext r; simp only [besselRepSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hq, u, g, hloc, hu, hg, -⟩; exact hne ⟨hq, u, g, hloc, hu, hg⟩
    change sInf (besselRepSet q β f) < ⊤ at hlt; rw [hempty, sInf_empty] at hlt
    exact lt_irrefl ⊤ hlt
  · rintro ⟨hq, u, g, hloc, hu, hg⟩
    rw [besselPotentialNorm_eq_of_besselPotential_eq (hq := hq) hloc hu hg]
    exact (Lp.memLp g).eLpNorm_lt_top

/-- For `q < 1`, `besselPotentialNorm q β f = ⊤`. -/
theorem besselPotentialNorm_of_lt_one {q : ℝ≥0∞} (hq : q < 1) (β : ℝ) (f : E → F) :
    besselPotentialNorm q β f = ⊤ := by
  rw [eq_top_iff, ← not_lt, besselPotentialNorm_lt_top_iff]
  rintro ⟨⟨h1⟩, -⟩; exact not_le_of_gt hq h1

/-- `besselPotentialNorm` is invariant under almost-everywhere equality. -/
theorem besselPotentialNorm_congr_ae {q : ℝ≥0∞} {β : ℝ} {f g : E → F} (hfg : f =ᵐ[volume] g) :
    besselPotentialNorm q β f = besselPotentialNorm q β g := by
  have step : ∀ {f₁ f₂ : E → F}, f₁ =ᵐ[volume] f₂ → besselRepSet q β f₁ ⊆ besselRepSet q β f₂ := by
    rintro f₁ f₂ h r ⟨hq, u, v, hloc, hu, hv, hr⟩
    exact ⟨hq, u, v, hloc.congr h, fun φ ↦
      have hae := h.mono fun x hx ↦ show φ x • f₁ x = φ x • f₂ x by rw [hx]
      ⟨(hu φ).1.congr hae, (hu φ).2.trans (integral_congr_ae hae)⟩, hv, hr⟩
  change sInf (besselRepSet q β f) = sInf (besselRepSet q β g)
  rw [Set.Subset.antisymm (step hfg) (step hfg.symm)]

/-- For `1 ≤ q`, the Bessel-potential norm of the zero function is `0`. -/
@[simp] theorem besselPotentialNorm_fun_zero {q : ℝ≥0∞} (hq : 1 ≤ q) (β : ℝ) :
    besselPotentialNorm q β (0 : E → F) = 0 := by
  have : Fact (1 ≤ q) := ⟨hq⟩
  rw [besselPotentialNorm_eq_of_besselPotential_eq (u := (0 : 𝓢'(E, F)))
    (g := (0 : Lp F q (volume : Measure E))) (integrable_zero E F volume).locallyIntegrable
    (fun φ ↦ ⟨by simp, by simp⟩) (by simp), eLpNorm_congr_ae (Lp.coeFn_zero F q volume)]; simp

/-- At order `β = 0` and `1 ≤ q`, `besselPotentialNorm q 0 f` equals `eLpNorm f q volume`. -/
@[simp] theorem besselPotentialNorm_order_zero {q : ℝ≥0∞} (hq : 1 ≤ q) (f : E → F) :
    besselPotentialNorm q 0 f = eLpNorm f q volume := by
  have : Fact (1 ≤ q) := ⟨hq⟩
  by_cases hmem : MemLp f q volume
  · let v := hmem.toLp f
    rw [besselPotentialNorm_eq_of_besselPotential_eq (u := (v : 𝓢'(E, F))) (g := v)
      (hmem.locallyIntegrable hq) (lp_pairing_eq v hmem.coeFn_toLp) (by simp)]
    exact eLpNorm_congr_ae hmem.coeFn_toLp
  · rw [show eLpNorm f q volume = ⊤ from
        by_contra fun h ↦ hmem ((memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hq).ne').mpr
          (lt_top_iff_ne_top.mpr h)),
      eq_top_iff, ← not_lt, besselPotentialNorm_lt_top_iff]
    rintro ⟨_, u, g, hloc, hu, hg⟩
    simp only [besselPotential_zero, ContinuousLinearMap.id_apply] at hg
    exact hmem ((Lp.memLp g).ae_eq (Lp.ae_eq_of_toTemperedDistribution_apply_eq g hloc fun φ ↦ by
      rw [← hg, (hu φ).2]))

/-- Positive homogeneity of `besselPotentialNorm` under complex scalar multiplication. -/
@[simp] theorem besselPotentialNorm_smul {q : ℝ≥0∞} (hq : 1 ≤ q) (β : ℝ) (c : ℂ) (f : E → F) :
    besselPotentialNorm q β (c • f) = ‖c‖ₑ * besselPotentialNorm q β f := by
  by_cases hc : c = 0
  · subst hc; rw [zero_smul, eNorm_zero, zero_mul, besselPotentialNorm_fun_zero hq]
  have hfact : Fact (1 ≤ q) := ⟨hq⟩
  by_cases hf : besselPotentialNorm q β f < ⊤
  · obtain ⟨_, u, g, hloc, hu, hg⟩ := besselPotentialNorm_lt_top_iff.mp hf
    rw [besselPotentialNorm_eq_of_besselPotential_eq (u := u) (g := g) hloc hu hg,
      besselPotentialNorm_eq_of_besselPotential_eq (u := c • u) (g := c • g) (hloc.smul c)
        (fun φ ↦ by
          rw [show (fun x ↦ φ x • (c • f) x) = fun x ↦ c • (φ x • f x) from
            funext fun _ ↦ smul_comm _ _ _]
          exact ⟨(hu φ).1.smul c, by simp only [smul_apply, (hu φ).2, integral_smul]⟩)
        (by rw [map_smul, hg, Lp.toTemperedDistribution_smul]),
      eLpNorm_congr_ae (Lp.coeFn_smul c g)]
    exact eLpNorm_const_smul c (g : E → F) q volume
  · rw [top_unique (not_lt.mp hf), ENNReal.mul_top (eNorm_ne_zero.mpr hc), eq_top_iff, ← not_lt,
      besselPotentialNorm_lt_top_iff]
    rintro ⟨_, u, g, hloc, hu, hg⟩
    refine hf (besselPotentialNorm_lt_top_iff.mpr ⟨hfact, c⁻¹ • u, c⁻¹ • g,
      (hloc.smul c⁻¹).congr (.of_forall fun x ↦ by simp [hc]), fun φ ↦ ?_,
      by rw [map_smul, hg, Lp.toTemperedDistribution_smul]⟩)
    rw [show (fun x ↦ φ x • f x) = fun x ↦ c⁻¹ • (φ x • (c • f) x) from funext fun x ↦ by
      rw [Pi.smul_apply, smul_comm (φ x) c, inv_smul_smul₀ hc]]
    exact ⟨(hu φ).1.smul c⁻¹, by simp only [smul_apply, (hu φ).2, integral_smul]⟩

/-- Negation preserves `besselPotentialNorm`. -/
@[simp] theorem besselPotentialNorm_neg (q : ℝ≥0∞) (β : ℝ) (f : E → F) :
    besselPotentialNorm q β (-f) = besselPotentialNorm q β f := by
  rcases lt_or_ge q 1 with hq | hq
  · rw [besselPotentialNorm_of_lt_one hq, besselPotentialNorm_of_lt_one hq]
  · rw [show -f = (-1 : ℂ) • f by ext; simp, besselPotentialNorm_smul hq, eNorm_neg, eNorm_one,
      one_mul]

/-- Triangle inequality for `besselPotentialNorm` at `1 ≤ q`. -/
theorem besselPotentialNorm_add_le {q : ℝ≥0∞} (hq : 1 ≤ q) (β : ℝ) (f g : E → F) :
    besselPotentialNorm q β (f + g) ≤ besselPotentialNorm q β f + besselPotentialNorm q β g := by
  by_cases hf : besselPotentialNorm q β f = ⊤; · simp [hf]
  by_cases hg : besselPotentialNorm q β g = ⊤; · simp [hg]
  obtain ⟨hfact, u₁, v₁, hloc₁, hu₁, hv₁⟩ :=
    besselPotentialNorm_lt_top_iff.mp (lt_top_iff_ne_top.mpr hf)
  obtain ⟨_, u₂, v₂, hloc₂, hu₂, hv₂⟩ :=
    besselPotentialNorm_lt_top_iff.mp (lt_top_iff_ne_top.mpr hg)
  rw [besselPotentialNorm_eq_of_besselPotential_eq (hq := hfact) hloc₁ hu₁ hv₁,
    besselPotentialNorm_eq_of_besselPotential_eq (hq := hfact) hloc₂ hu₂ hv₂,
    besselPotentialNorm_eq_of_besselPotential_eq (hq := hfact) (u := u₁ + u₂) (g := v₁ + v₂)
      (hloc₁.add hloc₂) (fun φ ↦ by
        rw [show (fun x ↦ φ x • (f + g) x) = fun x ↦ φ x • f x + φ x • g x from
          funext fun _ ↦ smul_add _ _ _]
        exact ⟨(hu₁ φ).1.add (hu₂ φ).1, by
          simp [(hu₁ φ).2, (hu₂ φ).2, integral_add (hu₁ φ).1 (hu₂ φ).1]⟩)
      (by rw [map_add, hv₁, hv₂, Lp.toTemperedDistribution_add]),
    eLpNorm_congr_ae (Lp.coeFn_add v₁ v₂)]
  exact eLpNorm_add_le hq

/-- Bridge to Mathlib's bundled `BesselPotentialSpace`. -/
theorem besselPotentialNorm_lp_eq_enorm {p q : ℝ≥0∞} [hp : Fact (1 ≤ p)] [hq : Fact (1 ≤ q)]
    {β : ℝ} (u : Lp F p (volume : Measure E)) (hu : MemSobolev β q (u : 𝓢'(E, F))) :
    besselPotentialNorm q β (u : E → F) = ‖hu.toBesselPotentialSpace‖ₑ := by
  have hg := hu.toBesselPotentialSpace.bessel_toDistr_eq_toLp
  rw [MemSobolev.toBesselPotentialSpace_toDistr] at hg
  rw [besselPotentialNorm_eq_of_besselPotential_eq (u := (u : 𝓢'(E, F)))
    (g := hu.toBesselPotentialSpace.toLp) ((Lp.memLp u).locallyIntegrable hp.out)
    (lp_pairing_eq u .rfl) hg, ← MeasureTheory.Lp.eNorm_def, ← ofReal_norm, ← ofReal_norm,
    BesselPotentialSpace.norm_toLp_eq]

/-- On a Schwartz function `f`, `besselPotentialNorm q β f` equals the `enorm` of
`SchwartzMap.toBesselPotentialSpaceCLM β q f`. -/
theorem besselPotentialNorm_schwartzMap_eq {q : ℝ≥0∞} [hq : Fact (1 ≤ q)] (β : ℝ) (f : 𝓢(E, F)) :
    besselPotentialNorm q β (f : E → F) = ‖SchwartzMap.toBesselPotentialSpaceCLM β q f‖ₑ := by
  rw [← besselPotentialNorm_congr_ae (f.coeFn_toLp (zero_lt_one.trans_le hq.out).ne' volume)]
  have hmem : MemSobolev β q ((f.toLp q (volume : Measure E) : 𝓢'(E, F))) := by
    rw [Lp.toTemperedDistribution_toLp_eq]; exact f.memSobolev
  rw [besselPotentialNorm_lp_eq_enorm (f.toLp q volume) hmem]; congr 1
  exact BesselPotentialSpace.ext (by
    rw [MemSobolev.toBesselPotentialSpace_toDistr, SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
      Lp.toTemperedDistribution_toLp_eq])

end BesselPotentialNorm

section BesselPotentialNormTwo

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

/-- **Plancherel equality for `q = 2`**: for any integrable `f : E → F` and any `β : ℝ`,
`besselPotentialNorm 2 β f` equals `eLpNorm (fun ξ ↦ (1 + ‖ξ‖ ^ 2) ^ (β / 2) • 𝓕 f ξ) 2`. -/
theorem besselPotentialNorm_two_eq_eLpNorm_fourier_of_integrable (β : ℝ) {f : E → F}
    (hf : Integrable f volume) :
    besselPotentialNorm 2 β f =
      eLpNorm (fun ξ : E ↦ ((1 + ‖ξ‖ ^ 2) ^ (β / 2) : ℝ) • 𝓕 f ξ) 2 volume := by
  let v : Lp F 1 (volume : Measure E) := (memLp_one_iff_integrable.mpr hf).toLp f
  have hvf : (v : E → F) =ᵐ[volume] f := (memLp_one_iff_integrable.mpr hf).coeFn_toLp
  have hw_cont : Continuous (fun ξ : E ↦ (1 + ‖ξ‖ ^ 2) ^ (β / 2)) :=
    (by fun_prop : Continuous fun ξ : E ↦ 1 + ‖ξ‖ ^ 2).rpow_const fun _ ↦
      Or.inl (by positivity : (0 : ℝ) < 1 + ‖_‖ ^ 2).ne'
  have hwg : (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (β / 2) : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
  have hpair (φ : 𝓢(E, ℂ)) : (smulLeftCLM F (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (β / 2) : ℝ) : ℂ))
      (𝓕 (v : 𝓢'(E, F)))) φ = ∫ ξ, φ ξ • (((1 + ‖ξ‖ ^ 2) ^ (β / 2) : ℝ) • 𝓕 f ξ) := by
    rw [smulLeftCLM_apply_apply, Lp.fourier_toTemperedDistribution_apply v hf hvf]
    congr 1; ext ξ
    rw [SchwartzMap.smulLeftCLM_apply_apply hwg, smul_eq_mul, mul_comm, mul_smul, Complex.coe_smul]
  by_cases hmem : MemLp (fun ξ : E ↦ ((1 + ‖ξ‖ ^ 2) ^ (β / 2) : ℝ) • 𝓕 f ξ) 2 volume
  · let G : Lp F 2 (volume : Measure E) := hmem.toLp
    let g : Lp F 2 (volume : Measure E) := 𝓕⁻ G
    have hG_eq : smulLeftCLM F (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (β / 2) : ℝ) : ℂ))
        (𝓕 (v : 𝓢'(E, F))) = (G : 𝓢'(E, F)) := by
      ext φ; rw [hpair φ, Lp.toTemperedDistribution_apply]
      exact integral_congr_ae (hmem.coeFn_toLp.mono fun ξ hξ ↦ by simp only [G, hξ])
    have hg_eq : besselPotential E F β (v : 𝓢'(E, F)) = (g : 𝓢'(E, F)) := by
      rw [besselPotential, TemperedDistribution.fourierMultiplierCLM_apply]
      apply_fun 𝓕⁻ at hG_eq; rw [hG_eq, Lp.fourierInv_toTemperedDistribution_eq G]
    have hng : ‖g‖ = ‖G‖ := by
      have := (Lp.norm_fourier_eq g).symm; rwa [show 𝓕 g = G by simp [g]] at this
    rw [besselPotentialNorm_eq_of_besselPotential_eq (u := (v : 𝓢'(E, F))) (g := g)
      hf.locallyIntegrable (lp_pairing_eq v hvf) hg_eq, ← MeasureTheory.Lp.eNorm_def, ← ofReal_norm,
        hng,
      ofReal_norm, MeasureTheory.Lp.eNorm_def]
    exact eLpNorm_congr_ae hmem.coeFn_toLp
  · rw [show eLpNorm _ 2 volume = ⊤ from by_contra fun h ↦
        hmem ((memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr (lt_top_iff_ne_top.mpr h)),
      eq_top_iff, ← not_lt, besselPotentialNorm_lt_top_iff]
    rintro ⟨_, u, g, -, hu, hg⟩
    rw [show u = (v : 𝓢'(E, F)) by ext φ; rw [(hu φ).2, (lp_pairing_eq v hvf φ).2]] at hg
    have hFg : smulLeftCLM F (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (β / 2) : ℝ) : ℂ))
        (𝓕 (v : 𝓢'(E, F))) = ((𝓕 g : Lp F 2 (volume : Measure E)) : 𝓢'(E, F)) := by
      rw [← fourier_besselPotential_eq_smulLeftCLM_fourier_apply, hg,
        Lp.fourier_toTemperedDistribution_eq g]
    exact hmem ((Lp.memLp (𝓕 g)).ae_eq (Lp.ae_eq_of_toTemperedDistribution_apply_eq (𝓕 g)
      (hw_cont.smul hf.continuous_fourier).locallyIntegrable fun φ ↦ by rw [← hFg, hpair φ]))

/-- Plancherel equality on Schwartz functions. -/
theorem besselPotentialNorm_two_schwartzMap_eq_eLpNorm_fourier (β : ℝ) (f : 𝓢(E, F)) :
    besselPotentialNorm 2 β (f : E → F) =
      eLpNorm (fun ξ : E ↦ ((1 + ‖ξ‖ ^ 2) ^ (β / 2) : ℝ) • 𝓕 (f : E → F) ξ) 2 volume :=
  besselPotentialNorm_two_eq_eLpNorm_fourier_of_integrable β (f.integrable (μ := volume))

/-- `L²` Plancherel equality `eLpNorm (𝓕 f) 2 volume = eLpNorm f 2 volume` for integrable `f`. -/
theorem eLpNorm_fourier_two {f : E → F} (hf : Integrable f volume) :
    eLpNorm (𝓕 f) 2 volume = eLpNorm f 2 volume := by
  simpa [zero_div, Real.rpow_zero] using
    (besselPotentialNorm_two_eq_eLpNorm_fourier_of_integrable 0 hf).symm.trans
      (besselPotentialNorm_order_zero one_le_two f)

/-- Monotonicity of `besselPotentialNorm 2` in the smoothness order `β`. -/
theorem besselPotentialNorm_two_mono {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂) (f : E → F) :
    besselPotentialNorm 2 β₁ f ≤ besselPotentialNorm 2 β₂ f := by
  by_cases hf : besselPotentialNorm 2 β₂ f = ⊤; · simp [hf]
  obtain ⟨_, u, g, hloc, hu, hg⟩ := besselPotentialNorm_lt_top_iff.mp (lt_top_iff_ne_top.mpr hf)
  have hmem2 : MemSobolev β₂ 2 u := ⟨g, hg⟩
  let inc := BesselPotentialSpace.inclusion hβ hmem2.toBesselPotentialSpace
  rw [besselPotentialNorm_eq_of_besselPotential_eq (u := u) (g := g) hloc hu hg,
    besselPotentialNorm_eq_of_besselPotential_eq (u := u) (g := inc.toLp) hloc hu
      (by simpa [inc] using inc.bessel_toDistr_eq_toLp),
    ← MeasureTheory.Lp.eNorm_def, ← MeasureTheory.Lp.eNorm_def, ← ofReal_norm, ← ofReal_norm]
  have hge : hmem2.toBesselPotentialSpace.toLp = g := lp_eq_of_toTemperedDistribution_eq (by
    rw [← hmem2.toBesselPotentialSpace.bessel_toDistr_eq_toLp,
      MemSobolev.toBesselPotentialSpace_toDistr, hg])
  exact ENNReal.ofReal_le_ofReal (by
    rw [BesselPotentialSpace.norm_toLp_eq, ← hge, BesselPotentialSpace.norm_toLp_eq]
    exact BesselPotentialSpace.norm_inclusion_apply_le hβ hmem2.toBesselPotentialSpace)

/-- Logarithmic convexity (Hölder interpolation in smoothness order) for `L²` Bessel norms. -/
theorem besselPotentialNorm_two_interp_le {β₀ β₁ θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {f : E → F} (hf : Integrable f volume) :
    besselPotentialNorm 2 (θ * β₁ + (1 - θ) * β₀) f ≤
      (besselPotentialNorm 2 β₁ f) ^ θ * (besselPotentialNorm 2 β₀ f) ^ (1 - θ) := by
  rw [besselPotentialNorm_two_eq_eLpNorm_fourier_of_integrable _ hf,
    besselPotentialNorm_two_eq_eLpNorm_fourier_of_integrable β₁ hf,
    besselPotentialNorm_two_eq_eLpNorm_fourier_of_integrable β₀ hf]
  rcases eq_or_lt_of_le hθ0 with rfl | hθpos; · simp
  rcases eq_or_lt_of_le hθ1 with rfl | hθlt1; · simp
  have h1m : 0 < 1 - θ := sub_pos.mpr hθlt1
  have hF_meas : AEStronglyMeasurable (𝓕 f) volume := hf.continuous_fourier.aestronglyMeasurable
  have hw_cont (r : ℝ) : Continuous fun ξ : E ↦ (1 + ‖ξ‖ ^ 2) ^ r :=
    (by fun_prop : Continuous fun ξ : E ↦ 1 + ‖ξ‖ ^ 2).rpow_const fun _ ↦
      Or.inl (by positivity : (0 : ℝ) < 1 + ‖_‖ ^ 2).ne'
  have hsq (s : ℝ) : eLpNorm (fun ξ : E ↦ ((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) • 𝓕 f ξ) 2 volume =
      (∫⁻ ξ : E, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) * ‖𝓕 f ξ‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
    have hsm : AEStronglyMeasurable
        (fun ξ : E ↦ ((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) • 𝓕 f ξ) volume :=
      (hw_cont (s / 2)).aestronglyMeasurable.smul hF_meas
    rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hsm,
      eLpNorm'_eq_lintegral_eNorm]; simp only [ENNReal.toReal_ofNat, one_div]
    congr 1; refine lintegral_congr fun ξ ↦ ?_
    rw [eNorm_smul, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, mul_pow,
      Real.eNorm_eq_ofReal (by positivity), ← ENNReal.ofReal_pow (by positivity),
      ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 2; rw [Nat.cast_ofNat, div_mul_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)]
  rw [hsq _, hsq β₁, hsq β₀, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    show (1 / 2 : ℝ) * θ = θ * (1 / 2) by ring,
    show (1 / 2 : ℝ) * (1 - θ) = (1 - θ) * (1 / 2) by ring,
    ENNReal.rpow_mul, ENNReal.rpow_mul, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  refine ENNReal.rpow_le_rpow ?_ (by norm_num)
  have hconj : Real.HolderConjugate (1 / θ) (1 / (1 - θ)) := (Real.holderConjugate_iff).mpr
    ⟨by rw [one_div]; exact (one_lt_inv₀ hθpos).mpr hθlt1, by field_simp; ring⟩
  have hsplit (ξ : E) :
      ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (θ * β₁ + (1 - θ) * β₀)) * ‖𝓕 f ξ‖ₑ ^ 2 =
        (ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ β₁) * ‖𝓕 f ξ‖ₑ ^ 2) ^ θ *
          (ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ β₀) * ‖𝓕 f ξ‖ₑ ^ 2) ^ (1 - θ) := by
    have hpos : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
    rw [ENNReal.mul_rpow_of_nonneg _ _ hθpos.le, ENNReal.mul_rpow_of_nonneg _ _ h1m.le,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hθpos.le,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) h1m.le,
      show (1 + ‖ξ‖ ^ 2) ^ (θ * β₁ + (1 - θ) * β₀) =
          ((1 + ‖ξ‖ ^ 2) ^ β₁) ^ θ * ((1 + ‖ξ‖ ^ 2) ^ β₀) ^ (1 - θ) by
        rw [← Real.rpow_mul hpos.le, ← Real.rpow_mul hpos.le, ← Real.rpow_add hpos]; congr 1; ring,
      ENNReal.ofReal_mul (by positivity)]
    conv_lhs => rw [show (‖𝓕 f ξ‖ₑ ^ 2 : ℝ≥0∞) = (‖𝓕 f ξ‖ₑ ^ 2) ^ θ * (‖𝓕 f ξ‖ₑ ^ 2) ^ (1 - θ) by
      rw [← ENNReal.rpow_add_of_nonneg (x := ‖𝓕 f ξ‖ₑ ^ 2) θ (1 - θ) hθpos.le h1m.le,
        add_sub_cancel, ENNReal.rpow_one]]
    ring
  simp_rw [hsplit]
  have hm (s t : ℝ) : AEMeasurable
      (fun ξ : E ↦ (ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) * ‖𝓕 f ξ‖ₑ ^ 2) ^ t) volume :=
    ((ENNReal.measurable_ofReal.comp (hw_cont s).measurable).aemeasurable.mul
      (hF_meas.eNorm.pow_const 2)).pow_const t
  refine (ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj (hm β₁ θ) (hm β₀ (1 - θ))).trans_eq ?_
  have hp {t : ℝ} (ht : t ≠ 0) (a : ℝ≥0∞) : (a ^ t) ^ t⁻¹ = a := by
    rw [← ENNReal.rpow_mul, mul_inv_cancel₀ ht, ENNReal.rpow_one]
  simp only [one_div, inv_inv, hp hθpos.ne', hp h1m.ne']

end BesselPotentialNormTwo


/-- Uniform bound on `iteratedDeriv m φ` for smooth compactly supported `φ : ℝ → F`. -/
theorem exists_bound_iteratedDeriv_of_compact {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {φ : ℝ → F} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (m : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u : ℝ, ‖iteratedDeriv m φ u‖ ≤ M := by
  have hcs : HasCompactSupport (fun u ↦ ‖iteratedDeriv m φ u‖) :=
    HasCompactSupport.of_support_subset_isCompact hc.isCompact fun u hu ↦
      by_contra fun hnot ↦ (by simpa using hu : iteratedDeriv m φ u ≠ 0) (by
        rw [(notMem_tsupport_iff_eventuallyEq.mp hnot).iteratedDeriv_eq m]; simp)
  obtain ⟨M, hM⟩ := (hφ.continuous_iteratedDeriv m (by simp)).norm.bounded_above_of_compact_support
    hcs
  exact ⟨max M 0, le_max_right _ _, fun u ↦ by
    have h := hM u; rw [Real.norm_of_nonneg (norm_nonneg _)] at h; exact h.trans (le_max_left _ _)⟩


/-! ### 5. Imaginary Bessel potential `J^{-iσ}` boundedness on `L^q(ℝ)` -/

section ImaginaryBesselPotential

/-- The Fourier symbol `(1 + ξ ^ 2) ^ (-i σ / 2)` of the imaginary Bessel potential `J^{-iσ}`. -/
def imaginaryBesselSymbol (σ : ℝ) (ξ : ℝ) : ℂ :=
  Complex.exp ((-(σ : ℂ) * Complex.I / 2) * (Real.log (1 + ξ ^ 2) : ℂ))

/-- Definitional formula for `imaginaryBesselSymbol`. -/
theorem imaginaryBesselSymbol_def (σ ξ : ℝ) :
    imaginaryBesselSymbol σ ξ =
      Complex.exp ((-(σ : ℂ) * Complex.I / 2) * (Real.log (1 + ξ ^ 2) : ℂ)) := by rfl

/-- `imaginaryBesselSymbol` equals the complex power `((1 + ξ ^ 2 : ℝ) : ℂ) ^ (-i σ / 2)`. -/
theorem imaginaryBesselSymbol_eq_cpow (σ ξ : ℝ) :
    imaginaryBesselSymbol σ ξ = ((1 + ξ ^ 2 : ℝ) : ℂ) ^ (-(σ : ℂ) * Complex.I / 2) := by
  have hpos : (0 : ℝ) < 1 + ξ ^ 2 := by positivity
  rw [imaginaryBesselSymbol_def, Complex.cpow_def_of_ne_zero (by exact_mod_cast hpos.ne'),
    Complex.ofReal_log hpos.le, mul_comm]

/-- `imaginaryBesselSymbol` has unit modulus everywhere on `ℝ`. -/
@[simp] theorem norm_imaginaryBesselSymbol (σ ξ : ℝ) : ‖imaginaryBesselSymbol σ ξ‖ = 1 := by
  rw [imaginaryBesselSymbol_def, Complex.norm_exp,
    show ((-(σ : ℂ) * Complex.I / 2) * (Real.log (1 + ξ ^ 2) : ℂ)).re = 0 by simp [div_eq_mul_inv],
    Real.exp_zero]

@[simp] theorem imaginaryBesselSymbol_zero (ξ : ℝ) : imaginaryBesselSymbol 0 ξ = 1 := by
  simp [imaginaryBesselSymbol_def]

theorem imaginaryBesselSymbol_add (σ₁ σ₂ ξ : ℝ) :
    imaginaryBesselSymbol (σ₁ + σ₂) ξ =
      imaginaryBesselSymbol σ₁ ξ * imaginaryBesselSymbol σ₂ ξ := by
  simp only [imaginaryBesselSymbol_def, ← Complex.exp_add]; congr 1; push_cast; ring

private lemma contDiff_imaginaryBesselSymbol (σ : ℝ) : ContDiff ℝ ∞ (imaginaryBesselSymbol σ) :=
  Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
    ((contDiff_const.add (contDiff_id.pow 2)).log fun _ ↦ by positivity)))

private lemma deriv_imaginaryBesselSymbol (σ ξ : ℝ) :
    deriv (imaginaryBesselSymbol σ) ξ =
      (-(σ : ℂ) * Complex.I * ((ξ * (1 + ξ ^ 2)⁻¹ : ℝ) : ℂ)) * imaginaryBesselSymbol σ ξ := by
  have hpos : (0 : ℝ) < 1 + ξ ^ 2 := by positivity
  have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t ^ 2)) ((2 * ξ) / (1 + ξ ^ 2)) ξ :=
    (by simpa using (hasDerivAt_pow 2 ξ).const_add 1 :
      HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * ξ) ξ).log hpos.ne'
  have hlogC : HasDerivAt (fun t : ℝ ↦ (Real.log (1 + t ^ 2) : ℂ))
      (((2 * ξ) / (1 + ξ ^ 2) : ℝ) : ℂ) ξ :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt ξ hlog
  have hexp : HasDerivAt (imaginaryBesselSymbol σ) _ ξ :=
    (hlogC.const_mul (-(σ : ℂ) * Complex.I / 2)).cexp
  rw [hexp.deriv]; unfold imaginaryBesselSymbol; push_cast
  have hne : (1 + (ξ : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hpos.ne'
  field_simp

/-- `imaginaryBesselSymbol σ` has temperate growth (all derivatives are globally bounded). -/
theorem hasTemperateGrowth_imaginaryBesselSymbol (σ : ℝ) :
    (imaginaryBesselSymbol σ).HasTemperateGrowth := by
  let gR : ℝ → ℝ := fun t ↦ t * (1 + t ^ 2)⁻¹
  have hgR_cd : ContDiff ℝ ∞ gR :=
    contDiff_id.mul ((contDiff_const.add (contDiff_id.pow 2)).inv fun _ ↦ by positivity)
  have hg_cd : ContDiff ℝ ∞ (fun t : ℝ ↦ (gR t : ℂ)) := Complex.ofRealCLM.contDiff.comp hgR_cd
  have hg_bd (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ ξ : ℝ, ‖iteratedDeriv k (fun t ↦ (gR t : ℂ)) ξ‖ ≤ C := by
    obtain ⟨C, hC⟩ := TauCeti.exists_norm_iteratedFDeriv_inner_mul_one_add_norm_sq_rpow_le
      (E := ℝ) (1 : ℝ) (-1) k
    refine ⟨max C 0, le_max_right _ _, fun ξ ↦ ?_⟩
    have hfun : gR = fun t : ℝ ↦ inner ℝ t (1 : ℝ) * (1 + ‖t‖ ^ 2) ^ (-1 : ℝ) :=
      funext fun t ↦ by simp [gR, Real.norm_eq_abs, sq_abs, Real.rpow_neg_one]
    rw [show (fun t : ℝ ↦ (gR t : ℂ)) = Complex.ofRealLI ∘ gR from rfl,
      ← norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      Complex.ofRealLI.norm_iteratedFDeriv_comp_left hgR_cd.contDiffAt (by simp), hfun]
    have hpow : (1 + ‖ξ‖ ^ 2) ^ ((-1 : ℝ) + 1 / 2 - (k : ℝ) / 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg ‖ξ‖])
        (by linarith [Nat.cast_nonneg (α := ℝ) k])
    exact (hC ξ).trans ((mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)).trans
      (mul_le_of_le_one_right (le_max_right C 0) hpow))
  have hbd : ∀ n : ℕ, ∃ C : ℝ, ∀ ξ : ℝ, ‖iteratedDeriv n (imaginaryBesselSymbol σ) ξ‖ ≤ C := by
    intro n; induction n using Nat.strong_induction_on with
    | _ n ih =>
      cases n with
      | zero => exact ⟨1, fun _ ↦ by simp⟩
      | succ n =>
        rw [iteratedDeriv_succ']
        have hfun : deriv (imaginaryBesselSymbol σ) =
            fun ξ ↦ (-(σ : ℂ) * Complex.I) * ((gR ξ : ℂ) * imaginaryBesselSymbol σ ξ) :=
          funext fun ξ ↦ by rw [deriv_imaginaryBesselSymbol]; ring
        choose Cg hCg0 hCg using hg_bd; choose Cm hCm using fun i (hi : i < n + 1) ↦ ih i hi
        refine ⟨|σ| * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * Cg i *
            (if h : n - i < n + 1 then max (Cm (n - i) h) 0 else 0), fun ξ ↦ ?_⟩
        rw [hfun, iteratedDeriv_const_mul_field, iteratedDeriv_fun_mul
            (hg_cd.contDiffAt.of_le (by simp))
            ((contDiff_imaginaryBesselSymbol σ).contDiffAt.of_le (by simp)),
          norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I,
          mul_one]
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_))
          (abs_nonneg σ)
        have hlt : n - i < n + 1 := by omega
        rw [norm_mul, norm_mul, Complex.norm_natCast]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hCg i ξ) (Nat.cast_nonneg _))
          (by simp only [hlt, ↓reduceDIte]; exact (hCm (n - i) hlt ξ).trans (le_max_left _ _))
          (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hCg0 i))
  exact Function.HasTemperateGrowth.of_norm_iteratedFDeriv_le (contDiff_imaginaryBesselSymbol σ)
    fun n ↦ let ⟨C, hC⟩ := hbd n; ⟨C, fun ξ ↦ by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]; exact hC ξ⟩

/-- The imaginary Bessel potential operator `J^{-iσ}` on tempered distributions `𝓢'(ℝ, ℂ)`. -/
def imaginaryBesselPotential (σ : ℝ) : 𝓢'(ℝ, ℂ) →L[ℂ] 𝓢'(ℝ, ℂ) :=
  fourierMultiplierCLM ℂ (imaginaryBesselSymbol σ)

/-- Exact `L²` isometry of the imaginary Bessel potential `J^{-iσ}` (`‖J^{-iσ} f‖₂ = ‖f‖₂`). -/
theorem exists_norm_imaginaryBesselPotential_two (σ : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ∃ g : Lp ℂ 2 (volume : Measure ℝ),
      imaginaryBesselPotential σ (f : 𝓢'(ℝ, ℂ)) = (g : 𝓢'(ℝ, ℂ)) ∧ ‖g‖ = ‖f‖ := by
  have hm_tg := hasTemperateGrowth_imaginaryBesselSymbol σ
  have hm_bdd : MemLp (imaginaryBesselSymbol σ) (⊤ : ℝ≥0∞) (volume : Measure ℝ) :=
    memLp_top_of_bound hm_tg.1.continuous.aestronglyMeasurable 1 (ae_of_all _ fun _ ↦ by simp)
  let m' : Lp ℂ (⊤ : ℝ≥0∞) (volume : Measure ℝ) := hm_bdd.toLp (imaginaryBesselSymbol σ)
  let g : Lp ℂ 2 (volume : Measure ℝ) := Lp.fourierMultiplierCLM ℂ m' f
  refine ⟨g, Lp.fourierMultiplierCLM_toTemperedDistribution_eq (f := f) hm_tg hm_bdd, ?_⟩
  rw [← Lp.norm_fourier_eq g, ← Lp.norm_fourier_eq f, Lp.fourier_fourierMultiplierCLM m' f,
    Lp.norm_def, Lp.norm_def]
  congr 1; refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
  filter_upwards [Lp.coeFn_lpSMul (r := 2) m' (𝓕 f), hm_bdd.coeFn_toLp] with ξ h1 h2
  rw [h1, Pi.smul_apply', smul_eq_mul, norm_mul, h2, norm_imaginaryBesselSymbol, one_mul]

/-- Linear-in-`σ` `L^q(ℝ)` boundedness of `J^{-iσ}` for `1 < q < ∞` via the Mihlin–Hörmander
multiplier theorem: `‖J^{-iσ} f‖_q ≤ C_q * (1 + |σ|) * ‖f‖_q`. -/
theorem exists_norm_imaginaryBesselPotential_le {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 1 < q)
    (hq_top : q ≠ ⊤) :
    ∃ C : ℝ≥0, ∀ (σ : ℝ) (f : Lp ℂ q (volume : Measure ℝ)),
      ∃ g : Lp ℂ q (volume : Measure ℝ),
        imaginaryBesselPotential σ (f : 𝓢'(ℝ, ℂ)) = (g : 𝓢'(ℝ, ℂ)) ∧
        ‖g‖ ≤ C * (1 + |σ|) * ‖f‖ := by
  obtain ⟨C, hC⟩ :=
    TauCeti.exists_fourierMultiplierCLM_eq_and_norm_le_of_norm_iteratedFDeriv_le (V := ℝ) (F := ℂ)
      (N := 1) (by norm_num) hq hq_top
  refine ⟨C, fun σ f ↦ ?_⟩
  let A : ℝ≥0 := ⟨1 + |σ|, by positivity⟩
  obtain ⟨g, hg, hnorm⟩ := hC (A := A) (hasTemperateGrowth_imaginaryBesselSymbol σ) (by
    intro k hk ξ hξ; rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    interval_cases k
    · simp only [iteratedDeriv_zero, norm_imaginaryBesselSymbol, pow_zero, div_one]
      exact le_add_of_nonneg_right (abs_nonneg σ)
    · rw [iteratedDeriv_one, deriv_imaginaryBesselSymbol, pow_one, norm_mul, norm_mul, norm_mul,
        norm_neg, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, norm_imaginaryBesselSymbol, mul_one, abs_mul, abs_inv,
        abs_of_pos (by positivity : (0 : ℝ) < 1 + ξ ^ 2), Real.norm_eq_abs]
      have hfrac : |ξ| * (1 + ξ ^ 2)⁻¹ ≤ |ξ|⁻¹ := by
        rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
        have hsq : |ξ| * |ξ| ≤ 1 + ξ ^ 2 := by rw [← sq, sq_abs]; linarith
        have := mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr (abs_nonneg ξ))
        rwa [← mul_assoc, inv_mul_cancel₀ (abs_pos.mpr hξ).ne', one_mul] at this
      calc |σ| * (|ξ| * (1 + ξ ^ 2)⁻¹) ≤ |σ| * |ξ|⁻¹ :=
            mul_le_mul_of_nonneg_left hfrac (abs_nonneg σ)
        _ ≤ (1 + |σ|) * |ξ|⁻¹ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (A : ℝ) / |ξ| := by rw [div_eq_mul_inv]; rfl) f
  exact ⟨g, hg, hnorm⟩

end ImaginaryBesselPotential


end TemperedDistribution
