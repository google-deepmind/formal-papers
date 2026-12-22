/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.RenormalizedPLaplacian.Solution
public import PaperLib.Analysis.NonlinearPotentialPDE.WolffPotential
public import TauCeti.Analysis.Sobolev.BesselPotential.Schwartz

import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion
import TauCeti.Analysis.SpecialFunctions.Pow.Integral

/-!
# Canonical Bessel Capacity, Wolff Subadditivity, and Lane–Emden Conditions

Canonical Fourier–Bessel $(\alpha, s)$-capacity `besselCapacity` defined via `BesselPotentialSpace`
norms of real Schwartz functions, compactness finiteness and volume domination via
`BesselPotentialSpace.inclusionLp`, (under standard Lean axioms) subadditivity of
`TauCeti.truncatedWolffPotential` for $2 \le p$, the four Phuc–Verbitsky
Lane–Emden conditions (`HasPowerSourceRenormalizedSol`, `SatisfiesBesselCapacityCond`,
`SatisfiesWolffTestingCond`, `SatisfiesIteratedWolffCond`), unconditional zero/density/Dirac
witnesses, and the bilateral $(1, 2)$-Wolff estimate for the radial torsion profile.

## Main declarations

* `TauCeti.PDE.besselCapacity`, `TauCeti.PDE.besselCapacity_def`,
  `TauCeti.PDE.besselCapacity_empty`, `TauCeti.PDE.besselCapacity_mono`,
  `TauCeti.PDE.besselCapacity_lt_top_of_isCompact`,
  `TauCeti.PDE.exists_volume_le_mul_besselCapacity`.
* `TauCeti.PDE.truncatedWolffPotential_add_le`.
* `TauCeti.PDE.HasPowerSourceRenormalizedSol`, `TauCeti.PDE.hasPowerSourceRenormalizedSol_iff`,
  `TauCeti.PDE.hasPowerSourceRenormalizedSol_zero`,
  `TauCeti.PDE.SatisfiesBesselCapacityCond`, `TauCeti.PDE.satisfiesBesselCapacityCond_iff`,
  `TauCeti.PDE.satisfiesBesselCapacityCond_zero`,
  `TauCeti.PDE.satisfiesBesselCapacityCond_withDensity_of_le`,
  `TauCeti.PDE.SatisfiesWolffTestingCond`, `TauCeti.PDE.satisfiesWolffTestingCond_iff`,
  `TauCeti.PDE.satisfiesWolffTestingCond_zero`,
  `TauCeti.PDE.SatisfiesIteratedWolffCond`, `TauCeti.PDE.satisfiesIteratedWolffCond_iff`,
  `TauCeti.PDE.satisfiesIteratedWolffCond_zero`.
* `TauCeti.PDE.not_satisfiesWolffTestingCond_dirac_ball`,
  `TauCeti.PDE.not_satisfiesIteratedWolffCond_dirac_ball`,
  `TauCeti.PDE.not_hasPowerSourceRenormalizedSol_top_dirac`,
  `TauCeti.PDE.not_satisfiesBesselCapacityCond_top_dirac`,
  `TauCeti.PDE.radialTorsion_bilateral_truncatedWolffPotential`.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Module Set
open scoped ENNReal NNReal SchwartzMap

namespace TauCeti.PDE

/-! ### Canonical Bessel Capacity, Wolff Subadditivity, and Lane–Emden Witnesses -/

section BesselAndWolff

variable {N : ℕ}

/-- Canonical Fourier–Bessel $(\alpha, s)$-capacity of $E \subseteq \mathbb{R}^N$ via
`BesselPotentialSpace` norms of real Schwartz functions dominating $1$ on $E$ ($s \ge 1$). -/
def besselCapacity (α s : ℝ) (E : Set (EuclideanSpace ℝ (Fin N))) : ℝ≥0∞ :=
  if hs : 1 ≤ s then
    have : Fact (1 ≤ ENNReal.ofReal s) := ⟨ENNReal.one_le_ofReal.mpr hs⟩
    sInf ((fun φ : 𝓢(EuclideanSpace ℝ (Fin N), ℝ) ↦
      ‖SchwartzMap.toBesselPotentialSpaceCLM α (ENNReal.ofReal s)
        (φ.postcompCLM Complex.ofRealCLM)‖ₑ ^ s) '' {φ | ∀ x ∈ E, 1 ≤ φ x})
  else 0

/-- Definitional unfolding of `besselCapacity`. -/
theorem besselCapacity_def (α s : ℝ) (E : Set (EuclideanSpace ℝ (Fin N))) :
    besselCapacity α s E = if hs : 1 ≤ s then
        have : Fact (1 ≤ ENNReal.ofReal s) := ⟨ENNReal.one_le_ofReal.mpr hs⟩
        sInf ((fun φ : 𝓢(EuclideanSpace ℝ (Fin N), ℝ) ↦
          ‖SchwartzMap.toBesselPotentialSpaceCLM α (ENNReal.ofReal s)
            (φ.postcompCLM Complex.ofRealCLM)‖ₑ ^ s) '' {φ | ∀ x ∈ E, 1 ≤ φ x})
      else 0 := by rfl

/-- The empty set has zero Bessel capacity. -/
@[simp] theorem besselCapacity_empty (α s : ℝ) :
    besselCapacity α s (∅ : Set (EuclideanSpace ℝ (Fin N))) = 0 := by
  rw [besselCapacity_def]; split_ifs with hs
  · have : Fact (1 ≤ ENNReal.ofReal s) := ⟨ENNReal.one_le_ofReal.mpr hs⟩
    refine nonpos_iff_eq_zero.mp ((sInf_le (mem_image_of_mem _ (by simp :
      (0 : 𝓢(EuclideanSpace ℝ (Fin N), ℝ)) ∈ {φ | ∀ x ∈ (∅ : Set _), 1 ≤ φ x}))).trans_eq ?_)
    simp [ENNReal.zero_rpow_of_pos (zero_lt_one.trans_le hs)]
  · rfl

/-- Monotonicity of `besselCapacity` in the set argument. -/
@[gcongr] theorem besselCapacity_mono (α s : ℝ) {E₁ E₂ : Set (EuclideanSpace ℝ (Fin N))}
    (hE : E₁ ⊆ E₂) : besselCapacity α s E₁ ≤ besselCapacity α s E₂ := by
  rw [besselCapacity_def, besselCapacity_def]; split_ifs with hs
  · have : Fact (1 ≤ ENNReal.ofReal s) := ⟨ENNReal.one_le_ofReal.mpr hs⟩
    exact sInf_le_sInf (image_mono fun _ hφ x hx ↦ hφ x (hE hx))
  · exact le_rfl

/-- Every compact set $K \subseteq \mathbb{R}^N$ has finite Bessel capacity (via `ContDiffBump`). -/
theorem besselCapacity_lt_top_of_isCompact (α s : ℝ) {K : Set (EuclideanSpace ℝ (Fin N))}
    (hK : IsCompact K) : besselCapacity α s K < ⊤ := by
  rw [besselCapacity_def]; split_ifs with hs
  · have : Fact (1 ≤ ENNReal.ofReal s) := ⟨ENNReal.one_le_ofReal.mpr hs⟩
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin N))
    let R₁ : ℝ := max R 0 + 1
    let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin N)) := ⟨R₁, R₁ + 1, by positivity, by linarith⟩
    let φ : 𝓢(EuclideanSpace ℝ (Fin N), ℝ) := χ.hasCompactSupport.toSchwartzMap χ.contDiff
    have hφK : φ ∈ {ψ : 𝓢(EuclideanSpace ℝ (Fin N), ℝ) | ∀ x ∈ K, 1 ≤ ψ x} := fun x hx ↦
      (χ.one_of_mem_closedBall (Metric.closedBall_subset_closedBall (by linarith [le_max_left R 0])
        (hR hx))).ge
    exact (sInf_le (mem_image_of_mem _ hφK)).trans_lt
      (ENNReal.rpow_lt_top_of_nonneg (zero_le_one.trans hs) eNorm_ne_top)
  · exact ENNReal.zero_lt_top

/-- Volume domination by Bessel capacity ($\alpha \ge 0$, $1 < s$) via
`BesselPotentialSpace.inclusionLp`. -/
theorem exists_volume_le_mul_besselCapacity {α s : ℝ} (hα : 0 ≤ α) (hs : 1 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ E : Set (EuclideanSpace ℝ (Fin N)), MeasurableSet E →
      volume E ≤ ENNReal.ofReal C * besselCapacity α s E := by
  have hs1 : 1 ≤ s := hs.le
  have hs0 : 0 < s := zero_lt_one.trans hs
  set sE : ℝ≥0∞ := ENNReal.ofReal s
  have : Fact (1 ≤ sE) := ⟨ENNReal.one_le_ofReal.mpr hs1⟩
  have hsE_ne : sE ≠ 0 := (ENNReal.ofReal_pos.mpr hs0).ne'
  have hsE_top : sE ≠ ⊤ := ENNReal.ofReal_ne_top
  refine ⟨1, zero_le_one, fun E hEm ↦ ?_⟩
  rw [ENNReal.ofReal_one, one_mul, besselCapacity_def]
  simp only [hs1, ↓reduceDIte, sInf_image, le_iInf_iff]
  intro φ hφE
  set φC := φ.postcompCLM Complex.ofRealCLM
  have hnorm : ‖φC.toLp sE‖ₑ = eLpNorm (φC : EuclideanSpace ℝ (Fin N) → ℂ) sE volume := by
    rw [← ofReal_norm, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    exact eLpNorm_congr_ae (φC.coeFn_toLp hsE_ne volume)
  have hpow : ∫⁻ x, ‖φC x‖ₑ ^ s ∂volume =
      eLpNorm (φC : EuclideanSpace ℝ (Fin N) → ℂ) sE volume ^ s := by
    have hto : sE.toReal = s := ENNReal.toReal_ofReal hs0.le
    calc ∫⁻ x, ‖φC x‖ₑ ^ s ∂volume
        = ∫⁻ x, ‖φC x‖ₑ ^ sE.toReal ∂volume := by rw [hto]
      _ = eLpNorm' (φC : EuclideanSpace ℝ (Fin N) → ℂ) sE.toReal volume ^ sE.toReal :=
          lintegral_rpow_eNorm_eq_rpow_eLpNorm' (ENNReal.toReal_pos hsE_ne hsE_top)
      _ = eLpNorm (φC : EuclideanSpace ℝ (Fin N) → ℂ) sE volume ^ s := by
          rw [eLpNorm_eq_eLpNorm' hsE_ne hsE_top φC.continuous.aestronglyMeasurable, hto]
  have hvol_le : volume E ≤ ‖φC.toLp sE‖ₑ ^ s := by
    rw [hnorm, ← hpow]
    calc volume E = ∫⁻ _ in E, (1 : ℝ≥0∞) ∂volume := by simp
      _ ≤ ∫⁻ x in E, ‖φC x‖ₑ ^ s ∂volume := setLIntegral_mono' hEm fun x hx ↦ by
          have h1 : (1 : ℝ≥0∞) ≤ ‖φC x‖ₑ := by
            rw [← ENNReal.ofReal_one, ← ofReal_norm]
            exact ENNReal.ofReal_le_ofReal (by
              simpa [φC, SchwartzMap.postcompCLM_apply] using (hφE x hx).trans (le_abs_self (φ x)))
          simpa using ENNReal.rpow_le_rpow h1 hs0.le
      _ ≤ ∫⁻ x, ‖φC x‖ₑ ^ s ∂volume := setLIntegral_le_lintegral _ _
  have hle : ‖φC.toLp sE‖ₑ ≤ ‖SchwartzMap.toBesselPotentialSpaceCLM α sE φC‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    simpa [BesselPotentialSpace.inclusionLp_toBesselPotentialSpaceCLM] using
      BesselPotentialSpace.norm_inclusionLp_apply_le hα
        (SchwartzMap.toBesselPotentialSpaceCLM α sE φC)
  exact hvol_le.trans (ENNReal.rpow_le_rpow hle hs0.le)

private lemma ennreal_rpow_add_le_of_le_one {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (a b : ℝ≥0∞) :
    (a + b) ^ θ ≤ a ^ θ + b ^ θ := by
  by_cases ha : a = ⊤; · subst ha; simp [hθ0]
  by_cases hb : b = ⊤; · subst hb; simp [hθ0]
  by_cases ha0 : a = 0; · subst ha0; simp
  by_cases hb0 : b = 0; · subst hb0; simp
  have har : 0 < a.toReal := ENNReal.toReal_pos ha0 ha
  have hbr : 0 < b.toReal := ENNReal.toReal_pos hb0 hb
  have hab : 0 < a.toReal + b.toReal := add_pos har hbr
  have h1 := Real.self_le_rpow_of_le_one (div_nonneg har.le hab.le)
    ((div_le_one hab).mpr (by linarith)) hθ1
  have h2 := Real.self_le_rpow_of_le_one (div_nonneg hbr.le hab.le)
    ((div_le_one hab).mpr (by linarith)) hθ1
  rw [Real.div_rpow har.le hab.le] at h1
  rw [Real.div_rpow hbr.le hab.le] at h2
  have hsum : (a.toReal + b.toReal) ^ θ ≤ a.toReal ^ θ + b.toReal ^ θ := by
    have h3 : 1 ≤ (a.toReal ^ θ + b.toReal ^ θ) / (a.toReal + b.toReal) ^ θ := by
      have : a.toReal / (a.toReal + b.toReal) + b.toReal / (a.toReal + b.toReal) = 1 := by
        field_simp [hab.ne']
      linarith [add_div (a.toReal ^ θ) (b.toReal ^ θ) ((a.toReal + b.toReal) ^ θ)]
    exact (one_le_div (Real.rpow_pos_of_pos hab θ)).mp h3
  rw [← ENNReal.ofReal_toReal ha, ← ENNReal.ofReal_toReal hb, ← ENNReal.ofReal_add har.le hbr.le,
    ENNReal.ofReal_rpow_of_pos hab, ENNReal.ofReal_rpow_of_pos har, ENNReal.ofReal_rpow_of_pos hbr,
    ← ENNReal.ofReal_add (Real.rpow_nonneg har.le θ) (Real.rpow_nonneg hbr.le θ)]
  exact ENNReal.ofReal_le_ofReal hsum

/-- Under standard Lean axioms, subadditivity of `TauCeti.truncatedWolffPotential` in the measure
for $2 \le p$. -/
theorem truncatedWolffPotential_add_le {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ ν : Measure X) (α : ℝ) {p : ℝ} (hp : 2 ≤ p) (s R : ℝ) (x : X) :
    TauCeti.truncatedWolffPotential (μ + ν) α p s R x ≤
      TauCeti.truncatedWolffPotential μ α p s R x +
        TauCeti.truncatedWolffPotential ν α p s R x := by
  have hθ0 : 0 < 1 / (p - 1) := div_pos one_pos (by linarith)
  have hθ1 : 1 / (p - 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hmeas : Measurable (TauCeti.wolffIntegrand μ α p s x) := by
    have hball : Measurable fun r : ℝ ↦ μ (Metric.ball x r) :=
      Monotone.measurable fun _ _ hr ↦ measure_mono (Metric.ball_subset_ball hr)
    rw [show TauCeti.wolffIntegrand μ α p s x = fun r ↦
      (μ (Metric.ball x r) * ENNReal.ofReal (r ^ (α * p - s))) ^ (1 / (p - 1)) /
        ENNReal.ofReal r from funext (TauCeti.wolffIntegrand_def μ α p s x)]
    exact ((hball.mul (by fun_prop)).pow_const _).div (by fun_prop)
  rw [TauCeti.truncatedWolffPotential_def, TauCeti.truncatedWolffPotential_def,
    TauCeti.truncatedWolffPotential_def, ← lintegral_add_left hmeas]
  refine lintegral_mono fun r ↦ ?_
  rw [TauCeti.wolffIntegrand_def, TauCeti.wolffIntegrand_def, TauCeti.wolffIntegrand_def,
    add_apply, add_mul, ← ENNReal.add_div]
  exact ENNReal.div_le_div_right (ennreal_rpow_add_le_of_le_one hθ0 hθ1 _ _) _

/-- Power-source Lane–Emden solvability $-\Delta_p u = u_{\mathbb{R}}^q\,dx + \varepsilon\,\mu$. -/
def HasPowerSourceRenormalizedSol (p q : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (μ : Measure (EuclideanSpace ℝ (Fin N))) : Prop :=
  ∃ (ε : ℝ) (u : EuclideanSpace ℝ (Fin N) → EReal), 0 < ε ∧
    IntegrableOn (fun x ↦ (u x).toReal ^ q) Ω volume ∧
    (∀ᵐ x ∂(volume.restrict Ω), 0 ≤ u x ∧ u x < ⊤) ∧
    IsRenormalizedPLaplaceSol p Ω
      ((volume.withDensity fun x ↦ ENNReal.ofReal ((u x).toReal ^ q)).restrict Ω +
        ENNReal.ofReal ε • μ.restrict Ω) u

/-- Bessel capacity domination $\mu(E) \le C_1\,\mathrm{Cap}_{p, q/(q - p + 1)}(E)$ on compact
subsets $E \subseteq \Omega$. -/
def SatisfiesBesselCapacityCond (p q : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (μ : Measure (EuclideanSpace ℝ (Fin N))) : Prop :=
  ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ E : Set (EuclideanSpace ℝ (Fin N)), IsCompact E → E ⊆ Ω →
    μ E ≤ ENNReal.ofReal C₁ * besselCapacity p (q / (q - p + 1)) E

/-- Localized truncated Wolff potential testing inequality on balls $B_r(x_0)$. -/
def SatisfiesWolffTestingCond (p q : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (μ : Measure (EuclideanSpace ℝ (Fin N))) : Prop :=
  ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ (x₀ : EuclideanSpace ℝ (Fin N)) (r : ℝ), 0 < r →
    ∫⁻ x in Metric.ball x₀ r,
      (TauCeti.truncatedWolffPotential (μ.restrict (Metric.ball x₀ r ∩ Ω)) 1 p (N : ℝ)
        (2 * Metric.diam Ω) x) ^ q ≤ ENNReal.ofReal C₂ * μ (Metric.ball x₀ r ∩ Ω)

/-- Integrability of $(\mathcal{W}_{1, p}^{2\,\mathrm{diam}(\Omega)}[\mu|_\Omega])^q$ and
pointwise a.e. iterated Wolff self-improvement bound on $\Omega$. -/
def SatisfiesIteratedWolffCond (p q : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (μ : Measure (EuclideanSpace ℝ (Fin N))) : Prop :=
  (∫⁻ y in Ω, (TauCeti.truncatedWolffPotential (μ.restrict Ω) 1 p (N : ℝ)
      (2 * Metric.diam Ω) y) ^ q) < ⊤ ∧
  ∃ C₃ : ℝ, 0 ≤ C₃ ∧ ∀ᵐ x ∂(volume.restrict Ω),
    TauCeti.truncatedWolffPotential
      ((volume.withDensity fun y ↦ (TauCeti.truncatedWolffPotential (μ.restrict Ω) 1 p (N : ℝ)
        (2 * Metric.diam Ω) y) ^ q).restrict Ω) 1 p (N : ℝ) (2 * Metric.diam Ω) x ≤
      ENNReal.ofReal C₃ *
        TauCeti.truncatedWolffPotential (μ.restrict Ω) 1 p (N : ℝ) (2 * Metric.diam Ω) x

variable {p q : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {μ : Measure (EuclideanSpace ℝ (Fin N))}

/-- Characterization of power-source renormalized $p$-Laplace solvability on $\Omega$. -/
@[grind =] theorem hasPowerSourceRenormalizedSol_iff :
    HasPowerSourceRenormalizedSol p q Ω μ ↔
      ∃ (ε : ℝ) (u : EuclideanSpace ℝ (Fin N) → EReal), 0 < ε ∧
        IntegrableOn (fun x ↦ (u x).toReal ^ q) Ω volume ∧
        (∀ᵐ x ∂(volume.restrict Ω), 0 ≤ u x ∧ u x < ⊤) ∧
        IsRenormalizedPLaplaceSol p Ω
          ((volume.withDensity fun x ↦ ENNReal.ofReal ((u x).toReal ^ q)).restrict Ω +
            ENNReal.ofReal ε • μ.restrict Ω) u := by rfl

/-- Characterization of the Bessel capacity domination condition on $\Omega$. -/
@[grind =] theorem satisfiesBesselCapacityCond_iff : SatisfiesBesselCapacityCond p q Ω μ ↔
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ E, IsCompact E → E ⊆ Ω →
      μ E ≤ ENNReal.ofReal C₁ * besselCapacity p (q / (q - p + 1)) E := by rfl

/-- Characterization of localized truncated Wolff potential testing on $\Omega$. -/
@[grind =] theorem satisfiesWolffTestingCond_iff : SatisfiesWolffTestingCond p q Ω μ ↔
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ x₀ r, 0 < r →
      ∫⁻ x in Metric.ball x₀ r,
        (TauCeti.truncatedWolffPotential (μ.restrict (Metric.ball x₀ r ∩ Ω)) 1 p (N : ℝ)
          (2 * Metric.diam Ω) x) ^ q ≤ ENNReal.ofReal C₂ * μ (Metric.ball x₀ r ∩ Ω) := by rfl

/-- Characterization of the iterated Wolff potential self-improvement condition on $\Omega$. -/
@[grind =] theorem satisfiesIteratedWolffCond_iff : SatisfiesIteratedWolffCond p q Ω μ ↔
    (∫⁻ y in Ω, (TauCeti.truncatedWolffPotential (μ.restrict Ω) 1 p (N : ℝ)
        (2 * Metric.diam Ω) y) ^ q) < ⊤ ∧
    ∃ C₃ : ℝ, 0 ≤ C₃ ∧ ∀ᵐ x ∂(volume.restrict Ω),
      TauCeti.truncatedWolffPotential
        ((volume.withDensity fun y ↦ (TauCeti.truncatedWolffPotential (μ.restrict Ω) 1 p (N : ℝ)
          (2 * Metric.diam Ω) y) ^ q).restrict Ω) 1 p (N : ℝ) (2 * Metric.diam Ω) x ≤
        ENNReal.ofReal C₃ *
          TauCeti.truncatedWolffPotential (μ.restrict Ω) 1 p (N : ℝ) (2 * Metric.diam Ω) x := by rfl

/-- Zero measure satisfies `HasPowerSourceRenormalizedSol` for $p > 0$ and $q > 0$. -/
theorem hasPowerSourceRenormalizedSol_zero (hp : 0 < p) (hq : 0 < q)
    (Ω : Set (EuclideanSpace ℝ (Fin N))) : HasPowerSourceRenormalizedSol p q Ω 0 :=
  ⟨1, 0, one_pos, by simp [Real.zero_rpow hq.ne'],
    Eventually.of_forall fun _ ↦ ⟨le_rfl, EReal.zero_lt_top⟩,
    (isRenormalizedPLaplaceSol_congr_restrict (by simp [Real.zero_rpow hq.ne'])).mpr
      (isRenormalizedPLaplaceSol_zero hp Ω)⟩

/-- Zero measure satisfies `SatisfiesBesselCapacityCond`. -/
theorem satisfiesBesselCapacityCond_zero (p q : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin N))) :
    SatisfiesBesselCapacityCond p q Ω 0 := ⟨0, le_rfl, fun _ _ _ ↦ by simp⟩

/-- Zero measure satisfies `SatisfiesWolffTestingCond` for $p > 1$ and $q > 0$. -/
theorem satisfiesWolffTestingCond_zero (hp : 1 < p) (hq : 0 < q)
    (Ω : Set (EuclideanSpace ℝ (Fin N))) : SatisfiesWolffTestingCond p q Ω 0 :=
  ⟨0, le_rfl, fun _ _ _ ↦ by
    simp [TauCeti.truncatedWolffPotential_zero 1 hp, ENNReal.zero_rpow_of_pos hq]⟩

/-- Zero measure satisfies `SatisfiesIteratedWolffCond` for $p > 1$ and $q > 0$. -/
theorem satisfiesIteratedWolffCond_zero (hp : 1 < p) (hq : 0 < q)
    (Ω : Set (EuclideanSpace ℝ (Fin N))) : SatisfiesIteratedWolffCond p q Ω 0 :=
  ⟨by simp [TauCeti.truncatedWolffPotential_zero 1 hp, ENNReal.zero_rpow_of_pos hq],
    0, le_rfl, Eventually.of_forall fun _ ↦ by
      simp [TauCeti.truncatedWolffPotential_zero 1 hp, ENNReal.zero_rpow_of_pos hq]⟩

/-- Every upper-bounded density $f \le M$ on $\Omega$ satisfies `SatisfiesBesselCapacityCond`
for $1 < p$ and $q > p - 1$. -/
theorem satisfiesBesselCapacityCond_withDensity_of_le {M : ℝ} (hp : 1 < p) (hq : p - 1 < q)
    (hM : 0 ≤ M) {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf : ∀ x ∈ Ω, f x ≤ M) :
    SatisfiesBesselCapacityCond p q Ω (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) := by
  have hs : 1 < q / (q - p + 1) := (one_lt_div (by linarith)).mpr (by linarith)
  obtain ⟨C, hC_nn, hC⟩ := exists_volume_le_mul_besselCapacity (N := N) (zero_le_one.trans hp.le) hs
  refine ⟨M * C, mul_nonneg hM hC_nn, fun E hE hEΩ ↦ ?_⟩
  calc (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) E
      = ∫⁻ x in E, ENNReal.ofReal (f x) := withDensity_apply _ hE.measurableSet
    _ ≤ ∫⁻ _ in E, ENNReal.ofReal M :=
        setLIntegral_mono' hE.measurableSet fun x hx ↦ ENNReal.ofReal_le_ofReal (hf x (hEΩ hx))
    _ = ENNReal.ofReal M * volume E := by rw [setLIntegral_const, mul_comm]
    _ ≤ ENNReal.ofReal M * (ENNReal.ofReal C * besselCapacity p (q / (q - p + 1)) E) :=
        mul_le_mul_of_nonneg_left (hC E hE.measurableSet) zero_le
    _ = ENNReal.ofReal (M * C) * besselCapacity p (q / (q - p + 1)) E := by
        rw [← mul_assoc, ENNReal.ofReal_mul hM]

private lemma three_mul_le_two_diam_ball [NeZero N] {R : ℝ} (hR : 0 < R) :
    3 * R ≤ 2 * Metric.diam (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R) := by
  let y : EuclideanSpace ℝ (Fin N) := ((3 / 4 : ℝ) * R) • EuclideanSpace.single ⟨0, NeZero.pos N⟩ 1
  have hy : ‖y‖ = (3 / 4 : ℝ) * R := by simp [y, norm_smul, abs_of_pos hR]
  have hd : dist y (-y) = (3 / 2 : ℝ) * R := by
    rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ, norm_smul, Real.norm_of_nonneg zero_le_two, hy]
    ring
  linarith [Metric.dist_le_diam_of_mem Metric.isBounded_ball
    (show y ∈ Metric.ball 0 R by simp [hy]; linarith)
    (show -y ∈ Metric.ball 0 R by simp [hy]; linarith)]

private lemma infDist_frontier_ball_eq [NeZero N] {R : ℝ} (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R) :
    Metric.infDist x (frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R)) = R - ‖x‖ := by
  have hx_lt : ‖x‖ < R := by simpa using hx
  let e : EuclideanSpace ℝ (Fin N) :=
    if x = 0 then EuclideanSpace.single ⟨0, NeZero.pos N⟩ 1 else ‖x‖⁻¹ • x
  have ⟨he_n, hxe⟩ : ‖e‖ = 1 ∧ ‖x‖ • e = x := by
    dsimp only [e]; split_ifs with hx0
    · simp [hx0]
    · exact ⟨by rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)],
        by rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx0), one_smul]⟩
  have hz_fr : R • e ∈ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R) := by
    rw [frontier_ball 0 hR.ne', Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos hR, he_n, mul_one]
  refine le_antisymm ((Metric.infDist_le_dist_of_mem hz_fr).trans_eq ?_)
    ((Metric.le_infDist ⟨R • e, hz_fr⟩).mpr fun z hz ↦ ?_)
  · have hsub : x - R • e = (‖x‖ - R) • e := by rw [← hxe, ← sub_smul, hxe]
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, he_n, mul_one, abs_of_neg (by linarith)]
    ring
  · rw [frontier_ball 0 hR.ne', Metric.mem_sphere, dist_zero_right] at hz
    rw [dist_eq_norm, norm_sub_rev]
    linarith [(by simpa using norm_add_le (z - x) x : ‖z‖ ≤ ‖z - x‖ + ‖x‖)]

private lemma le_truncatedWolffPotential_two_of_forall_Ioo (hN : 1 ≤ N) {m a b T : ℝ}
    (hm : 0 ≤ m) (ha : 0 < a) (hab : a ≤ b) (hbT : b ≤ T) {ν : Measure (EuclideanSpace ℝ (Fin N))}
    {x : EuclideanSpace ℝ (Fin N)} (hge : ∀ t ∈ Ioo a b, ENNReal.ofReal m ≤ ν (Metric.ball x t)) :
    ENNReal.ofReal ((b - a) * (m / b ^ (N - 1))) ≤
      TauCeti.truncatedWolffPotential ν 1 2 (N : ℝ) T x := by
  rw [TauCeti.truncatedWolffPotential_def]
  refine le_trans ?_ (lintegral_mono_set (s := Ioo a b) fun _ ht ↦
    ⟨ha.trans ht.1, (ht.2.trans_le hbT).le⟩)
  have hb : 0 < b := ha.trans_le hab
  have hc : ∫⁻ _ in Ioo a b, ENNReal.ofReal (m / b ^ (N - 1)) =
      ENNReal.ofReal ((b - a) * (m / b ^ (N - 1))) := by
    rw [setLIntegral_const, Real.volume_Ioo, ← ENNReal.ofReal_mul (by positivity), mul_comm]
  rw [← hc]
  refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
  have ht_pos : 0 < t := ha.trans ht.1
  rw [TauCeti.wolffIntegrand_def, show (1 : ℝ) / (2 - 1) = 1 by ring, ENNReal.rpow_one]
  calc ENNReal.ofReal (m / b ^ (N - 1))
      ≤ ENNReal.ofReal (m / t ^ (N - 1)) := ENNReal.ofReal_le_ofReal
        (div_le_div_of_nonneg_left hm (pow_pos ht_pos _) (pow_le_pow_left₀ ht_pos.le ht.2.le _))
    _ = ENNReal.ofReal m * ENNReal.ofReal (t ^ (1 * 2 - (N : ℝ))) / ENNReal.ofReal t := by
        rw [← ENNReal.ofReal_mul hm, ← ENNReal.ofReal_div_of_pos ht_pos]
        congr 1; rw [mul_div_assoc, div_eq_mul_inv, div_eq_mul_inv]; congr 1
        rw [← Real.rpow_neg_one t, ← Real.rpow_add ht_pos,
          show 1 * 2 - (N : ℝ) + -1 = -(((N - 1 : ℕ) : ℝ)) by
            rw [Nat.cast_sub hN, Nat.cast_one]; ring,
          Real.rpow_neg ht_pos.le, Real.rpow_natCast]
    _ ≤ ν (Metric.ball x t) * ENNReal.ofReal (t ^ (1 * 2 - (N : ℝ))) / ENNReal.ofReal t := by
        gcongr; exact hge t ht

private lemma volume_euclidean_ball_eq [NeZero N] {r : ℝ} (hr : 0 ≤ r)
    (x : EuclideanSpace ℝ (Fin N)) :
    volume (Metric.ball x r) =
      ENNReal.ofReal (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) * r ^ N) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) :=
    ⟨0, EuclideanSpace.single ⟨0, NeZero.pos N⟩ 1,
      fun h ↦ by simpa using congrArg (· ⟨0, NeZero.pos N⟩) h⟩
  have hd : finrank ℝ (EuclideanSpace ℝ (Fin N)) = N := by simp
  rw [Measure.addHaar_ball volume x hr, hd,
    ← ofReal_measureReal (measure_ball_lt_top (x := (0 : EuclideanSpace ℝ (Fin N))) (r := 1)).ne,
    ← ENNReal.ofReal_mul (pow_nonneg hr N), mul_comm]

private lemma exists_radius_wolff_pow_four_dirac_gt (C : ℝ) (hC : 0 ≤ C) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 2 ∧
      ∀ S : Set (EuclideanSpace ℝ (Fin 3)), MeasurableSet S → (0 : EuclideanSpace ℝ (Fin 3)) ∈ S →
        ENNReal.ofReal (C + 1) ≤ ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r,
          (TauCeti.truncatedWolffPotential ((Measure.dirac 0).restrict S) 1 2 ((3 : ℕ) : ℝ)
            (2 * Metric.diam (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)) x) ^ (4 : ℝ) := by
  set v₁ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)
  have hv₁ : 0 < v₁ := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin 3)) one_pos).ne'
    measure_ball_lt_top.ne
  set r := min (1 / 2) (v₁ / (256 * (C + 1)))
  have hr_pos : 0 < r := lt_min (by norm_num) (by positivity)
  have hr_half : r ≤ 1 / 2 := min_le_left _ _
  refine ⟨r, hr_pos, hr_half, fun S hS h0S ↦ ?_⟩
  set T : ℝ := 2 * Metric.diam (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)
  have hT_ge : 3 ≤ T := (mul_one (3 : ℝ)).symm.trans_le (three_mul_le_two_diam_ball one_pos)
  set ν := (Measure.dirac (0 : EuclideanSpace ℝ (Fin 3))).restrict S
  have hmr := (le_div_iff₀ (by positivity : 0 < 256 * (C + 1))).mp
    (min_le_right (1 / 2) (v₁ / (256 * (C + 1))))
  have hC1_le : C + 1 ≤ v₁ / (256 * r) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hpt : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r,
      ENNReal.ofReal (((4 * r)⁻¹) ^ 4) ≤
        (TauCeti.truncatedWolffPotential ν 1 2 ((3 : ℕ) : ℝ) T x) ^ (4 : ℝ) := fun x hx ↦ by
    have h1 : ENNReal.ofReal ((4 * r)⁻¹) ≤
        TauCeti.truncatedWolffPotential ν 1 2 ((3 : ℕ) : ℝ) T x := by
      refine le_trans (le_of_eq (congrArg ENNReal.ofReal (by field_simp [hr_pos.ne']; ring :
          (4 * r)⁻¹ = (2 * r - r) * (1 / (2 * r) ^ (3 - 1)))))
        (le_truncatedWolffPotential_two_of_forall_Ioo (N := 3) (by decide) zero_le_one hr_pos
          (by linarith) (by linarith) fun t ht ↦ ?_)
      have h0_in : (0 : EuclideanSpace ℝ (Fin 3)) ∈ Metric.ball x t ∩ S := ⟨by
        rw [Metric.mem_ball, dist_zero_left]; linarith [(by simpa using hx : ‖x‖ < r), ht.1], h0S⟩
      rw [ENNReal.ofReal_one, Measure.restrict_apply measurableSet_ball,
        Measure.dirac_apply' 0 (measurableSet_ball.inter hS), indicator_of_mem h0_in, Pi.one_apply]
    rw [ENNReal.ofReal_pow (by positivity), ← ENNReal.rpow_ofNat]
    exact ENNReal.rpow_le_rpow h1 (by norm_num)
  calc ENNReal.ofReal (C + 1) ≤ ENNReal.ofReal (v₁ / (256 * r)) := ENNReal.ofReal_le_ofReal hC1_le
    _ = ENNReal.ofReal (((4 * r)⁻¹) ^ 4) *
          volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r) := by
        rw [volume_euclidean_ball_eq hr_pos.le, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; field_simp [hr_pos.ne']; ring
    _ = ∫⁻ _ in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r,
          ENNReal.ofReal (((4 * r)⁻¹) ^ 4) := by rw [setLIntegral_const, mul_comm]
    _ ≤ ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r,
          (TauCeti.truncatedWolffPotential ν 1 2 ((3 : ℕ) : ℝ) T x) ^ (4 : ℝ) :=
        setLIntegral_mono' measurableSet_ball hpt

/-- The unit Dirac mass $\delta_0$ on $B_1(0) \subseteq \mathbb{R}^3$ fails localized Wolff
testing at $(p, q) = (2, 4)$. -/
theorem not_satisfiesWolffTestingCond_dirac_ball :
    ¬ SatisfiesWolffTestingCond (N := 3) 2 4
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) (Measure.dirac 0) := by
  rintro ⟨C₂, hC₂_nn, hC₂⟩
  obtain ⟨r, hr_pos, _, hr_lb⟩ := exists_radius_wolff_pow_four_dirac_gt C₂ hC₂_nn
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 3)) ∈ Metric.ball 0 r ∩ Metric.ball 0 1 :=
    ⟨Metric.mem_ball_self hr_pos, Metric.mem_ball_self one_pos⟩
  have htest := hC₂ 0 r hr_pos
  rw [Measure.dirac_apply' 0 (measurableSet_ball.inter measurableSet_ball), indicator_of_mem h0_mem,
    Pi.one_apply, mul_one] at htest
  linarith [(ENNReal.ofReal_le_ofReal_iff hC₂_nn).mp
    ((hr_lb _ (measurableSet_ball.inter measurableSet_ball) h0_mem).trans htest)]

/-- The unit Dirac mass $\delta_0$ on $B_1(0) \subseteq \mathbb{R}^3$ fails the iterated Wolff
condition at $(p, q) = (2, 4)$. -/
theorem not_satisfiesIteratedWolffCond_dirac_ball :
    ¬ SatisfiesIteratedWolffCond (N := 3) 2 4
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) (Measure.dirac 0) := by
  rintro ⟨hfin, _⟩
  set B₁ : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 1
  set M : ℝ := (∫⁻ y in B₁, (TauCeti.truncatedWolffPotential ((Measure.dirac 0).restrict B₁)
    1 2 ((3 : ℕ) : ℝ) (2 * Metric.diam B₁) y) ^ (4 : ℝ)).toReal
  obtain ⟨r, _, hr_half, hr_lb⟩ := exists_radius_wolff_pow_four_dirac_gt M ENNReal.toReal_nonneg
  have hle := (hr_lb B₁ measurableSet_ball (Metric.mem_ball_self one_pos)).trans
    ((lintegral_mono_set (Metric.ball_subset_ball (hr_half.trans (by norm_num)))).trans_eq
      (ENNReal.ofReal_toReal hfin.ne).symm)
  linarith [(ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hle]

/-- An infinite point mass $(+\infty) \cdot \delta_{x_0}$ ($x_0 \in \Omega$) fails power-source
renormalized solvability. -/
theorem not_hasPowerSourceRenormalizedSol_top_dirac (p q : ℝ) {x₀ : EuclideanSpace ℝ (Fin N)}
    (hx₀ : x₀ ∈ Ω) : ¬ HasPowerSourceRenormalizedSol p q Ω ((⊤ : ℝ≥0∞) • Measure.dirac x₀) := by
  rintro ⟨ε, _, hε, _, _, hsol⟩
  rcases isRenormalizedPLaplaceSol_iff.mp hsol with ⟨μ₀, μs, _, _, hd, _⟩
  have hd' := isCapacityDecomp_iff.mp hd
  have : IsFiniteMeasure (μ₀.restrict Ω) := hd'.2.1
  have : IsFiniteMeasure (μs.restrict Ω) := hd'.2.2.1
  have hlt : (μ₀.restrict Ω + μs.restrict Ω) {x₀} < ⊤ := measure_lt_top _ _
  rw [← hd'.1] at hlt
  refine hlt.ne ?_
  simp only [Measure.restrict_apply (measurableSet_singleton x₀),
    inter_eq_self_of_subset_left (singleton_subset_iff.mpr hx₀), add_apply, smul_apply,
    Measure.dirac_apply' x₀ (measurableSet_singleton x₀), indicator_of_mem (mem_singleton x₀),
    Pi.one_apply, smul_eq_mul, mul_one, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hε).ne', add_top]

/-- An infinite point mass $(+\infty) \cdot \delta_{x_0}$ ($x_0 \in \Omega$) fails Bessel capacity
domination. -/
theorem not_satisfiesBesselCapacityCond_top_dirac (p q : ℝ) {x₀ : EuclideanSpace ℝ (Fin N)}
    (hx₀ : x₀ ∈ Ω) : ¬ SatisfiesBesselCapacityCond p q Ω ((⊤ : ℝ≥0∞) • Measure.dirac x₀) := by
  rintro ⟨C₁, _, hC₁⟩
  have hle := hC₁ {x₀} isCompact_singleton (singleton_subset_iff.mpr hx₀)
  rw [smul_apply, Measure.dirac_apply' x₀ (measurableSet_singleton x₀),
    indicator_of_mem (mem_singleton x₀), Pi.one_apply, smul_eq_mul, mul_one, top_le_iff] at hle
  exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (besselCapacity_lt_top_of_isCompact p (q / (q - p + 1)) isCompact_singleton)).ne hle

/-- Unconditional bilateral $(1, 2)$-Wolff estimate for the radial torsion profile
$x \mapsto \max(0, R^2 - \|x\|^2)$ on $B_R(0) \subseteq \mathbb{R}^N$ ($N \ge 2$). -/
theorem radialTorsion_bilateral_truncatedWolffPotential (hN : 2 ≤ N) :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ R : ℝ, 0 < R → ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R,
      (ENNReal.ofReal K₀⁻¹ * TauCeti.truncatedWolffPotential
        (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R)) 1 2 (N : ℝ)
        (Metric.infDist x (frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R)) / 3) x).toEReal
        ≤ ((max (0 : ℝ) (R ^ 2 - ‖x‖ ^ 2) : ℝ) : EReal) ∧
      ((max (0 : ℝ) (R ^ 2 - ‖x‖ ^ 2) : ℝ) : EReal) ≤
        (ENNReal.ofReal K₀ * TauCeti.truncatedWolffPotential
          (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R)) 1 2 (N : ℝ)
          (2 * Metric.diam (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R)) x).toEReal := by
  have : NeZero N := ⟨by omega⟩
  set v₁ : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1)
  have hv₁ : 0 < v₁ := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin N)) one_pos).ne'
    measure_ball_lt_top.ne
  set K₀ : ℝ := max (v₁ / 18) ((3 : ℝ) ^ (N - 1) / v₁) + 1
  have hK₀ : 0 < K₀ := by positivity
  refine ⟨K₀, hK₀, fun R hR x hx ↦ ?_⟩
  set B₀ : Set (EuclideanSpace ℝ (Fin N)) := Metric.ball 0 R
  set μR : Measure (EuclideanSpace ℝ (Fin N)) := volume.restrict B₀
  have hx_lt : ‖x‖ < R := by simpa [B₀] using hx
  have htor_nn : 0 ≤ max (0 : ℝ) (R ^ 2 - ‖x‖ ^ 2) := le_max_left _ _
  rw [show ((max (0 : ℝ) (R ^ 2 - ‖x‖ ^ 2) : ℝ) : EReal) =
      (ENNReal.ofReal (max (0 : ℝ) (R ^ 2 - ‖x‖ ^ 2))).toEReal by
    rw [EReal.coe_ennreal_ofReal, max_eq_left htor_nn]]
  refine ⟨EReal.coe_ennreal_le_coe_ennreal_iff.mpr ?_, EReal.coe_ennreal_le_coe_ennreal_iff.mpr ?_⟩
  · set d₃ : ℝ := Metric.infDist x (frontier B₀) / 3
    have hd₃_eq : d₃ = (R - ‖x‖) / 3 := congrArg (· / 3) (infDist_frontier_ball_eq hR hx)
    have hd₃_pos : 0 < d₃ := hd₃_eq ▸ div_pos (sub_pos.mpr hx_lt) (by norm_num)
    have hwolff_eq : TauCeti.truncatedWolffPotential μR 1 2 (N : ℝ) d₃ x =
        ENNReal.ofReal (v₁ * (d₃ ^ 2 / 2)) := by
      rw [TauCeti.truncatedWolffPotential_def, setLIntegral_congr Ioo_ae_eq_Ioc.symm]
      have hcongr : ∫⁻ t in Ioo 0 d₃, TauCeti.wolffIntegrand μR 1 2 (N : ℝ) x t =
          ENNReal.ofReal v₁ * ∫⁻ t in Ioo 0 d₃, ENNReal.ofReal (t ^ (1 : ℕ)) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
        have hsub : Metric.ball x t ⊆ B₀ := fun y hy ↦ by
          rw [Metric.mem_ball, dist_eq_norm] at hy; rw [Metric.mem_ball, dist_zero_right]
          linarith [(by simpa using norm_add_le (y - x) x : ‖y‖ ≤ ‖y - x‖ + ‖x‖), ht.2, hd₃_eq]
        rw [TauCeti.wolffIntegrand_def, show (1 : ℝ) / (2 - 1) = 1 by ring, ENNReal.rpow_one,
          Measure.restrict_apply measurableSet_ball, inter_eq_left.mpr hsub,
          volume_euclidean_ball_eq ht.1.le x,
          ← ENNReal.ofReal_mul (mul_nonneg hv₁.le (pow_nonneg ht.1.le N)),
          ← ENNReal.ofReal_div_of_pos ht.1, ← ENNReal.ofReal_mul hv₁.le]
        congr 1; rw [pow_one, mul_assoc, mul_div_assoc]; congr 1
        rw [div_eq_mul_inv, mul_assoc, ← Real.rpow_neg_one t, ← Real.rpow_add ht.1,
          ← Real.rpow_natCast t N, ← Real.rpow_add ht.1,
          show (N : ℝ) + (1 * 2 - (N : ℝ) + -1) = 1 by ring, Real.rpow_one]
      rw [hcongr, TauCeti.lintegral_ofReal_pow_Ioo 1 hd₃_pos.le, ← ENNReal.ofReal_mul hv₁.le]
      norm_num
    rw [hwolff_eq, ← ENNReal.ofReal_mul (inv_nonneg.mpr hK₀.le)]
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left ?_
      (inv_nonneg.mpr hK₀.le)).trans_eq (inv_mul_cancel_left₀ hK₀.ne' _))
    have hdiff : (R - ‖x‖) ^ 2 ≤ max (0 : ℝ) (R ^ 2 - ‖x‖ ^ 2) :=
      (by nlinarith [norm_nonneg x] : (R - ‖x‖) ^ 2 ≤ R ^ 2 - ‖x‖ ^ 2).trans (le_max_right _ _)
    have hK₀_ge : v₁ / 18 ≤ K₀ := (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
    rw [hd₃_eq]
    calc v₁ * (((R - ‖x‖) / 3) ^ 2 / 2) = (v₁ / 18) * (R - ‖x‖) ^ 2 := by ring
      _ ≤ (v₁ / 18) * max (0 : ℝ) (R ^ 2 - ‖x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hdiff (by positivity)
      _ ≤ K₀ * max (0 : ℝ) (R ^ 2 - ‖x‖ ^ 2) := mul_le_mul_of_nonneg_right hK₀_ge htor_nn
  · set c₀ : ℝ := v₁ / (3 : ℝ) ^ (N - 1)
    have hc₀ : 0 < c₀ := by positivity
    have hwolff_ge : ENNReal.ofReal (c₀ * R ^ 2) ≤
        TauCeti.truncatedWolffPotential μR 1 2 (N : ℝ) (2 * Metric.diam B₀) x := by
      refine le_trans (le_of_eq (congrArg ENNReal.ofReal ?_))
        (le_truncatedWolffPotential_two_of_forall_Ioo (by omega) (m := v₁ * R ^ N) (a := 2 * R)
          (b := 3 * R) (by positivity) (by positivity) (by linarith)
          (three_mul_le_two_diam_ball (N := N) hR) (ν := μR) (x := x) fun t ht ↦ ?_)
      · rw [mul_pow, show R ^ N = R * R ^ (N - 1) by
          conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ N by omega), pow_succ, mul_comm]]
        dsimp only [c₀]; field_simp [hR.ne']; ring
      · have hsub : B₀ ⊆ Metric.ball x t := fun z hz ↦ by
          rw [Metric.mem_ball, dist_zero_right] at hz; rw [Metric.mem_ball, dist_eq_norm]
          linarith [norm_sub_le z x, ht.1]
        rw [Measure.restrict_apply measurableSet_ball, inter_eq_right.mpr hsub,
          volume_euclidean_ball_eq hR.le 0]
    have htor_le : max (0 : ℝ) (R ^ 2 - ‖x‖ ^ 2) ≤ R ^ 2 :=
      max_le (sq_nonneg R) (sub_le_self _ (sq_nonneg ‖x‖))
    have hK₀_c₀ : 1 ≤ K₀ * c₀ := (inv_mul_cancel₀ hc₀.ne').symm.trans_le
      (mul_le_mul_of_nonneg_right ((inv_div _ _).trans_le ((le_max_right _ _).trans
        (le_add_of_nonneg_right zero_le_one))) hc₀.le)
    exact ((ENNReal.ofReal_le_ofReal (by nlinarith only [htor_le, hK₀_c₀, sq_nonneg R])).trans_eq
      (ENNReal.ofReal_mul hK₀.le)).trans (mul_le_mul_of_nonneg_left hwolff_ge zero_le)

end BesselAndWolff

end TauCeti.PDE
