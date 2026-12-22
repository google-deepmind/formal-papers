/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

module

public import PaperLib.Probability.BrownianMotion.BesselProcess
public import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
public import PaperLib.Probability.StochasticCalculus.QuadraticVariation.Bracket
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LevyCharacterization.Basic
import PaperLib.Probability.StochasticIntegration.Elementary
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Probability.BrownianMotion.Martingale
import TauCeti.Probability.Finance.SimpleStrategy.Approximation
import TauCeti.Probability.Moments.Covariance.Basic
import TauCeti.Probability.Moments.Covariance.InfiniteMeasure

/-!
# Correlated Planar Brownian Motion and Orthogonal Decorrelation

Develops the theory (under standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`) of
`ρ`-correlated planar Brownian motions for `ρ ∈ [-1, 1]`, orthogonal decorrelation via Paul Lévy's
characterization, Itô integral cross-covariation, and predictable indicator Lévy switching:

1. **Correlated planar Brownian motion**: `PaperLib.ProbabilityTheory.IsCorrelatedPreBrownian`,
   `PaperLib.ProbabilityTheory.IsCorrelatedBrownian`, and
   `PaperLib.ProbabilityTheory.IsFilteredCorrelatedBrownian`, with covariance extraction, symmetry,
   sign reversal, independent embedding (`ρ = 0`), and `ρ = ±1` identification.
2. **Cholesky construction and orthogonal decorrelation**:
   `PaperLib.ProbabilityTheory.correlatedBMCoord`,
   `PaperLib.ProbabilityTheory.decorrelatedBMCoord`, Paul Lévy decorrelation, linear-combination
   invariance, and orthogonal rotation invariance
   (`PaperLib.ProbabilityTheory.IsFilteredCorrelatedBrownian.orthRotate_of_zero`).
3. **Itô integral cross-covariation and Lévy switching**: driver congruence and linearity, the
   compensated product martingale for correlated Itô integrals, and predictable `{0, 1}`-valued
   Lévy switching (`PaperLib.ProbabilityTheory.switchedCorrelatedBM`).
4. **Canonical glued Wiener realizations and sharpness**: existence of nontrivial filtered
   `ρ`-correlated Brownian pairs on `piGluedWienerMeasure (Fin 2)` and sharpness at `ρ = 1` for
   independent coordinates.

## Main declarations

- `PaperLib.ProbabilityTheory.IsCorrelatedPreBrownian`,
  `PaperLib.ProbabilityTheory.IsCorrelatedBrownian`,
  `PaperLib.ProbabilityTheory.IsFilteredCorrelatedBrownian`,
  `PaperLib.ProbabilityTheory.IsFilteredCorrelatedBrownian.cov_eq`,
  `PaperLib.ProbabilityTheory.IsCorrelatedPreBrownian.ae_eq_of_one`,
  `PaperLib.ProbabilityTheory.IsBrownianVector.isCorrelatedBrownian_zero`,
  `PaperLib.ProbabilityTheory.IsFilteredIndepPreBrownian.isFilteredCorrelatedBrownian_zero`.
- `PaperLib.ProbabilityTheory.correlatedBMCoord`,
  `PaperLib.ProbabilityTheory.decorrelatedBMCoord`,
  `PaperLib.ProbabilityTheory.IsFilteredCorrelatedBrownian.isBrownianReal_decorrelatedBMCoord`,
  `PaperLib.ProbabilityTheory.IsFilteredCorrelatedBrownian.linearComb_of_zero`,
  `PaperLib.ProbabilityTheory.IsFilteredCorrelatedBrownian.orthRotate_of_zero`.
- `PaperLib.ProbabilityTheory.itoIntegral_linearComb_driver_indist`,
  `PaperLib.ProbabilityTheory.IsFilteredCorrelatedBrownian.martingale_itoIntegral_mul_of_zero`,
  `PaperLib.ProbabilityTheory.switchedCorrelatedBM`,
  `PaperLib.ProbabilityTheory.isFilteredCorrelatedBrownian_switchedCorrelatedBM`.
- `PaperLib.ProbabilityTheory.exists_nontrivial_isFilteredCorrelatedBrownian`,
  `PaperLib.ProbabilityTheory.not_isCorrelatedPreBrownian_one_piGluedWiener`.

## References

- D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, 3rd ed., Grundlehren der
  mathematischen Wissenschaften 293, Springer, Berlin, 1999,
  DOI `10.1007/978-3-662-06400-9`.
- I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd ed., Graduate
  Texts in Mathematics 113, Springer, New York, 1998, DOI `10.1007/978-1-4612-0949-2`.
- O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Probability Theory and Stochastic
  Modelling 99, Springer Nature Switzerland, Cham, 2021, DOI `10.1007/978-3-030-61871-1`,
  ISBN `978-3-030-61871-1`.
* Jacopo Borga, *The skew Brownian permuton: a new universality class for random constrained
  permutations*, arXiv:2112.00156 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Finance
  TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Correlated Planar Brownian Motion -/

section CorrelatedDefs

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- `IsCorrelatedPreBrownian ρ X Y P`: `ρ ∈ [-1, 1]`, `P` a probability measure, `X, Y`
pre-Brownian, `(X, Y)` jointly Gaussian, and `cov[X t, Y s; P] = ρ * min t s`. -/
@[expose]
def IsCorrelatedPreBrownian (ρ : ℝ) (X Y : ℝ≥0 → Ω → ℝ) (P : Measure Ω := by volume_tac) : Prop :=
  ρ ∈ Set.Icc (-1 : ℝ) 1 ∧ IsProbabilityMeasure P ∧ IsPreBrownianReal X P ∧
    IsPreBrownianReal Y P ∧
    IsGaussianProcess (fun p : Bool × ℝ≥0 ↦ bif p.1 then X p.2 else Y p.2) P ∧
    ∀ t s : ℝ≥0, cov[X t, Y s; P] = ρ * min (t : ℝ) (s : ℝ)

/-- Definitional `↔` characterization of `IsCorrelatedPreBrownian`. -/
@[grind =]
theorem isCorrelatedPreBrownian_iff {ρ : ℝ} {X Y : ℝ≥0 → Ω → ℝ} {P : Measure Ω} :
    IsCorrelatedPreBrownian ρ X Y P ↔ ρ ∈ Set.Icc (-1 : ℝ) 1 ∧ IsProbabilityMeasure P ∧
      IsPreBrownianReal X P ∧ IsPreBrownianReal Y P ∧
      IsGaussianProcess (fun p : Bool × ℝ≥0 ↦ bif p.1 then X p.2 else Y p.2) P ∧
      ∀ t s : ℝ≥0, cov[X t, Y s; P] = ρ * min (t : ℝ) (s : ℝ) := Iff.rfl

/-- `IsCorrelatedBrownian ρ X Y P`: `IsCorrelatedPreBrownian` with a.s. continuous paths. -/
@[expose]
def IsCorrelatedBrownian (ρ : ℝ) (X Y : ℝ≥0 → Ω → ℝ) (P : Measure Ω := by volume_tac) : Prop :=
  IsCorrelatedPreBrownian ρ X Y P ∧ (∀ᵐ ω ∂P, Continuous (X · ω)) ∧ (∀ᵐ ω ∂P, Continuous (Y · ω))

/-- Definitional `↔` characterization of `IsCorrelatedBrownian`. -/
@[grind =]
theorem isCorrelatedBrownian_iff {ρ : ℝ} {X Y : ℝ≥0 → Ω → ℝ} {P : Measure Ω} :
    IsCorrelatedBrownian ρ X Y P ↔ IsCorrelatedPreBrownian ρ X Y P ∧
      (∀ᵐ ω ∂P, Continuous (X · ω)) ∧ (∀ᵐ ω ∂P, Continuous (Y · ω)) := Iff.rfl

/-- `IsFilteredCorrelatedBrownian ℱ ρ X Y P`: `ρ ∈ [-1, 1]`, `X, Y` `ℱ`-filtered Brownian motions
with a.s. continuous paths, and `t ↦ X t * Y t - ρ * t` an `ℱ`-martingale under `P`. -/
@[expose]
def IsFilteredCorrelatedBrownian (ℱ : Filtration ℝ≥0 mΩ) (ρ : ℝ) (X Y : ℝ≥0 → Ω → ℝ)
    (P : Measure Ω := by volume_tac) : Prop :=
  ρ ∈ Set.Icc (-1 : ℝ) 1 ∧ IsProbabilityMeasure P ∧ IsFilteredPreBrownianReal ℱ X P ∧
    IsFilteredPreBrownianReal ℱ Y P ∧ (∀ᵐ ω ∂P, Continuous (X · ω)) ∧
    (∀ᵐ ω ∂P, Continuous (Y · ω)) ∧ Martingale (fun t ω ↦ X t ω * Y t ω - ρ * (t : ℝ)) ℱ P

/-- Definitional `↔` characterization of `IsFilteredCorrelatedBrownian`. -/
@[grind =]
theorem isFilteredCorrelatedBrownian_iff {ℱ : Filtration ℝ≥0 mΩ} {ρ : ℝ}
    {X Y : ℝ≥0 → Ω → ℝ} {P : Measure Ω} :
    IsFilteredCorrelatedBrownian ℱ ρ X Y P ↔ ρ ∈ Set.Icc (-1 : ℝ) 1 ∧ IsProbabilityMeasure P ∧
      IsFilteredPreBrownianReal ℱ X P ∧ IsFilteredPreBrownianReal ℱ Y P ∧
      (∀ᵐ ω ∂P, Continuous (X · ω)) ∧ (∀ᵐ ω ∂P, Continuous (Y · ω)) ∧
      Martingale (fun t ω ↦ X t ω * Y t ω - ρ * (t : ℝ)) ℱ P := Iff.rfl

end CorrelatedDefs

section CorrelatedAPI

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {ρ : ℝ} {X Y : ℝ≥0 → Ω → ℝ}
/-- Extract `ρ ∈ [-1, 1]` from `IsCorrelatedPreBrownian`. -/
theorem IsCorrelatedPreBrownian.mem_Icc (h : IsCorrelatedPreBrownian ρ X Y P) :
    ρ ∈ Set.Icc (-1 : ℝ) 1 := h.1

/-- Extract `IsProbabilityMeasure P` from `IsCorrelatedPreBrownian`. -/
protected theorem IsCorrelatedPreBrownian.isProbabilityMeasure
    (h : IsCorrelatedPreBrownian ρ X Y P) : IsProbabilityMeasure P := h.2.1

/-- Extract `IsPreBrownianReal X P` from `IsCorrelatedPreBrownian`. -/
theorem IsCorrelatedPreBrownian.isPreBrownianReal_fst (h : IsCorrelatedPreBrownian ρ X Y P) :
    IsPreBrownianReal X P := h.2.2.1

/-- Extract `IsPreBrownianReal Y P` from `IsCorrelatedPreBrownian`. -/
theorem IsCorrelatedPreBrownian.isPreBrownianReal_snd (h : IsCorrelatedPreBrownian ρ X Y P) :
    IsPreBrownianReal Y P := h.2.2.2.1

/-- Extract joint Gaussianity from `IsCorrelatedPreBrownian`. -/
theorem IsCorrelatedPreBrownian.isGaussianProcess (h : IsCorrelatedPreBrownian ρ X Y P) :
    IsGaussianProcess (fun p : Bool × ℝ≥0 ↦ bif p.1 then X p.2 else Y p.2) P := h.2.2.2.2.1

/-- Extract `cov[X t, Y s; P] = ρ * min t s` from `IsCorrelatedPreBrownian`. -/
theorem IsCorrelatedPreBrownian.cov_eq (h : IsCorrelatedPreBrownian ρ X Y P) (t s : ℝ≥0) :
    cov[X t, Y s; P] = ρ * min (t : ℝ) (s : ℝ) := h.2.2.2.2.2 t s

/-- Symmetry of `IsCorrelatedPreBrownian`. -/
theorem IsCorrelatedPreBrownian.symm (h : IsCorrelatedPreBrownian ρ X Y P) :
    IsCorrelatedPreBrownian ρ Y X P :=
  ⟨h.mem_Icc, h.isProbabilityMeasure, h.isPreBrownianReal_snd, h.isPreBrownianReal_fst,
    (h.isGaussianProcess.comp_right fun p : Bool × ℝ≥0 ↦ (!p.1, p.2)).congr fun p ↦
      Eventually.of_forall fun _ ↦ by cases h1 : p.1 <;> simp [h1],
    fun t s ↦ by rw [covariance_comm, h.cov_eq s t, min_comm]⟩

/-- Negating the second coordinate negates the correlation in `IsCorrelatedPreBrownian`. -/
theorem IsCorrelatedPreBrownian.neg_right (h : IsCorrelatedPreBrownian ρ X Y P) :
    IsCorrelatedPreBrownian (-ρ) X (-Y) P := by
  refine ⟨⟨neg_le_neg h.mem_Icc.2, neg_le.mp h.mem_Icc.1⟩, h.isProbabilityMeasure,
    h.isPreBrownianReal_fst, h.isPreBrownianReal_snd.neg, ?_, fun t s ↦ ?_⟩
  · refine h.isGaussianProcess.of_isGaussianProcess fun p ↦ ?_
    let L : (↥({p} : Finset (Bool × ℝ≥0)) → ℝ) →ₗ[ℝ] ℝ :=
      { toFun z := if p.1 then z ⟨p, mem_singleton_self p⟩ else -z ⟨p, mem_singleton_self p⟩
        map_add' _ _ := by cases p.1 <;> simp [Pi.add_apply]; ring
        map_smul' _ _ := by cases p.1 <;> simp [Pi.smul_apply] }
    exact ⟨{p}, L.toContinuousLinearMap, fun _ ↦ by cases h1 : p.1 <;> simp [L, h1]⟩
  · rw [show (-Y) s = -(Y s) from rfl, covariance_neg_right, h.cov_eq t s]; ring

/-- Negating the first coordinate negates the correlation in `IsCorrelatedPreBrownian`. -/
theorem IsCorrelatedPreBrownian.neg_left (h : IsCorrelatedPreBrownian ρ X Y P) :
    IsCorrelatedPreBrownian (-ρ) (-X) Y P := h.symm.neg_right.symm

/-- Fixed-time almost-sure congruence for `IsCorrelatedPreBrownian`. -/
theorem IsCorrelatedPreBrownian.congr {X' Y' : ℝ≥0 → Ω → ℝ}
    (h : IsCorrelatedPreBrownian ρ X Y P) (hX : ∀ t, X t =ᵐ[P] X' t)
    (hY : ∀ t, Y t =ᵐ[P] Y' t) : IsCorrelatedPreBrownian ρ X' Y' P :=
  ⟨h.mem_Icc, h.isProbabilityMeasure, h.isPreBrownianReal_fst.congr hX,
    h.isPreBrownianReal_snd.congr hY,
    h.isGaussianProcess.congr fun p ↦ by
      cases p.1 with | false => exact hY p.2 | true => exact hX p.2,
    fun t s ↦ by rw [← TauCeti.covariance_congr_ae (hX t) (hY s), h.cov_eq t s]⟩

private lemma ae_eq_of_cov_eq_self [IsProbabilityMeasure P]
    (hX : IsPreBrownianReal X P) (hY : IsPreBrownianReal Y P) (t : ℝ≥0)
    (hcov : cov[X t, Y t; P] = (t : ℝ)) : X t =ᵐ[P] Y t := by
  have hX2 : MemLp (X t) 2 P := hX.memLp_eval t (by simp)
  have hY2 : MemLp (Y t) 2 P := hY.memLp_eval t (by simp)
  have hXY2 := hX2.sub hY2
  have hmean : ∫ ω, (X t - Y t) ω ∂P = 0 := by
    have hm := integral_sub (hX2.integrable one_le_two) (hY2.integrable one_le_two)
    rw [hX.integral_eval, hY.integral_eval, sub_zero] at hm; simpa only [Pi.sub_apply] using hm
  have hvar : Var[X t - Y t; P] = 0 := by
    rw [← covariance_self hXY2.aemeasurable, covariance_sub_sub hX2 hY2 hX2 hY2,
      covariance_self hX2.aemeasurable, covariance_self hY2.aemeasurable,
      (hX.hasLaw_eval t).variance_eq, (hY.hasLaw_eval t).variance_eq,
      variance_id_gaussianReal, hcov, covariance_comm (Y t), hcov]; simp
  have hv := variance_eq_sub hXY2
  change Var[X t - Y t; P] = (∫ ω, (X t - Y t) ω ^ 2 ∂P) - (∫ ω, (X t - Y t) ω ∂P) ^ 2 at hv
  exact ((integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hXY2.integrable_sq).mp
    (by rw [hvar, hmean] at hv; linarith)).mono fun _ hω ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp hω)

/-- At correlation `ρ = 1`, `X t =ᵐ[P] Y t` for every `t : ℝ≥0`. -/
theorem IsCorrelatedPreBrownian.ae_eq_of_one (h : IsCorrelatedPreBrownian 1 X Y P) (t : ℝ≥0) :
    X t =ᵐ[P] Y t :=
  have := h.isProbabilityMeasure
  ae_eq_of_cov_eq_self h.isPreBrownianReal_fst h.isPreBrownianReal_snd t
    (by simpa using h.cov_eq t t)

/-- At correlation `ρ = -1`, `X t =ᵐ[P] (-Y) t` for every `t : ℝ≥0`. -/
theorem IsCorrelatedPreBrownian.ae_eq_neg_of_neg_one
    (h : IsCorrelatedPreBrownian (-1) X Y P) (t : ℝ≥0) : X t =ᵐ[P] (-Y) t := by
  have h1 := h.neg_right; rw [neg_neg] at h1; exact h1.ae_eq_of_one t

/-- Extract `IsCorrelatedPreBrownian` from `IsCorrelatedBrownian`. -/
theorem IsCorrelatedBrownian.toIsCorrelatedPreBrownian (h : IsCorrelatedBrownian ρ X Y P) :
    IsCorrelatedPreBrownian ρ X Y P := h.1

/-- Extract a.s. continuity of `X` from `IsCorrelatedBrownian`. -/
theorem IsCorrelatedBrownian.ae_continuous_fst (h : IsCorrelatedBrownian ρ X Y P) :
    ∀ᵐ ω ∂P, Continuous (X · ω) := h.2.1

/-- Extract a.s. continuity of `Y` from `IsCorrelatedBrownian`. -/
theorem IsCorrelatedBrownian.ae_continuous_snd (h : IsCorrelatedBrownian ρ X Y P) :
    ∀ᵐ ω ∂P, Continuous (Y · ω) := h.2.2

/-- Extract `IsBrownianReal X P` from `IsCorrelatedBrownian`. -/
theorem IsCorrelatedBrownian.isBrownianReal_fst (h : IsCorrelatedBrownian ρ X Y P) :
    IsBrownianReal X P := ⟨h.toIsCorrelatedPreBrownian.isPreBrownianReal_fst, h.ae_continuous_fst⟩

/-- Extract `IsBrownianReal Y P` from `IsCorrelatedBrownian`. -/
theorem IsCorrelatedBrownian.isBrownianReal_snd (h : IsCorrelatedBrownian ρ X Y P) :
    IsBrownianReal Y P := ⟨h.toIsCorrelatedPreBrownian.isPreBrownianReal_snd, h.ae_continuous_snd⟩

/-- Symmetry of `IsCorrelatedBrownian`. -/
theorem IsCorrelatedBrownian.symm (h : IsCorrelatedBrownian ρ X Y P) :
    IsCorrelatedBrownian ρ Y X P :=
  ⟨h.toIsCorrelatedPreBrownian.symm, h.ae_continuous_snd, h.ae_continuous_fst⟩

/-- Negating the second coordinate negates the correlation in `IsCorrelatedBrownian`. -/
theorem IsCorrelatedBrownian.neg_right (h : IsCorrelatedBrownian ρ X Y P) :
    IsCorrelatedBrownian (-ρ) X (-Y) P :=
  ⟨h.toIsCorrelatedPreBrownian.neg_right, h.ae_continuous_fst,
    h.ae_continuous_snd.mono fun _ hω ↦ hω.neg⟩

/-- Negating the first coordinate negates the correlation in `IsCorrelatedBrownian`. -/
theorem IsCorrelatedBrownian.neg_left (h : IsCorrelatedBrownian ρ X Y P) :
    IsCorrelatedBrownian (-ρ) (-X) Y P := h.symm.neg_right.symm

/-- At correlation `ρ = 1`, `X` and `Y` are `P`-indistinguishable. -/
theorem IsCorrelatedBrownian.indist_of_one (h : IsCorrelatedBrownian 1 X Y P) : X ≡ᵐ[P] Y :=
  (indist_iff_forall_ae_eq h.ae_continuous_fst h.ae_continuous_snd).mpr
    h.toIsCorrelatedPreBrownian.ae_eq_of_one

/-- At correlation `ρ = -1`, `X` and `-Y` are `P`-indistinguishable. -/
theorem IsCorrelatedBrownian.indist_neg_of_neg_one (h : IsCorrelatedBrownian (-1) X Y P) :
    X ≡ᵐ[P] -Y := by have h1 := h.neg_right; rw [neg_neg] at h1; exact h1.indist_of_one

/-- Extract `ρ ∈ [-1, 1]` from `IsFilteredCorrelatedBrownian`. -/
theorem IsFilteredCorrelatedBrownian.mem_Icc (h : IsFilteredCorrelatedBrownian ℱ ρ X Y P) :
    ρ ∈ Set.Icc (-1 : ℝ) 1 := h.1

/-- Extract `IsProbabilityMeasure P` from `IsFilteredCorrelatedBrownian`. -/
protected theorem IsFilteredCorrelatedBrownian.isProbabilityMeasure
    (h : IsFilteredCorrelatedBrownian ℱ ρ X Y P) : IsProbabilityMeasure P := h.2.1

/-- Extract `IsFilteredPreBrownianReal ℱ X P` from `IsFilteredCorrelatedBrownian`. -/
theorem IsFilteredCorrelatedBrownian.isFilteredPreBrownianReal_fst
    (h : IsFilteredCorrelatedBrownian ℱ ρ X Y P) : IsFilteredPreBrownianReal ℱ X P := h.2.2.1

/-- Extract `IsFilteredPreBrownianReal ℱ Y P` from `IsFilteredCorrelatedBrownian`. -/
theorem IsFilteredCorrelatedBrownian.isFilteredPreBrownianReal_snd
    (h : IsFilteredCorrelatedBrownian ℱ ρ X Y P) : IsFilteredPreBrownianReal ℱ Y P := h.2.2.2.1

/-- Extract a.s. continuity of `X` from `IsFilteredCorrelatedBrownian`. -/
theorem IsFilteredCorrelatedBrownian.ae_continuous_fst
    (h : IsFilteredCorrelatedBrownian ℱ ρ X Y P) : ∀ᵐ ω ∂P, Continuous (X · ω) := h.2.2.2.2.1

/-- Extract a.s. continuity of `Y` from `IsFilteredCorrelatedBrownian`. -/
theorem IsFilteredCorrelatedBrownian.ae_continuous_snd
    (h : IsFilteredCorrelatedBrownian ℱ ρ X Y P) : ∀ᵐ ω ∂P, Continuous (Y · ω) := h.2.2.2.2.2.1

/-- Extract `IsBrownianReal X P` from `IsFilteredCorrelatedBrownian`. -/
theorem IsFilteredCorrelatedBrownian.isBrownianReal_fst
    (h : IsFilteredCorrelatedBrownian ℱ ρ X Y P) : IsBrownianReal X P :=
  ⟨h.isFilteredPreBrownianReal_fst.toIsPreBrownianReal, h.ae_continuous_fst⟩

/-- Extract `IsBrownianReal Y P` from `IsFilteredCorrelatedBrownian`. -/
theorem IsFilteredCorrelatedBrownian.isBrownianReal_snd
    (h : IsFilteredCorrelatedBrownian ℱ ρ X Y P) : IsBrownianReal Y P :=
  ⟨h.isFilteredPreBrownianReal_snd.toIsPreBrownianReal, h.ae_continuous_snd⟩

/-- Extract `Martingale (fun t ω ↦ X t ω * Y t ω - ρ * t) ℱ P`. -/
theorem IsFilteredCorrelatedBrownian.martingale_mul_sub
    (h : IsFilteredCorrelatedBrownian ℱ ρ X Y P) :
    Martingale (fun t ω ↦ X t ω * Y t ω - ρ * (t : ℝ)) ℱ P := h.2.2.2.2.2.2

/-- Symmetry of `IsFilteredCorrelatedBrownian`. -/
theorem IsFilteredCorrelatedBrownian.symm (h : IsFilteredCorrelatedBrownian ℱ ρ X Y P) :
    IsFilteredCorrelatedBrownian ℱ ρ Y X P :=
  ⟨h.mem_Icc, h.isProbabilityMeasure, h.isFilteredPreBrownianReal_snd,
    h.isFilteredPreBrownianReal_fst, h.ae_continuous_snd, h.ae_continuous_fst,
    h.martingale_mul_sub.congr (fun t ↦ (((h.isFilteredPreBrownianReal_snd.adapted t).mul
      (h.isFilteredPreBrownianReal_fst.adapted t)).sub measurable_const).stronglyMeasurable)
      fun _ ↦ Eventually.of_forall fun _ ↦ by ring⟩

/-- Negating the second coordinate negates the correlation in `IsFilteredCorrelatedBrownian`. -/
theorem IsFilteredCorrelatedBrownian.neg_right (h : IsFilteredCorrelatedBrownian ℱ ρ X Y P) :
    IsFilteredCorrelatedBrownian ℱ (-ρ) X (-Y) P := by
  have hY := h.isFilteredPreBrownianReal_snd
  have hYn : IsFilteredPreBrownianReal ℱ (-Y) P :=
    ⟨hY.toIsPreBrownianReal.neg, fun t ↦ (hY.adapted t).neg, fun s t hst ↦ by
      rw [show (-Y) t - (-Y) s = (-·) ∘ (Y t - Y s) by ext ω; simp; ring,
        ← MeasurableSpace.comap_comp]
      exact indep_of_indep_of_le_left (hY.indep_sub hst)
        (MeasurableSpace.comap_mono measurable_neg.comap_le)⟩
  exact ⟨⟨neg_le_neg h.mem_Icc.2, neg_le.mp h.mem_Icc.1⟩, h.isProbabilityMeasure,
    h.isFilteredPreBrownianReal_fst, hYn, h.ae_continuous_fst,
    h.ae_continuous_snd.mono fun _ hω ↦ hω.neg, h.martingale_mul_sub.neg.congr
      (fun t ↦ (((h.isFilteredPreBrownianReal_fst.adapted t).mul (hYn.adapted t)).sub
        measurable_const).stronglyMeasurable) fun _ ↦ Eventually.of_forall fun _ ↦ by simp; ring⟩

/-- Negating the first coordinate negates the correlation in `IsFilteredCorrelatedBrownian`. -/
theorem IsFilteredCorrelatedBrownian.neg_left (h : IsFilteredCorrelatedBrownian ℱ ρ X Y P) :
    IsFilteredCorrelatedBrownian ℱ (-ρ) (-X) Y P := h.symm.neg_right.symm

private lemma integral_mul_eq_of_isFilteredCorrelatedBrownian_le
    (h : IsFilteredCorrelatedBrownian ℱ ρ X Y P) {s t : ℝ≥0} (hst : s ≤ t) :
    ∫ ω, X t ω * Y s ω ∂P = ρ * (s : ℝ) := by
  have := h.isProbabilityMeasure
  have hX := h.isFilteredPreBrownianReal_fst; have hY := h.isFilteredPreBrownianReal_snd
  have hXs : MemLp (X s) 2 P := hX.memLp_eval s (by simp)
  have hYs : MemLp (Y s) 2 P := hY.memLp_eval s (by simp)
  have hD : MemLp (X t - X s) 2 P := (hX.memLp_eval t (by simp)).sub hXs
  have hcross : ∫ ω, (X t - X s) ω * Y s ω ∂P = 0 := by
    have hind : IndepFun (X t - X s) (Y s) P := by
      rw [IndepFun_iff_Indep]
      exact indep_of_indep_of_le_right (hX.indep_sub hst) (hY.adapted s).comap_le
    have hcov0 := hind.covariance_eq_zero hD hYs
    rwa [covariance_eq_sub hD hYs, hY.integral_eval, mul_zero, sub_zero] at hcov0
  have hmart0 : ∫ ω, (X s ω * Y s ω - ρ * (s : ℝ)) ∂P = 0 := by
    have hset := h.martingale_mul_sub.setIntegral_eq (zero_le (a := s)) MeasurableSet.univ
    rw [Measure.restrict_univ] at hset
    have hzero : (fun ω ↦ X 0 ω * Y 0 ω - ρ * ((0 : ℝ≥0) : ℝ)) =ᵐ[P] 0 := by
      filter_upwards [hX.eval_zero_ae_eq_zero, hY.eval_zero_ae_eq_zero] with ω hx hy; simp [hx, hy]
    rw [← hset, integral_congr_ae hzero]; simp
  have hs := integral_sub (hXs.integrable_mul hYs) (integrable_const (ρ * (s : ℝ)))
  simp only [Pi.mul_apply, integral_const, probReal_univ, one_smul] at hs
  rw [show (fun ω ↦ X t ω * Y s ω) = fun ω ↦ X s ω * Y s ω + (X t - X s) ω * Y s ω by
      ext ω; simp only [Pi.sub_apply]; ring,
    integral_add (f := fun ω ↦ X s ω * Y s ω) (g := fun ω ↦ (X t - X s) ω * Y s ω)
      (hXs.integrable_mul hYs) (hD.integrable_mul hYs), hcross, add_zero]; linarith

/-- **Covariance extraction for `IsFilteredCorrelatedBrownian`**:
`cov[X t, Y s; P] = ρ * min t s`. -/
theorem IsFilteredCorrelatedBrownian.cov_eq (h : IsFilteredCorrelatedBrownian ℱ ρ X Y P)
    (t s : ℝ≥0) : cov[X t, Y s; P] = ρ * min (t : ℝ) (s : ℝ) := by
  have := h.isProbabilityMeasure
  have hX := h.isFilteredPreBrownianReal_fst; have hY := h.isFilteredPreBrownianReal_snd
  rw [covariance_eq_sub (hX.memLp_eval t (by simp)) (hY.memLp_eval s (by simp)),
    hX.integral_eval, hY.integral_eval, mul_zero, sub_zero]
  rcases le_total s t with hst | hts
  · rw [min_eq_right (NNReal.coe_le_coe.mpr hst)]
    exact integral_mul_eq_of_isFilteredCorrelatedBrownian_le h hst
  · rw [min_eq_left (NNReal.coe_le_coe.mpr hts)]
    simpa only [Pi.mul_apply, mul_comm (X t _)] using
      integral_mul_eq_of_isFilteredCorrelatedBrownian_le h.symm hts

/-- At correlation `ρ = 1`, `X t =ᵐ[P] Y t` for every `t : ℝ≥0`. -/
theorem IsFilteredCorrelatedBrownian.ae_eq_of_one
    (h : IsFilteredCorrelatedBrownian ℱ 1 X Y P) (t : ℝ≥0) : X t =ᵐ[P] Y t :=
  have := h.isProbabilityMeasure
  ae_eq_of_cov_eq_self h.isFilteredPreBrownianReal_fst.toIsPreBrownianReal
    h.isFilteredPreBrownianReal_snd.toIsPreBrownianReal t (by simpa using h.cov_eq t t)

/-- At correlation `ρ = 1`, `X` and `Y` are `P`-indistinguishable. -/
theorem IsFilteredCorrelatedBrownian.indist_of_one
    (h : IsFilteredCorrelatedBrownian ℱ 1 X Y P) : X ≡ᵐ[P] Y :=
  (indist_iff_forall_ae_eq h.ae_continuous_fst h.ae_continuous_snd).mpr h.ae_eq_of_one

/-- An independent planar pre-Brownian motion gives an uncorrelated (`ρ = 0`) pair `(W 0, W 1)`. -/
theorem IsPreBrownianVector.isCorrelatedPreBrownian_zero {W : Fin 2 → ℝ≥0 → Ω → ℝ}
    (hW : IsPreBrownianVector W P) : IsCorrelatedPreBrownian 0 (W 0) (W 1) P :=
  ⟨by norm_num, hW.isProbabilityMeasure, hW.isPreBrownianReal 0, hW.isPreBrownianReal 1,
    hW.isGaussianProcess.comp_right
      (fun p : Bool × ℝ≥0 ↦ (if p.1 then (0 : Fin 2) else 1, p.2)) |>.congr fun p ↦
      Eventually.of_forall fun _ ↦ by cases h1 : p.1 <;> simp [h1],
    fun t s ↦ by rw [hW.covariance_eval (0 : Fin 2) 1 t s]; simp⟩

/-- An independent planar Brownian motion gives an uncorrelated (`ρ = 0`) pair `(W 0, W 1)`. -/
theorem IsBrownianVector.isCorrelatedBrownian_zero {W : Fin 2 → ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianVector W P) : IsCorrelatedBrownian 0 (W 0) (W 1) P :=
  ⟨IsPreBrownianVector.isCorrelatedPreBrownian_zero hW.toIsPreBrownianVector,
    hW.ae_continuous 0, hW.ae_continuous 1⟩

/-- A filtered independent planar pre-Brownian motion with continuous paths gives a filtered
uncorrelated Brownian pair `(W 0, W 1)`. -/
theorem IsFilteredIndepPreBrownian.isFilteredCorrelatedBrownian_zero
    {W : Fin 2 → ℝ≥0 → Ω → ℝ} (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ i : Fin 2, ∀ᵐ ω ∂P, Continuous (W i · ω)) :
    IsFilteredCorrelatedBrownian ℱ 0 (W 0) (W 1) P :=
  ⟨by norm_num, hW.isProbabilityMeasure, hW.coord_isFilteredPreBrownianReal 0,
    hW.coord_isFilteredPreBrownianReal 1, hc 0, hc 1, by
    simpa only [zero_mul, sub_zero] using hW.martingale_mul_of_ne (show (0 : Fin 2) ≠ 1 by decide)⟩

end CorrelatedAPI

/-! ### 2. Cholesky Construction, Orthogonal Decorrelation, and Rotation Invariance -/

section CholeskyAndDecorrelation

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {ρ : ℝ} {X Y : ℝ≥0 → Ω → ℝ}
/-- Cholesky correlated second coordinate `ρ * W 0 t ω + √(1 - ρ ^ 2) * W 1 t ω`. -/
@[expose]
def correlatedBMCoord (ρ : ℝ) (W : Fin 2 → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ρ * W 0 t ω + Real.sqrt (1 - ρ ^ 2) * W 1 t ω

/-- Definitional unfolding of `correlatedBMCoord`. -/
theorem correlatedBMCoord_def (ρ : ℝ) (W : Fin 2 → ℝ≥0 → Ω → ℝ) :
    correlatedBMCoord ρ W = fun t ω ↦ ρ * W 0 t ω + Real.sqrt (1 - ρ ^ 2) * W 1 t ω := rfl

/-- Pointwise evaluation of `correlatedBMCoord`. -/
@[simp, grind =]
theorem correlatedBMCoord_apply (ρ : ℝ) (W : Fin 2 → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    correlatedBMCoord ρ W t ω = ρ * W 0 t ω + Real.sqrt (1 - ρ ^ 2) * W 1 t ω := rfl

/-- Orthogonal decorrelation coordinate `(Y t ω - ρ * X t ω) / √(1 - ρ ^ 2)`. -/
@[expose]
def decorrelatedBMCoord (ρ : ℝ) (X Y : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (Y t ω - ρ * X t ω) / Real.sqrt (1 - ρ ^ 2)

/-- Definitional unfolding of `decorrelatedBMCoord`. -/
theorem decorrelatedBMCoord_def (ρ : ℝ) (X Y : ℝ≥0 → Ω → ℝ) :
    decorrelatedBMCoord ρ X Y = fun t ω ↦ (Y t ω - ρ * X t ω) / Real.sqrt (1 - ρ ^ 2) := rfl

/-- Pointwise evaluation of `decorrelatedBMCoord`. -/
@[simp, grind =]
theorem decorrelatedBMCoord_apply (ρ : ℝ) (X Y : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    decorrelatedBMCoord ρ X Y t ω = (Y t ω - ρ * X t ω) / Real.sqrt (1 - ρ ^ 2) := rfl

private lemma one_sub_sq_nonneg_of_mem_Icc {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    0 ≤ 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]

private lemma one_sub_sq_pos_of_mem_Ioo {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) :
    0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]

/-- For any `ρ ∈ [-1, 1]`, `correlatedBMCoord ρ W` is pre-Brownian under `IsPreBrownianVector`. -/
theorem IsPreBrownianVector.isPreBrownianReal_correlatedBMCoord {W : Fin 2 → ℝ≥0 → Ω → ℝ}
    (hW : IsPreBrownianVector W P) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    IsPreBrownianReal (correlatedBMCoord ρ W) P := by
  let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![ρ, Real.sqrt (1 - ρ ^ 2)]]
  have hA : A * A.transpose = 1 := by
    ext i j
    fin_cases i; fin_cases j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, Fin.sum_univ_two, A,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [← sq, ← sq, Real.sq_sqrt (one_sub_sq_nonneg_of_mem_Icc hρ)]; ring
  have hproc : (fun t ω ↦ A.mulVec (W · t ω) 0) = correlatedBMCoord ρ W := by
    ext t ω
    simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two, correlatedBMCoord_apply]
  exact hproc ▸ (hW.mulVec_of_mul_transpose_eq_one hA).isPreBrownianReal 0

/-- **Cholesky correlated pre-Brownian construction**: for all `ρ ∈ [-1, 1]`,
`(W 0, correlatedBMCoord ρ W)` is `IsCorrelatedPreBrownian ρ`. -/
theorem IsPreBrownianVector.isCorrelatedPreBrownian_correlatedBMCoord {W : Fin 2 → ℝ≥0 → Ω → ℝ}
    (hW : IsPreBrownianVector W P) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    IsCorrelatedPreBrownian ρ (W 0) (correlatedBMCoord ρ W) P := by
  have := hW.isProbabilityMeasure
  refine ⟨hρ, this, hW.isPreBrownianReal 0,
    IsPreBrownianVector.isPreBrownianReal_correlatedBMCoord hW hρ, ?_, fun t s ↦ ?_⟩
  · refine hW.isGaussianProcess.of_isGaussianProcess fun p ↦ ?_
    cases p.1 with
    | true => exact ⟨{(0, p.2)},
        { toFun z := z ⟨(0, p.2), by simp⟩
          map_add' _ _ := by simp
          map_smul' _ _ := by simp
          cont := by fun_prop }, fun _ ↦ rfl⟩
    | false =>
      classical
      exact ⟨{(0, p.2), (1, p.2)},
        { toFun z := ρ * z ⟨(0, p.2), by simp⟩ + Real.sqrt (1 - ρ ^ 2) * z ⟨(1, p.2), by simp⟩
          map_add' _ _ := by simp; ring
          map_smul' _ _ := by simp; ring
          cont := by fun_prop }, fun _ ↦ rfl⟩
  · simp only [correlatedBMCoord_def]
    rw [show (fun ω ↦ ρ * W 0 s ω + Real.sqrt (1 - ρ ^ 2) * W 1 s ω) =
        (fun ω ↦ ρ * W 0 s ω) + (fun ω ↦ Real.sqrt (1 - ρ ^ 2) * W 1 s ω) from rfl,
      covariance_add_right (hW.memLp_two_eval 0 t)
        ((hW.memLp_two_eval 0 s).const_mul ρ)
        ((hW.memLp_two_eval 1 s).const_mul _),
      covariance_const_mul_right, covariance_const_mul_right,
      (hW.isPreBrownianReal 0).covariance_eval,
      show cov[W 0 t, W 1 s; P] = 0 by simpa using hW.covariance_eval (0 : Fin 2) 1 t s,
      mul_zero, add_zero, NNReal.coe_min]

private lemma ae_continuous_linearComb {X Y : ℝ≥0 → Ω → ℝ} {a b : ℝ}
    (hX : ∀ᵐ ω ∂P, Continuous (X · ω)) (hY : ∀ᵐ ω ∂P, Continuous (Y · ω)) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ a * X t ω + b * Y t ω) := by
  filter_upwards [hX, hY] with ω hx hy
  exact (continuous_const.mul hx).add (continuous_const.mul hy)

/-- **Cholesky correlated Brownian construction**: for all `ρ ∈ [-1, 1]`,
`(W 0, correlatedBMCoord ρ W)` is `IsCorrelatedBrownian ρ`. -/
theorem IsBrownianVector.isCorrelatedBrownian_correlatedBMCoord {W : Fin 2 → ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianVector W P) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    IsCorrelatedBrownian ρ (W 0) (correlatedBMCoord ρ W) P :=
  ⟨IsPreBrownianVector.isCorrelatedPreBrownian_correlatedBMCoord hW.toIsPreBrownianVector hρ,
    hW.ae_continuous 0, ae_continuous_linearComb (hW.ae_continuous 0) (hW.ae_continuous 1)⟩

/-- For filtered independent `W` and `i ≠ j`, `ρ * W i + √(1 - ρ²) * W j` is filtered
pre-Brownian. -/
theorem IsFilteredIndepPreBrownian.isFilteredPreBrownianReal_pair {ι : Type*}
    {W : ι → ℝ≥0 → Ω → ℝ} (hW : IsFilteredIndepPreBrownian ℱ W P)
    {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) {i j : ι} (hij : i ≠ j) :
    IsFilteredPreBrownianReal ℱ (fun t ω ↦ ρ * W i t ω + Real.sqrt (1 - ρ ^ 2) * W j t ω) P := by
  have := hW.isProbabilityMeasure
  let Z : ℝ≥0 → Ω → ℝ := fun t ω ↦ ρ * W i t ω + Real.sqrt (1 - ρ ^ 2) * W j t ω
  have hi := hW.coord_isFilteredPreBrownianReal i; have hj := hW.coord_isFilteredPreBrownianReal j
  have hadp : Adapted ℱ Z := fun t ↦ ((hi.adapted t).const_mul ρ).add ((hj.adapted t).const_mul _)
  have hlaw : ∀ t : ℝ≥0, HasLaw (Z t) (gaussianReal 0 t) P := fun t ↦ by
    have h0t : (0 : ℝ≥0) ≤ t := zero_le
    have hind_ij : IndepFun (fun ω ↦ ρ * (W i t ω - W i 0 ω))
        (fun ω ↦ Real.sqrt (1 - ρ ^ 2) * (W j t ω - W j 0 ω)) P :=
      ((hW.2.2.2 h0t).1.indepFun hij).comp (measurable_const.mul measurable_id)
        (measurable_const.mul measurable_id)
    have hsum_law := gaussianReal_add_gaussianReal_of_indepFun hind_ij
      (gaussianReal_const_mul (hi.hasLaw_sub_of_le h0t) ρ)
      (gaussianReal_const_mul (hj.hasLaw_sub_of_le h0t) (Real.sqrt (1 - ρ ^ 2)))
    have hvar : (NNReal.mk (ρ ^ 2) (sq_nonneg ρ)) * t +
        (NNReal.mk ((Real.sqrt (1 - ρ ^ 2)) ^ 2) (sq_nonneg _)) * t = t := by
      ext; push_cast; rw [Real.sq_sqrt (one_sub_sq_nonneg_of_mem_Icc hρ)]; ring
    have heq_ae : Z t =ᵐ[P] (fun ω ↦ ρ * (W i t ω - W i 0 ω)) +
        fun ω ↦ Real.sqrt (1 - ρ ^ 2) * (W j t ω - W j 0 ω) := by
      filter_upwards [hi.eval_zero_ae_eq_zero, hj.eval_zero_ae_eq_zero] with ω h0i h0j
      simp [Z, h0i, h0j]
    refine ⟨Measurable.aemeasurable ((hadp t).mono (ℱ.le t) le_rfl), ?_⟩
    simp only [tsub_zero, mul_zero, add_zero] at hsum_law
    rw [Measure.map_congr heq_ae, hsum_law, hvar]
  have hind : ∀ ⦃s t : ℝ≥0⦄, s ≤ t → Indep (MeasurableSpace.comap (Z t - Z s) inferInstance)
      (ℱ s) P := fun s t hst ↦ by
    rw [show Z t - Z s = (fun v : ι → ℝ ↦ ρ * v i + Real.sqrt (1 - ρ ^ 2) * v j) ∘
        (fun ω k ↦ W k t ω - W k s ω) by ext ω; simp [Z]; ring, ← MeasurableSpace.comap_comp]
    exact indep_of_indep_of_le_left (hW.2.2.2 hst).2 (MeasurableSpace.comap_mono
      (Measurable.comap_le (f := fun v : ι → ℝ ↦ ρ * v i + Real.sqrt (1 - ρ ^ 2) * v j)
        (by fun_prop)))
  exact hadp.isFilteredPreBrownianReal hlaw hind

/-- **Filtered Cholesky correlated Brownian construction**: for all `ρ ∈ [-1, 1]`,
`(W 0, correlatedBMCoord ρ W)` is `IsFilteredCorrelatedBrownian ℱ ρ`. -/
theorem IsFilteredIndepPreBrownian.isFilteredCorrelatedBrownian_correlatedBMCoord
    {W : Fin 2 → ℝ≥0 → Ω → ℝ} (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ i : Fin 2, ∀ᵐ ω ∂P, Continuous (W i · ω))
    {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    IsFilteredCorrelatedBrownian ℱ ρ (W 0) (correlatedBMCoord ρ W) P := by
  have h0 := hW.coord_isFilteredPreBrownianReal 0
  have h1 := IsFilteredIndepPreBrownian.isFilteredPreBrownianReal_pair hW hρ
    (show (0 : Fin 2) ≠ 1 by decide)
  exact ⟨hρ, hW.isProbabilityMeasure, h0, h1, hc 0, ae_continuous_linearComb (hc 0) (hc 1),
    ((h0.martingale_sq_sub.smul ρ).add
      ((hW.martingale_mul_of_ne (show (0 : Fin 2) ≠ 1 by decide)).smul
        (Real.sqrt (1 - ρ ^ 2)))).congr
      (fun t ↦ (((h0.adapted t).mul (h1.adapted t)).sub measurable_const).stronglyMeasurable)
      fun _ ↦ Eventually.of_forall fun _ ↦ by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, correlatedBMCoord_apply]; ring⟩

/-- Reconstruction identity: for `ρ ∈ (-1, 1)`,
`Y t ω = ρ * X t ω + √(1 - ρ ^ 2) * decorrelatedBMCoord ρ X Y t ω`. -/
theorem eq_add_mul_decorrelatedBMCoord {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1)
    (X Y : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    Y t ω = ρ * X t ω + Real.sqrt (1 - ρ ^ 2) * decorrelatedBMCoord ρ X Y t ω := by
  rw [decorrelatedBMCoord_apply,
    mul_div_cancel₀ _ (Real.sqrt_pos.mpr (one_sub_sq_pos_of_mem_Ioo hρ)).ne']; ring

/-- **Paul Lévy decorrelation (filtered pre-Brownian)**: for `ρ ∈ (-1, 1)`,
`decorrelatedBMCoord ρ X Y` satisfies `IsFilteredPreBrownianReal ℱ _ P`. -/
theorem IsFilteredCorrelatedBrownian.isFilteredPreBrownianReal_decorrelatedBMCoord
    (hXY : IsFilteredCorrelatedBrownian ℱ ρ X Y P) (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) :
    IsFilteredPreBrownianReal ℱ (decorrelatedBMCoord ρ X Y) P := by
  have := hXY.isProbabilityMeasure
  have hX := hXY.isFilteredPreBrownianReal_fst; have hY := hXY.isFilteredPreBrownianReal_snd
  let B := decorrelatedBMCoord ρ X Y; let r : ℝ := Real.sqrt (1 - ρ ^ 2)
  have hadp : Adapted ℱ B := fun t ↦ ((hY.adapted t).sub ((hX.adapted t).const_mul ρ)).div_const r
  have hc : ∀ᵐ ω ∂P, Continuous (B · ω) := by
    filter_upwards [hXY.ae_continuous_fst, hXY.ae_continuous_snd] with ω hcx hcy
    exact (hcy.sub (continuous_const.mul hcx)).div_const r
  have h0 : B 0 =ᵐ[P] 0 := by
    filter_upwards [hX.eval_zero_ae_eq_zero, hY.eval_zero_ae_eq_zero] with ω hx0 hy0
    simp [B, decorrelatedBMCoord_apply, hx0, hy0]
  have hmartB : Martingale B ℱ P :=
    ((hY.martingale.sub (hX.martingale.smul ρ)).smul r⁻¹).congr hadp.stronglyAdapted
      fun _ ↦ Eventually.of_forall fun _ ↦ by
        simp only [B, r, decorrelatedBMCoord_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
          div_eq_inv_mul]
  have hL2 : ∀ t : ℝ≥0, MemLp (B t) 2 P := fun t ↦ by
    have hdiff : MemLp (Y t - ρ • X t) 2 P :=
      (hY.memLp_eval t (by simp)).sub ((hX.memLp_eval t (by simp)).const_mul ρ)
    simpa only [B, r, decorrelatedBMCoord_def, div_eq_inv_mul, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul] using hdiff.const_mul r⁻¹
  have hmart_sq : Martingale (fun t ω ↦ B t ω ^ 2 - (t : ℝ)) ℱ P :=
    ((((hY.martingale_sq_sub.sub (hXY.martingale_mul_sub.smul (2 * ρ))).add
      (hX.martingale_sq_sub.smul (ρ ^ 2))).smul (1 - ρ ^ 2)⁻¹)).congr
      (fun t ↦ (((hadp t).pow_const 2).sub measurable_const).stronglyMeasurable)
      fun _ ↦ Eventually.of_forall fun _ ↦ by
        simp only [B, decorrelatedBMCoord_apply, Pi.smul_apply, Pi.add_apply, Pi.sub_apply,
          smul_eq_mul, div_pow, Real.sq_sqrt (one_sub_sq_pos_of_mem_Ioo hρ).le]
        field_simp [(one_sub_sq_pos_of_mem_Ioo hρ).ne']; ring
  exact (isFilteredPreBrownianReal_iff_martingale_and_sq_sub hadp hc h0).mpr
    ⟨hmartB, hL2, hmart_sq⟩

/-- For `ρ ∈ (-1, 1)`, `decorrelatedBMCoord ρ X Y` is a standard real Brownian motion. -/
theorem IsFilteredCorrelatedBrownian.isBrownianReal_decorrelatedBMCoord
    (hXY : IsFilteredCorrelatedBrownian ℱ ρ X Y P) (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) :
    IsBrownianReal (decorrelatedBMCoord ρ X Y) P :=
  ⟨(hXY.isFilteredPreBrownianReal_decorrelatedBMCoord hρ).toIsPreBrownianReal, by
    filter_upwards [hXY.ae_continuous_fst, hXY.ae_continuous_snd] with ω hcx hcy
    exact (hcy.sub (continuous_const.mul hcx)).div_const _⟩

/-- **Paul Lévy orthogonal decorrelation**: for `ρ ∈ (-1, 1)`,
`(X, decorrelatedBMCoord ρ X Y)` satisfies `IsFilteredCorrelatedBrownian ℱ 0`. -/
theorem IsFilteredCorrelatedBrownian.isFilteredCorrelatedBrownian_decorrelatedBMCoord
    (hXY : IsFilteredCorrelatedBrownian ℱ ρ X Y P) (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) :
    IsFilteredCorrelatedBrownian ℱ 0 X (decorrelatedBMCoord ρ X Y) P := by
  have hX := hXY.isFilteredPreBrownianReal_fst
  have hB := hXY.isFilteredPreBrownianReal_decorrelatedBMCoord hρ
  exact ⟨by norm_num, hXY.isProbabilityMeasure, hX, hB, hXY.ae_continuous_fst,
    (hXY.isBrownianReal_decorrelatedBMCoord hρ).cont,
    ((hXY.martingale_mul_sub.sub (hX.martingale_sq_sub.smul ρ)).smul
      (Real.sqrt (1 - ρ ^ 2))⁻¹).congr
      (fun t ↦ (((hX.adapted t).mul (hB.adapted t)).sub measurable_const).stronglyMeasurable)
      fun _ ↦ Eventually.of_forall fun _ ↦ by
        simp only [decorrelatedBMCoord_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, zero_mul,
          sub_zero, div_eq_inv_mul]; ring⟩

/-- **Linear combination invariance**: if `IsFilteredCorrelatedBrownian ℱ 0 B₁ B₂ P` and
`a₁² + b₁² = 1`, `a₂² + b₂² = 1`, `a₁ a₂ + b₁ b₂ = ρ`, then
`IsFilteredCorrelatedBrownian ℱ ρ (a₁ • B₁ + b₁ • B₂) (a₂ • B₁ + b₂ • B₂) P`. -/
theorem IsFilteredCorrelatedBrownian.linearComb_of_zero {B₁ B₂ : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredCorrelatedBrownian ℱ 0 B₁ B₂ P) {a₁ b₁ a₂ b₂ ρ : ℝ}
    (h₁ : a₁ ^ 2 + b₁ ^ 2 = 1) (h₂ : a₂ ^ 2 + b₂ ^ 2 = 1) (hρ : a₁ * a₂ + b₁ * b₂ = ρ) :
    IsFilteredCorrelatedBrownian ℱ ρ (a₁ • B₁ + b₁ • B₂) (a₂ • B₁ + b₂ • B₂) P := by
  have := hB.isProbabilityMeasure
  have hB₁ := hB.isFilteredPreBrownianReal_fst; have hB₂ := hB.isFilteredPreBrownianReal_snd
  have hρ_mem : ρ ∈ Set.Icc (-1 : ℝ) 1 := by
    have hsq : ρ ^ 2 ≤ 1 := by
      have hid : ρ ^ 2 + (a₁ * b₂ - a₂ * b₁) ^ 2 = 1 := by
        rw [← hρ]; linear_combination (a₂ ^ 2 + b₂ ^ 2) * h₁ + h₂
      linarith [sq_nonneg (a₁ * b₂ - a₂ * b₁)]
    exact abs_le_of_sq_le_sq' (by simpa using hsq) zero_le_one
  have hmart0 : Martingale (fun t ω ↦ B₁ t ω * B₂ t ω) ℱ P := by
    simpa only [zero_mul, sub_zero] using hB.martingale_mul_sub
  have mk_unit (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) :
      IsFilteredPreBrownianReal ℱ (a • B₁ + b • B₂) P ∧
        ∀ᵐ ω ∂P, Continuous ((a • B₁ + b • B₂) · ω) := by
    have hadp : Adapted ℱ (a • B₁ + b • B₂) := fun t ↦
      ((hB₁.adapted t).const_mul a).add ((hB₂.adapted t).const_mul b)
    have hc : ∀ᵐ ω ∂P, Continuous ((a • B₁ + b • B₂) · ω) :=
      ae_continuous_linearComb hB.ae_continuous_fst hB.ae_continuous_snd
    have h0 : (a • B₁ + b • B₂) 0 =ᵐ[P] 0 := by
      filter_upwards [hB₁.eval_zero_ae_eq_zero, hB₂.eval_zero_ae_eq_zero] with ω h01 h02
      simp [h01, h02]
    exact ⟨(isFilteredPreBrownianReal_iff_martingale_and_sq_sub hadp hc h0).mpr
      ⟨((hB₁.martingale.smul a).add (hB₂.martingale.smul b)).congr hadp.stronglyAdapted
        fun _ ↦ Eventually.of_forall fun _ ↦ rfl,
       fun t ↦ ((hB₁.memLp_eval t (by simp)).const_mul a).add
        ((hB₂.memLp_eval t (by simp)).const_mul b),
       (((hB₁.martingale_sq_sub.smul (a ^ 2)).add (hmart0.smul (2 * a * b))).add
        (hB₂.martingale_sq_sub.smul (b ^ 2))).congr
        (fun t ↦ (((hadp t).pow_const 2).sub measurable_const).stronglyMeasurable)
        fun t ↦ Eventually.of_forall fun ω ↦ by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linear_combination -(t : ℝ) * hab⟩,
      hc⟩
  obtain ⟨hU, hcU⟩ := mk_unit a₁ b₁ h₁; obtain ⟨hV, hcV⟩ := mk_unit a₂ b₂ h₂
  exact ⟨hρ_mem, this, hU, hV, hcU, hcV,
    (((hB₁.martingale_sq_sub.smul (a₁ * a₂)).add
      (hmart0.smul (a₁ * b₂ + a₂ * b₁))).add (hB₂.martingale_sq_sub.smul (b₁ * b₂))).congr
      (fun t ↦ (((hU.adapted t).mul (hV.adapted t)).sub measurable_const).stronglyMeasurable)
      fun t ↦ Eventually.of_forall fun ω ↦ by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linear_combination -(t : ℝ) * hρ⟩

/-- **Orthogonal rotation invariance**: rotating an uncorrelated filtered Brownian pair `(X, B)`
by `(c, s)` with `c² + s² = 1` yields an uncorrelated filtered Brownian pair
`(c • X + s • B, -s • X + c • B)`. -/
theorem IsFilteredCorrelatedBrownian.orthRotate_of_zero {X B : ℝ≥0 → Ω → ℝ}
    (hXB : IsFilteredCorrelatedBrownian ℱ 0 X B P) {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    IsFilteredCorrelatedBrownian ℱ 0 (c • X + s • B) (-s • X + c • B) P :=
  hXB.linearComb_of_zero hcs (by linarith : (-s) ^ 2 + c ^ 2 = 1) (by ring)

end CholeskyAndDecorrelation

/-! ### 3. Itô Integral Cross-Covariation and Predictable Indicator Lévy Switching -/

section ItoCrossCovariationAndSwitching

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {ρ : ℝ} {X Y : ℝ≥0 → Ω → ℝ}
/-- A bounded strongly predictable process is `BrownianIntegrable` under any finite measure. -/
theorem brownianIntegrable_of_isStronglyPredictable_bdd [IsFiniteMeasure P]
    {H : ℝ≥0 → Ω → ℝ} (hH : IsStronglyPredictable ℱ H) (C : ℝ)
    (hb : ∀ t ω, ‖H t ω‖ ≤ C) : BrownianIntegrable ℱ P H := by
  refine ⟨hH, fun T ↦ ?_⟩
  rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← timeMeasure_def]
  exact MemLp.of_bound (hH.mono ℱ.predictable_le_prod).aestronglyMeasurable C
    (.of_forall fun p ↦ hb p.1 p.2)

private lemma memLp_bdd_mul {f g : Ω → ℝ} (hf_sm : AEStronglyMeasurable f P) {C : ℝ}
    (hf_bdd : ∀ ω, ‖f ω‖ ≤ C) (hg : MemLp g 2 P) : MemLp (fun ω ↦ f ω * g ω) 2 P :=
  hg.of_le_mul (hf_sm.mul hg.aestronglyMeasurable) (.of_forall fun ω ↦ by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hf_bdd ω) (norm_nonneg _))

private lemma memLp_simpleHolding_coeffs [IsFiniteMeasure P] {n : ℕ → ℕ}
    {a : ℕ → ℕ → Ω → ℝ} {C : ℕ → ℝ} {τ : ℕ → ℕ → ℝ≥0}
    (ha : ∀ m j, j < n m → StronglyMeasurable[ℱ (τ m j)] (a m j))
    (hb : ∀ m j, j < n m → ∀ ω, ‖a m j ω‖ ≤ C m) (m j : ℕ) (hj : j < n m) :
    MemLp (a m j) 2 P :=
  MemLp.of_bound ((ha m j hj).mono (ℱ.le _)).aestronglyMeasurable (C m)
    (.of_forall fun ω ↦ hb m j hj ω)

/-- Congruence of the Brownian Itô integral under `P`-indistinguishable Brownian drivers. -/
theorem itoIntegral_congr_driver_indist {B₁ B₂ : ℝ≥0 → Ω → ℝ}
    (hB₁ : IsFilteredPreBrownianReal ℱ B₁ P) (hB₂ : IsFilteredPreBrownianReal ℱ B₂ P)
    (hc₁ : ∀ᵐ ω ∂P, Continuous (B₁ · ω)) (hc₂ : ∀ᵐ ω ∂P, Continuous (B₂ · ω))
    (hB : B₁ ≡ᵐ[P] B₂) {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H) :
    hB₁.itoIntegral H ≡ᵐ[P] hB₂.itoIntegral H := by
  have := (hB₁.hasLaw_eval 0).isProbabilityMeasure
  rw [indist_iff_forall_ae_eq (hB₁.ae_continuous_itoIntegral hc₁ hH)
    (hB₂.ae_continuous_itoIntegral hc₂ hH)]
  intro t
  obtain ⟨n, τ, a, C, -, hτ, ha, hbdd, herr⟩ := hH.exists_seq_simpleHolding_tendsto_eLpNorm
  have ha₂ := memLp_simpleHolding_coeffs (P := P) ha hbdd
  have ht1 : Tendsto (fun m ↦ eLpNorm
      (simpleGains (τ m) (n m) (a m) B₂ t - hB₁.itoIntegral H t) 2 P) atTop (𝓝 0) :=
    ((hB₁.isBrownianItoIntegral_itoIntegral hc₁ hH).tendsto_simpleGains t n τ a
      (fun m ↦ (hτ m).monotoneOn) ha ha₂ (herr t)).congr fun m ↦ eLpNorm_congr_ae <|
        hB.mono fun ω hω ↦ by simp [simpleGains_congr_price ω fun j _ ↦ hω _]
  exact ae_eq_of_tendsto_eLpNorm_two
    (fun m ↦ hB₂.memLp_simpleGains (hτ m).monotoneOn (ha m) (ha₂ m) t)
    (hB₁.memLp_itoIntegral hc₁ hH t) (hB₂.memLp_itoIntegral hc₂ hH t) ht1
    ((hB₂.isBrownianItoIntegral_itoIntegral hc₂ hH).tendsto_simpleGains t n τ a
      (fun m ↦ (hτ m).monotoneOn) ha ha₂ (herr t))

/-- Linearity of the Brownian Itô integral in the driving Brownian motion for
`c₁ • B₁ + c₂ • B₂`. -/
theorem itoIntegral_linearComb_driver_indist {B₁ B₂ : ℝ≥0 → Ω → ℝ} {c₁ c₂ : ℝ}
    (hU : IsFilteredPreBrownianReal ℱ (c₁ • B₁ + c₂ • B₂) P)
    (hB₁ : IsFilteredPreBrownianReal ℱ B₁ P) (hB₂ : IsFilteredPreBrownianReal ℱ B₂ P)
    (hc₁ : ∀ᵐ ω ∂P, Continuous (B₁ · ω)) (hc₂ : ∀ᵐ ω ∂P, Continuous (B₂ · ω))
    {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H) :
    hU.itoIntegral H ≡ᵐ[P] c₁ • hB₁.itoIntegral H + c₂ • hB₂.itoIntegral H := by
  have := (hU.hasLaw_eval 0).isProbabilityMeasure
  have hcU : ∀ᵐ ω ∂P, Continuous ((c₁ • B₁ + c₂ • B₂) · ω) := ae_continuous_linearComb hc₁ hc₂
  have hcR : ∀ᵐ ω ∂P, Continuous ((c₁ • hB₁.itoIntegral H + c₂ • hB₂.itoIntegral H) · ω) :=
    ae_continuous_linearComb (hB₁.ae_continuous_itoIntegral hc₁ hH)
      (hB₂.ae_continuous_itoIntegral hc₂ hH)
  rw [indist_iff_forall_ae_eq (hU.ae_continuous_itoIntegral hcU hH) hcR]
  intro t
  obtain ⟨n, τ, a, C, -, hτ, ha, hbdd, herr⟩ := hH.exists_seq_simpleHolding_tendsto_eLpNorm
  have ha₂ := memLp_simpleHolding_coeffs (P := P) ha hbdd
  have ht1 := (hB₁.isBrownianItoIntegral_itoIntegral hc₁ hH).tendsto_simpleGains t n τ a
    (fun m ↦ (hτ m).monotoneOn) ha ha₂ (herr t)
  have ht2 := (hB₂.isBrownianItoIntegral_itoIntegral hc₂ hH).tendsto_simpleGains t n τ a
    (fun m ↦ (hτ m).monotoneOn) ha ha₂ (herr t)
  have hsum0 : Tendsto (fun m ↦ ‖c₁‖ₑ * eLpNorm (simpleGains (τ m) (n m) (a m) B₁ t -
      hB₁.itoIntegral H t) 2 P + ‖c₂‖ₑ * eLpNorm (simpleGains (τ m) (n m) (a m) B₂ t -
      hB₂.itoIntegral H t) 2 P) atTop (𝓝 0) := by
    have h1 := ENNReal.Tendsto.const_mul ht1 (Or.inr (eNorm_ne_top (x := c₁)))
    have h2 := ENNReal.Tendsto.const_mul ht2 (Or.inr (eNorm_ne_top (x := c₂)))
    simpa only [mul_zero, add_zero] using h1.add h2
  have htR : Tendsto (fun m ↦ eLpNorm (simpleGains (τ m) (n m) (a m) (c₁ • B₁ + c₂ • B₂) t -
      (c₁ • hB₁.itoIntegral H + c₂ • hB₂.itoIntegral H) t) 2 P) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum0 (fun _ ↦ zero_le) fun m ↦ by
      rw [show simpleGains (τ m) (n m) (a m) (c₁ • B₁ + c₂ • B₂) t -
            (c₁ • hB₁.itoIntegral H + c₂ • hB₂.itoIntegral H) t =
          c₁ • (simpleGains (τ m) (n m) (a m) B₁ t - hB₁.itoIntegral H t) +
          c₂ • (simpleGains (τ m) (n m) (a m) B₂ t - hB₂.itoIntegral H t) by
        ext ω; simp only [simpleGains_def, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [mul_sub, mul_sub, Finset.mul_sum, Finset.mul_sum]
        have hlc : ∑ j ∈ Finset.range (n m), a m j ω *
            ((c₁ * B₁ (min (τ m (j + 1)) t) ω + c₂ * B₂ (min (τ m (j + 1)) t) ω) -
             (c₁ * B₁ (min (τ m j) t) ω + c₂ * B₂ (min (τ m j) t) ω)) =
            (∑ j ∈ Finset.range (n m), c₁ * (a m j ω * (B₁ (min (τ m (j + 1)) t) ω -
              B₁ (min (τ m j) t) ω))) + ∑ j ∈ Finset.range (n m), c₂ * (a m j ω *
              (B₂ (min (τ m (j + 1)) t) ω - B₂ (min (τ m j) t) ω)) := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
        linarith]
      exact (eLpNorm_add_le one_le_two).trans (by rw [eLpNorm_const_smul, eLpNorm_const_smul])
  exact ae_eq_of_tendsto_eLpNorm_two
    (fun m ↦ hU.memLp_simpleGains (hτ m).monotoneOn (ha m) (ha₂ m) t)
    (hU.memLp_itoIntegral hcU hH t)
    (((hB₁.memLp_itoIntegral hc₁ hH t).const_mul c₁).add
      ((hB₂.memLp_itoIntegral hc₂ hH t).const_mul c₂))
    ((hU.isBrownianItoIntegral_itoIntegral hcU hH).tendsto_simpleGains t n τ a
      (fun m ↦ (hτ m).monotoneOn) ha ha₂ (herr t)) htR

/-- Transfer `IsFilteredCorrelatedBrownian` across an indistinguishable, `ℱ`-adapted replacement of
the second coordinate. -/
theorem IsFilteredCorrelatedBrownian.congr_snd {Y' : ℝ≥0 → Ω → ℝ}
    (hXY : IsFilteredCorrelatedBrownian ℱ ρ X Y P) (hY' : Y' ≡ᵐ[P] Y) (hadp : Adapted ℱ Y') :
    IsFilteredCorrelatedBrownian ℱ ρ X Y' P := by
  have := hXY.isProbabilityMeasure
  have hX := hXY.isFilteredPreBrownianReal_fst; have hY := hXY.isFilteredPreBrownianReal_snd
  have hcY' : ∀ᵐ ω ∂P, Continuous (Y' · ω) := by
    filter_upwards [hXY.ae_continuous_snd, hY'] with ω hc hω
    simpa only [show (Y' · ω) = (Y · ω) from funext hω] using hc
  have hFB' : IsFilteredPreBrownianReal ℱ Y' P :=
    (isFilteredPreBrownianReal_iff_martingale_and_sq_sub hadp hcY'
      ((hY'.ae_eq_eval 0).trans hY.eval_zero_ae_eq_zero)).mpr
      ⟨hY.martingale.congr hadp.stronglyAdapted fun t ↦ (hY'.ae_eq_eval t).symm,
       fun t ↦ (hY.memLp_eval t (by simp)).ae_eq (hY'.ae_eq_eval t).symm,
       hY.martingale_sq_sub.congr (fun t ↦ (((hadp t).pow_const 2).sub
         measurable_const).stronglyMeasurable) fun t ↦
         (hY'.ae_eq_eval t).mono fun _ hω ↦ by simp [hω]⟩
  exact ⟨hXY.mem_Icc, this, hX, hFB', hXY.ae_continuous_fst, hcY', hXY.martingale_mul_sub.congr
    (fun t ↦ (((hX.adapted t).mul (hadp t)).sub measurable_const).stronglyMeasurable)
    fun t ↦ (hY'.ae_eq_eval t).mono fun _ hω ↦ by simp [hω]⟩

private lemma condExp_martingale_sub_eq_zero [IsFiniteMeasure P] {M : ℝ≥0 → Ω → ℝ}
    (hM : Martingale M ℱ P) {u v : ℝ≥0} (huv : u ≤ v) : P[M v - M u | ℱ u] =ᵐ[P] 0 := by
  filter_upwards [MeasureTheory.condExp_sub (m := ℱ u) (hM.integrable v) (hM.integrable u),
    hM.condExp_ae_eq huv] with ω hs hm
  rw [condExp_of_stronglyMeasurable (ℱ.le u) (hM.stronglyAdapted u) (hM.integrable u)] at hs
  change P[M v - M u | ℱ u] ω = P[M v | ℱ u] ω - M u ω at hs; rw [hs, hm, sub_self]; rfl

private lemma condExp_mul_martingale_sub_eq_zero [IsFiniteMeasure P] {M : ℝ≥0 → Ω → ℝ}
    {Z : Ω → ℝ} {u v : ℝ≥0} (hM : Martingale M ℱ P) (huv : u ≤ v)
    (hZ : StronglyMeasurable[ℱ u] Z) (hZM : Integrable (Z * (M v - M u)) P) :
    P[Z * (M v - M u) | ℱ u] =ᵐ[P] 0 := by
  filter_upwards [condExp_mul_of_stronglyMeasurable_left (m := ℱ u) hZ hZM
      ((hM.integrable v).sub (hM.integrable u)),
    condExp_martingale_sub_eq_zero hM huv] with ω hm hz
  rw [hm, Pi.mul_apply, hz, Pi.zero_apply, mul_zero]

private lemma condExp_sub_mul_sub_eq_zero_of_zero {B₁ B₂ : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredCorrelatedBrownian ℱ 0 B₁ B₂ P) {u v : ℝ≥0} (huv : u ≤ v) :
    P[(B₁ v - B₁ u) * (B₂ v - B₂ u) | ℱ u] =ᵐ[P] 0 := by
  have := hB.isProbabilityMeasure
  have h1 := hB.isFilteredPreBrownianReal_fst; have h2 := hB.isFilteredPreBrownianReal_snd
  have h1v : MemLp (B₁ v) 2 P := h1.memLp_eval v (by simp)
  have h1u : MemLp (B₁ u) 2 P := h1.memLp_eval u (by simp)
  have h2v : MemLp (B₂ v) 2 P := h2.memLp_eval v (by simp)
  have h2u : MemLp (B₂ u) 2 P := h2.memLp_eval u (by simp)
  have i1 := (h1v.integrable_mul h2v).sub (h1u.integrable_mul h2u)
  have i2 := h1u.integrable_mul (h2v.sub h2u); have i3 := h2u.integrable_mul (h1v.sub h1u)
  have hmart0 : Martingale (fun t ↦ B₁ t * B₂ t) ℱ P :=
    hB.martingale_mul_sub.congr (fun t ↦ ((h1.adapted t).mul (h2.adapted t)).stronglyMeasurable)
      fun _ ↦ Eventually.of_forall fun _ ↦ by simp [Pi.mul_apply]
  rw [show (B₁ v - B₁ u) * (B₂ v - B₂ u) =
      (B₁ v * B₂ v - B₁ u * B₂ u) - B₁ u * (B₂ v - B₂ u) - B₂ u * (B₁ v - B₁ u) by
    ext ω; simp only [Pi.mul_apply, Pi.sub_apply]; ring]
  filter_upwards [MeasureTheory.condExp_sub (m := ℱ u) (i1.sub i2) i3,
    MeasureTheory.condExp_sub (m := ℱ u) i1 i2, condExp_martingale_sub_eq_zero hmart0 huv,
    condExp_mul_martingale_sub_eq_zero h2.martingale huv (h1.adapted u).stronglyMeasurable i2,
    condExp_mul_martingale_sub_eq_zero h1.martingale huv (h2.adapted u).stronglyMeasurable i3]
    with ω s3 s2 e12 e1 e2
  rw [s3, Pi.sub_apply, s2, Pi.sub_apply, e12, e1, e2]; simp

private lemma integral_mul_sub_eq_zero_of_adapted {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredPreBrownianReal ℱ B P) {u v : ℝ≥0} (huv : u ≤ v)
    {Z : Ω → ℝ} (hZ_sm : StronglyMeasurable[ℱ u] Z) (hZ_lp : MemLp Z 2 P) :
    ∫ ω, Z ω * (B v ω - B u ω) ∂P = 0 := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hD : MemLp (B v - B u) 2 P := (hB.memLp_eval v (by simp)).sub (hB.memLp_eval u (by simp))
  have hind : IndepFun Z (B v - B u) P := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_left (hB.indep_sub huv).symm hZ_sm.measurable.comap_le
  have hcov0 := hind.covariance_eq_zero hZ_lp hD
  rw [covariance_eq_sub hZ_lp hD] at hcov0
  have hmeanD : ∫ ω, (B v - B u) ω ∂P = 0 := by
    have hs := integral_sub ((hB.memLp_eval v (by simp)).integrable one_le_two)
      ((hB.memLp_eval u (by simp)).integrable one_le_two)
    rw [hB.integral_eval, hB.integral_eval, sub_zero] at hs; simpa only [Pi.sub_apply] using hs
  rw [hmeanD, mul_zero, sub_zero] at hcov0; exact hcov0

private lemma integral_bdd_mul_sub_mul_sub_eq_zero {B₁ B₂ : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredCorrelatedBrownian ℱ 0 B₁ B₂ P) {u₁ v₁ u₂ v₂ : ℝ≥0}
    (h1 : u₁ ≤ v₁) (h2 : u₂ ≤ v₂) {Z : Ω → ℝ} {C : ℝ}
    (hZ_sm : StronglyMeasurable[ℱ (max u₁ u₂)] Z) (hZ_bdd : ∀ ω, ‖Z ω‖ ≤ C) :
    ∫ ω, Z ω * ((B₁ v₁ ω - B₁ u₁ ω) * (B₂ v₂ ω - B₂ u₂ ω)) ∂P = 0 := by
  have := hB.isProbabilityMeasure
  have hB₁ := hB.isFilteredPreBrownianReal_fst; have hB₂ := hB.isFilteredPreBrownianReal_snd
  have mem_d (B : ℝ≥0 → Ω → ℝ) (hBt : IsFilteredPreBrownianReal ℱ B P) (a b : ℝ≥0) :
      MemLp (B b - B a) 2 P := (hBt.memLp_eval b (by simp)).sub (hBt.memLp_eval a (by simp))
  let u := max u₁ u₂; let v := min v₁ v₂
  have z_inc {A B : ℝ≥0 → Ω → ℝ} (hA : IsFilteredPreBrownianReal ℱ A P)
      (hB' : IsFilteredPreBrownianReal ℱ B P) {w₁ w₂ z₁ z₂ : ℝ≥0}
      (hw : w₁ ≤ w₂) (hz₁ : z₁ ≤ w₁) (hz₂ : z₂ ≤ w₁) (huw : u ≤ w₁) :
      ∫ ω, Z ω * (B z₂ ω - B z₁ ω) * (A w₂ ω - A w₁ ω) ∂P = 0 :=
    integral_mul_sub_eq_zero_of_adapted hA hw
      ((hZ_sm.mono (ℱ.mono huw)).mul (((hB'.adapted z₂).stronglyMeasurable.mono (ℱ.mono hz₂)).sub
        ((hB'.adapted z₁).stronglyMeasurable.mono (ℱ.mono hz₁))))
      (memLp_bdd_mul (hZ_sm.mono (ℱ.le _)).aestronglyMeasurable hZ_bdd (mem_d B hB' z₁ z₂))
  by_cases huv : u < v
  · have mk_i {A B : ℝ≥0 → Ω → ℝ} (hA : IsFilteredPreBrownianReal ℱ A P)
        (hB' : IsFilteredPreBrownianReal ℱ B P) (a₁ b₁ a₂ b₂ : ℝ≥0) :
        Integrable (fun ω ↦ Z ω * (B b₂ ω - B a₂ ω) * (A b₁ ω - A a₁ ω)) P :=
      (memLp_bdd_mul (hZ_sm.mono (ℱ.le _)).aestronglyMeasurable hZ_bdd
        (mem_d B hB' a₂ b₂)).integrable_mul (mem_d A hA a₁ b₁)
    let T₁ ω := Z ω * (B₂ v₂ ω - B₂ u₂ ω) * (B₁ v₁ ω - B₁ v ω)
    let T₂ ω := Z ω * (B₁ v ω - B₁ u₁ ω) * (B₂ v₂ ω - B₂ v ω)
    let T₃ ω := Z ω * (B₁ v ω - B₁ u ω) * (B₂ v ω - B₂ u ω)
    let T₄ ω := Z ω * (B₂ u ω - B₂ u₂ ω) * (B₁ v ω - B₁ u ω)
    let T₅ ω := Z ω * (B₁ u ω - B₁ u₁ ω) * (B₂ v ω - B₂ u ω)
    have hsplit : (fun ω ↦ Z ω * ((B₁ v₁ ω - B₁ u₁ ω) * (B₂ v₂ ω - B₂ u₂ ω))) =
        fun ω ↦ (((T₁ ω + T₂ ω) + T₃ ω) + T₄ ω) + T₅ ω := by
      ext ω
      have hu_prod : (B₁ u ω - B₁ u₁ ω) * (B₂ u ω - B₂ u₂ ω) = 0 := by
        rcases le_total u₁ u₂ with h12 | h21
        · simp [u, max_eq_right h12]
        · simp [u, max_eq_left h21]
      dsimp [T₁, T₂, T₃, T₄, T₅]; linear_combination Z ω * hu_prod
    have hT1 : ∫ ω, T₁ ω ∂P = 0 := by
      rcases min_cases v₁ v₂ with ⟨hm, _⟩ | ⟨hm, _⟩
      · simp [T₁, v, hm]
      · exact z_inc hB₁ hB₂ (min_le_left _ _) ((le_max_right u₁ u₂).trans huv.le) hm.symm.le huv.le
    have hT2 : ∫ ω, T₂ ω ∂P = 0 := by
      rcases min_cases v₁ v₂ with ⟨hm, _⟩ | ⟨hm, _⟩
      · exact z_inc hB₂ hB₁ (min_le_right _ _) ((le_max_left u₁ u₂).trans huv.le) le_rfl huv.le
      · simp [T₂, v, hm]
    have hT3 : ∫ ω, T₃ ω ∂P = 0 := by
      have hint : Integrable (Z * ((B₁ v - B₁ u) * (B₂ v - B₂ u))) P :=
        (mk_i hB₂ hB₁ u v u v).congr
          (.of_forall fun ω ↦ by simp only [Pi.mul_apply, Pi.sub_apply]; ring)
      have hce : P[Z * ((B₁ v - B₁ u) * (B₂ v - B₂ u)) | ℱ u] =ᵐ[P] 0 := by
        filter_upwards [condExp_mul_of_stronglyMeasurable_left (m := ℱ u) hZ_sm hint
            ((mem_d B₁ hB₁ u v).integrable_mul (mem_d B₂ hB₂ u v)),
          condExp_sub_mul_sub_eq_zero_of_zero hB huv.le] with ω hm hz
        rw [hm, Pi.mul_apply, hz, Pi.zero_apply, mul_zero]
      have hi := (integral_condExp (m := ℱ u) (μ := P) (ℱ.le u)
        (f := Z * ((B₁ v - B₁ u) * (B₂ v - B₂ u)))).symm
      rw [integral_congr_ae hce] at hi
      simpa only [T₃, Pi.mul_apply, Pi.sub_apply, Pi.zero_apply, integral_zero, mul_assoc] using hi
    have hi1 := mk_i hB₁ hB₂ v v₁ u₂ v₂; have hi2 := mk_i hB₂ hB₁ v v₂ u₁ v
    have hi3 := mk_i hB₂ hB₁ u v u v; have hi4 := mk_i hB₁ hB₂ u v u₂ u
    have hi5 := mk_i hB₂ hB₁ u v u₁ u
    rw [hsplit, integral_add (f := fun ω ↦ ((T₁ ω + T₂ ω) + T₃ ω) + T₄ ω)
        (((hi1.add hi2).add hi3).add hi4) hi5,
      integral_add (f := fun ω ↦ (T₁ ω + T₂ ω) + T₃ ω) ((hi1.add hi2).add hi3) hi4,
      integral_add (f := fun ω ↦ T₁ ω + T₂ ω) (hi1.add hi2) hi3, integral_add hi1 hi2,
      hT1, hT2, hT3, z_inc hB₁ hB₂ huv.le (le_max_right u₁ u₂) le_rfl le_rfl,
      z_inc hB₂ hB₁ huv.le (le_max_left u₁ u₂) le_rfl le_rfl]; ring
  · have hvu : v ≤ u := le_of_not_gt huv
    rcases le_total u₁ u₂ with h12 | h21 <;> rcases min_cases v₁ v₂ with ⟨hm, _⟩ | ⟨hm, _⟩
    · simpa only [mul_assoc] using z_inc hB₂ hB₁ h2 h12
        (by simpa only [v, u, hm, max_eq_right h12] using hvu) (max_eq_right h12 ▸ le_rfl)
    · simp [le_antisymm (by simpa only [v, u, hm, max_eq_right h12] using hvu) h2]
    · simp [le_antisymm (by simpa only [v, u, hm, max_eq_left h21] using hvu) h1]
    · rw [show (fun ω ↦ Z ω * ((B₁ v₁ ω - B₁ u₁ ω) * (B₂ v₂ ω - B₂ u₂ ω))) =
        fun ω ↦ Z ω * (B₂ v₂ ω - B₂ u₂ ω) * (B₁ v₁ ω - B₁ u₁ ω) by ext ω; ring]
      exact z_inc hB₁ hB₂ h1 h21 (by simpa only [v, u, hm, max_eq_left h21] using hvu)
        (max_eq_left h21 ▸ le_rfl)

private lemma simpleGains_sub_eq_sum {τ : ℕ → ℝ≥0} {n : ℕ} {a : ℕ → Ω → ℝ}
    {B : ℝ≥0 → Ω → ℝ} {s t : ℝ≥0} (hst : s ≤ t) (hτ : MonotoneOn τ (Set.Iic n)) (ω : Ω) :
    simpleGains τ n a B t ω - simpleGains τ n a B s ω =
      ∑ j ∈ Finset.range n, a j ω *
        (B (max s (min (τ (j + 1)) t)) ω - B (max s (min (τ j) t)) ω) := by
  simp only [simpleGains_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_lt := Finset.mem_range.mp hj
  have hab := hτ (Nat.le_of_lt hj_lt) (Nat.succ_le_of_lt hj_lt) (Nat.le_succ j)
  rcases le_total (τ (j + 1)) s with h1 | h1
  · have h2 := hab.trans h1
    rw [min_eq_left (h1.trans hst), min_eq_left (h2.trans hst), min_eq_left h1, min_eq_left h2,
      max_eq_left h1, max_eq_left h2]; ring
  · rcases le_total (τ j) s with h2 | h2
    · rw [min_eq_left (h2.trans hst), min_eq_right h1, min_eq_left h2, max_eq_left h2,
        max_eq_right (le_min h1 hst)]; ring
    · rw [min_eq_right h2, min_eq_right (h2.trans hab), max_eq_right (le_min h2 hst),
        max_eq_right (le_min (h2.trans hab) hst)]; ring

private lemma tendsto_eLpNorm_diff_simpleGains {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hc : ∀ᵐ ω ∂P, Continuous (B · ω))
    {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H) (s t : ℝ≥0)
    {n : ℕ → ℕ} {τ : ℕ → ℕ → ℝ≥0} {a : ℕ → ℕ → Ω → ℝ} {C : ℕ → ℝ}
    (hτ : ∀ m, StrictMonoOn (τ m) (Set.Iic (n m)))
    (ha : ∀ m j, j < n m → StronglyMeasurable[ℱ (τ m j)] (a m j))
    (hb : ∀ m j, j < n m → ∀ ω, ‖a m j ω‖ ≤ C m)
    (herr : ∀ T : ℝ≥0, Tendsto (fun m ↦ eLpNorm
      (fun p ↦ simpleHolding (τ m) (n m) (a m) p.1 p.2 - H p.1 p.2) 2
        ((timeMeasure T).prod P)) atTop (𝓝 0)) :
    Tendsto (fun m ↦ eLpNorm ((simpleGains (τ m) (n m) (a m) B t -
        simpleGains (τ m) (n m) (a m) B s) - (hB.itoIntegral H t - hB.itoIntegral H s)) 2 P)
      atTop (𝓝 0) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have ha₂ := memLp_simpleHolding_coeffs (P := P) ha hb
  have ht_t := (hB.isBrownianItoIntegral_itoIntegral hc hH).tendsto_simpleGains t n τ a
    (fun m ↦ (hτ m).monotoneOn) ha ha₂ (herr t)
  have ht_s := (hB.isBrownianItoIntegral_itoIntegral hc hH).tendsto_simpleGains s n τ a
    (fun m ↦ (hτ m).monotoneOn) ha ha₂ (herr s)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using ht_t.add ht_s) (fun _ ↦ zero_le) fun m ↦ ?_
  rw [show (simpleGains (τ m) (n m) (a m) B t - simpleGains (τ m) (n m) (a m) B s) -
      (hB.itoIntegral H t - hB.itoIntegral H s) =
      (simpleGains (τ m) (n m) (a m) B t - hB.itoIntegral H t) -
      (simpleGains (τ m) (n m) (a m) B s - hB.itoIntegral H s) by ext ω; simp; ring]
  exact eLpNorm_sub_le one_le_two

private lemma inner_L2_indicator_eq {f g : Ω → ℝ} {A : Set Ω} (hAm : MeasurableSet A)
    (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    inner ℝ (hf.toLp f : Lp ℝ 2 P)
        ((hg.indicator hAm.nullMeasurableSet).toLp (A.indicator g) : Lp ℝ 2 P) =
      ∫ ω in A, f ω * g ω ∂P := by
  rw [L2.inner_def, ← integral_indicator hAm]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, (hg.indicator hAm.nullMeasurableSet).coeFn_toLp] with ω h1 h2
  rw [h1, h2]; by_cases hω : ω ∈ A <;> simp [indicator_of_mem, indicator_of_notMem, hω, mul_comm]

/-- **Orthogonal Itô integral product martingale**: if `IsFilteredCorrelatedBrownian ℱ 0 B₁ B₂ P`
and `H, K : ℝ≥0 → Ω → ℝ` are `BrownianIntegrable ℱ P`, then `t ↦ hB₁.itoIntegral H t *
hB₂.itoIntegral K t` is an `(ℱ, P)`-martingale. -/
theorem IsFilteredCorrelatedBrownian.martingale_itoIntegral_mul_of_zero {B₁ B₂ : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredCorrelatedBrownian ℱ 0 B₁ B₂ P) {H K : ℝ≥0 → Ω → ℝ}
    (hH : BrownianIntegrable ℱ P H) (hK : BrownianIntegrable ℱ P K) :
    Martingale (fun t ω ↦ hB.isFilteredPreBrownianReal_fst.itoIntegral H t ω *
      hB.isFilteredPreBrownianReal_snd.itoIntegral K t ω) ℱ P := by
  have := hB.isProbabilityMeasure
  have hB₁ := hB.isFilteredPreBrownianReal_fst; have hB₂ := hB.isFilteredPreBrownianReal_snd
  have hc₁ := hB.ae_continuous_fst; have hc₂ := hB.ae_continuous_snd
  let M₁ := hB₁.itoIntegral H; let M₂ := hB₂.itoIntegral K
  have hM₁ := hB₁.martingale_itoIntegral hc₁ hH; have hM₂ := hB₂.martingale_itoIntegral hc₂ hK
  refine ⟨fun t ↦ (hM₁.stronglyAdapted t).mul (hM₂.stronglyAdapted t), fun {s t} hst ↦ ?_⟩
  have hL2_1 (u : ℝ≥0) : MemLp (M₁ u) 2 P := hB₁.memLp_itoIntegral hc₁ hH u
  have hL2_2 (u : ℝ≥0) : MemLp (M₂ u) 2 P := hB₂.memLp_itoIntegral hc₂ hK u
  have hD₁ := (hL2_1 t).sub (hL2_1 s); have hD₂ := (hL2_2 t).sub (hL2_2 s)
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s)
    ((hL2_1 t).integrable_mul (hL2_2 t))
    (fun _ _ _ ↦ ((hL2_1 s).integrable_mul (hL2_2 s)).integrableOn) (fun A hA _ ↦ ?_)
    ((hM₁.stronglyAdapted s).mul (hM₂.stronglyAdapted s)).aestronglyMeasurable).symm
  have hAm : MeasurableSet A := ℱ.le s A hA
  have hsub : ∫ ω in A, (M₁ t ω * M₂ t ω - M₁ s ω * M₂ s ω) ∂P = 0 := by
    have i12 := (hL2_1 s).integrable_mul hD₂; have i21 := (hL2_2 s).integrable_mul hD₁
    have i22 := hD₁.integrable_mul hD₂
    have hI1 : ∫ ω in A, (M₁ s * (M₂ t - M₂ s)) ω ∂P = 0 := by
      rw [← setIntegral_condExp (ℱ.le s) i12 hA]
      exact setIntegral_eq_zero_of_ae_eq_zero
        ((condExp_mul_martingale_sub_eq_zero hM₂ hst (hM₁.stronglyAdapted s) i12).mono
          fun _ hω _ ↦ hω)
    have hI2 : ∫ ω in A, (M₂ s * (M₁ t - M₁ s)) ω ∂P = 0 := by
      rw [← setIntegral_condExp (ℱ.le s) i21 hA]
      exact setIntegral_eq_zero_of_ae_eq_zero
        ((condExp_mul_martingale_sub_eq_zero hM₁ hst (hM₂.stronglyAdapted s) i21).mono
          fun _ hω _ ↦ hω)
    have hI3 : ∫ ω in A, ((M₁ t - M₁ s) * (M₂ t - M₂ s)) ω ∂P = 0 := by
      obtain ⟨n₁, τ₁, a₁, C₁, -, hτ₁, ha₁, hb₁, herr₁⟩ :=
        hH.exists_seq_simpleHolding_tendsto_eLpNorm
      obtain ⟨n₂, τ₂, a₂, C₂, -, hτ₂, ha₂, hb₂, herr₂⟩ :=
        hK.exists_seq_simpleHolding_tendsto_eLpNorm
      have ha1₂ := memLp_simpleHolding_coeffs (P := P) ha₁ hb₁
      have ha2₂ := memLp_simpleHolding_coeffs (P := P) ha₂ hb₂
      let D₁ (m : ℕ) := simpleGains (τ₁ m) (n₁ m) (a₁ m) B₁ t -
        simpleGains (τ₁ m) (n₁ m) (a₁ m) B₁ s
      let D₂ (m : ℕ) := simpleGains (τ₂ m) (n₂ m) (a₂ m) B₂ t -
        simpleGains (τ₂ m) (n₂ m) (a₂ m) B₂ s
      have hD1_lp (m : ℕ) : MemLp (D₁ m) 2 P :=
        (hB₁.memLp_simpleGains (hτ₁ m).monotoneOn (ha₁ m) (ha1₂ m) t).sub
          (hB₁.memLp_simpleGains (hτ₁ m).monotoneOn (ha₁ m) (ha1₂ m) s)
      have hD2_lp (m : ℕ) : MemLp (D₂ m) 2 P :=
        (hB₂.memLp_simpleGains (hτ₂ m).monotoneOn (ha₂ m) (ha2₂ m) t).sub
          (hB₂.memLp_simpleGains (hτ₂ m).monotoneOn (ha₂ m) (ha2₂ m) s)
      have hD_approx (m : ℕ) : ∫ ω in A, D₁ m ω * D₂ m ω ∂P = 0 := by
        rw [← integral_indicator hAm]
        have hZ_bdd {j k : ℕ} (hj : j < n₁ m) (hk : k < n₂ m) (ω : Ω) :
            ‖A.indicator (fun ω' ↦ a₁ m j ω' * a₂ m k ω') ω‖ ≤
              max (C₁ m) 0 * max (C₂ m) 0 := by
          by_cases hω : ω ∈ A
          · rw [indicator_of_mem hω, norm_mul]
            exact mul_le_mul ((hb₁ m j hj ω).trans (le_max_left _ _))
              ((hb₂ m k hk ω).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)
          · rw [indicator_of_notMem hω, norm_zero]; positivity
        have hterm_int {j k : ℕ} (hj : j < n₁ m) (hk : k < n₂ m) :
            Integrable (fun ω ↦ (A.indicator (fun ω' ↦ a₁ m j ω' * a₂ m k ω') ω) *
              ((B₁ (max s (min (τ₁ m (j + 1)) t)) ω - B₁ (max s (min (τ₁ m j) t)) ω) *
               (B₂ (max s (min (τ₂ m (k + 1)) t)) ω - B₂ (max s (min (τ₂ m k) t)) ω))) P := by
          have hZ_sm : StronglyMeasurable (A.indicator (fun ω' ↦ a₁ m j ω' * a₂ m k ω')) :=
            (((ha₁ m j hj).mono (ℱ.le _)).mul ((ha₂ m k hk).mono (ℱ.le _))).indicator hAm
          have d1 : MemLp (B₁ (max s (min (τ₁ m (j + 1)) t)) - B₁ (max s (min (τ₁ m j) t))) 2 P :=
            (hB₁.memLp_eval _ (by simp)).sub (hB₁.memLp_eval _ (by simp))
          have d2 : MemLp (B₂ (max s (min (τ₂ m (k + 1)) t)) - B₂ (max s (min (τ₂ m k) t))) 2 P :=
            (hB₂.memLp_eval _ (by simp)).sub (hB₂.memLp_eval _ (by simp))
          exact ((memLp_bdd_mul hZ_sm.aestronglyMeasurable (hZ_bdd hj hk) d1).integrable_mul
            d2).congr (.of_forall fun ω ↦ by simp only [Pi.mul_apply, Pi.sub_apply]; ring)
        rw [show (fun ω ↦ A.indicator (fun ω' ↦ D₁ m ω' * D₂ m ω') ω) =
            fun ω ↦ ∑ j ∈ Finset.range (n₁ m), ∑ k ∈ Finset.range (n₂ m),
              (A.indicator (fun ω' ↦ a₁ m j ω' * a₂ m k ω') ω) *
                ((B₁ (max s (min (τ₁ m (j + 1)) t)) ω - B₁ (max s (min (τ₁ m j) t)) ω) *
                 (B₂ (max s (min (τ₂ m (k + 1)) t)) ω - B₂ (max s (min (τ₂ m k) t)) ω)) by
            ext ω; by_cases hω : ω ∈ A
            · simp only [indicator_of_mem hω, D₁, D₂, Pi.sub_apply]
              rw [simpleGains_sub_eq_sum hst (hτ₁ m).monotoneOn,
                simpleGains_sub_eq_sum hst (hτ₂ m).monotoneOn, Finset.sum_mul]
              exact Finset.sum_congr rfl fun j _ ↦ by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
            · simp [indicator_of_notMem hω],
          integral_finsetSum _ fun j hj ↦ integrable_finsetSum _ fun k hk ↦
            hterm_int (Finset.mem_range.mp hj) (Finset.mem_range.mp hk)]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [integral_finsetSum _ fun k hk ↦
          hterm_int (Finset.mem_range.mp hj) (Finset.mem_range.mp hk)]
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hj' := Finset.mem_range.mp hj; have hk' := Finset.mem_range.mp hk
        have hτ1_le := (hτ₁ m).monotoneOn (Nat.le_of_lt hj') (Nat.succ_le_of_lt hj') (Nat.le_succ j)
        have hτ2_le := (hτ₂ m).monotoneOn (Nat.le_of_lt hk') (Nat.succ_le_of_lt hk') (Nat.le_succ k)
        by_cases ht1 : t < τ₁ m j
        · simp [min_eq_right ht1.le, min_eq_right (ht1.le.trans hτ1_le)]
        · by_cases ht2 : t < τ₂ m k
          · simp [min_eq_right ht2.le, min_eq_right (ht2.le.trans hτ2_le)]
          · exact integral_bdd_mul_sub_mul_sub_eq_zero hB
              (max_le (le_max_left _ _) ((min_le_min_right t hτ1_le).trans (le_max_right _ _)))
              (max_le (le_max_left _ _) ((min_le_min_right t hτ2_le).trans (le_max_right _ _)))
              ((((ha₁ m j hj').mono (ℱ.mono (((le_min le_rfl (le_of_not_gt ht1)).trans
                  (le_max_right s _)).trans (le_max_left _ _)))).mul
                ((ha₂ m k hk').mono (ℱ.mono (((le_min le_rfl (le_of_not_gt ht2)).trans
                  (le_max_right s _)).trans (le_max_right _ _))))).indicator
                (ℱ.mono ((le_max_left s _).trans (le_max_left _ _)) A hA)) (hZ_bdd hj' hk')
      let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨one_le_two⟩
      have hAmN := hAm.nullMeasurableSet (μ := P)
      have hL2_1 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' D₁ hD1_lp (M₁ t - M₁ s) hD₁).mpr
        (tendsto_eLpNorm_diff_simpleGains hB₁ hc₁ hH s t hτ₁ ha₁ hb₁ herr₁)
      have hL2_2 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun m ↦ A.indicator (D₂ m))
        (fun m ↦ (hD2_lp m).indicator hAmN) (A.indicator (M₂ t - M₂ s))
        (hD₂.indicator hAmN)).mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (tendsto_eLpNorm_diff_simpleGains hB₂ hc₂ hK s t hτ₂ ha₂ hb₂ herr₂) (fun _ ↦ zero_le)
          fun m ↦ eLpNorm_mono (((hD2_lp m).indicator hAmN).sub
            (hD₂.indicator hAmN)).aestronglyMeasurable fun ω ↦ by
              by_cases hω : ω ∈ A
              · simp [D₂, M₂, Pi.sub_apply, indicator_of_mem hω]
              · simp [Pi.sub_apply, indicator_of_notMem hω])
      simpa only [Pi.mul_apply, Pi.sub_apply] using
        (inner_L2_indicator_eq hAm hD₁ hD₂).symm.trans (tendsto_nhds_unique (hL2_1.inner hL2_2)
          (tendsto_const_nhds.congr fun m ↦ by
            rw [inner_L2_indicator_eq hAm (hD1_lp m) (hD2_lp m), hD_approx m]))
    rw [show (fun ω ↦ M₁ t ω * M₂ t ω - M₁ s ω * M₂ s ω) =
        fun ω ↦ ((M₁ s * (M₂ t - M₂ s)) ω + (M₂ s * (M₁ t - M₁ s)) ω) +
          ((M₁ t - M₁ s) * (M₂ t - M₂ s)) ω by ext ω; simp only [Pi.mul_apply, Pi.sub_apply]; ring,
      integral_add (f := fun ω ↦ (M₁ s * (M₂ t - M₂ s)) ω + (M₂ s * (M₁ t - M₁ s)) ω)
        (g := (M₁ t - M₁ s) * (M₂ t - M₂ s)) (i12.add i21).integrableOn i22.integrableOn,
      integral_add (f := M₁ s * (M₂ t - M₂ s)) (g := M₂ s * (M₁ t - M₁ s))
        i12.integrableOn i21.integrableOn, hI1, hI2, hI3, add_zero, add_zero]
  have hs := integral_sub (μ := P.restrict A) (f := M₁ t * M₂ t) (g := M₁ s * M₂ s)
    ((hL2_1 t).integrable_mul (hL2_2 t)).integrableOn
    ((hL2_1 s).integrable_mul (hL2_2 s)).integrableOn
  change (∫ ω in A, (M₁ t ω * M₂ t ω - M₁ s ω * M₂ s ω) ∂P) =
    (∫ ω in A, (M₁ t * M₂ t) ω ∂P) - ∫ ω in A, (M₁ s * M₂ s) ω ∂P at hs; linarith

/-- **Correlated Itô integral cross-covariation martingale**: for any `ρ ∈ [-1, 1]`,
`IsFilteredCorrelatedBrownian ℱ ρ X Y P`, and `H, K ∈ BrownianIntegrable ℱ P`, the compensated
product `t ↦ hX.itoIntegral H t * hY.itoIntegral K t - ρ * itoCovariation H K t` is an
`(ℱ, P)`-martingale. -/
theorem IsFilteredCorrelatedBrownian.martingale_itoIntegral_mul_sub_itoCovariation
    (hXY : IsFilteredCorrelatedBrownian ℱ ρ X Y P) {H K : ℝ≥0 → Ω → ℝ}
    (hH : BrownianIntegrable ℱ P H) (hK : BrownianIntegrable ℱ P K) :
    Martingale (fun t ω ↦ hXY.isFilteredPreBrownianReal_fst.itoIntegral H t ω *
      hXY.isFilteredPreBrownianReal_snd.itoIntegral K t ω - ρ * itoCovariation H K t ω) ℱ P := by
  have := hXY.isProbabilityMeasure
  have hX := hXY.isFilteredPreBrownianReal_fst; have hY := hXY.isFilteredPreBrownianReal_snd
  have hcX := hXY.ae_continuous_fst; have hcY := hXY.ae_continuous_snd
  have hadp : StronglyAdapted ℱ (fun t ω ↦ hX.itoIntegral H t ω * hY.itoIntegral K t ω -
      ρ * itoCovariation H K t ω) := fun t ↦
    (((hX.martingale_itoIntegral hcX hH).stronglyAdapted t).mul
      ((hY.martingale_itoIntegral hcY hK).stronglyAdapted t)).sub
      ((isStronglyPredictable_itoCovariation hH.isStronglyPredictable
        hK.isStronglyPredictable).stronglyAdapted t |>.const_mul ρ)
  rcases eq_or_lt_of_le hXY.mem_Icc.1 with rfl | hgt
  · have hXY_neg := hXY.neg_right; rw [neg_neg] at hXY_neg
    have hYneg := hXY_neg.isFilteredPreBrownianReal_snd; have hcYneg := hXY_neg.ae_continuous_snd
    have hU : IsFilteredPreBrownianReal ℱ ((-1 : ℝ) • Y + (0 : ℝ) • X) P :=
      (show (-Y) = (-1 : ℝ) • Y + (0 : ℝ) • X by ext t ω; simp) ▸ hYneg
    have hlin := (itoIntegral_congr_driver_indist hYneg hU hcYneg (ae_continuous_linearComb hcY hcX)
      (Eventually.of_forall fun _ _ ↦ by simp) hK).trans
      (itoIntegral_linearComb_driver_indist hU hY hX hcY hcX hK)
    have hKY : hY.itoIntegral K ≡ᵐ[P] (-1 : ℝ) • hX.itoIntegral K := by
      filter_upwards [hlin, itoIntegral_congr_driver_indist hYneg hX hcYneg hcX
        hXY_neg.symm.indist_of_one hK] with ω h1 h2 t
      have h1' := h1 t; have h2' := h2 t
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_mul, add_zero] at h1' ⊢; linarith
    refine ((hX.martingale_itoIntegral_mul_sub_itoCovariation hcX hH hK).smul (-1 : ℝ)).congr
      hadp fun t ↦ (hKY.ae_eq_eval t).mono fun ω hω ↦ by
        simp only [Pi.smul_apply, smul_eq_mul] at hω ⊢; rw [hω]; ring
  · rcases eq_or_lt_of_le hXY.mem_Icc.2 with rfl | hlt
    · refine (hX.martingale_itoIntegral_mul_sub_itoCovariation hcX hH hK).congr hadp fun t ↦
        ((itoIntegral_congr_driver_indist hY hX hcY hcX hXY.symm.indist_of_one hK).ae_eq_eval
          t).mono fun ω hω ↦ by simp [hω]
    · have hρ_oo : ρ ∈ Set.Ioo (-1 : ℝ) 1 := ⟨hgt, hlt⟩
      have hXB := hXY.isFilteredCorrelatedBrownian_decorrelatedBMCoord hρ_oo
      have hB := hXB.isFilteredPreBrownianReal_snd; have hcB := hXB.ae_continuous_snd
      have hU : IsFilteredPreBrownianReal ℱ
          (ρ • X + Real.sqrt (1 - ρ ^ 2) • decorrelatedBMCoord ρ X Y) P :=
        (show Y = ρ • X + Real.sqrt (1 - ρ ^ 2) • decorrelatedBMCoord ρ X Y by
          ext t ω; exact eq_add_mul_decorrelatedBMCoord hρ_oo X Y t ω) ▸ hY
      have hY_lin := (itoIntegral_congr_driver_indist hY hU hcY (ae_continuous_linearComb hcX hcB)
        (Eventually.of_forall fun ω t ↦ eq_add_mul_decorrelatedBMCoord hρ_oo X Y t ω) hK).trans
        (itoIntegral_linearComb_driver_indist hU hX hB hcX hcB hK)
      refine (((hX.martingale_itoIntegral_mul_sub_itoCovariation hcX hH hK).smul ρ).add
        ((hXB.martingale_itoIntegral_mul_of_zero hH hK).smul
          (Real.sqrt (1 - ρ ^ 2)))).congr hadp fun t ↦ (hY_lin.ae_eq_eval t).mono fun ω hω ↦ by
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hω ⊢; rw [hω]; ring

/-- Predictable indicator Lévy switching between two correlated Brownian copies built from
`W : Fin 3 → ℝ≥0 → Ω → ℝ` and a strongly predictable process `H : ℝ≥0 → Ω → ℝ`. -/
@[expose]
def switchedCorrelatedBM (ℱ : Filtration ℝ≥0 mΩ) (W : Fin 3 → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (ρ : ℝ) (H : ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ := by
  classical
  exact if h : IsFilteredIndepPreBrownian ℱ W P ∧ ρ ∈ Set.Icc (-1 : ℝ) 1 then
    (IsFilteredIndepPreBrownian.isFilteredPreBrownianReal_pair h.1 h.2
      (show (0 : Fin 3) ≠ 1 by decide)).itoIntegral H +
    (IsFilteredIndepPreBrownian.isFilteredPreBrownianReal_pair h.1 h.2
      (show (0 : Fin 3) ≠ 2 by decide)).itoIntegral (1 - H)
  else 0

/-- Definitional unfolding of `switchedCorrelatedBM` under valid hypotheses. -/
theorem switchedCorrelatedBM_eq {W : Fin 3 → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1)
    (H : ℝ≥0 → Ω → ℝ) :
    switchedCorrelatedBM ℱ W P ρ H =
      (IsFilteredIndepPreBrownian.isFilteredPreBrownianReal_pair hW hρ
        (show (0 : Fin 3) ≠ 1 by decide)).itoIntegral H +
      (IsFilteredIndepPreBrownian.isFilteredPreBrownianReal_pair hW hρ
        (show (0 : Fin 3) ≠ 2 by decide)).itoIntegral (1 - H) := by
  classical simp [switchedCorrelatedBM, hW, hρ]

private lemma isStronglyPredictable_one_sub {H : ℝ≥0 → Ω → ℝ} [IsProbabilityMeasure P]
    (hH : IsStronglyPredictable ℱ H) : IsStronglyPredictable ℱ (1 - H) := by
  have h1 := ((brownianIntegrable_const_iff (ℱ := ℱ) (P := P) (ξ := fun _ ↦ (1 : ℝ))).mpr
    ⟨stronglyMeasurable_const, memLp_const 1⟩).isStronglyPredictable
  rw [show (1 - H) = fun t ω ↦ (1 : ℝ) + (-1 : ℝ) * H t ω by ext t ω; simp; ring]
  exact h1.add (hH.const_mul (-1))

private lemma isFilteredPreBrownianReal_itoIntegral_add_of_zero {B₁ B₂ G₁ G₂ : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredCorrelatedBrownian ℱ 0 B₁ B₂ P)
    (hG₁ : BrownianIntegrable ℱ P G₁) (hG₂ : BrownianIntegrable ℱ P G₂)
    (hunit : ∀ s ω, G₁ s ω ^ 2 + G₂ s ω ^ 2 = 1) :
    IsFilteredPreBrownianReal ℱ (hB.isFilteredPreBrownianReal_fst.itoIntegral G₁ +
      hB.isFilteredPreBrownianReal_snd.itoIntegral G₂) P := by
  have := hB.isProbabilityMeasure
  have hB₁ := hB.isFilteredPreBrownianReal_fst; have hB₂ := hB.isFilteredPreBrownianReal_snd
  have hc₁ := hB.ae_continuous_fst; have hc₂ := hB.ae_continuous_snd
  let Z := hB₁.itoIntegral G₁ + hB₂.itoIntegral G₂
  have hadp : Adapted ℱ Z := fun t ↦
    ((hB₁.martingale_itoIntegral hc₁ hG₁).stronglyAdapted t).measurable.add
      ((hB₂.martingale_itoIntegral hc₂ hG₂).stronglyAdapted t).measurable
  have hcZ : ∀ᵐ ω ∂P, Continuous (Z · ω) := by
    filter_upwards [hB₁.ae_continuous_itoIntegral hc₁ hG₁,
      hB₂.ae_continuous_itoIntegral hc₂ hG₂] with ω ha hb; exact ha.add hb
  have h0Z : Z 0 =ᵐ[P] 0 := by
    filter_upwards [hB₁.itoIntegral_zero_ae_eq hc₁ hG₁,
      hB₂.itoIntegral_zero_ae_eq hc₂ hG₂] with ω ha hb; simp [Z, ha, hb]
  have hMsq : Martingale (fun t ω ↦ Z t ω ^ 2 - (t : ℝ)) ℱ P := by
    refine (((hB₁.martingale_sq_itoIntegral_sub_itoQuadVar hc₁ hG₁).add
      (hB₂.martingale_sq_itoIntegral_sub_itoQuadVar hc₂ hG₂)).add
      ((hB.martingale_itoIntegral_mul_of_zero hG₁ hG₂).smul (2 : ℝ))).congr
      (fun t ↦ (((hadp t).pow_const 2).sub measurable_const).stronglyMeasurable)
      fun t ↦ Eventually.of_forall fun ω ↦ ?_
    have heq : nnvolume.restrict (Ioc 0 t) = timeMeasure t := by rw [nnvolume_def, timeMeasure_def]
    have hi {G : ℝ≥0 → Ω → ℝ} (hG : BrownianIntegrable ℱ P G) (hle : ∀ s, G s ω ^ 2 ≤ 1) :
        IntegrableOn (fun s ↦ G s ω ^ 2) (Ioc 0 t) nnvolume := by
      change Integrable _ (nnvolume.restrict (Ioc 0 t)); rw [heq]
      exact (MemLp.of_bound (((hG.isStronglyPredictable.mono ℱ.predictable_le_prod).measurable.comp
        (measurable_id.prodMk measurable_const)).pow_const 2).aestronglyMeasurable 1
        (.of_forall fun s ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hle s)).integrable one_le_two
    have hqv : itoQuadVar G₁ t ω + itoQuadVar G₂ t ω = (t : ℝ) := by
      simp only [itoQuadVar_apply]
      rw [← integral_add (hi hG₁ fun s ↦ by linarith [hunit s ω, sq_nonneg (G₂ s ω)])
            (hi hG₂ fun s ↦ by linarith [hunit s ω, sq_nonneg (G₁ s ω)]),
        show (fun s ↦ G₁ s ω ^ 2 + G₂ s ω ^ 2) = fun _ ↦ (1 : ℝ) from funext fun s ↦ hunit s ω,
        setIntegral_const, smul_eq_mul, mul_one, Measure.real_def,
        ← Measure.restrict_apply_univ (μ := nnvolume) (s := Ioc 0 t), heq, timeMeasure_univ,
        ENNReal.coe_toReal]
    simp only [Z, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith
  exact (isFilteredPreBrownianReal_iff_martingale_and_sq_sub hadp hcZ h0Z).mpr
    ⟨(hB₁.martingale_itoIntegral hc₁ hG₁).add (hB₂.martingale_itoIntegral hc₂ hG₂),
     fun t ↦ (hB₁.memLp_itoIntegral hc₁ hG₁ t).add (hB₂.memLp_itoIntegral hc₂ hG₂ t), hMsq⟩

/-- **Predictable indicator Lévy switching theorem**: switching between two correlated Brownian
copies along a `{0, 1}`-valued strongly predictable process preserves
`IsFilteredCorrelatedBrownian ℱ ρ`. -/
theorem isFilteredCorrelatedBrownian_switchedCorrelatedBM
    {W : Fin 3 → ℝ≥0 → Ω → ℝ} (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ i : Fin 3, ∀ᵐ ω ∂P, Continuous (W i · ω)) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1)
    {H : ℝ≥0 → Ω → ℝ} (hH : IsStronglyPredictable ℱ H)
    (hH01 : ∀ t ω, H t ω = 0 ∨ H t ω = 1) :
    IsFilteredCorrelatedBrownian ℱ ρ (W 0) (switchedCorrelatedBM ℱ W P ρ H) P := by
  have := hW.isProbabilityMeasure
  have h0 := hW.coord_isFilteredPreBrownianReal 0
  have hW1 := hW.coord_isFilteredPreBrownianReal 1; have hW2 := hW.coord_isFilteredPreBrownianReal 2
  have h1 := IsFilteredIndepPreBrownian.isFilteredPreBrownianReal_pair hW hρ
    (show (0 : Fin 3) ≠ 1 by decide)
  have h2 := IsFilteredIndepPreBrownian.isFilteredPreBrownianReal_pair hW hρ
    (show (0 : Fin 3) ≠ 2 by decide)
  have hH_bi : BrownianIntegrable ℱ P H := brownianIntegrable_of_isStronglyPredictable_bdd hH 1
    fun t ω ↦ by rcases hH01 t ω with h | h <;> simp [h]
  have h1H_bi : BrownianIntegrable ℱ P (1 - H) := brownianIntegrable_of_isStronglyPredictable_bdd
    (isStronglyPredictable_one_sub (P := P) hH) 1 fun t ω ↦ by
      rcases hH01 t ω with h | h <;> simp [h]
  have mk_ind {i j : Fin 3} (hij : i ≠ j) : IsFilteredCorrelatedBrownian ℱ 0 (W i) (W j) P :=
    ⟨by norm_num, this, hW.coord_isFilteredPreBrownianReal i, hW.coord_isFilteredPreBrownianReal j,
      hc i, hc j, by simpa only [zero_mul, sub_zero] using hW.martingale_mul_of_ne hij⟩
  let B : ℝ≥0 → Ω → ℝ := hW1.itoIntegral H + hW2.itoIntegral (1 - H)
  have hFB := isFilteredPreBrownianReal_itoIntegral_add_of_zero
    (mk_ind (show (1 : Fin 3) ≠ 2 by decide)) hH_bi h1H_bi fun s ω ↦ by
      rcases hH01 s ω with h | h <;> simp [h]
  have h1_bi : BrownianIntegrable ℱ P 1 :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 1⟩
  have h0B : IsFilteredCorrelatedBrownian ℱ 0 (W 0) B P :=
    ⟨by norm_num, this, h0, hFB, hc 0, by
      filter_upwards [hW1.ae_continuous_itoIntegral (hc 1) hH_bi,
        hW2.ae_continuous_itoIntegral (hc 2) h1H_bi] with ω ha hb; exact ha.add hb,
      (((mk_ind (show (0 : Fin 3) ≠ 1 by decide)).martingale_itoIntegral_mul_of_zero h1_bi
        hH_bi).add ((mk_ind (show (0 : Fin 3) ≠ 2 by decide)).martingale_itoIntegral_mul_of_zero
        h1_bi h1H_bi)).congr (fun t ↦ (((h0.adapted t).mul (hFB.adapted t)).sub
          measurable_const).stronglyMeasurable) fun t ↦
          ((h0.itoIntegral_one_indist (hc 0)).ae_eq_eval t).mono fun ω hω ↦ by
            simp only [B, Pi.add_apply, zero_mul, sub_zero] at hω ⊢; rw [hω]; ring⟩
  have hρ_corr' : IsFilteredCorrelatedBrownian ℱ ρ (W 0)
      (ρ • W 0 + Real.sqrt (1 - ρ ^ 2) • B) P := by
    simpa only [one_smul, zero_smul, add_zero] using
      h0B.linearComb_of_zero (a₁ := 1) (b₁ := 0) (a₂ := ρ) (b₂ := Real.sqrt (1 - ρ ^ 2))
        (by norm_num) (by rw [Real.sq_sqrt (one_sub_sq_nonneg_of_mem_Icc hρ)]; ring) (by ring)
  have hsw_ind : switchedCorrelatedBM ℱ W P ρ H ≡ᵐ[P] ρ • W 0 + Real.sqrt (1 - ρ ^ 2) • B := by
    rw [switchedCorrelatedBM_eq hW hρ H]
    have hsum0 : h0.itoIntegral H + h0.itoIntegral (1 - H) ≡ᵐ[P] W 0 :=
      (h0.itoIntegral_add_indist (hc 0) hH_bi h1H_bi).symm.trans
        (congrArg h0.itoIntegral (show H + (1 - H) = 1 by ext u ω; simp) ▸
          h0.itoIntegral_one_indist (hc 0))
    filter_upwards [itoIntegral_linearComb_driver_indist h1 h0 hW1 (hc 0) (hc 1) hH_bi,
      itoIntegral_linearComb_driver_indist h2 h0 hW2 (hc 0) (hc 2) h1H_bi, hsum0]
      with ω h_1 h_2 h_s t
    have a1 := h_1 t; have a2 := h_2 t; have a0 := h_s t
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, B] at a1 a2 a0 ⊢; rw [a1, a2, ← a0]; ring
  exact hρ_corr'.congr_snd hsw_ind (by
    rw [switchedCorrelatedBM_eq hW hρ H]
    exact fun t ↦ ((h1.martingale_itoIntegral (ae_continuous_linearComb (hc 0) (hc 1))
      hH_bi).stronglyAdapted t).measurable.add ((h2.martingale_itoIntegral
      (ae_continuous_linearComb (hc 0) (hc 2)) h1H_bi).stronglyAdapted t).measurable)

end ItoCrossCovariationAndSwitching

/-! ### 4. Canonical Glued Wiener Realizations and Sharpness -/

section WienerRealizations

/-- **Canonical glued Wiener realization**: for every `ρ ∈ [-1, 1]`, the canonical glued Wiener
space admits a filtered `ρ`-correlated planar Brownian pair on a `Nontrivial` probability space. -/
theorem exists_nontrivial_isFilteredCorrelatedBrownian {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 ‹_›) (P : Measure Ω)
      (X Y : ℝ≥0 → Ω → ℝ), Nontrivial Ω ∧ IsFilteredCorrelatedBrownian ℱ ρ X Y P ∧
        IsCorrelatedBrownian ρ X Y P :=
  ⟨_, _, _, piGluedWienerMeasure (Fin 2), piGluedWienerProcess (Fin 2) 0,
    correlatedBMCoord ρ (piGluedWienerProcess (Fin 2)), inferInstance,
    IsFilteredIndepPreBrownian.isFilteredCorrelatedBrownian_correlatedBMCoord
      (isFilteredIndepPreBrownian_piGluedWienerProcess (Fin 2))
      (fun i ↦ (isBrownianVector_piGluedWienerProcess (Fin 2)).ae_continuous i) hρ,
    IsBrownianVector.isCorrelatedBrownian_correlatedBMCoord
      (isBrownianVector_piGluedWienerProcess (Fin 2)) hρ⟩

/-- **Sharpness at `ρ = 1`**: independent planar Brownian coordinates `(W 0, W 1)` on the
canonical glued Wiener space cannot have correlation `1`. -/
theorem not_isCorrelatedPreBrownian_one_piGluedWiener :
    Nontrivial (Fin 2 → ℕ → C(unitInterval, ℝ)) ∧
      ¬ IsCorrelatedPreBrownian 1 (piGluedWienerProcess (Fin 2) 0)
        (piGluedWienerProcess (Fin 2) 1) (piGluedWienerMeasure (Fin 2)) := by
  refine ⟨inferInstance, fun h ↦ ?_⟩
  have hcov := h.cov_eq 1 1
  rw [(isPreBrownianVector_piGluedWienerProcess (Fin 2)).covariance_eval (0 : Fin 2) 1 1 1] at hcov
  norm_num at hcov

end WienerRealizations

end PaperLib.ProbabilityTheory
