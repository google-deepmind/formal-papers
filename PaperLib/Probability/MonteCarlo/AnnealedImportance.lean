module

public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.MarkovProcess.IntertwiningDuality
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Annealed Importance Sampling and Common Random Numbers

This module develops finite-state Annealed Importance Sampling (AIS), single-site Metropolis
dynamics on binary spin configurations $C \to \mathbb{Z}/2\mathbb{Z}$, geometric annealing
schedules, multi-chain independent replica averaging, and Common Random Numbers (CRN) coupling on
canonical `Matrix` transition operators (`ProbabilityTheory.IsStochasticMatrix`,
`ProbabilityTheory.IsStationaryMeasure`, `ProbabilityTheory.IsReversibleMeasure`) and finite
probability distributions (`ProbabilityTheory.IsProbDist`):

1. **Finite-state stochastic matrices, stationary distributions, and single-site Metropolis
   dynamics**: entry upper bounds `ProbabilityTheory.IsStochasticMatrix.entry_le_one`,
   Chapman–Kolmogorov stationarity closure `ProbabilityTheory.IsStationaryMeasure.mul`, involutive
   single-coordinate
   spin flips `ProbabilityTheory.singleFlip`, single-site Metropolis transition matrices
   `ProbabilityTheory.singleSiteMetropolis` with reversibility
   `ProbabilityTheory.isReversibleMeasure_singleSiteMetropolis` (pointwise detailed balance
   `ProbabilityTheory.detailedBalance_singleSiteMetropolis`) and Boltzmann stationarity
   `ProbabilityTheory.isStationaryMeasure_singleSiteMetropolis`, and sequential site sweeps
   `ProbabilityTheory.metropolisSweep`.
2. **AIS path measures and exact partition-function unbiasedness**: finite-horizon trajectory
   probabilities `ProbabilityTheory.aisPathProb` (`ProbabilityTheory.isProbDist_aisPathProb`), path
   probability mass functions `ProbabilityTheory.aisPathPMF` and measures
   `ProbabilityTheory.aisPathMeasure`, unnormalized importance weights
   `ProbabilityTheory.aisWeight`, and exact unbiasedness
   `ProbabilityTheory.integral_aisWeight_eq_partition` for the target partition function
   $\sum_y f_T(y)$.
3. **Geometric annealing schedules and base distributions**: geometric interpolation potentials
   `ProbabilityTheory.geometricAnnealPotential`, unbiasedness
   `ProbabilityTheory.integral_aisWeight_geometricAnnealPotential` (specialized to Metropolis
   sweeps in `ProbabilityTheory.integral_aisWeight_geometricAnnealPotential_metropolisSweep`), and
   explicit instantiations for uniform base laws `ProbabilityTheory.uniformConfigProb`
   (`ProbabilityTheory.isProbDist_uniformConfigProb`) and product Bernoulli base laws
   `ProbabilityTheory.bernoulliProductProb` (`ProbabilityTheory.isProbDist_bernoulliProductProb`).
4. **Multi-chain averaging, uniform step simulation, and Common Random Numbers (CRN)**:
   $K$-chain empirical weight averages `ProbabilityTheory.aisMeanWeight` with product-measure
   expectation preservation `ProbabilityTheory.integral_aisMeanWeight_pi`, deterministic uniform
   step simulation `ProbabilityTheory.metropolisStep` pushed forward from
   `TauCeti.Probability.uniformMeasure 0 1` to `ProbabilityTheory.singleSiteMetropolis`
   (`ProbabilityTheory.measureReal_metropolisStep_uniform`), paired-difference variance identity
   `ProbabilityTheory.crn_paired_variance_eq` and reduction
   `ProbabilityTheory.crn_paired_variance_le_of_nonneg_cov`, and exact nonnegativity of coupled
   Metropolis step covariances `ProbabilityTheory.covariance_metropolisStep_uniform_nonneg`.
5. **Concrete witnesses on `Fin 1 → ZMod 2`**: nontriviality of `Fin 1 → ZMod 2` and explicit
   two-state Ising witnesses for Metropolis invariance, geometric AIS partition estimation, and
   strict CRN variance reduction.

## Main declarations

* `ProbabilityTheory.IsStochasticMatrix.entry_le_one`,
  `ProbabilityTheory.IsStationaryMeasure.mul`.
* `ProbabilityTheory.singleFlip`, `ProbabilityTheory.singleFlip_apply`,
  `ProbabilityTheory.singleFlip_self`, `ProbabilityTheory.singleFlip_of_ne`,
  `ProbabilityTheory.singleFlip_singleFlip`, `ProbabilityTheory.singleFlip_ne`,
  `ProbabilityTheory.singleFlip_injective`, `ProbabilityTheory.singleFlip_eq_iff`.
* `ProbabilityTheory.singleSiteMetropolis`, `ProbabilityTheory.singleSiteMetropolis_def`,
  `ProbabilityTheory.singleSiteMetropolis_singleFlip`,
  `ProbabilityTheory.singleSiteMetropolis_self`, `ProbabilityTheory.singleSiteMetropolis_of_ne`,
  `ProbabilityTheory.isStochasticMatrix_singleSiteMetropolis`,
  `ProbabilityTheory.detailedBalance_singleSiteMetropolis`,
  `ProbabilityTheory.isReversibleMeasure_singleSiteMetropolis`,
  `ProbabilityTheory.isStationaryMeasure_singleSiteMetropolis`, `ProbabilityTheory.metropolisSweep`,
  `ProbabilityTheory.metropolisSweep_nil`, `ProbabilityTheory.metropolisSweep_cons`,
  `ProbabilityTheory.metropolisSweep_singleton`,
  `ProbabilityTheory.isStochasticMatrix_metropolisSweep`,
  `ProbabilityTheory.isStationaryMeasure_metropolisSweep`.
* `ProbabilityTheory.aisPathProb`, `ProbabilityTheory.aisPathProb_apply`,
  `ProbabilityTheory.aisPathProb_nonneg`, `ProbabilityTheory.sum_aisPathProb_eq_one`,
  `ProbabilityTheory.isProbDist_aisPathProb`, `ProbabilityTheory.aisPathPMF`,
  `ProbabilityTheory.aisPathPMF_apply`, `ProbabilityTheory.aisPathMeasure`,
  `ProbabilityTheory.aisPathMeasure_def`, `ProbabilityTheory.isProbabilityMeasure_aisPathMeasure`,
  `ProbabilityTheory.aisPathMeasure_singleton`, `ProbabilityTheory.aisWeight`,
  `ProbabilityTheory.aisWeight_apply`, `ProbabilityTheory.sum_aisPathProb_mul_aisWeight`,
  `ProbabilityTheory.integral_aisWeight_eq_partition`.
* `ProbabilityTheory.geometricAnnealPotential`,
  `ProbabilityTheory.geometricAnnealPotential_apply`,
  `ProbabilityTheory.geometricAnnealPotential_pos`,
  `ProbabilityTheory.geometricAnnealPotential_zero`,
  `ProbabilityTheory.geometricAnnealPotential_last`,
  `ProbabilityTheory.integral_aisWeight_geometricAnnealPotential`,
  `ProbabilityTheory.integral_aisWeight_geometricAnnealPotential_metropolisSweep`,
  `ProbabilityTheory.uniformConfigProb`, `ProbabilityTheory.uniformConfigProb_apply`,
  `ProbabilityTheory.uniformConfigProb_pos`, `ProbabilityTheory.sum_uniformConfigProb_eq_one`,
  `ProbabilityTheory.isProbDist_uniformConfigProb`,
  `ProbabilityTheory.integral_aisWeight_geometricAnnealPotential_uniform`,
  `ProbabilityTheory.bernoulliProductProb`, `ProbabilityTheory.bernoulliProductProb_apply`,
  `ProbabilityTheory.bernoulliProductProb_pos`,
  `ProbabilityTheory.sum_bernoulliProductProb_eq_one`,
  `ProbabilityTheory.isProbDist_bernoulliProductProb`,
  `ProbabilityTheory.integral_aisWeight_geometricAnnealPotential_bernoulli`.
* `ProbabilityTheory.aisMeanWeight`, `ProbabilityTheory.aisMeanWeight_apply`,
  `ProbabilityTheory.integral_aisMeanWeight_pi`, `ProbabilityTheory.metropolisStep`,
  `ProbabilityTheory.metropolisStep_apply`, `ProbabilityTheory.measureReal_metropolisStep_uniform`,
  `ProbabilityTheory.measureReal_metropolisStep_uniform_of_nonneg`,
  `ProbabilityTheory.crn_paired_variance_eq`,
  `ProbabilityTheory.crn_paired_variance_le_of_nonneg_cov`,
  `ProbabilityTheory.crn_paired_variance_lt_of_pos_cov`,
  `ProbabilityTheory.covariance_metropolisStep_uniform_eq`,
  `ProbabilityTheory.covariance_metropolisStep_uniform_nonneg`,
  `ProbabilityTheory.variance_metropolisStep_crn_le`.
* `ProbabilityTheory.nontrivial_fin_one_zmod_two`, `ProbabilityTheory.twoStateIsingWeight`,
  `ProbabilityTheory.twoStateIsingWeight_pos`,
  `ProbabilityTheory.twoStateIsing_metropolisSweep_witness`,
  `ProbabilityTheory.twoStateIsing_ais_witness`,
  `ProbabilityTheory.twoStateIsing_crn_witness`.

## References

* Ragavi Krishnamoorthy, Florian Gerhardt, Johannes Knaute, Thomas Klir, Stefan Raimund Maschek,
  et al., *Certified decoding of quantum LDPC codes*, arXiv:2608.25545 (2026) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Matrix Finset
open scoped ENNReal

namespace ProbabilityTheory

section KernelsAndMetropolis

/-! ### Finite-State Stochastic Matrices and Single-Site Metropolis Dynamics -/

/-- Every transition entry of a row-stochastic matrix is at most $1$. -/
theorem IsStochasticMatrix.entry_le_one {Ω₁ Ω₂ : Type*} [Fintype Ω₂] {K : Matrix Ω₁ Ω₂ ℝ}
    (hK : IsStochasticMatrix K) (x : Ω₁) (y : Ω₂) : K x y ≤ 1 := by
  calc K x y ≤ ∑ z, K x z :=
        Finset.single_le_sum (fun z _ ↦ hK.nonneg x z) (Finset.mem_univ y)
    _ = 1 := hK.row_sum x

/-- If $\pi$ is stationary for both $K_1$ and $K_2$, then $\pi$ is stationary for their matrix
product $K_1 K_2$. -/
theorem IsStationaryMeasure.mul {Ω : Type*} [Fintype Ω] {K₁ K₂ : Matrix Ω Ω ℝ} {π : Ω → ℝ}
    (h₁ : IsStationaryMeasure K₁ π) (h₂ : IsStationaryMeasure K₂ π) :
    IsStationaryMeasure (K₁ * K₂) π := by
  rw [isStationaryMeasure_iff] at h₁ h₂ ⊢
  rw [← Matrix.vecMul_vecMul, h₁, h₂]

/-- Single-coordinate spin flip on binary configurations $u \colon C \to \mathbb{Z}/2\mathbb{Z}$,
replacing coordinate $c \in C$ by $u(c) + 1 \pmod 2$. -/
def singleFlip {C : Type*} [DecidableEq C] (u : C → ZMod 2) (c : C) : C → ZMod 2 :=
  Function.update u c (u c + 1)

/-- Pointwise evaluation formula for `ProbabilityTheory.singleFlip`. -/
@[simp, grind =]
theorem singleFlip_apply {C : Type*} [DecidableEq C] (u : C → ZMod 2) (c c' : C) :
    singleFlip u c c' = if c' = c then u c + 1 else u c' :=
  Function.update_apply u c (u c + 1) c'

/-- Evaluating `ProbabilityTheory.singleFlip u c` at the flipped coordinate $c$ increments
$u(c)$ by $1 \pmod 2$. -/
theorem singleFlip_self {C : Type*} [DecidableEq C] (u : C → ZMod 2) (c : C) :
    singleFlip u c c = u c + 1 := by
  rw [singleFlip_apply]
  simp only [reduceIte]

/-- Evaluating `ProbabilityTheory.singleFlip u c` away from $c$ leaves coordinates unchanged. -/
theorem singleFlip_of_ne {C : Type*} [DecidableEq C] (u : C → ZMod 2) {c c' : C}
    (h : c' ≠ c) : singleFlip u c c' = u c' := by
  rw [singleFlip_apply]
  simp [h]

/-- Flipping coordinate $c$ twice is an involution on $C \to \mathbb{Z}/2\mathbb{Z}$. -/
@[simp]
theorem singleFlip_singleFlip {C : Type*} [DecidableEq C] (u : C → ZMod 2) (c : C) :
    singleFlip (singleFlip u c) c = u := by
  ext c'
  by_cases h : c' = c
  · subst h
    rw [singleFlip_self, singleFlip_self, add_assoc]
    have h2 : (1 : ZMod 2) + 1 = 0 := by decide
    rw [h2, add_zero]
  · rw [singleFlip_of_ne _ h, singleFlip_of_ne _ h]

/-- Flipping coordinate $c$ always produces a distinct configuration. -/
theorem singleFlip_ne {C : Type*} [DecidableEq C] (u : C → ZMod 2) (c : C) :
    singleFlip u c ≠ u := by
  intro h
  have hc := congr_fun h c
  rw [singleFlip_self] at hc
  have h0 : u c + 1 = u c + 0 := by
    rw [add_zero]
    exact hc
  have h1 : (1 : ZMod 2) ≠ 0 := by decide
  exact h1 (add_left_cancel h0)

/-- The single-site spin flip map $u \mapsto \mathrm{singleFlip}(u, c)$ is injective. -/
theorem singleFlip_injective {C : Type*} [DecidableEq C] (c : C) :
    Function.Injective (fun u : C → ZMod 2 ↦ singleFlip u c) :=
  Function.Involutive.injective (fun u ↦ singleFlip_singleFlip u c)

/-- Symmetry equivalence for single-site spin flips: $u' = \mathrm{singleFlip}(u, c)$ if and only
if $u = \mathrm{singleFlip}(u', c)$. -/
theorem singleFlip_eq_iff {C : Type*} [DecidableEq C] (u v : C → ZMod 2) (c : C) :
    singleFlip u c = v ↔ u = singleFlip v c := by
  constructor <;> rintro rfl <;> rw [singleFlip_singleFlip]

/-- Single-site Metropolis transition matrix on $C \to \mathbb{Z}/2\mathbb{Z}$ for an unnormalized
target weight $f \colon (C \to \mathbb{Z}/2\mathbb{Z}) \to \mathbb{R}$ at coordinate $c \in C$:
from $u$, the flipped state $\mathrm{singleFlip}(u, c)$ is accepted with probability
$\min(1, f(\mathrm{singleFlip}(u, c)) / f(u))$, and the chain remains at $u$ otherwise. -/
noncomputable def singleSiteMetropolis {C : Type*} [Fintype C] [DecidableEq C]
    (f : (C → ZMod 2) → ℝ) (c : C) : Matrix (C → ZMod 2) (C → ZMod 2) ℝ :=
  fun u u' ↦
    if u' = singleFlip u c then min 1 (f (singleFlip u c) / f u)
    else if u' = u then 1 - min 1 (f (singleFlip u c) / f u)
    else 0

/-- Definitional formula for `ProbabilityTheory.singleSiteMetropolis`. -/
theorem singleSiteMetropolis_def {C : Type*} [Fintype C] [DecidableEq C]
    (f : (C → ZMod 2) → ℝ) (c : C) (u u' : C → ZMod 2) :
    singleSiteMetropolis f c u u' =
      if u' = singleFlip u c then min 1 (f (singleFlip u c) / f u)
      else if u' = u then 1 - min 1 (f (singleFlip u c) / f u)
      else 0 := rfl

/-- Acceptance entry of `ProbabilityTheory.singleSiteMetropolis` at the flipped state. -/
@[simp]
theorem singleSiteMetropolis_singleFlip {C : Type*} [Fintype C] [DecidableEq C]
    (f : (C → ZMod 2) → ℝ) (c : C) (u : C → ZMod 2) :
    singleSiteMetropolis f c u (singleFlip u c) = min 1 (f (singleFlip u c) / f u) := by
  rw [singleSiteMetropolis_def]
  split_ifs with h1 h2
  · rfl
  · exact False.elim (h1 rfl)
  · exact False.elim (h1 rfl)

/-- Rejection (diagonal) entry of `ProbabilityTheory.singleSiteMetropolis`. -/
@[simp]
theorem singleSiteMetropolis_self {C : Type*} [Fintype C] [DecidableEq C]
    (f : (C → ZMod 2) → ℝ) (c : C) (u : C → ZMod 2) :
    singleSiteMetropolis f c u u = 1 - min 1 (f (singleFlip u c) / f u) := by
  rw [singleSiteMetropolis_def]
  split_ifs with h1 h2
  · exact False.elim ((singleFlip_ne u c).symm h1)
  · rfl
  · exact False.elim (h2 rfl)

/-- Off-support entry of `ProbabilityTheory.singleSiteMetropolis` when $u' \notin
\{\mathrm{singleFlip}(u, c), u\}$. -/
theorem singleSiteMetropolis_of_ne {C : Type*} [Fintype C] [DecidableEq C]
    (f : (C → ZMod 2) → ℝ) (c : C) {u u' : C → ZMod 2}
    (h₁ : u' ≠ singleFlip u c) (h₂ : u' ≠ u) :
    singleSiteMetropolis f c u u' = 0 := by
  rw [singleSiteMetropolis_def]
  simp [h₁, h₂]

/-- Whenever $f(u) > 0$ for all $u$, `ProbabilityTheory.singleSiteMetropolis f c` is a
row-stochastic matrix on $C \to \mathbb{Z}/2\mathbb{Z}$. -/
theorem isStochasticMatrix_singleSiteMetropolis {C : Type*} [Fintype C] [DecidableEq C]
    (f : (C → ZMod 2) → ℝ) (c : C) (hf : ∀ u, 0 < f u) :
    IsStochasticMatrix (singleSiteMetropolis f c) := by
  refine ⟨fun u u' ↦ ?_, fun u ↦ ?_⟩
  · have hpos : 0 ≤ min 1 (f (singleFlip u c) / f u) :=
      le_min zero_le_one (div_nonneg (hf _).le (hf _).le)
    have hle : min 1 (f (singleFlip u c) / f u) ≤ 1 := min_le_left 1 _
    rw [singleSiteMetropolis_def]
    split_ifs
    · exact hpos
    · linarith
    · exact le_rfl
  · have hsum_ne : ∑ u' : C → ZMod 2,
        (if u' = singleFlip u c then min 1 (f (singleFlip u c) / f u) else 0) =
        min 1 (f (singleFlip u c) / f u) := by simp
    have hsum_eq : ∑ u' : C → ZMod 2,
        (if u' = u then 1 - min 1 (f (singleFlip u c) / f u) else 0) =
        1 - min 1 (f (singleFlip u c) / f u) := by simp
    have hsplit : ∀ u' : C → ZMod 2, singleSiteMetropolis f c u u' =
        (if u' = singleFlip u c then min 1 (f (singleFlip u c) / f u) else 0) +
        (if u' = u then 1 - min 1 (f (singleFlip u c) / f u) else 0) := by
      intro u'
      rw [singleSiteMetropolis_def]
      split_ifs with h1 h2
      · exact False.elim (singleFlip_ne u c (h1.symm.trans h2))
      · ring
      · ring
      · ring
    simp_rw [hsplit, Finset.sum_add_distrib, hsum_ne, hsum_eq]
    ring

/-- Pointwise detailed balance for `ProbabilityTheory.singleSiteMetropolis`: whenever $f(u) > 0$
for all configurations $u$, $f(u) K_c(u, u') = f(u') K_c(u', u)$ for all $u, u'$. -/
theorem detailedBalance_singleSiteMetropolis {C : Type*} [Fintype C] [DecidableEq C]
    (f : (C → ZMod 2) → ℝ) (c : C) (hf : ∀ u, 0 < f u) (u u' : C → ZMod 2) :
    f u * singleSiteMetropolis f c u u' = f u' * singleSiteMetropolis f c u' u := by
  by_cases h1 : u' = singleFlip u c
  · subst h1
    have hu : 0 < f u := hf u
    have hv : 0 < f (singleFlip u c) := hf (singleFlip u c)
    have hsf : singleSiteMetropolis f c (singleFlip u c) u =
        min 1 (f u / f (singleFlip u c)) := by
      have hflip_eq : u = singleFlip (singleFlip u c) c := (singleFlip_singleFlip u c).symm
      calc singleSiteMetropolis f c (singleFlip u c) u
          = singleSiteMetropolis f c (singleFlip u c) (singleFlip (singleFlip u c) c) :=
              congrArg _ hflip_eq
        _ = min 1 (f (singleFlip (singleFlip u c) c) / f (singleFlip u c)) :=
              singleSiteMetropolis_singleFlip f c (singleFlip u c)
        _ = min 1 (f u / f (singleFlip u c)) := by rw [singleFlip_singleFlip]
    rw [singleSiteMetropolis_singleFlip, hsf,
      mul_min_of_nonneg _ _ hu.le, mul_min_of_nonneg _ _ hv.le, mul_one, mul_one,
      mul_div_cancel₀ _ hu.ne', mul_div_cancel₀ _ hv.ne', min_comm]
  · by_cases h2 : u' = u
    · subst h2; rfl
    · have hrev : u ≠ singleFlip u' c := fun h ↦ h1 ((singleFlip_eq_iff u' u c).mp h.symm)
      rw [singleSiteMetropolis_of_ne f c h1 h2, singleSiteMetropolis_of_ne f c hrev (Ne.symm h2),
        mul_zero, mul_zero]

/-- Reversibility (`ProbabilityTheory.IsReversibleMeasure`) of `singleSiteMetropolis f c` with
respect to an unnormalized positive weight $f$. -/
theorem isReversibleMeasure_singleSiteMetropolis {C : Type*} [Fintype C] [DecidableEq C]
    (f : (C → ZMod 2) → ℝ) (c : C) (hf : ∀ u, 0 < f u) :
    IsReversibleMeasure (singleSiteMetropolis f c) f :=
  detailedBalance_singleSiteMetropolis f c hf

/-- Stationarity (`ProbabilityTheory.IsStationaryMeasure`) of the normalized Boltzmann distribution
$\pi(u) = f(u) / \sum_v f(v)$ under `ProbabilityTheory.singleSiteMetropolis f c`. -/
theorem isStationaryMeasure_singleSiteMetropolis {C : Type*} [Fintype C] [DecidableEq C]
    (f : (C → ZMod 2) → ℝ) (c : C) (hf : ∀ u, 0 < f u) :
    IsStationaryMeasure (singleSiteMetropolis f c) (fun u ↦ f u / ∑ v, f v) := by
  refine IsReversibleMeasure.isStationaryMeasure
    (isStochasticMatrix_singleSiteMetropolis f c hf) (fun u u' ↦ ?_)
  rw [div_mul_eq_mul_div, detailedBalance_singleSiteMetropolis f c hf u u', ← div_mul_eq_mul_div]

/-- Sequential single-site Metropolis sweep across a list of coordinates `cs : List C`,
multiplying `ProbabilityTheory.singleSiteMetropolis f c` along `cs` (and acting as the identity
matrix `1` on the empty list). -/
noncomputable def metropolisSweep {C : Type*} [Fintype C] [DecidableEq C]
    (f : (C → ZMod 2) → ℝ) : List C → Matrix (C → ZMod 2) (C → ZMod 2) ℝ
  | [] => 1
  | c :: cs => singleSiteMetropolis f c * metropolisSweep f cs

/-- Evaluation of `ProbabilityTheory.metropolisSweep` on the empty coordinate list. -/
@[simp]
theorem metropolisSweep_nil {C : Type*} [Fintype C] [DecidableEq C]
    (f : (C → ZMod 2) → ℝ) :
    metropolisSweep f [] = 1 := rfl

/-- Recursive evaluation of `ProbabilityTheory.metropolisSweep` on `c :: cs`. -/
@[simp]
theorem metropolisSweep_cons {C : Type*} [Fintype C] [DecidableEq C]
    (f : (C → ZMod 2) → ℝ) (c : C) (cs : List C) :
    metropolisSweep f (c :: cs) = singleSiteMetropolis f c * metropolisSweep f cs := rfl

/-- A single-element sweep `ProbabilityTheory.metropolisSweep f [c]` reduces to
`ProbabilityTheory.singleSiteMetropolis f c`. -/
theorem metropolisSweep_singleton {C : Type*} [Fintype C] [DecidableEq C]
    (f : (C → ZMod 2) → ℝ) (c : C) :
    metropolisSweep f [c] = singleSiteMetropolis f c := by
  simp

/-- Any sequential single-site Metropolis sweep `ProbabilityTheory.metropolisSweep f cs` is a
row-stochastic matrix whenever $f > 0$ everywhere. -/
theorem isStochasticMatrix_metropolisSweep {C : Type*} [Fintype C] [DecidableEq C]
    (f : (C → ZMod 2) → ℝ) (cs : List C) (hf : ∀ u, 0 < f u) :
    IsStochasticMatrix (metropolisSweep f cs) := by
  classical
  induction cs with
  | nil => exact isStochasticMatrix_one
  | cons c cs ih =>
    exact (isStochasticMatrix_singleSiteMetropolis f c hf).mul ih

/-- Every sequential single-site Metropolis sweep `ProbabilityTheory.metropolisSweep f cs` leaves
the normalized Boltzmann distribution $\pi(u) = f(u) / \sum_v f(v)$ stationary. -/
theorem isStationaryMeasure_metropolisSweep {C : Type*} [Fintype C] [DecidableEq C]
    (f : (C → ZMod 2) → ℝ) (cs : List C) (hf : ∀ u, 0 < f u) :
    IsStationaryMeasure (metropolisSweep f cs) (fun u ↦ f u / ∑ v, f v) := by
  classical
  induction cs with
  | nil =>
    rw [metropolisSweep_nil, isStationaryMeasure_iff, Matrix.vecMul_one]
  | cons c cs ih =>
    exact (isStationaryMeasure_singleSiteMetropolis f c hf).mul ih

end KernelsAndMetropolis

section AISPathMeasure

/-! ### AIS Path Measures and Exact Partition-Function Unbiasedness -/

private def finSuccEquivProd (n : ℕ) (Ω : Type*) : (Fin (n + 1) → Ω) ≃ (Fin n → Ω) × Ω where
  toFun x := (Fin.init x, x (Fin.last n))
  invFun p := Fin.snoc p.1 p.2
  left_inv x := Fin.snoc_init_self x
  right_inv p := by
    ext i
    · simp [Fin.init]
    · simp

/-- Trajectory probability $\pi_0(x_0) \prod_{t=0}^{T-1} K_t(x_t, x_{t+1})$ of an annealed
importance sampling path $x \colon \mathrm{Fin}(T + 1) \to \Omega$ under initial distribution
$\pi_0$ and transition matrices $K_0, \dots, K_{T-1}$. -/
def aisPathProb {Ω : Type*} {T : ℕ}
    (π₀ : Ω → ℝ) (K : Fin T → Matrix Ω Ω ℝ) (x : Fin (T + 1) → Ω) : ℝ :=
  π₀ (x 0) * ∏ t : Fin T, K t (x t.castSucc) (x t.succ)

/-- Pointwise evaluation formula for `ProbabilityTheory.aisPathProb`. -/
@[simp, grind =]
theorem aisPathProb_apply {Ω : Type*} {T : ℕ}
    (π₀ : Ω → ℝ) (K : Fin T → Matrix Ω Ω ℝ) (x : Fin (T + 1) → Ω) :
    aisPathProb π₀ K x = π₀ (x 0) * ∏ t : Fin T, K t (x t.castSucc) (x t.succ) := rfl

private theorem aisPathProb_snoc {Ω : Type*} {T : ℕ}
    (π₀ : Ω → ℝ) (K : Fin (T + 1) → Matrix Ω Ω ℝ) (x' : Fin (T + 1) → Ω) (z : Ω) :
    aisPathProb π₀ K (Fin.snoc x' z) =
      aisPathProb π₀ (fun s ↦ K s.castSucc) x' * K (Fin.last T) (x' (Fin.last T)) z := by
  simp only [aisPathProb_apply, Fin.prod_univ_castSucc]
  have h0 : (Fin.snoc x' z : Fin (T + 2) → Ω) 0 = x' 0 := by
    rw [← Fin.castSucc_zero]
    simp
  have hprod : ∏ s : Fin T,
        K s.castSucc ((Fin.snoc x' z : Fin (T + 2) → Ω) s.castSucc.castSucc)
          ((Fin.snoc x' z : Fin (T + 2) → Ω) s.castSucc.succ) =
      ∏ s : Fin T, K s.castSucc (x' s.castSucc) (x' s.succ) := by
    refine Finset.prod_congr rfl fun s _ ↦ ?_
    have hcs : (s.castSucc).succ = (s.succ).castSucc := Fin.ext rfl
    rw [Fin.snoc_castSucc (i := s.castSucc), hcs, Fin.snoc_castSucc (i := s.succ)]
  have hlast1 : (Fin.snoc x' z : Fin (T + 2) → Ω) (Fin.last T).castSucc = x' (Fin.last T) := by
    simp
  have hlast2 : (Fin.snoc x' z : Fin (T + 2) → Ω) (Fin.last T).succ = z := by
    rw [Fin.succ_last]
    simp
  rw [h0, hprod, hlast1, hlast2]
  ring

/-- Nonnegativity of `ProbabilityTheory.aisPathProb` when $\pi_0 \ge 0$ and each $K_t$ is a
row-stochastic matrix. -/
theorem aisPathProb_nonneg {Ω : Type*} [Fintype Ω] {T : ℕ}
    (π₀ : Ω → ℝ) (hπ₀ : ∀ y, 0 ≤ π₀ y)
    (K : Fin T → Matrix Ω Ω ℝ) (hK : ∀ t, IsStochasticMatrix (K t))
    (x : Fin (T + 1) → Ω) : 0 ≤ aisPathProb π₀ K x :=
  mul_nonneg (hπ₀ (x 0)) (Finset.prod_nonneg fun t _ ↦ (hK t).nonneg _ _)

/-- Total probability mass of `ProbabilityTheory.aisPathProb` over all trajectories
$x \colon \mathrm{Fin}(T + 1) \to \Omega$ equals $1$. -/
theorem sum_aisPathProb_eq_one {Ω : Type*} [Fintype Ω] {T : ℕ}
    (π₀ : Ω → ℝ) (hπ₀_sum : ∑ y, π₀ y = 1)
    (K : Fin T → Matrix Ω Ω ℝ) (hK : ∀ t, IsStochasticMatrix (K t)) :
    ∑ x : Fin (T + 1) → Ω, aisPathProb π₀ K x = 1 := by
  induction T with
  | zero =>
    rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) Ω) _ (fun y ↦ π₀ y) (fun x ↦ by simp)]
    exact hπ₀_sum
  | succ T ih =>
    rw [Fintype.sum_equiv (finSuccEquivProd (T + 1) Ω) _
      (fun p : (Fin (T + 1) → Ω) × Ω ↦ aisPathProb π₀ K (Fin.snoc p.1 p.2))
      (fun x ↦ congr_arg (aisPathProb π₀ K) (Fin.snoc_init_self x).symm),
      Fintype.sum_prod_type]
    simp_rw [aisPathProb_snoc, ← Finset.mul_sum, (hK (Fin.last T)).row_sum, mul_one]
    exact ih (fun s ↦ K s.castSucc) (fun s ↦ hK s.castSucc)

/-- When $\pi_0$ is a finite probability distribution (`ProbabilityTheory.IsProbDist`) and each
$K_t$ is row-stochastic, `ProbabilityTheory.aisPathProb π₀ K` is a finite probability distribution
on $\mathrm{Fin}(T + 1) \to \Omega$. -/
theorem isProbDist_aisPathProb {Ω : Type*} [Fintype Ω] {T : ℕ}
    {π₀ : Ω → ℝ} (hπ₀ : IsProbDist π₀)
    {K : Fin T → Matrix Ω Ω ℝ} (hK : ∀ t, IsStochasticMatrix (K t)) :
    IsProbDist (aisPathProb π₀ K) :=
  ⟨aisPathProb_nonneg π₀ hπ₀.nonneg K hK, sum_aisPathProb_eq_one π₀ hπ₀.sum_eq_one K hK⟩

/-- Probability mass function on trajectories $\mathrm{Fin}(T + 1) \to \Omega$ induced by
initial probability distribution $\pi_0$ (`IsProbDist π₀`) and row-stochastic matrices
$K_0, \dots, K_{T-1}$. -/
noncomputable def aisPathPMF {Ω : Type*} [Fintype Ω] {T : ℕ}
    {π₀ : Ω → ℝ} (hπ₀ : IsProbDist π₀)
    {K : Fin T → Matrix Ω Ω ℝ} (hK : ∀ t, IsStochasticMatrix (K t)) :
    PMF (Fin (T + 1) → Ω) :=
  (isProbDist_aisPathProb hπ₀ hK).toPMF

/-- Pointwise mass evaluation of `ProbabilityTheory.aisPathPMF`. -/
@[simp]
theorem aisPathPMF_apply {Ω : Type*} [Fintype Ω] {T : ℕ}
    {π₀ : Ω → ℝ} (hπ₀ : IsProbDist π₀)
    {K : Fin T → Matrix Ω Ω ℝ} (hK : ∀ t, IsStochasticMatrix (K t))
    (x : Fin (T + 1) → Ω) :
    aisPathPMF hπ₀ hK x = ENNReal.ofReal (aisPathProb π₀ K x) :=
  (isProbDist_aisPathProb hπ₀ hK).toPMF_apply x

/-- Trajectory probability measure on $\mathrm{Fin}(T + 1) \to \Omega$ associated with
`ProbabilityTheory.aisPathPMF`. -/
noncomputable def aisPathMeasure {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] {T : ℕ}
    {π₀ : Ω → ℝ} (hπ₀ : IsProbDist π₀)
    {K : Fin T → Matrix Ω Ω ℝ} (hK : ∀ t, IsStochasticMatrix (K t)) :
    Measure (Fin (T + 1) → Ω) :=
  (aisPathPMF hπ₀ hK).toMeasure

/-- Definitional formula for `ProbabilityTheory.aisPathMeasure`. -/
theorem aisPathMeasure_def {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] {T : ℕ}
    {π₀ : Ω → ℝ} (hπ₀ : IsProbDist π₀)
    {K : Fin T → Matrix Ω Ω ℝ} (hK : ∀ t, IsStochasticMatrix (K t)) :
    aisPathMeasure hπ₀ hK = (aisPathPMF hπ₀ hK).toMeasure := rfl

/-- Every `ProbabilityTheory.aisPathMeasure` is a probability measure. -/
instance isProbabilityMeasure_aisPathMeasure {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] {T : ℕ}
    {π₀ : Ω → ℝ} (hπ₀ : IsProbDist π₀)
    {K : Fin T → Matrix Ω Ω ℝ} (hK : ∀ t, IsStochasticMatrix (K t)) :
    IsProbabilityMeasure (aisPathMeasure hπ₀ hK) := by
  rw [aisPathMeasure_def]
  infer_instance

/-- Singleton measure evaluation for `ProbabilityTheory.aisPathMeasure`. -/
@[simp]
theorem aisPathMeasure_singleton {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {T : ℕ}
    {π₀ : Ω → ℝ} (hπ₀ : IsProbDist π₀)
    {K : Fin T → Matrix Ω Ω ℝ} (hK : ∀ t, IsStochasticMatrix (K t))
    (x : Fin (T + 1) → Ω) :
    aisPathMeasure hπ₀ hK {x} = ENNReal.ofReal (aisPathProb π₀ K x) := by
  rw [aisPathMeasure_def, PMF.toMeasure_apply_singleton _ x (measurableSet_singleton x),
    aisPathPMF_apply]

/-- Unnormalized AIS importance weight
$W(x) = \bigl(\sum_y f_0(y)\bigr) \prod_{t=0}^{T-1} \frac{f_{t+1}(x_t)}{f_t(x_t)}$
along a trajectory $x \colon \mathrm{Fin}(T + 1) \to \Omega$. -/
noncomputable def aisWeight {Ω : Type*} [Fintype Ω] {T : ℕ}
    (f : Fin (T + 1) → Ω → ℝ) (x : Fin (T + 1) → Ω) : ℝ :=
  (∑ y, f 0 y) * ∏ t : Fin T, f t.succ (x t.castSucc) / f t.castSucc (x t.castSucc)

/-- Pointwise evaluation formula for `ProbabilityTheory.aisWeight`. -/
@[simp, grind =]
theorem aisWeight_apply {Ω : Type*} [Fintype Ω] {T : ℕ}
    (f : Fin (T + 1) → Ω → ℝ) (x : Fin (T + 1) → Ω) :
    aisWeight f x =
      (∑ y, f 0 y) * ∏ t : Fin T, f t.succ (x t.castSucc) / f t.castSucc (x t.castSucc) := rfl

private theorem aisWeight_snoc {Ω : Type*} [Fintype Ω] {T : ℕ}
    (f : Fin (T + 2) → Ω → ℝ) (x' : Fin (T + 1) → Ω) (z : Ω) :
    aisWeight f (Fin.snoc x' z) = aisWeight (fun t ↦ f t.castSucc) x' *
      (f (Fin.last (T + 1)) (x' (Fin.last T)) / f (Fin.last T).castSucc (x' (Fin.last T))) := by
  simp only [aisWeight_apply, Fin.prod_univ_castSucc, Fin.castSucc_zero]
  have hprod : ∏ s : Fin T,
        f s.castSucc.succ ((Fin.snoc x' z : Fin (T + 2) → Ω) s.castSucc.castSucc) /
        f s.castSucc.castSucc ((Fin.snoc x' z : Fin (T + 2) → Ω) s.castSucc.castSucc) =
      ∏ s : Fin T,
        f s.succ.castSucc (x' s.castSucc) / f s.castSucc.castSucc (x' s.castSucc) := by
    refine Finset.prod_congr rfl fun s _ ↦ ?_
    have hcs : (s.castSucc).succ = (s.succ).castSucc := Fin.ext rfl
    rw [Fin.snoc_castSucc (i := s.castSucc), hcs]
  have hlast1 : (Fin.snoc x' z : Fin (T + 2) → Ω) (Fin.last T).castSucc = x' (Fin.last T) := by
    simp
  have hlast2 : (Fin.last T : Fin (T + 1)).succ = Fin.last (T + 1) := Fin.succ_last T
  rw [hprod, hlast1, hlast2]
  ring

private theorem sum_aisPathProb_mul_aisWeight_filter_last {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {T : ℕ} (f : Fin (T + 1) → Ω → ℝ) (π₀ : Ω → ℝ) (K : Fin T → Matrix Ω Ω ℝ)
    (hf : ∀ t y, 0 < f t y) (hπ₀ : ∀ y, π₀ y = f 0 y / ∑ z, f 0 z)
    (hinv : ∀ t, IsStationaryMeasure (K t) (fun y ↦ f t.succ y / ∑ z, f t.succ z))
    (y : Ω) :
    ∑ x : Fin (T + 1) → Ω with x (Fin.last T) = y,
      aisPathProb π₀ K x * aisWeight f x = f (Fin.last T) y := by
  induction T generalizing y with
  | zero =>
    have hZ : ∑ z : Ω, f 0 z ≠ 0 :=
      (Finset.sum_pos (fun z _ ↦ hf 0 z) ⟨y, Finset.mem_univ y⟩).ne'
    have hsingle : ∀ x : Fin 1 → Ω,
        (if x (Fin.last 0) = y then aisPathProb π₀ K x * aisWeight f x else 0) =
        if x = (fun _ ↦ y) then f 0 y else 0 := by
      intro x
      have hx_iff : x (Fin.last 0) = y ↔ x = (fun _ ↦ y) := by
        constructor
        · intro h
          ext i
          rw [Fin.eq_zero i]
          exact h
        · intro h
          rw [h]
      by_cases h1 : x (Fin.last 0) = y
      · have h2 : x = (fun _ ↦ y) := hx_iff.mp h1
        split_ifs
        rw [h2, aisPathProb_apply, aisWeight_apply]
        simp [hπ₀ y, div_mul_cancel₀ _ hZ]
      · have h2 : x ≠ (fun _ ↦ y) := fun h ↦ h1 (hx_iff.mpr h)
        split_ifs
        rfl
    rw [Finset.sum_filter]
    simp_rw [hsingle]
    simp
  | succ T ih =>
    have hZ : ∑ z : Ω, f (Fin.last (T + 1)) z ≠ 0 :=
      (Finset.sum_pos (fun z _ ↦ hf (Fin.last (T + 1)) z) ⟨y, Finset.mem_univ y⟩).ne'
    rw [Finset.sum_filter,
      Fintype.sum_equiv (finSuccEquivProd (T + 1) Ω) _
        (fun p : (Fin (T + 1) → Ω) × Ω ↦
          if p.2 = y then aisPathProb π₀ K (Fin.snoc p.1 p.2) *
            aisWeight f (Fin.snoc p.1 p.2) else 0)
        (fun x ↦ by
          change (if x (Fin.last (T + 1)) = y then
              aisPathProb π₀ K x * aisWeight f x else 0) =
            if x (Fin.last (T + 1)) = y then
              aisPathProb π₀ K (Fin.snoc (Fin.init x) (x (Fin.last (T + 1)))) *
                aisWeight f (Fin.snoc (Fin.init x) (x (Fin.last (T + 1)))) else 0
          rw [Fin.snoc_init_self]),
      Fintype.sum_prod_type]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, reduceIte]
    simp_rw [aisPathProb_snoc, aisWeight_snoc]
    have hterm : ∀ x' : Fin (T + 1) → Ω,
        (aisPathProb π₀ (fun s ↦ K s.castSucc) x' * K (Fin.last T) (x' (Fin.last T)) y) *
          (aisWeight (fun t ↦ f t.castSucc) x' *
            (f (Fin.last (T + 1)) (x' (Fin.last T)) /
              f (Fin.last T).castSucc (x' (Fin.last T)))) =
        (aisPathProb π₀ (fun s ↦ K s.castSucc) x' * aisWeight (fun t ↦ f t.castSucc) x') *
          (K (Fin.last T) (x' (Fin.last T)) y *
            (f (Fin.last (T + 1)) (x' (Fin.last T)) /
              f (Fin.last T).castSucc (x' (Fin.last T)))) := by
      intro x'; ring
    simp_rw [hterm]
    rw [← Finset.sum_fiberwise Finset.univ (fun x' : Fin (T + 1) → Ω ↦ x' (Fin.last T))]
    have hfiber : ∀ u : Ω,
        (∑ x' ∈ Finset.univ.filter (fun x' : Fin (T + 1) → Ω ↦ x' (Fin.last T) = u),
          (aisPathProb π₀ (fun s ↦ K s.castSucc) x' * aisWeight (fun t ↦ f t.castSucc) x') *
            (K (Fin.last T) (x' (Fin.last T)) y *
              (f (Fin.last (T + 1)) (x' (Fin.last T)) /
                f (Fin.last T).castSucc (x' (Fin.last T))))) =
        f (Fin.last (T + 1)) u * K (Fin.last T) u y := by
      intro u
      have hcongr :
          ∑ x' ∈ Finset.univ.filter (fun x' : Fin (T + 1) → Ω ↦ x' (Fin.last T) = u),
            (aisPathProb π₀ (fun s ↦ K s.castSucc) x' * aisWeight (fun t ↦ f t.castSucc) x') *
              (K (Fin.last T) (x' (Fin.last T)) y *
                (f (Fin.last (T + 1)) (x' (Fin.last T)) /
                  f (Fin.last T).castSucc (x' (Fin.last T)))) =
          (∑ x' ∈ Finset.univ.filter (fun x' : Fin (T + 1) → Ω ↦ x' (Fin.last T) = u),
            aisPathProb π₀ (fun s ↦ K s.castSucc) x' * aisWeight (fun t ↦ f t.castSucc) x') *
            (K (Fin.last T) u y *
              (f (Fin.last (T + 1)) u / f (Fin.last T).castSucc u)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x' hx' ↦ ?_
        rw [(Finset.mem_filter.mp hx').2]
      rw [hcongr, ih (fun t ↦ f t.castSucc) (fun s ↦ K s.castSucc)
        (fun t z ↦ hf t.castSucc z) hπ₀ (fun s ↦ hinv s.castSucc) u]
      have hu_ne : f (Fin.last T).castSucc u ≠ 0 := (hf (Fin.last T).castSucc u).ne'
      calc f (Fin.last T).castSucc u *
            (K (Fin.last T) u y * (f (Fin.last (T + 1)) u / f (Fin.last T).castSucc u))
          = (f (Fin.last T).castSucc u *
              (f (Fin.last (T + 1)) u / f (Fin.last T).castSucc u)) * K (Fin.last T) u y := by ring
        _ = f (Fin.last (T + 1)) u * K (Fin.last T) u y := by
            rw [mul_div_cancel₀ _ hu_ne]
    simp_rw [hfiber]
    have hinv_last := congr_fun (isStationaryMeasure_iff _ _ |>.mp (hinv (Fin.last T))) y
    rw [Fin.succ_last] at hinv_last
    simp only [Matrix.vecMul, dotProduct] at hinv_last
    have hdiv : (∑ u : Ω, f (Fin.last (T + 1)) u * K (Fin.last T) u y) /
        ∑ z : Ω, f (Fin.last (T + 1)) z =
        f (Fin.last (T + 1)) y / ∑ z : Ω, f (Fin.last (T + 1)) z := by
      rw [Finset.sum_div]
      simpa [div_mul_eq_mul_div] using hinv_last
    exact div_left_inj₀ hZ |>.mp hdiv

/-- Finite-sum partition-function identity for AIS: the weighted trajectory sum
$\sum_x P_{\mathrm{AIS}}(x) W(x)$ equals the target partition function $\sum_y f_T(y)$. -/
theorem sum_aisPathProb_mul_aisWeight {Ω : Type*} [Fintype Ω] {T : ℕ}
    (f : Fin (T + 1) → Ω → ℝ) (π₀ : Ω → ℝ) (K : Fin T → Matrix Ω Ω ℝ)
    (hf : ∀ t y, 0 < f t y) (hπ₀ : ∀ y, π₀ y = f 0 y / ∑ z, f 0 z)
    (hinv : ∀ t, IsStationaryMeasure (K t) (fun y ↦ f t.succ y / ∑ z, f t.succ z)) :
    ∑ x : Fin (T + 1) → Ω, aisPathProb π₀ K x * aisWeight f x = ∑ y, f (Fin.last T) y := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ (fun x : Fin (T + 1) → Ω ↦ x (Fin.last T))]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  exact sum_aisPathProb_mul_aisWeight_filter_last f π₀ K hf hπ₀ hinv y

/-- **Exact Unbiasedness of Annealed Importance Sampling (Neal 2001)**: when $f_t > 0$ everywhere,
$\pi_0(y) = f_0(y) / \sum_z f_0(z)$, and each row-stochastic transition matrix $K_t$ leaves
$f_{t+1}(y) / \sum_z f_{t+1}(z)$ stationary, the expected AIS importance weight under
`ProbabilityTheory.aisPathMeasure` equals the unnormalized target partition function
$Z_T = \sum_y f_T(y)$. -/
theorem integral_aisWeight_eq_partition {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {T : ℕ}
    (f : Fin (T + 1) → Ω → ℝ) {π₀ : Ω → ℝ} (hπ₀_prob : IsProbDist π₀)
    {K : Fin T → Matrix Ω Ω ℝ} (hK : ∀ t, IsStochasticMatrix (K t))
    (hf : ∀ t y, 0 < f t y) (hπ₀ : ∀ y, π₀ y = f 0 y / ∑ z, f 0 z)
    (hinv : ∀ t, IsStationaryMeasure (K t) (fun y ↦ f t.succ y / ∑ z, f t.succ z)) :
    ∫ x, aisWeight f x ∂(aisPathMeasure hπ₀_prob hK) = ∑ y, f (Fin.last T) y := by
  rw [aisPathMeasure_def, PMF.integral_eq_sum]
  have hterm : ∀ x : Fin (T + 1) → Ω,
      (aisPathPMF hπ₀_prob hK x).toReal • aisWeight f x =
      aisPathProb π₀ K x * aisWeight f x := by
    intro x
    rw [aisPathPMF_apply, ENNReal.toReal_ofReal (aisPathProb_nonneg π₀ hπ₀_prob.nonneg K hK x),
      smul_eq_mul]
  simp_rw [hterm]
  exact sum_aisPathProb_mul_aisWeight f π₀ K hf hπ₀ hinv

end AISPathMeasure

section GeometricAnnealing

/-! ### Geometric Annealing Schedules and Canonical Base Distributions -/

/-- Geometric annealing potential $f_t(y) = p_0(y)^{1 - \beta_t} q(y)^{\beta_t}$ interpolating
between a normalized base distribution $p_0$ and an unnormalized target density $q$. -/
noncomputable def geometricAnnealPotential {Ω : Type*} {T : ℕ}
    (p₀ q : Ω → ℝ) (β : Fin (T + 1) → ℝ) (t : Fin (T + 1)) (y : Ω) : ℝ :=
  p₀ y ^ (1 - β t) * q y ^ (β t)

/-- Pointwise evaluation formula for `ProbabilityTheory.geometricAnnealPotential`. -/
@[simp, grind =]
theorem geometricAnnealPotential_apply {Ω : Type*} {T : ℕ}
    (p₀ q : Ω → ℝ) (β : Fin (T + 1) → ℝ) (t : Fin (T + 1)) (y : Ω) :
    geometricAnnealPotential p₀ q β t y = p₀ y ^ (1 - β t) * q y ^ (β t) := rfl

/-- Positivity of `ProbabilityTheory.geometricAnnealPotential` when $p_0 > 0$ and $q > 0$. -/
theorem geometricAnnealPotential_pos {Ω : Type*} {T : ℕ}
    (p₀ q : Ω → ℝ) (β : Fin (T + 1) → ℝ)
    (hp₀ : ∀ y, 0 < p₀ y) (hq : ∀ y, 0 < q y) (t : Fin (T + 1)) (y : Ω) :
    0 < geometricAnnealPotential p₀ q β t y :=
  mul_pos (Real.rpow_pos_of_pos (hp₀ y) _) (Real.rpow_pos_of_pos (hq y) _)

/-- At $\beta_0 = 0$, `ProbabilityTheory.geometricAnnealPotential` reduces to $p_0$. -/
theorem geometricAnnealPotential_zero {Ω : Type*} {T : ℕ}
    (p₀ q : Ω → ℝ) (β : Fin (T + 1) → ℝ) (hβ₀ : β 0 = 0) (y : Ω) :
    geometricAnnealPotential p₀ q β 0 y = p₀ y := by
  simp [geometricAnnealPotential_apply, hβ₀]

/-- At $\beta_T = 1$, `ProbabilityTheory.geometricAnnealPotential` reduces to $q$. -/
theorem geometricAnnealPotential_last {Ω : Type*} {T : ℕ}
    (p₀ q : Ω → ℝ) (β : Fin (T + 1) → ℝ) (hβT : β (Fin.last T) = 1) (y : Ω) :
    geometricAnnealPotential p₀ q β (Fin.last T) y = q y := by
  simp [geometricAnnealPotential_apply, hβT]

/-- **Unbiasedness of Geometric Annealing AIS**: for a positive probability distribution $p_0$
(`IsProbDist p₀`), a positive target weight $q$, an annealing schedule with $\beta_0 = 0$ and
$\beta_T = 1$, and row-stochastic transition matrices $K_t$ preserving the intermediate Boltzmann
distributions, the expected AIS importance weight equals the target partition function
$\sum_y q(y)$. -/
theorem integral_aisWeight_geometricAnnealPotential {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {T : ℕ}
    {p₀ : Ω → ℝ} (hp₀_prob : IsProbDist p₀) (q : Ω → ℝ) (β : Fin (T + 1) → ℝ)
    (hp₀_pos : ∀ y, 0 < p₀ y) (hq_pos : ∀ y, 0 < q y)
    (hβ₀ : β 0 = 0) (hβT : β (Fin.last T) = 1)
    {K : Fin T → Matrix Ω Ω ℝ} (hK : ∀ t, IsStochasticMatrix (K t))
    (hinv : ∀ t, IsStationaryMeasure (K t)
      (fun y ↦ geometricAnnealPotential p₀ q β t.succ y /
        ∑ z, geometricAnnealPotential p₀ q β t.succ z)) :
    ∫ x, aisWeight (geometricAnnealPotential p₀ q β) x ∂(aisPathMeasure hp₀_prob hK) =
      ∑ y, q y := by
  have hf_pos : ∀ t y, 0 < geometricAnnealPotential p₀ q β t y :=
    geometricAnnealPotential_pos p₀ q β hp₀_pos hq_pos
  have hp₀_eq : ∀ y, p₀ y = geometricAnnealPotential p₀ q β 0 y /
      ∑ z, geometricAnnealPotential p₀ q β 0 z := by
    intro y
    simp [hβ₀, hp₀_prob.sum_eq_one]
  rw [integral_aisWeight_eq_partition (geometricAnnealPotential p₀ q β) hp₀_prob hK
    hf_pos hp₀_eq hinv]
  simp [hβT]

/-- Specialization of `ProbabilityTheory.integral_aisWeight_geometricAnnealPotential` to
configuration spaces $C \to \mathbb{Z}/2\mathbb{Z}$ with sequential single-site Metropolis sweeps
`ProbabilityTheory.metropolisSweep`. -/
theorem integral_aisWeight_geometricAnnealPotential_metropolisSweep
    {C : Type*} [Fintype C] [DecidableEq C] {T : ℕ}
    {p₀ : (C → ZMod 2) → ℝ} (hp₀_prob : IsProbDist p₀)
    (q : (C → ZMod 2) → ℝ) (β : Fin (T + 1) → ℝ) (cs : Fin T → List C)
    (hp₀_pos : ∀ u, 0 < p₀ u) (hq_pos : ∀ u, 0 < q u)
    (hβ₀ : β 0 = 0) (hβT : β (Fin.last T) = 1) :
    ∫ x, aisWeight (geometricAnnealPotential p₀ q β) x ∂
      (aisPathMeasure hp₀_prob
        (K := fun t ↦ metropolisSweep (geometricAnnealPotential p₀ q β t.succ) (cs t))
        (fun t ↦ isStochasticMatrix_metropolisSweep _ (cs t)
          (geometricAnnealPotential_pos p₀ q β hp₀_pos hq_pos t.succ))) =
      ∑ u, q u :=
  integral_aisWeight_geometricAnnealPotential hp₀_prob q β hp₀_pos hq_pos hβ₀ hβT _
    (fun t ↦ isStationaryMeasure_metropolisSweep _ (cs t)
      (geometricAnnealPotential_pos p₀ q β hp₀_pos hq_pos t.succ))

/-- Uniform base probability distribution $p_0(y) = |\Omega|^{-1}$ on a finite state space
$\Omega$. -/
noncomputable def uniformConfigProb (Ω : Type*) [Fintype Ω] (_y : Ω) : ℝ :=
  (Fintype.card Ω : ℝ)⁻¹

/-- Pointwise evaluation formula for `ProbabilityTheory.uniformConfigProb`. -/
@[simp, grind =]
theorem uniformConfigProb_apply (Ω : Type*) [Fintype Ω] (y : Ω) :
    uniformConfigProb Ω y = (Fintype.card Ω : ℝ)⁻¹ := rfl

/-- Positivity of `ProbabilityTheory.uniformConfigProb` on any nonempty finite state space. -/
theorem uniformConfigProb_pos (Ω : Type*) [Fintype Ω] [Nonempty Ω] (y : Ω) :
    0 < uniformConfigProb Ω y := by
  rw [uniformConfigProb_apply, inv_pos]
  exact Nat.cast_pos.mpr Fintype.card_pos

/-- Normalization $\sum_y |\Omega|^{-1} = 1$ for `ProbabilityTheory.uniformConfigProb` on a
nonempty finite state space. -/
theorem sum_uniformConfigProb_eq_one (Ω : Type*) [Fintype Ω] [Nonempty Ω] :
    ∑ y : Ω, uniformConfigProb Ω y = 1 := by
  have hcard : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [uniformConfigProb_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ hcard

/-- `ProbabilityTheory.uniformConfigProb Ω` is a finite probability distribution on any nonempty
finite state space $\Omega$. -/
theorem isProbDist_uniformConfigProb (Ω : Type*) [Fintype Ω] [Nonempty Ω] :
    IsProbDist (uniformConfigProb Ω) :=
  ⟨fun y ↦ (uniformConfigProb_pos Ω y).le, sum_uniformConfigProb_eq_one Ω⟩

/-- Geometric annealing AIS unbiasedness from the uniform base distribution
`ProbabilityTheory.uniformConfigProb Ω`. -/
theorem integral_aisWeight_geometricAnnealPotential_uniform
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {T : ℕ} (q : Ω → ℝ) (β : Fin (T + 1) → ℝ)
    (hq_pos : ∀ y, 0 < q y) (hβ₀ : β 0 = 0) (hβT : β (Fin.last T) = 1)
    {K : Fin T → Matrix Ω Ω ℝ} (hK : ∀ t, IsStochasticMatrix (K t))
    (hinv : ∀ t, IsStationaryMeasure (K t)
      (fun y ↦ geometricAnnealPotential (uniformConfigProb Ω) q β t.succ y /
        ∑ z, geometricAnnealPotential (uniformConfigProb Ω) q β t.succ z)) :
    ∫ x, aisWeight (geometricAnnealPotential (uniformConfigProb Ω) q β) x ∂
      (aisPathMeasure (isProbDist_uniformConfigProb Ω) hK) =
      ∑ y, q y :=
  integral_aisWeight_geometricAnnealPotential (isProbDist_uniformConfigProb Ω) q β
    (uniformConfigProb_pos Ω) hq_pos hβ₀ hβT hK hinv

/-- Product Bernoulli($q_0$) base distribution on binary spin configurations
$u \colon C \to \mathbb{Z}/2\mathbb{Z}$, assigning probability $q_0$ to $u(c) = 1$ and $1 - q_0$
to $u(c) = 0$ independently across sites $c \in C$. -/
def bernoulliProductProb {C : Type*} [Fintype C]
    (q₀ : ℝ) (u : C → ZMod 2) : ℝ :=
  ∏ c : C, if u c = 1 then q₀ else 1 - q₀

/-- Pointwise evaluation formula for `ProbabilityTheory.bernoulliProductProb`. -/
@[simp, grind =]
theorem bernoulliProductProb_apply {C : Type*} [Fintype C]
    (q₀ : ℝ) (u : C → ZMod 2) :
    bernoulliProductProb q₀ u = ∏ c : C, if u c = 1 then q₀ else 1 - q₀ := rfl

/-- Positivity of `ProbabilityTheory.bernoulliProductProb` when $0 < q_0 < 1$. -/
theorem bernoulliProductProb_pos {C : Type*} [Fintype C] {q₀ : ℝ}
    (hq₀_pos : 0 < q₀) (hq₀_lt : q₀ < 1) (u : C → ZMod 2) :
    0 < bernoulliProductProb q₀ u := by
  refine Finset.prod_pos fun c _ ↦ ?_
  split_ifs
  · exact hq₀_pos
  · linarith

/-- Total probability mass
$\sum_{u \in C \to \mathbb{Z}/2\mathbb{Z}} \mathrm{Bernoulli}(q_0)^{\otimes C}(u) = 1$. -/
theorem sum_bernoulliProductProb_eq_one {C : Type*} [Fintype C] [DecidableEq C] (q₀ : ℝ) :
    ∑ u : C → ZMod 2, bernoulliProductProb q₀ u = 1 := by
  have hpi : (Finset.univ : Finset (C → ZMod 2)) =
      Fintype.piFinset fun _ : C ↦ (Finset.univ : Finset (ZMod 2)) := by
    ext u
    simp
  simp_rw [bernoulliProductProb_apply]
  rw [hpi, Finset.sum_prod_piFinset (Finset.univ : Finset (ZMod 2))
    (fun (_ : C) (b : ZMod 2) ↦ if b = 1 then q₀ else 1 - q₀)]
  have hsite : ∀ _c : C, ∑ b : ZMod 2, (if b = 1 then q₀ else 1 - q₀) = 1 := by
    intro _
    have hz : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    have h01 : (0 : ZMod 2) ≠ 1 := by decide
    rw [hz, Finset.sum_pair h01]
    simp [h01]
  rw [Finset.prod_congr rfl fun c _ ↦ hsite c, Finset.prod_const_one]

/-- When $0 \le q_0 \le 1$, `ProbabilityTheory.bernoulliProductProb q₀` is a finite probability
distribution on $C \to \mathbb{Z}/2\mathbb{Z}$. -/
theorem isProbDist_bernoulliProductProb {C : Type*} [Fintype C] [DecidableEq C] {q₀ : ℝ}
    (hq₀_nonneg : 0 ≤ q₀) (hq₀_le : q₀ ≤ 1) :
    IsProbDist (bernoulliProductProb (C := C) q₀) := by
  refine ⟨fun u ↦ ?_, sum_bernoulliProductProb_eq_one q₀⟩
  rw [bernoulliProductProb_apply]
  refine Finset.prod_nonneg fun c _ ↦ ?_
  split_ifs <;> linarith

/-- Geometric annealing AIS unbiasedness from a product Bernoulli($q_0$) base distribution
`ProbabilityTheory.bernoulliProductProb q₀` with $0 < q_0 < 1$. -/
theorem integral_aisWeight_geometricAnnealPotential_bernoulli
    {C : Type*} [Fintype C] [DecidableEq C] {T : ℕ}
    {q₀ : ℝ} (hq₀_pos : 0 < q₀) (hq₀_lt : q₀ < 1)
    (q : (C → ZMod 2) → ℝ) (β : Fin (T + 1) → ℝ)
    (hq_pos : ∀ u, 0 < q u) (hβ₀ : β 0 = 0) (hβT : β (Fin.last T) = 1)
    {K : Fin T → Matrix (C → ZMod 2) (C → ZMod 2) ℝ} (hK : ∀ t, IsStochasticMatrix (K t))
    (hinv : ∀ t, IsStationaryMeasure (K t)
      (fun u ↦ geometricAnnealPotential (bernoulliProductProb q₀) q β t.succ u /
        ∑ v, geometricAnnealPotential (bernoulliProductProb q₀) q β t.succ v)) :
    ∫ x, aisWeight (geometricAnnealPotential (bernoulliProductProb q₀) q β) x ∂
      (aisPathMeasure (isProbDist_bernoulliProductProb hq₀_pos.le hq₀_lt.le) hK) =
      ∑ u, q u :=
  integral_aisWeight_geometricAnnealPotential
    (isProbDist_bernoulliProductProb hq₀_pos.le hq₀_lt.le) q β
    (bernoulliProductProb_pos hq₀_pos hq₀_lt) hq_pos hβ₀ hβT hK hinv

end GeometricAnnealing

section MultiChainAndCRN

/-! ### Multi-Chain Averaging and Common Random Numbers (CRN) Coupling -/

/-- Empirical multi-chain average
$K_{\mathrm{chains}}^{-1} \sum_{i=1}^{K_{\mathrm{chains}}} W(x^{(i)})$
over $K_{\mathrm{chains}}$ trajectory replicas. -/
noncomputable def aisMeanWeight {S : Type*} {K_chains : ℕ}
    (W : S → ℝ) (xs : Fin K_chains → S) : ℝ :=
  (K_chains : ℝ)⁻¹ * ∑ i : Fin K_chains, W (xs i)

/-- Pointwise evaluation formula for `ProbabilityTheory.aisMeanWeight`. -/
@[simp, grind =]
theorem aisMeanWeight_apply {S : Type*} {K_chains : ℕ}
    (W : S → ℝ) (xs : Fin K_chains → S) :
    aisMeanWeight W xs = (K_chains : ℝ)⁻¹ * ∑ i : Fin K_chains, W (xs i) := rfl

private theorem integral_aisMeanWeight_pi_general {S : Type*} [MeasurableSpace S]
    (μ : Measure S) [IsProbabilityMeasure μ] {K_chains : ℕ} (hK : 0 < K_chains)
    (W : S → ℝ) (hW : Integrable W μ) :
    ∫ xs, aisMeanWeight W xs ∂(Measure.pi fun _ : Fin K_chains ↦ μ) = ∫ x, W x ∂μ := by
  have hg_int : ∀ i j : Fin K_chains, Integrable (fun x ↦ if j = i then W x else (1 : ℝ)) μ := by
    intro i j
    by_cases hij : j = i
    · simp [hij, hW]
    · simp [hij]
  have hcoord_eq : ∀ i (xs : Fin K_chains → S),
      (∏ j : Fin K_chains, (if j = i then W (xs j) else (1 : ℝ))) = W (xs i) := by
    intro i xs
    simp
  have hcoord_int : ∀ i, Integrable (fun xs : Fin K_chains → S ↦ W (xs i))
      (Measure.pi fun _ : Fin K_chains ↦ μ) := by
    intro i
    simpa [hcoord_eq i] using
      Integrable.fintype_prod (μ := fun _ : Fin K_chains ↦ μ) (hg_int i)
  have hcoord_integral : ∀ i,
      ∫ xs : Fin K_chains → S, W (xs i) ∂(Measure.pi fun _ : Fin K_chains ↦ μ) =
      ∫ x, W x ∂μ := by
    intro i
    simp_rw [← hcoord_eq i]
    rw [MeasureTheory.integral_fintype_prod_eq_prod
      (fun (j : Fin K_chains) (x : S) ↦ if j = i then W x else (1 : ℝ))]
    have hfactor : ∀ j : Fin K_chains,
        (∫ x, (if j = i then W x else (1 : ℝ)) ∂μ) = if j = i then (∫ x, W x ∂μ) else 1 := by
      intro j
      by_cases hij : j = i
      · simp [hij]
      · simp [hij, probReal_univ]
    simp_rw [hfactor]
    simp
  simp only [aisMeanWeight_apply]
  rw [MeasureTheory.integral_const_mul,
    MeasureTheory.integral_finsetSum _ (fun i _ ↦ hcoord_int i)]
  simp_rw [hcoord_integral]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hne : (K_chains : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]

/-- Multi-chain expectation invariance under independent product trajectory measures: for
$K_{\mathrm{chains}} > 0$, the expectation of `ProbabilityTheory.aisMeanWeight W` under the
$K_{\mathrm{chains}}$-fold product measure of `ProbabilityTheory.aisPathMeasure` equals the
single-chain expectation $\int W \,\mathrm{d}\mu$. -/
theorem integral_aisMeanWeight_pi {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {T K_chains : ℕ} (hK_chains : 0 < K_chains)
    (W : (Fin (T + 1) → Ω) → ℝ)
    {π₀ : Ω → ℝ} (hπ₀ : IsProbDist π₀)
    {K : Fin T → Matrix Ω Ω ℝ} (hK : ∀ t, IsStochasticMatrix (K t)) :
    ∫ xs, aisMeanWeight W xs ∂
      (Measure.pi fun _ : Fin K_chains ↦ aisPathMeasure hπ₀ hK) =
      ∫ x, W x ∂(aisPathMeasure hπ₀ hK) := by
  have hW : Integrable W (aisPathMeasure hπ₀ hK) :=
    ⟨(measurable_of_finite W).aestronglyMeasurable, HasFiniteIntegral.of_finite⟩
  exact integral_aisMeanWeight_pi_general (aisPathMeasure hπ₀ hK) hK_chains W hW

/-- Deterministic single-site Metropolis update driven by an auxiliary uniform threshold
$r \in \mathbb{R}$: from configuration $u$, transitions to $\mathrm{singleFlip}(u, c)$ if
$r \le \min(1, f(\mathrm{singleFlip}(u, c)) / f(u))$ and stays at $u$ otherwise. -/
noncomputable def metropolisStep {C : Type*} [DecidableEq C]
    (f : (C → ZMod 2) → ℝ) (c : C) (u : C → ZMod 2) (r : ℝ) : C → ZMod 2 :=
  if r ≤ min 1 (f (singleFlip u c) / f u) then singleFlip u c else u

/-- Pointwise evaluation formula for `ProbabilityTheory.metropolisStep`. -/
@[simp, grind =]
theorem metropolisStep_apply {C : Type*} [DecidableEq C]
    (f : (C → ZMod 2) → ℝ) (c : C) (u : C → ZMod 2) (r : ℝ) :
    metropolisStep f c u r =
      if r ≤ min 1 (f (singleFlip u c) / f u) then singleFlip u c else u := rfl

private theorem uniformMeasure_zero_one_real_Iic {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (TauCeti.Probability.uniformMeasure 0 1).real (Set.Iic p) = p := by
  rw [← cdf_eq_real, TauCeti.Probability.cdf_uniformMeasure zero_lt_one p]
  split_ifs <;> linarith

/-- Exact pushforward law of `ProbabilityTheory.metropolisStep` under
`TauCeti.Probability.uniformMeasure 0 1` when $f(u) > 0$ and
$f(\mathrm{singleFlip}(u, c)) \ge 0$. -/
theorem measureReal_metropolisStep_uniform_of_nonneg {C : Type*} [Fintype C] [DecidableEq C]
    (f : (C → ZMod 2) → ℝ) (c : C) (u u' : C → ZMod 2)
    (hu : 0 < f u) (hflip : 0 ≤ f (singleFlip u c)) :
    (TauCeti.Probability.uniformMeasure 0 1).real {r | metropolisStep f c u r = u'} =
      singleSiteMetropolis f c u u' := by
  set p : ℝ := min 1 (f (singleFlip u c) / f u)
  have hp0 : 0 ≤ p := le_min zero_le_one (div_nonneg hflip hu.le)
  have hp1 : p ≤ 1 := min_le_left 1 _
  by_cases h1 : u' = singleFlip u c
  · subst h1
    have hset : {r | metropolisStep f c u r = singleFlip u c} = Set.Iic p := by
      ext r
      rw [Set.mem_ofPred_eq, Set.mem_Iic, metropolisStep_apply]
      change (if r ≤ p then singleFlip u c else u) = singleFlip u c ↔ r ≤ p
      split_ifs with hr
      · exact iff_of_true rfl hr
      · exact iff_of_false (singleFlip_ne u c).symm hr
    rw [hset, uniformMeasure_zero_one_real_Iic hp0 hp1, singleSiteMetropolis_singleFlip]
  · by_cases h2 : u' = u
    · subst h2
      have hset : {r | metropolisStep f c u' r = u'} = (Set.Iic p)ᶜ := by
        ext r
        rw [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_Iic, metropolisStep_apply]
        change (if r ≤ p then singleFlip u' c else u') = u' ↔ ¬r ≤ p
        split_ifs with hr
        · exact iff_of_false (singleFlip_ne u' c) (not_not.mpr hr)
        · exact iff_of_true rfl hr
      rw [hset, measureReal_compl measurableSet_Iic, probReal_univ,
        uniformMeasure_zero_one_real_Iic hp0 hp1, singleSiteMetropolis_self]
    · have hset : {r | metropolisStep f c u r = u'} = ∅ := by
        ext r
        rw [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, metropolisStep_apply]
        split_ifs
        · exact Ne.symm h1
        · exact Ne.symm h2
      rw [hset, measureReal_empty, singleSiteMetropolis_of_ne f c h1 h2]

/-- Exact pushforward law of `ProbabilityTheory.metropolisStep` under
`TauCeti.Probability.uniformMeasure 0 1`: for $f > 0$ everywhere, drawing
$r \sim \mathrm{Uniform}(0, 1)$ and applying `ProbabilityTheory.metropolisStep f c u r` realizes the
transition kernel `ProbabilityTheory.singleSiteMetropolis f c u`. -/
theorem measureReal_metropolisStep_uniform {C : Type*} [Fintype C] [DecidableEq C]
    (f : (C → ZMod 2) → ℝ) (c : C) (u u' : C → ZMod 2) (hf : ∀ v, 0 < f v) :
    (TauCeti.Probability.uniformMeasure 0 1).real {r | metropolisStep f c u r = u'} =
      singleSiteMetropolis f c u u' :=
  measureReal_metropolisStep_uniform_of_nonneg f c u u' (hf u) (hf (singleFlip u c)).le

/-- **CRN Paired-Difference Variance Identity**: for any square-integrable real random variables
$X, Y \in L^2(\mu)$ on a finite measure space,
$\mathrm{Var}_\mu(X - Y) = \mathrm{Var}_\mu(X) + \mathrm{Var}_\mu(Y) -
2\,\mathrm{Cov}_\mu(X, Y)$. -/
theorem crn_paired_variance_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    Var[X - Y; μ] = Var[X; μ] + Var[Y; μ] - 2 * cov[X, Y; μ] := by
  rw [variance_sub hX hY]
  ring

/-- **CRN Variance Reduction Inequality**: whenever two square-integrable estimators $X, Y$ have
nonnegative covariance $\mathrm{Cov}_\mu(X, Y) \ge 0$, their coupled difference satisfies
$\mathrm{Var}_\mu(X - Y) \le \mathrm{Var}_\mu(X) + \mathrm{Var}_\mu(Y)$. -/
theorem crn_paired_variance_le_of_nonneg_cov {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (hcov : 0 ≤ cov[X, Y; μ]) :
    Var[X - Y; μ] ≤ Var[X; μ] + Var[Y; μ] := by
  rw [crn_paired_variance_eq hX hY]
  linarith

/-- **Strict CRN Variance Reduction**: whenever two square-integrable estimators $X, Y$ have
strictly positive covariance $\mathrm{Cov}_\mu(X, Y) > 0$, their coupled difference satisfies
$\mathrm{Var}_\mu(X - Y) < \mathrm{Var}_\mu(X) + \mathrm{Var}_\mu(Y)$. -/
theorem crn_paired_variance_lt_of_pos_cov {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (hcov : 0 < cov[X, Y; μ]) :
    Var[X - Y; μ] < Var[X; μ] + Var[Y; μ] := by
  rw [crn_paired_variance_eq hX hY]
  linarith

private noncomputable def unitStepInd (p r : ℝ) : ℝ := if r ≤ p then 1 else 0

private theorem measurable_unitStepInd (p : ℝ) : Measurable (unitStepInd p) :=
  measurable_const.ite measurableSet_Iic measurable_const

private theorem memLp_unitStepInd (p : ℝ) :
    MemLp (unitStepInd p) 2 (TauCeti.Probability.uniformMeasure 0 1) := by
  refine MemLp.of_bound (measurable_unitStepInd p).aestronglyMeasurable 1 (ae_of_all _ fun r ↦ ?_)
  rw [unitStepInd]
  split_ifs <;> norm_num

private theorem integral_unitStepInd {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∫ r, unitStepInd p r ∂(TauCeti.Probability.uniformMeasure 0 1) = p := by
  have hind : unitStepInd p = Set.indicator (Set.Iic p) 1 := by
    ext r
    simp [unitStepInd, Set.indicator]
  rw [hind, integral_indicator_one measurableSet_Iic, uniformMeasure_zero_one_real_Iic hp0 hp1]

private theorem unitStepInd_mul (p₁ p₂ : ℝ) :
    unitStepInd p₁ * unitStepInd p₂ = unitStepInd (min p₁ p₂) := by
  ext r
  simp only [Pi.mul_apply, unitStepInd, le_min_iff]
  split_ifs with h1 h2 h3 <;> simp_all

private theorem observable_metropolisStep_eq {C : Type*} [DecidableEq C]
    (f : (C → ZMod 2) → ℝ) (c : C) (u : C → ZMod 2) (φ : (C → ZMod 2) → ℝ) :
    (fun r ↦ φ (metropolisStep f c u r)) =
      fun r ↦ (φ (singleFlip u c) - φ u) *
        unitStepInd (min 1 (f (singleFlip u c) / f u)) r + φ u := by
  ext r
  simp only [metropolisStep_apply, unitStepInd]
  split_ifs <;> ring

private theorem memLp_observable_metropolisStep {C : Type*} [DecidableEq C]
    (f : (C → ZMod 2) → ℝ) (c : C) (u : C → ZMod 2) (φ : (C → ZMod 2) → ℝ) :
    MemLp (fun r ↦ φ (metropolisStep f c u r)) 2 (TauCeti.Probability.uniformMeasure 0 1) := by
  rw [observable_metropolisStep_eq]
  exact ((memLp_unitStepInd _).const_mul _).add (memLp_const _)

/-- Exact covariance formula for two single-site Metropolis updates sharing a common uniform
random number $r \sim \mathrm{Uniform}(0, 1)$:
$\mathrm{Cov}(\varphi(U_1(r)), \varphi(U_2(r))) =
(\varphi(\mathrm{singleFlip}(u, c)) - \varphi(u))^2 (\min(p_1, p_2) - p_1 p_2)$. -/
theorem covariance_metropolisStep_uniform_eq {C : Type*} [DecidableEq C]
    (f₁ f₂ : (C → ZMod 2) → ℝ) (c : C) (u : C → ZMod 2) (φ : (C → ZMod 2) → ℝ)
    (hf₁ : ∀ v, 0 < f₁ v) (hf₂ : ∀ v, 0 < f₂ v) :
    cov[fun r ↦ φ (metropolisStep f₁ c u r), fun r ↦ φ (metropolisStep f₂ c u r);
      TauCeti.Probability.uniformMeasure 0 1] =
      (φ (singleFlip u c) - φ u) ^ 2 *
        (min (min 1 (f₁ (singleFlip u c) / f₁ u)) (min 1 (f₂ (singleFlip u c) / f₂ u)) -
          min 1 (f₁ (singleFlip u c) / f₁ u) * min 1 (f₂ (singleFlip u c) / f₂ u)) := by
  set μ := TauCeti.Probability.uniformMeasure 0 1
  set p₁ : ℝ := min 1 (f₁ (singleFlip u c) / f₁ u)
  set p₂ : ℝ := min 1 (f₂ (singleFlip u c) / f₂ u)
  set Δ : ℝ := φ (singleFlip u c) - φ u
  have hp₁0 : 0 ≤ p₁ := le_min zero_le_one (div_nonneg (hf₁ _).le (hf₁ _).le)
  have hp₁1 : p₁ ≤ 1 := min_le_left 1 _
  have hp₂0 : 0 ≤ p₂ := le_min zero_le_one (div_nonneg (hf₂ _).le (hf₂ _).le)
  have hp₂1 : p₂ ≤ 1 := min_le_left 1 _
  have hmin0 : 0 ≤ min p₁ p₂ := le_min hp₁0 hp₂0
  have hmin1 : min p₁ p₂ ≤ 1 := (min_le_left p₁ p₂).trans hp₁1
  have hI₁ : MemLp (unitStepInd p₁) 2 μ := memLp_unitStepInd p₁
  have hI₂ : MemLp (unitStepInd p₂) 2 μ := memLp_unitStepInd p₂
  have hcov_ind : cov[unitStepInd p₁, unitStepInd p₂; μ] = min p₁ p₂ - p₁ * p₂ := by
    rw [covariance_eq_sub hI₁ hI₂, unitStepInd_mul, integral_unitStepInd hmin0 hmin1,
      integral_unitStepInd hp₁0 hp₁1, integral_unitStepInd hp₂0 hp₂1]
  rw [observable_metropolisStep_eq f₁ c u φ, observable_metropolisStep_eq f₂ c u φ,
    covariance_add_const_left ((hI₁.const_mul Δ).integrable (by simp)) (φ u),
    covariance_add_const_right ((hI₂.const_mul Δ).integrable (by simp)) (φ u),
    covariance_const_mul_left Δ, covariance_const_mul_right Δ, hcov_ind]
  ring

/-- **Positivity of CRN Coupling Covariance for Single-Site Metropolis**: sharing a single uniform
variate $r \sim \mathrm{Uniform}(0, 1)$ between two Metropolis steps at the same configuration and
site induces nonnegative covariance for every observable $\varphi$. -/
theorem covariance_metropolisStep_uniform_nonneg {C : Type*} [DecidableEq C]
    (f₁ f₂ : (C → ZMod 2) → ℝ) (c : C) (u : C → ZMod 2) (φ : (C → ZMod 2) → ℝ)
    (hf₁ : ∀ v, 0 < f₁ v) (hf₂ : ∀ v, 0 < f₂ v) :
    0 ≤ cov[fun r ↦ φ (metropolisStep f₁ c u r), fun r ↦ φ (metropolisStep f₂ c u r);
      TauCeti.Probability.uniformMeasure 0 1] := by
  rw [covariance_metropolisStep_uniform_eq f₁ f₂ c u φ hf₁ hf₂]
  set p₁ : ℝ := min 1 (f₁ (singleFlip u c) / f₁ u)
  set p₂ : ℝ := min 1 (f₂ (singleFlip u c) / f₂ u)
  have hp₁0 : 0 ≤ p₁ := le_min zero_le_one (div_nonneg (hf₁ _).le (hf₁ _).le)
  have hp₁1 : p₁ ≤ 1 := min_le_left 1 _
  have hp₂0 : 0 ≤ p₂ := le_min zero_le_one (div_nonneg (hf₂ _).le (hf₂ _).le)
  have hp₂1 : p₂ ≤ 1 := min_le_left 1 _
  have hdiff : 0 ≤ min p₁ p₂ - p₁ * p₂ := by
    rcases le_total p₁ p₂ with hle | hle
    · rw [min_eq_left hle]
      nlinarith
    · rw [min_eq_right hle]
      nlinarith
  exact mul_nonneg (sq_nonneg _) hdiff

/-- **CRN Variance Reduction for Coupled Single-Site Metropolis Steps**: coupling two single-site
Metropolis transitions under $r \sim \mathrm{Uniform}(0, 1)$ guarantees
$\mathrm{Var}(\varphi(U_1) - \varphi(U_2)) \le \mathrm{Var}(\varphi(U_1)) +
\mathrm{Var}(\varphi(U_2))$. -/
theorem variance_metropolisStep_crn_le {C : Type*} [DecidableEq C]
    (f₁ f₂ : (C → ZMod 2) → ℝ) (c : C) (u : C → ZMod 2) (φ : (C → ZMod 2) → ℝ)
    (hf₁ : ∀ v, 0 < f₁ v) (hf₂ : ∀ v, 0 < f₂ v) :
    Var[(fun r ↦ φ (metropolisStep f₁ c u r)) - (fun r ↦ φ (metropolisStep f₂ c u r));
      TauCeti.Probability.uniformMeasure 0 1] ≤
      Var[fun r ↦ φ (metropolisStep f₁ c u r); TauCeti.Probability.uniformMeasure 0 1] +
      Var[fun r ↦ φ (metropolisStep f₂ c u r); TauCeti.Probability.uniformMeasure 0 1] :=
  crn_paired_variance_le_of_nonneg_cov
    (memLp_observable_metropolisStep f₁ c u φ)
    (memLp_observable_metropolisStep f₂ c u φ)
    (covariance_metropolisStep_uniform_nonneg f₁ f₂ c u φ hf₁ hf₂)

end MultiChainAndCRN

section Witnesses

/-! ### Concrete `[Nontrivial]` Witnesses on `Fin 1 → ZMod 2` -/

/-- The single-site spin configuration space `Fin 1 → ZMod 2` is nontrivial. -/
theorem nontrivial_fin_one_zmod_two : Nontrivial (Fin 1 → ZMod 2) :=
  ⟨⟨singleFlip (fun _ : Fin 1 ↦ (0 : ZMod 2)) 0, fun _ ↦ 0, singleFlip_ne _ 0⟩⟩

/-- Concrete positive unnormalized target potential on `Fin 1 → ZMod 2` with partition sum $3$. -/
def twoStateIsingWeight (u : Fin 1 → ZMod 2) : ℝ :=
  if u 0 = 0 then 1 else 2

/-- Positivity of `ProbabilityTheory.twoStateIsingWeight`. -/
theorem twoStateIsingWeight_pos (u : Fin 1 → ZMod 2) : 0 < twoStateIsingWeight u := by
  rw [twoStateIsingWeight]
  split_ifs <;> norm_num

private theorem sum_twoStateIsingWeight :
    ∑ u : Fin 1 → ZMod 2, twoStateIsingWeight u = 3 := by
  have heq : (∑ u : Fin 1 → ZMod 2, twoStateIsingWeight u) =
      ∑ b : ZMod 2, (if b = 0 then (1 : ℝ) else 2) := by
    rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) (ZMod 2)) _
      (fun b : ZMod 2 ↦ if b = 0 then (1 : ℝ) else 2)
      (fun u ↦ by simp [twoStateIsingWeight])]
  have hz : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  rw [heq, hz, Finset.sum_pair h01]
  simp only [reduceIte, h01.symm]
  norm_num

/-- Concrete Metropolis sweep witness on `Fin 1 → ZMod 2`: `metropolisSweep twoStateIsingWeight [0]`
is a row-stochastic matrix leaving `fun u ↦ twoStateIsingWeight u / 3` stationary. -/
theorem twoStateIsing_metropolisSweep_witness :
    IsStochasticMatrix (metropolisSweep twoStateIsingWeight [0]) ∧
      IsStationaryMeasure (metropolisSweep twoStateIsingWeight [0])
        (fun u ↦ twoStateIsingWeight u / 3) := by
  have hinv : (fun u ↦ twoStateIsingWeight u / ∑ v, twoStateIsingWeight v) =
      fun u ↦ twoStateIsingWeight u / 3 := by
    ext u
    rw [sum_twoStateIsingWeight]
  refine ⟨isStochasticMatrix_metropolisSweep twoStateIsingWeight [0] twoStateIsingWeight_pos, ?_⟩
  rw [← hinv]
  exact isStationaryMeasure_metropolisSweep twoStateIsingWeight [0] twoStateIsingWeight_pos

/-- Concrete 1-step ($T = 1$) geometric AIS and 2-chain average witness on `Fin 1 → ZMod 2`:
both the single-chain AIS weight and the 2-chain mean weight integrate to the exact partition
function $Z_1 = 3$. -/
theorem twoStateIsing_ais_witness :
    let p₀ := uniformConfigProb (Fin 1 → ZMod 2)
    let β : Fin 2 → ℝ := ![0, 1]
    let f := geometricAnnealPotential p₀ twoStateIsingWeight β
    let K : Fin 1 → Matrix (Fin 1 → ZMod 2) (Fin 1 → ZMod 2) ℝ :=
      fun t ↦ metropolisSweep (f t.succ) [0]
    let μ := aisPathMeasure (isProbDist_uniformConfigProb (Fin 1 → ZMod 2))
      (K := K) (fun t ↦ isStochasticMatrix_metropolisSweep _ [0]
        (geometricAnnealPotential_pos p₀ twoStateIsingWeight β
          (uniformConfigProb_pos (Fin 1 → ZMod 2)) twoStateIsingWeight_pos t.succ))
    (∫ x, aisWeight f x ∂μ = 3) ∧
      (∫ xs, aisMeanWeight (aisWeight f) xs ∂(Measure.pi fun _ : Fin 2 ↦ μ) = 3) := by
  intro p₀ β f K μ
  have hβ₀ : β 0 = 0 := rfl
  have hβ₁ : β (Fin.last 1) = 1 := rfl
  have hint : ∫ x, aisWeight f x ∂μ = 3 := by
    rw [integral_aisWeight_geometricAnnealPotential_metropolisSweep
      (isProbDist_uniformConfigProb (Fin 1 → ZMod 2)) twoStateIsingWeight β (fun _ ↦ [0])
      (uniformConfigProb_pos (Fin 1 → ZMod 2))
      twoStateIsingWeight_pos hβ₀ hβ₁, sum_twoStateIsingWeight]
  refine ⟨hint, ?_⟩
  rw [integral_aisMeanWeight_pi (by decide : 0 < 2) (aisWeight f)
    (isProbDist_uniformConfigProb (Fin 1 → ZMod 2)) _, hint]

/-- Concrete CRN coupling witness on `Fin 1 → ZMod 2` under
`TauCeti.Probability.uniformMeasure 0 1`: coupled single-site Metropolis updates under two distinct
potentials exhibit positive covariance $1 / 8$ and strictly smaller paired-difference variance. -/
theorem twoStateIsing_crn_witness :
    let f₁ : (Fin 1 → ZMod 2) → ℝ := fun v ↦ if v 0 = 0 then 3 else 4
    let f₂ : (Fin 1 → ZMod 2) → ℝ := twoStateIsingWeight
    let u : Fin 1 → ZMod 2 := fun _ ↦ 1
    let φ : (Fin 1 → ZMod 2) → ℝ := fun v ↦ if v 0 = 0 then 1 else 0
    let μ := TauCeti.Probability.uniformMeasure 0 1
    let X : ℝ → ℝ := fun r ↦ φ (metropolisStep f₁ 0 u r)
    let Y : ℝ → ℝ := fun r ↦ φ (metropolisStep f₂ 0 u r)
    cov[X, Y; μ] = 1 / 8 ∧ Var[X - Y; μ] < Var[X; μ] + Var[Y; μ] := by
  intro f₁ f₂ u φ μ X Y
  have hf₁ : ∀ v, 0 < f₁ v := fun v ↦ by dsimp [f₁]; split_ifs <;> norm_num
  have hflip0 : singleFlip u 0 0 = 0 := by decide
  have hu0 : u 0 = 1 := rfl
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have hp₁ : min 1 (f₁ (singleFlip u 0) / f₁ u) = 3 / 4 := by
    dsimp [f₁]
    simp only [hflip0, hu0, reduceIte, h10]
    norm_num
  have hp₂ : min 1 (f₂ (singleFlip u 0) / f₂ u) = 1 / 2 := by
    dsimp [f₂, twoStateIsingWeight]
    simp only [hflip0, hu0, reduceIte, h10]
    norm_num
  have hφ : φ (singleFlip u 0) - φ u = 1 := by
    dsimp [φ]
    simp only [hflip0, hu0, reduceIte, h10]
    norm_num
  have hcov : cov[X, Y; μ] = 1 / 8 := by
    rw [covariance_metropolisStep_uniform_eq f₁ f₂ 0 u φ hf₁ twoStateIsingWeight_pos,
      hp₁, hp₂, hφ]
    norm_num
  refine ⟨hcov, crn_paired_variance_lt_of_pos_cov
    (memLp_observable_metropolisStep f₁ 0 u φ)
    (memLp_observable_metropolisStep f₂ 0 u φ)
    (by linarith)⟩

end Witnesses

end ProbabilityTheory
