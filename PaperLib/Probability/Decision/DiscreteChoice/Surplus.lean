/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.PerspectiveRecession
public import TauCeti.Probability.Distributions.Uniform.Basic

import PaperLib.Analysis.Convex.BoundaryC1
import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# Random Utility Expected Surplus, Choice Probabilities, and the Williams–Daly–Zachary Theorem

This module develops the general theory of expected surplus and discrete choice probabilities for
additive random utility models $U_j(\omega) = u_j + \varepsilon_j(\omega)$ over a nonempty finite
alternative set $\iota$:

1. **Tie-free noise, expected surplus, and choice probabilities**:
   `ProbabilityTheory.IsTieFree` captures almost-sure absence of constant-shift ties
   $\varepsilon_i - \varepsilon_j = c$ ($i \neq j$), alongside the expected surplus functional
   `ProbabilityTheory.surplusFun` and weak/strict choice probabilities
   `ProbabilityTheory.choiceProb` and `ProbabilityTheory.strictChoiceProb`.
2. **Tie-free criteria and simplex laws**:
   Absolute continuity of the joint noise vector with respect to Lebesgue measure
   (`ProbabilityTheory.IsTieFree.of_absolutelyContinuous`) and pairwise independence of atomless
   marginals (`ProbabilityTheory.IsTieFree.of_pairwise_indepFun_noAtoms`) both imply
   `IsTieFree`. Under `IsTieFree`, weak and strict choice probabilities agree
   (`ProbabilityTheory.choiceProb_eq_strictChoiceProb`) and sum to `1`
   (`ProbabilityTheory.sum_choiceProb`).
3. **Integrability, convexity, Lipschitz, and recession properties**:
   Finite-maximum integrability (`ProbabilityTheory.integrable_sup'_add`), constant-shift
   equivariance, monotonicity, `1`-Lipschitz continuity
   (`ProbabilityTheory.lipschitzWith_surplusFun`), global convexity
   (`ProbabilityTheory.convexOn_univ_surplusFun`), and the recession slope
   `TauCeti.recessionFun` (`ProbabilityTheory.recessionFun_surplusFun`).
4. **Williams–Daly–Zachary theorem and `C¹` regularity**:
   Without any tie-free hypothesis, right and left directional difference quotients of `surplusFun`
   converge to `choiceProb` and `strictChoiceProb` respectively
   (`ProbabilityTheory.tendsto_surplusFun_pos_quotient`,
   `ProbabilityTheory.tendsto_surplusFun_neg_quotient`). Under `IsTieFree`, `surplusFun` is
   Fréchet differentiable with derivative given by the choice-probability vector
   (`ProbabilityTheory.hasFDerivAt_surplusFun`,
   `ProbabilityTheory.hasGradientAt_surplusFun_euclidean`), hence globally `ContDiff ℝ 1`
   (`ProbabilityTheory.contDiff_one_surplusFun`), and `choiceProb` is continuous
   (`ProbabilityTheory.continuous_choiceProb`).
5. **Non-vacuity and sharpness witnesses**:
   Independent `uniformMeasure 0 1` noise on `Fin 2` yields a tie-free, `C¹` surplus functional
   with simplex choice probabilities (`ProbabilityTheory.fin2_uniform_isTieFree_contDiff`), whereas
   deterministic zero noise fails differentiability at `0`
   (`ProbabilityTheory.fin2_zero_noise_not_differentiableAt`).

## Main declarations

* `ProbabilityTheory.IsTieFree`, `ProbabilityTheory.isTieFree_def`,
  `ProbabilityTheory.isTieFree_iff`, `ProbabilityTheory.isTieFree_zero_measure`
* `ProbabilityTheory.surplusFun`, `ProbabilityTheory.surplusFun_def`,
  `ProbabilityTheory.surplusFun_zero_measure`, `ProbabilityTheory.surplusFun_unique`
* `ProbabilityTheory.choiceProb`, `ProbabilityTheory.choiceProb_def`,
  `ProbabilityTheory.choiceProb_zero_measure`, `ProbabilityTheory.choiceProb_nonneg`,
  `ProbabilityTheory.choiceProb_le_one`, `ProbabilityTheory.choiceProb_add_const`,
  `ProbabilityTheory.choiceProb_unique`
* `ProbabilityTheory.strictChoiceProb`, `ProbabilityTheory.strictChoiceProb_def`,
  `ProbabilityTheory.strictChoiceProb_zero_measure`, `ProbabilityTheory.strictChoiceProb_nonneg`,
  `ProbabilityTheory.strictChoiceProb_le_one`, `ProbabilityTheory.strictChoiceProb_add_const`,
  `ProbabilityTheory.strictChoiceProb_unique`
* `ProbabilityTheory.IsTieFree.of_absolutelyContinuous`,
  `ProbabilityTheory.IsTieFree.of_pairwise_indepFun_noAtoms`,
  `ProbabilityTheory.IsTieFree.ae_ne_sub`,
  `ProbabilityTheory.IsTieFree.ae_unique_maximizer`,
  `ProbabilityTheory.choiceProb_eq_strictChoiceProb`, `ProbabilityTheory.sum_choiceProb`
* `ProbabilityTheory.integrable_sup'_add`, `ProbabilityTheory.surplusFun_add_const`,
  `ProbabilityTheory.surplusFun_add_shift`, `ProbabilityTheory.surplusFun_mono`,
  `ProbabilityTheory.surplusFun_le_add_sup'`, `ProbabilityTheory.add_inf'_le_surplusFun`,
  `ProbabilityTheory.lipschitzWith_surplusFun`, `ProbabilityTheory.convexOn_univ_surplusFun`,
  `ProbabilityTheory.tendsto_recessionQuotient_surplusFun`,
  `ProbabilityTheory.recessionFun_surplusFun`, `ProbabilityTheory.choiceProb_eq_zero_of_ae_abs_le`
* `ProbabilityTheory.tendsto_surplusFun_pos_quotient`,
  `ProbabilityTheory.tendsto_surplusFun_neg_quotient`,
  `ProbabilityTheory.hasDerivAt_surplusFun_add_mul_single`,
  `ProbabilityTheory.hasFDerivAt_surplusFun`,
  `ProbabilityTheory.hasGradientAt_surplusFun_euclidean`,
  `ProbabilityTheory.differentiable_surplusFun`,
  `ProbabilityTheory.contDiff_one_surplusFun`, `ProbabilityTheory.continuous_choiceProb`
* `ProbabilityTheory.fin2_uniform_isTieFree_contDiff`,
  `ProbabilityTheory.fin2_zero_noise_not_differentiableAt`

## References

* Joris van de Klundert, Roberto Cominetti, Yun Liu, Qingxia Kong, *The interdependence between
  hospital choice and waiting time -- with a case study in urban China*, arXiv:2306.16256 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Core Definitions and Basic API -/

section CoreDefs

variable {ι Ω : Type*} [MeasurableSpace Ω]

/-- Random utility noise `ε : ι → Ω → ℝ` is **tie-free** under `P` if every pairwise difference
`ε i - ε j` (`i ≠ j`) assigns measure zero to every singleton `{c}`. -/
def IsTieFree (ε : ι → Ω → ℝ) (P : Measure Ω) : Prop :=
  ∀ ⦃i j : ι⦄, i ≠ j → ∀ c : ℝ, P {ω | ε i ω - ε j ω = c} = 0

/-- Definitional expansion of `IsTieFree`. -/
theorem isTieFree_def (ε : ι → Ω → ℝ) (P : Measure Ω) :
    IsTieFree ε P ↔ ∀ ⦃i j : ι⦄, i ≠ j → ∀ c : ℝ, P {ω | ε i ω - ε j ω = c} = 0 :=
  Iff.rfl

/-- Characterization of `IsTieFree`. -/
@[simp, grind =]
theorem isTieFree_iff (ε : ι → Ω → ℝ) (P : Measure Ω) :
    IsTieFree ε P ↔ ∀ ⦃i j : ι⦄, i ≠ j → ∀ c : ℝ, P {ω | ε i ω - ε j ω = c} = 0 :=
  Iff.rfl

/-- Every noise family is tie-free under the zero measure.
Tagged `@[simp high]` so `IsTieFree ε 0` simplifies directly to `True` before `isTieFree_iff`. -/
@[simp high]
theorem isTieFree_zero_measure (ε : ι → Ω → ℝ) : IsTieFree ε (0 : Measure Ω) := by
  intro i j _ c; simp

/-- **Strict choice probability** that alternative `i` strictly beats every other alternative
`j ≠ i`. -/
def strictChoiceProb (ε : ι → Ω → ℝ) (P : Measure Ω) (u : ι → ℝ) (i : ι) : ℝ :=
  P.real {ω | ∀ j, j ≠ i → u j + ε j ω < u i + ε i ω}

/-- Definitional expansion of `strictChoiceProb`. -/
theorem strictChoiceProb_def (ε : ι → Ω → ℝ) (P : Measure Ω) (u : ι → ℝ) (i : ι) :
    strictChoiceProb ε P u i = P.real {ω | ∀ j, j ≠ i → u j + ε j ω < u i + ε i ω} :=
  rfl

/-- Strict choice probabilities vanish under the zero measure. -/
@[simp]
theorem strictChoiceProb_zero_measure (ε : ι → Ω → ℝ) (u : ι → ℝ) (i : ι) :
    strictChoiceProb ε (0 : Measure Ω) u i = 0 := by
  simp [strictChoiceProb_def]

/-- Strict choice probabilities are always nonnegative. -/
theorem strictChoiceProb_nonneg (ε : ι → Ω → ℝ) (P : Measure Ω) (u : ι → ℝ) (i : ι) :
    0 ≤ strictChoiceProb ε P u i :=
  measureReal_nonneg

/-- Strict choice probabilities under a probability measure are at most `1`. -/
theorem strictChoiceProb_le_one (ε : ι → Ω → ℝ) (P : Measure Ω) [IsProbabilityMeasure P]
    (u : ι → ℝ) (i : ι) :
    strictChoiceProb ε P u i ≤ 1 :=
  measureReal_le_one

/-- Strict choice probabilities are invariant under adding a constant across all alternatives. -/
theorem strictChoiceProb_add_const (ε : ι → Ω → ℝ) (P : Measure Ω) (u : ι → ℝ) (c : ℝ) (i : ι) :
    strictChoiceProb ε P (fun j ↦ u j + c) i = strictChoiceProb ε P u i := by
  simp only [strictChoiceProb_def]
  congr 2; ext ω
  simp only [add_right_comm _ c, add_lt_add_iff_right]

end CoreDefs

section SurplusAndChoiceDefs

variable {ι Ω : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Ω]

private lemma sup'_univ_add_const (f : ι → ℝ) (c : ℝ) :
    Finset.univ.sup' Finset.univ_nonempty (fun j ↦ f j + c) =
      Finset.univ.sup' Finset.univ_nonempty f + c := by
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le Finset.univ_nonempty _ fun j hj ↦ ?_
    exact add_le_add_left (Finset.le_sup' f hj) c
  · obtain ⟨j₀, hj₀, hmax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
    rw [hmax]
    exact Finset.le_sup' (fun j ↦ f j + c) hj₀

/-- **Expected surplus** (inclusive value) of an additive random utility model `u j + ε j ω` over
a nonempty finite alternative set `ι`. -/
def surplusFun (ε : ι → Ω → ℝ) (P : Measure Ω) (u : ι → ℝ) : ℝ :=
  ∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun j ↦ u j + ε j ω) ∂P

/-- Definitional expansion of `surplusFun`. -/
theorem surplusFun_def (ε : ι → Ω → ℝ) (P : Measure Ω) (u : ι → ℝ) :
    surplusFun ε P u =
      ∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun j ↦ u j + ε j ω) ∂P :=
  rfl

/-- Expected surplus under the zero measure vanishes identically. -/
@[simp]
theorem surplusFun_zero_measure (ε : ι → Ω → ℝ) (u : ι → ℝ) :
    surplusFun ε (0 : Measure Ω) u = 0 := by
  simp [surplusFun_def]

/-- **Weak choice probability** that alternative `i` attains the maximum random utility
`u j + ε j ω`. -/
def choiceProb (ε : ι → Ω → ℝ) (P : Measure Ω) (u : ι → ℝ) (i : ι) : ℝ :=
  P.real {ω | u i + ε i ω = Finset.univ.sup' Finset.univ_nonempty (fun j ↦ u j + ε j ω)}

/-- Definitional expansion of `choiceProb`. -/
theorem choiceProb_def (ε : ι → Ω → ℝ) (P : Measure Ω) (u : ι → ℝ) (i : ι) :
    choiceProb ε P u i =
      P.real {ω | u i + ε i ω = Finset.univ.sup' Finset.univ_nonempty (fun j ↦ u j + ε j ω)} :=
  rfl

/-- Weak choice probabilities vanish under the zero measure. -/
@[simp]
theorem choiceProb_zero_measure (ε : ι → Ω → ℝ) (u : ι → ℝ) (i : ι) :
    choiceProb ε (0 : Measure Ω) u i = 0 := by
  simp [choiceProb_def]

/-- Weak choice probabilities are always nonnegative. -/
theorem choiceProb_nonneg (ε : ι → Ω → ℝ) (P : Measure Ω) (u : ι → ℝ) (i : ι) :
    0 ≤ choiceProb ε P u i :=
  measureReal_nonneg

/-- Weak choice probabilities under a probability measure are at most `1`. -/
theorem choiceProb_le_one (ε : ι → Ω → ℝ) (P : Measure Ω) [IsProbabilityMeasure P]
    (u : ι → ℝ) (i : ι) :
    choiceProb ε P u i ≤ 1 :=
  measureReal_le_one

/-- Weak choice probabilities are invariant under adding a constant across all alternatives. -/
theorem choiceProb_add_const (ε : ι → Ω → ℝ) (P : Measure Ω) (u : ι → ℝ) (c : ℝ) (i : ι) :
    choiceProb ε P (fun j ↦ u j + c) i = choiceProb ε P u i := by
  simp only [choiceProb_def]
  congr 2; ext ω
  simp only [add_right_comm _ c]
  rw [sup'_univ_add_const (fun j ↦ u j + ε j ω) c]
  exact add_left_inj c

end SurplusAndChoiceDefs

section UniqueAlt

/-- On a singleton alternative set `[Unique ι]` under a probability measure, expected surplus
reduces to `u default + ∫ ω, ε default ω ∂P` whenever `ε default` is integrable. -/
theorem surplusFun_unique {ι Ω : Type*} [Fintype ι] [Unique ι] [MeasurableSpace Ω]
    {ε : ι → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {u : ι → ℝ} (hε : Integrable (ε default) P) :
    surplusFun ε P u = u default + ∫ ω, ε default ω ∂P := by
  rw [surplusFun_def]
  have hfun : (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ u j + ε j ω)) =
      fun ω ↦ u default + ε default ω := by
    ext ω
    refine le_antisymm ?_ (Finset.le_sup' (fun j ↦ u j + ε j ω) (Finset.mem_univ default))
    exact Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ by rw [Unique.eq_default j]
  rw [hfun, integral_add (integrable_const _) hε, integral_const, probReal_univ, one_smul]

/-- On a singleton alternative set `[Unique ι]` under a probability measure, the unique alternative
has weak choice probability `1`. -/
@[simp]
theorem choiceProb_unique {ι Ω : Type*} [Fintype ι] [Unique ι] [MeasurableSpace Ω]
    (ε : ι → Ω → ℝ) (P : Measure Ω) [IsProbabilityMeasure P] (u : ι → ℝ) (i : ι) :
    choiceProb ε P u i = 1 := by
  rw [choiceProb_def]
  have hset : {ω | u i + ε i ω = Finset.univ.sup' Finset.univ_nonempty (fun j ↦ u j + ε j ω)} =
      Set.univ := by
    ext ω; simp only [mem_ofPred_eq, mem_univ, iff_true]
    refine le_antisymm (Finset.le_sup' (fun j ↦ u j + ε j ω) (Finset.mem_univ i)) ?_
    exact Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ by rw [Subsingleton.elim j i]
  rw [hset, probReal_univ]

/-- On a singleton alternative set `[Unique ι]` under a probability measure, the unique alternative
has strict choice probability `1`. -/
@[simp]
theorem strictChoiceProb_unique {ι Ω : Type*} [Unique ι] [MeasurableSpace Ω]
    (ε : ι → Ω → ℝ) (P : Measure Ω) [IsProbabilityMeasure P] (u : ι → ℝ) (i : ι) :
    strictChoiceProb ε P u i = 1 := by
  rw [strictChoiceProb_def]
  have hset : {ω | ∀ j, j ≠ i → u j + ε j ω < u i + ε i ω} = Set.univ := by
    ext ω; simp only [mem_ofPred_eq, mem_univ, iff_true]
    exact fun j hj ↦ absurd (Subsingleton.elim j i) hj
  rw [hset, probReal_univ]

end UniqueAlt

/-! ### 2. Tie-Free Criteria and Choice Probability Simplex Properties -/

section TieFreeCriteria

/-- If the joint noise law `P.map (fun ω j ↦ ε j ω)` is absolutely continuous with respect to
Lebesgue measure `volume` on `ι → ℝ`, then `ε` is tie-free. -/
theorem IsTieFree.of_absolutelyContinuous {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {ε : ι → Ω → ℝ} {P : Measure Ω} (hε : AEMeasurable (fun ω j ↦ ε j ω) P)
    (hac : P.map (fun ω j ↦ ε j ω) ≪ volume) :
    IsTieFree ε P := by
  classical
  intro i j hij c
  let L : (ι → ℝ) →ₗ[ℝ] ℝ :=
    LinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i -
      LinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j
  let K : Submodule ℝ (ι → ℝ) := LinearMap.ker L
  have hK_ne_top : K ≠ ⊤ := by
    intro htop
    have hmem : Pi.single i (1 : ℝ) ∈ K := htop ▸ Submodule.mem_top
    rw [LinearMap.mem_ker] at hmem
    have hval : L (Pi.single i (1 : ℝ)) = 1 := by simp [L, hij.symm]
    exact one_ne_zero (hval ▸ hmem)
  let x₀ : ι → ℝ := Pi.single i c
  let S : Set (ι → ℝ) := {x : ι → ℝ | x i - x j = c}
  have hS_meas : MeasurableSet S :=
    (measurableSet_singleton c).preimage ((measurable_pi_apply i).sub (measurable_pi_apply j))
  have hS_pre : S = (fun x : ι → ℝ ↦ x + (-x₀)) ⁻¹' (K : Set (ι → ℝ)) := by
    ext x
    simp only [S, K, mem_ofPred_eq, mem_preimage, SetLike.mem_coe, LinearMap.mem_ker,
      map_add, map_neg, L, LinearMap.sub_apply, LinearMap.proj_apply, x₀, Pi.single_apply,
      hij.symm, ↓reduceIte, sub_zero]
    constructor <;> intro h <;> linarith
  have hS_vol : volume S = 0 := by
    rw [hS_pre, measure_preimage_add_right]
    exact Measure.addHaar_submodule volume K hK_ne_top
  have hpre : {ω | ε i ω - ε j ω = c} = (fun ω j ↦ ε j ω) ⁻¹' S := rfl
  rw [hpre, ← Measure.map_apply_of_aemeasurable hε hS_meas]
  exact hac hS_vol

/-- Pairwise independent random utility components with atomless marginal laws are tie-free. -/
theorem IsTieFree.of_pairwise_indepFun_noAtoms {ι Ω : Type*} [MeasurableSpace Ω]
    {ε : ι → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hε : ∀ j, AEMeasurable (ε j) P) (hindep : Pairwise fun i j ↦ IndepFun (ε i) (ε j) P)
    (hno : ∀ j, NullSingletonClass (P.map (ε j))) :
    IsTieFree ε P := by
  intro i j hij c
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 - p.2 = c}
  have hS_meas : MeasurableSet S :=
    (measurableSet_singleton c).preimage (measurable_fst.sub measurable_snd)
  have hpre : {ω | ε i ω - ε j ω = c} = (fun ω ↦ (ε i ω, ε j ω)) ⁻¹' S := rfl
  let _ : NullSingletonClass (P.map (ε j)) := hno j
  rw [hpre, ← Measure.map_apply_of_aemeasurable ((hε i).prodMk (hε j)) hS_meas,
    (hindep hij).map_prod_eq_prod_map_map (hε i) (hε j), Measure.prod_apply hS_meas]
  have hslice : ∀ x : ℝ, (P.map (ε j)) (Prod.mk x ⁻¹' S) = 0 := fun x ↦ by
    have heq : Prod.mk x ⁻¹' S = {x - c} := by
      ext y; simp only [S, mem_preimage, mem_ofPred_eq, mem_singleton_iff]
      constructor <;> intro h <;> linarith
    rw [heq, measure_singleton]
  simp [hslice]

/-- Under `IsTieFree ε P`, `ε i ω - ε j ω ≠ c` almost surely whenever `i ≠ j`. -/
theorem IsTieFree.ae_ne_sub {ι Ω : Type*} [MeasurableSpace Ω] {ε : ι → Ω → ℝ} {P : Measure Ω}
    (htie : IsTieFree ε P) {i j : ι} (hij : i ≠ j) (c : ℝ) :
    ∀ᵐ ω ∂P, ε i ω - ε j ω ≠ c := by
  rw [ae_iff]
  simpa only [ne_eq, not_not] using htie hij c

/-- Under `IsTieFree ε P` on a nonempty finite alternative set, almost every realization admits a
unique strict utility maximizer. -/
theorem IsTieFree.ae_unique_maximizer {ι Ω : Type*} [Finite ι] [Nonempty ι] [MeasurableSpace Ω]
    {ε : ι → Ω → ℝ} {P : Measure Ω} (htie : IsTieFree ε P) (u : ι → ℝ) :
    ∀ᵐ ω ∂P, ∃ i : ι, ∀ j : ι, j ≠ i → u j + ε j ω < u i + ε i ω := by
  let _ := Fintype.ofFinite ι
  have hall : ∀ᵐ ω ∂P, ∀ i j : ι, i ≠ j → u j + ε j ω ≠ u i + ε i ω := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j
    by_cases hij : j = i
    · refine ae_of_all P fun _ hne ↦ absurd hij.symm hne
    · filter_upwards [htie.ae_ne_sub hij (u i - u j)] with ω hω _ heq
      exact hω (by linarith)
  filter_upwards [hall] with ω hω
  obtain ⟨i, _, himax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j ↦ u j + ε j ω)
  refine ⟨i, fun j hji ↦ lt_of_le_of_ne ?_ (hω i j (Ne.symm hji))⟩
  rw [← himax]
  exact Finset.le_sup' (fun k ↦ u k + ε k ω) (Finset.mem_univ j)

/-- Under `IsTieFree ε P`, weak and strict choice probabilities coincide for every alternative. -/
theorem choiceProb_eq_strictChoiceProb {ι Ω : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Ω]
    {ε : ι → Ω → ℝ} {P : Measure Ω} (htie : IsTieFree ε P) (u : ι → ℝ) (i : ι) :
    choiceProb ε P u i = strictChoiceProb ε P u i := by
  rw [choiceProb_def, strictChoiceProb_def]
  let A : Set Ω := {ω | ∀ j, j ≠ i → u j + ε j ω < u i + ε i ω}
  let B : Set Ω := {ω | u i + ε i ω = Finset.univ.sup' Finset.univ_nonempty (fun j ↦ u j + ε j ω)}
  have hAB : A ⊆ B := fun ω hω ↦ by
    refine le_antisymm (Finset.le_sup' (fun j ↦ u j + ε j ω) (Finset.mem_univ i)) ?_
    refine Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ ?_
    by_cases hji : j = i
    · rw [hji]
    · exact (hω j hji).le
  have hBA : ∀ᵐ ω ∂P, ω ∈ B → ω ∈ A := by
    filter_upwards [htie.ae_unique_maximizer u] with ω ⟨k, hk⟩ hωB j hji
    have hki : k = i := by
      by_contra hne
      have hlt := hk i (Ne.symm hne)
      have hle : u k + ε k ω ≤ u i + ε i ω :=
        hωB ▸ Finset.le_sup' (fun z ↦ u z + ε z ω) (Finset.mem_univ k)
      linarith
    subst hki
    exact hk j hji
  have hmeas_eq : P B = P A := by
    refine le_antisymm ?_ (measure_mono hAB)
    have hsub : B ⊆ A ∪ {ω | ¬ (ω ∈ B → ω ∈ A)} := fun ω hω ↦
      by_cases (fun hA : ω ∈ A ↦ Or.inl hA) (fun hnA ↦ Or.inr fun h ↦ hnA (h hω))
    calc P B ≤ P (A ∪ {ω | ¬ (ω ∈ B → ω ∈ A)}) := measure_mono hsub
      _ ≤ P A + P {ω | ¬ (ω ∈ B → ω ∈ A)} := measure_union_le _ _
      _ = P A := by rw [ae_iff.1 hBA, add_zero]
  rw [measureReal_def, measureReal_def]
  exact congrArg ENNReal.toReal hmeas_eq

/-- Under `IsTieFree ε P` with `AEMeasurable` noise components on a probability space, choice
probabilities sum to `1`. -/
theorem sum_choiceProb {ι Ω : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Ω]
    {ε : ι → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hε : ∀ j, AEMeasurable (ε j) P) (htie : IsTieFree ε P) (u : ι → ℝ) :
    ∑ i : ι, choiceProb ε P u i = 1 := by
  let ε' : ι → Ω → ℝ := fun j ↦ (hε j).mk (ε j)
  have hε'_meas : ∀ j, Measurable (ε' j) := fun j ↦ (hε j).measurable_mk
  have hε_ae : ∀ᵐ ω ∂P, ∀ j, ε j ω = ε' j ω := ae_all_iff.2 fun j ↦ (hε j).ae_eq_mk
  let S : ι → Set Ω := fun i ↦ {ω | ∀ j, j ≠ i → u j + ε j ω < u i + ε i ω}
  let S' : ι → Set Ω := fun i ↦ {ω | ∀ j, j ≠ i → u j + ε' j ω < u i + ε' i ω}
  have hS'_meas : ∀ i, MeasurableSet (S' i) := fun i ↦ by
    have heq : S' i = ⋂ (j : ι) (_ : j ≠ i), {ω | u j + ε' j ω < u i + ε' i ω} := by
      ext ω; simp [S']
    rw [heq]
    exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_lt (measurable_const.add (hε'_meas j)) (measurable_const.add (hε'_meas i))
  have hS'_disj : Pairwise (Function.onFun Disjoint S') := fun i j hij ↦ by
    rw [Function.onFun, Set.disjoint_left]
    exact fun _ hwi hwj ↦ lt_asymm (hwi j (Ne.symm hij)) (hwj i hij)
  have hSS' : ∀ i, S i =ᵐ[P] S' i := fun i ↦ by
    filter_upwards [hε_ae] with ω hω
    exact forall₂_congr fun j _ ↦ by simp only [hω j, hω i]
  have hunion : (⋃ i ∈ (Finset.univ : Finset ι), S' i) =ᵐ[P] Set.univ := by
    filter_upwards [htie.ae_unique_maximizer u, hε_ae] with ω ⟨i, hi⟩ hω
    refine ⟨fun _ ↦ trivial, fun _ ↦ mem_iUnion₂.2 ⟨i, Finset.mem_univ i, fun j hji ↦ ?_⟩⟩
    simpa only [← hω j, ← hω i] using hi j hji
  have hsum_enn : ∑ i : ι, P (S' i) = 1 := by
    rw [← measure_biUnion_finset (fun i _ j _ hij ↦ hS'_disj hij) (fun i _ ↦ hS'_meas i),
      measure_congr hunion, measure_univ]
  calc
    ∑ i : ι, choiceProb ε P u i
        = ∑ i : ι, strictChoiceProb ε P u i :=
      Finset.sum_congr rfl fun i _ ↦ choiceProb_eq_strictChoiceProb htie u i
    _ = ∑ i : ι, P.real (S' i) := Finset.sum_congr rfl fun i _ ↦ by
      rw [strictChoiceProb_def, measureReal_def, measureReal_def, measure_congr (hSS' i)]
    _ = (∑ i : ι, P (S' i)).toReal := by
      simp only [measureReal_def]
      exact (ENNReal.toReal_sum fun i _ ↦ measure_ne_top P (S' i)).symm
    _ = 1 := by rw [hsum_enn, ENNReal.toReal_one]

end TieFreeCriteria

/-! ### 3. Integrability, Bounds, Convexity, Lipschitz, and Recession Slope -/

private lemma integrable_finset_sup'_add {ι Ω : Type*} [MeasurableSpace Ω]
    {ε : ι → Ω → ℝ} {P : Measure Ω} [IsFiniteMeasure P]
    (hε : ∀ j, Integrable (ε j) P) (u : ι → ℝ) {J : Finset ι} (hJ : J.Nonempty) :
    Integrable (fun ω ↦ J.sup' hJ fun j ↦ u j + ε j ω) P := by
  classical
  refine Finset.Nonempty.cons_induction (s := J) (hs := hJ) ?_ ?_
  · intro a
    simpa only [Finset.sup'_singleton] using integrable_const_add_iff.2 (hε a)
  · intro a s has hs ih
    have hfun : (fun ω ↦ (s.cons a has).sup' (Finset.cons_nonempty has) fun j ↦ u j + ε j ω) =
        fun ω ↦ (u a + ε a ω) ⊔ (s.sup' hs fun j ↦ u j + ε j ω) := by
      ext ω; exact Finset.sup'_cons (f := fun j ↦ u j + ε j ω) hs
    rw [hfun]
    exact (integrable_const_add_iff.2 (hε a)).sup ih

section SurplusProperties

variable {ι Ω : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Ω]

/-- If each noise coordinate `ε j` is integrable under a finite measure `P`, then the pointwise
maximum `Finset.univ.sup' Finset.univ_nonempty (fun j ↦ u j + ε j ω)` is integrable. -/
theorem integrable_sup'_add {ε : ι → Ω → ℝ} {P : Measure Ω} [IsFiniteMeasure P]
    (hε : ∀ j, Integrable (ε j) P) (u : ι → ℝ) :
    Integrable (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ u j + ε j ω)) P :=
  integrable_finset_sup'_add hε u Finset.univ_nonempty

/-- Adding a uniform constant `c` to every deterministic utility shifts `surplusFun` by `c`. -/
theorem surplusFun_add_const {ε : ι → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hε : ∀ j, Integrable (ε j) P) (u : ι → ℝ) (c : ℝ) :
    surplusFun ε P (fun j ↦ u j + c) = surplusFun ε P u + c := by
  rw [surplusFun_def, surplusFun_def]
  have hfun : (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty fun j ↦ u j + c + ε j ω) =
      fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ u j + ε j ω) + c := by
    ext ω
    simpa only [add_right_comm _ c] using sup'_univ_add_const (fun j ↦ u j + ε j ω) c
  rw [hfun, integral_add (integrable_sup'_add hε u) (integrable_const c), integral_const,
    probReal_univ, one_smul]

/-- Shifting the noise vector `ε` by `d` equals shifting the deterministic utility `u` by `d`. -/
theorem surplusFun_add_shift (ε : ι → Ω → ℝ) (P : Measure Ω) (u d : ι → ℝ) :
    surplusFun (fun j ω ↦ ε j ω + d j) P u = surplusFun ε P (u + d) := by
  simp only [surplusFun_def, Pi.add_apply]
  congr 1; ext ω; congr 1; ext j; ring

/-- `surplusFun` is coordinatewise monotone on `ι → ℝ`. -/
theorem surplusFun_mono {ε : ι → Ω → ℝ} {P : Measure Ω} [IsFiniteMeasure P]
    (hε : ∀ j, Integrable (ε j) P) {u v : ι → ℝ} (huv : u ≤ v) :
    surplusFun ε P u ≤ surplusFun ε P v := by
  refine integral_mono (integrable_sup'_add hε u) (integrable_sup'_add hε v) fun ω ↦ ?_
  refine Finset.sup'_le Finset.univ_nonempty _ fun j hj ↦ ?_
  exact (add_le_add_left (huv j) (ε j ω)).trans (Finset.le_sup' (fun k ↦ v k + ε k ω) hj)

/-- Lower translation bound for `surplusFun` in terms of the minimum coordinate increment. -/
theorem add_inf'_le_surplusFun {ε : ι → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hε : ∀ j, Integrable (ε j) P) (u d : ι → ℝ) :
    surplusFun ε P u + Finset.univ.inf' Finset.univ_nonempty d ≤ surplusFun ε P (u + d) := by
  rw [← surplusFun_add_const hε u (Finset.univ.inf' Finset.univ_nonempty d)]
  exact surplusFun_mono hε fun j ↦
    add_le_add_right (Finset.inf'_le d (Finset.mem_univ j)) (u j)

/-- Upper translation bound for `surplusFun` in terms of the maximum coordinate increment. -/
theorem surplusFun_le_add_sup' {ε : ι → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hε : ∀ j, Integrable (ε j) P) (u d : ι → ℝ) :
    surplusFun ε P (u + d) ≤ surplusFun ε P u + Finset.univ.sup' Finset.univ_nonempty d := by
  rw [← surplusFun_add_const hε u (Finset.univ.sup' Finset.univ_nonempty d)]
  exact surplusFun_mono hε fun j ↦
    add_le_add_right (Finset.le_sup' d (Finset.mem_univ j)) (u j)

/-- `surplusFun ε P` is `1`-Lipschitz on `(ι → ℝ)` equipped with the supremum norm. -/
theorem lipschitzWith_surplusFun {ε : ι → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hε : ∀ j, Integrable (ε j) P) :
    LipschitzWith 1 (surplusFun ε P) := by
  refine lipschitzWith_iff_dist_le_mul.2 fun u v ↦ ?_
  have h1 : surplusFun ε P u ≤ surplusFun ε P v + dist u v := by
    have hsup := surplusFun_le_add_sup' hε v (u - v)
    rw [add_sub_cancel] at hsup
    refine hsup.trans (add_le_add_right (Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ ?_) _)
    exact (le_abs_self (u j - v j)).trans
      ((norm_le_pi_norm (u - v) j).trans_eq (dist_eq_norm u v).symm)
  have h2 : surplusFun ε P v ≤ surplusFun ε P u + dist u v := by
    have hsup := surplusFun_le_add_sup' hε u (v - u)
    rw [add_sub_cancel] at hsup
    refine hsup.trans (add_le_add_right (Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ ?_) _)
    exact (le_abs_self (v j - u j)).trans
      ((norm_le_pi_norm (v - u) j).trans_eq (by rw [← dist_eq_norm, dist_comm]))
  rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_le]
  exact ⟨by linarith, by linarith⟩

/-- `surplusFun ε P` is globally convex on `ι → ℝ`. -/
theorem convexOn_univ_surplusFun {ε : ι → Ω → ℝ} {P : Measure Ω} [IsFiniteMeasure P]
    (hε : ∀ j, Integrable (ε j) P) :
    ConvexOn ℝ Set.univ (surplusFun ε P) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [surplusFun_def, smul_eq_mul]
  have hpt : ∀ ω, Finset.univ.sup' Finset.univ_nonempty (fun j ↦ (a • u + b • v) j + ε j ω) ≤
      a * Finset.univ.sup' Finset.univ_nonempty (fun j ↦ u j + ε j ω) +
        b * Finset.univ.sup' Finset.univ_nonempty (fun j ↦ v j + ε j ω) := fun ω ↦ by
    refine Finset.sup'_le Finset.univ_nonempty _ fun j hj ↦ ?_
    have hcomb : (a • u + b • v) j + ε j ω = a * (u j + ε j ω) + b * (v j + ε j ω) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc a * u j + b * v j + ε j ω = a * u j + b * v j + (a + b) * ε j ω := by rw [hab, one_mul]
        _ = a * (u j + ε j ω) + b * (v j + ε j ω) := by ring
    rw [hcomb]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun k ↦ u k + ε k ω) hj) ha)
      (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun k ↦ v k + ε k ω) hj) hb)
  have hint := integral_mono (integrable_sup'_add hε (a • u + b • v))
    (((integrable_sup'_add hε u).const_mul a).add ((integrable_sup'_add hε v).const_mul b)) hpt
  simp only [Pi.add_apply] at hint
  rw [integral_add ((integrable_sup'_add hε u).const_mul a)
      ((integrable_sup'_add hε v).const_mul b),
    integral_const_mul, integral_const_mul] at hint
  exact hint

private lemma sup'_smul_of_pos (d : ι → ℝ) {t : ℝ} (ht : 0 < t) :
    Finset.univ.sup' Finset.univ_nonempty (t • d) =
      t * Finset.univ.sup' Finset.univ_nonempty d := by
  refine le_antisymm ?_ ?_
  · exact Finset.sup'_le Finset.univ_nonempty _ fun j hj ↦
      mul_le_mul_of_nonneg_left (Finset.le_sup' d hj) ht.le
  · obtain ⟨j₀, hj₀, hdj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty d
    rw [hdj₀]
    exact Finset.le_sup' (t • d) hj₀

/-- Asymptotic recession slope of `surplusFun ε P` along direction `d` equals `max_j d j`. -/
theorem tendsto_recessionQuotient_surplusFun {ε : ι → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hε : ∀ j, Integrable (ε j) P) (u d : ι → ℝ) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * (surplusFun ε P (u + t • d) - surplusFun ε P u))
      atTop (𝓝 (Finset.univ.sup' Finset.univ_nonempty d)) := by
  set dmax : ℝ := Finset.univ.sup' Finset.univ_nonempty d
  obtain ⟨j₀, hj₀, hdj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty d
  have hdmax : d j₀ = dmax := hdj₀.symm
  let C : ℝ := surplusFun ε P u - (u j₀ + ∫ ω, ε j₀ ω ∂P)
  have hlow_int : ∀ t : ℝ, (u j₀ + ∫ ω, ε j₀ ω ∂P) + t * dmax ≤ surplusFun ε P (u + t • d) :=
    fun t ↦ by
      have hpt : ∀ ω, u j₀ + t * dmax + ε j₀ ω ≤
          Finset.univ.sup' Finset.univ_nonempty (fun j ↦ (u + t • d) j + ε j ω) := fun ω ↦ by
        have hmem := Finset.le_sup' (fun j ↦ (u + t • d) j + ε j ω) hj₀
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hdmax] at hmem
        exact hmem
      have hint := integral_mono (integrable_const_add_iff.2 (hε j₀))
        (integrable_sup'_add hε (u + t • d)) hpt
      rw [integral_add (integrable_const _) (hε j₀), integral_const, probReal_univ, one_smul]
        at hint
      simpa [surplusFun_def] using hint.trans_eq' (by ring)
  have hup_ev : ∀ᶠ t : ℝ in atTop,
      t⁻¹ * (surplusFun ε P (u + t • d) - surplusFun ε P u) ≤ dmax := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hsup := surplusFun_le_add_sup' hε u (t • d)
    rw [sup'_smul_of_pos d ht] at hsup
    have hmul := mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.2 hsup) (inv_pos.2 ht).le
    simpa only [← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul] using hmul
  have hlow_ev : ∀ᶠ t : ℝ in atTop,
      dmax - t⁻¹ * C ≤ t⁻¹ * (surplusFun ε P (u + t • d) - surplusFun ε P u) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have h1 : t * dmax - C ≤ surplusFun ε P (u + t • d) - surplusFun ε P u := by
      have := hlow_int t; dsimp only [C]; linarith
    have hmul := mul_le_mul_of_nonneg_left h1 (inv_pos.2 ht).le
    rwa [mul_sub, ← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul] at hmul
  have hlim_low : Tendsto (fun t : ℝ ↦ dmax - t⁻¹ * C) atTop (𝓝 dmax) := by
    simpa only [zero_mul, sub_zero] using
      tendsto_const_nhds.sub (tendsto_inv_atTop_zero.mul_const C)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_low tendsto_const_nhds hlow_ev hup_ev

/-- The extended-real recession function `TauCeti.recessionFun` of `surplusFun ε P` along
direction `d` equals `(Finset.univ.sup' Finset.univ_nonempty d : EReal)`. -/
theorem recessionFun_surplusFun {ε : ι → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hε : ∀ j, Integrable (ε j) P) (d : ι → ℝ) :
    TauCeti.recessionFun (fun u ↦ (surplusFun ε P u : EReal)) d =
      ((Finset.univ.sup' Finset.univ_nonempty d : ℝ) : EReal) := by
  set dmax : ℝ := Finset.univ.sup' Finset.univ_nonempty d
  refine le_antisymm ?_ ?_
  · rw [TauCeti.recessionFun_le_iff]
    intro u _ _ t ht
    have hsup := surplusFun_le_add_sup' hε u (t • d)
    rw [sup'_smul_of_pos d ht] at hsup
    rw [EReal.toReal_coe, ← EReal.coe_sub, ← EReal.coe_mul, EReal.coe_le_coe_iff]
    have hmul := mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.2 hsup) (inv_pos.2 ht).le
    simpa only [← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul] using hmul
  · have hle_ev : ∀ᶠ t : ℝ in atTop,
        ((t⁻¹ * (surplusFun ε P (0 + t • d) - surplusFun ε P 0) : ℝ) : EReal) ≤
          TauCeti.recessionFun (fun u ↦ (surplusFun ε P u : EReal)) d := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hmem := TauCeti.mul_sub_toReal_le_recessionFun
        (f := fun u ↦ (surplusFun ε P u : EReal)) (x := 0) (d := d)
        (EReal.coe_ne_top _) (EReal.coe_ne_bot _) ht
      simpa only [EReal.toReal_coe, ← EReal.coe_sub, ← EReal.coe_mul] using hmem
    have htend : Tendsto
        (fun t : ℝ ↦ ((t⁻¹ * (surplusFun ε P (0 + t • d) - surplusFun ε P 0) : ℝ) : EReal))
        atTop (𝓝 (dmax : EReal)) :=
      continuous_coe_real_ereal.continuousAt.tendsto.comp
        (tendsto_recessionQuotient_surplusFun hε 0 d)
    exact le_of_tendsto htend hle_ev

/-- If the noise vector is almost surely bounded in absolute value by `M` and alternative `i` is
strictly dominated by `j` with margin `u i + M < u j - M`, then `choiceProb ε P u i = 0`. -/
theorem choiceProb_eq_zero_of_ae_abs_le {ε : ι → Ω → ℝ} {P : Measure Ω} {u : ι → ℝ} {M : ℝ}
    (hbound : ∀ᵐ ω ∂P, ∀ j, |ε j ω| ≤ M) {i j : ι} (hlt : u i + M < u j - M) :
    choiceProb ε P u i = 0 := by
  rw [choiceProb_def]
  have hae : ∀ᵐ ω ∂P,
      u i + ε i ω ≠ Finset.univ.sup' Finset.univ_nonempty (fun k ↦ u k + ε k ω) := by
    filter_upwards [hbound] with ω hω
    have hi := abs_le.1 (hω i)
    have hj := abs_le.1 (hω j)
    have hsup := Finset.le_sup' (fun k ↦ u k + ε k ω) (Finset.mem_univ j)
    linarith
  have hnull : P {ω | u i + ε i ω = Finset.univ.sup' Finset.univ_nonempty (fun k ↦ u k + ε k ω)} =
      0 := by
    rw [ae_iff] at hae; simpa only [ne_eq, not_not] using hae
  simp [measureReal_def, hnull]

end SurplusProperties

/-! ### 4. Williams–Daly–Zachary Theorem and `C¹` Regularity -/

section WilliamsDalyZachary

variable {ι Ω : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Ω]

omit [MeasurableSpace Ω] in
private lemma sup'_update_add_le [DecidableEq ι] {ε : ι → Ω → ℝ} (u : ι → ℝ) (i : ι) {t : ℝ}
    (ht : 0 ≤ t) (ω : Ω) :
    Finset.univ.sup' Finset.univ_nonempty (fun j ↦ Function.update u i (u i + t) j + ε j ω) ≤
      Finset.univ.sup' Finset.univ_nonempty (fun j ↦ u j + ε j ω) + t := by
  refine Finset.sup'_le Finset.univ_nonempty _ fun j hj ↦ ?_
  by_cases hji : j = i
  · subst hji; simp only [Function.update_self]
    linarith [Finset.le_sup' (fun k ↦ u k + ε k ω) (Finset.mem_univ j)]
  · simp only [Function.update_of_ne hji]
    exact (Finset.le_sup' (fun k ↦ u k + ε k ω) hj).trans (le_add_of_nonneg_right ht)

omit [MeasurableSpace Ω] in
private lemma le_sup'_update_add [DecidableEq ι] {ε : ι → Ω → ℝ} (u : ι → ℝ) (i : ι) {t : ℝ}
    (ht : 0 ≤ t) (ω : Ω) :
    Finset.univ.sup' Finset.univ_nonempty (fun j ↦ u j + ε j ω) ≤
      Finset.univ.sup' Finset.univ_nonempty (fun j ↦ Function.update u i (u i + t) j + ε j ω) := by
  refine Finset.sup'_le Finset.univ_nonempty _ fun j hj ↦ ?_
  by_cases hji : j = i
  · subst hji
    have hle := Finset.le_sup' (fun k ↦ Function.update u j (u j + t) k + ε k ω) hj
    simp only [Function.update_self] at hle
    linarith
  · have hle := Finset.le_sup' (fun k ↦ Function.update u i (u i + t) k + ε k ω) hj
    simpa only [Function.update_of_ne hji] using hle

private lemma aemeasurable_sup'_add_integrable {ε : ι → Ω → ℝ} {P : Measure Ω}
    [IsFiniteMeasure P] (hε : ∀ j, Integrable (ε j) P) (u : ι → ℝ) :
    AEStronglyMeasurable
      (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ u j + ε j ω)) P :=
  (integrable_sup'_add hε u).aestronglyMeasurable

private lemma integrable_and_integral_indicator_eq {P : Measure Ω} [IsProbabilityMeasure P]
    {S S' : Set Ω} (hS'_meas : MeasurableSet S') (hSS' : S =ᵐ[P] S') :
    Integrable (S.indicator (fun _ ↦ (1 : ℝ))) P ∧
      ∫ ω, S.indicator (fun _ ↦ (1 : ℝ)) ω ∂P = P.real S := by
  have hind_ae : S.indicator (fun _ ↦ (1 : ℝ)) =ᵐ[P] S'.indicator (fun _ ↦ (1 : ℝ)) := by
    filter_upwards [hSS'] with ω hω
    by_cases hmem : ω ∈ S
    · simp [hmem, hω.mp hmem]
    · have hnot : ω ∉ S' := fun h ↦ hmem (hω.mpr h)
      simp [hmem, hnot]
  refine ⟨((integrable_const (1 : ℝ)).indicator hS'_meas).congr hind_ae.symm, ?_⟩
  rw [integral_congr_ae hind_ae, integral_indicator_const 1 hS'_meas, smul_eq_mul, mul_one,
    measureReal_def, measureReal_def]
  exact congrArg ENNReal.toReal (measure_congr hSS'.symm)

private lemma integral_indicator_eq_choiceProb {ε : ι → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hε : ∀ j, Integrable (ε j) P) (u : ι → ℝ) (i : ι) :
    ∫ ω, ({ω | u i + ε i ω = Finset.univ.sup' Finset.univ_nonempty (fun j ↦ u j + ε j ω)}.indicator
      (fun _ ↦ (1 : ℝ)) ω) ∂P = choiceProb ε P u i := by
  classical
  let ε' : ι → Ω → ℝ := fun j ↦ (hε j).aemeasurable.mk (ε j)
  have hε'_meas : ∀ j, Measurable (ε' j) := fun j ↦ (hε j).aemeasurable.measurable_mk
  have hε_ae : ∀ᵐ ω ∂P, ∀ j, ε j ω = ε' j ω := ae_all_iff.2 fun j ↦ (hε j).aemeasurable.ae_eq_mk
  let S' : Set Ω :=
    {ω | u i + ε' i ω = Finset.univ.sup' Finset.univ_nonempty (fun j ↦ u j + ε' j ω)}
  have hS'_meas : MeasurableSet S' := by
    have hf : Measurable fun ω ↦
        Finset.univ.sup' Finset.univ_nonempty (fun j ↦ u j + ε' j ω) := by
      refine Finset.Nonempty.cons_induction (s := Finset.univ)
        (hs := Finset.univ_nonempty) ?_ ?_
      · intro a
        simpa only [Finset.sup'_singleton] using (hε'_meas a).const_add (u a)
      · intro a s has hs ih
        have hfun : (fun ω ↦ (s.cons a has).sup' (Finset.cons_nonempty has) fun j ↦ u j + ε' j ω) =
            fun ω ↦ (u a + ε' a ω) ⊔ (s.sup' hs fun j ↦ u j + ε' j ω) := by
          ext ω; exact Finset.sup'_cons (f := fun j ↦ u j + ε' j ω) hs
        rw [hfun]
        exact ((hε'_meas a).const_add (u a)).sup ih
    exact measurableSet_eq_fun (measurable_const.add (hε'_meas i)) hf
  have hSS' :
      {ω | u i + ε i ω = Finset.univ.sup' Finset.univ_nonempty (fun j ↦ u j + ε j ω)} =ᵐ[P]
        S' := by
    filter_upwards [hε_ae] with ω hω
    simp only [S', mem_ofPred_eq, hω]
  exact (integrable_and_integral_indicator_eq hS'_meas hSS').2

end WilliamsDalyZachary

private lemma integrable_and_integral_indicator_strictArgmax {ι Ω : Type*} [Finite ι]
    [MeasurableSpace Ω] {ε : ι → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hε : ∀ j, Integrable (ε j) P) (u : ι → ℝ) (i : ι) :
    Integrable ({ω | ∀ j, j ≠ i → u j + ε j ω < u i + ε i ω}.indicator (fun _ ↦ (1 : ℝ))) P ∧
      ∫ ω, ({ω | ∀ j, j ≠ i → u j + ε j ω < u i + ε i ω}.indicator (fun _ ↦ (1 : ℝ)) ω) ∂P =
        strictChoiceProb ε P u i := by
  let _ := Fintype.ofFinite ι
  let ε' : ι → Ω → ℝ := fun j ↦ (hε j).aemeasurable.mk (ε j)
  have hε'_meas : ∀ j, Measurable (ε' j) := fun j ↦ (hε j).aemeasurable.measurable_mk
  have hε_ae : ∀ᵐ ω ∂P, ∀ j, ε j ω = ε' j ω := ae_all_iff.2 fun j ↦ (hε j).aemeasurable.ae_eq_mk
  let S' : Set Ω := {ω | ∀ j, j ≠ i → u j + ε' j ω < u i + ε' i ω}
  have hS'_meas : MeasurableSet S' := by
    have heq : S' = ⋂ (j : ι) (_ : j ≠ i), {ω | u j + ε' j ω < u i + ε' i ω} := by
      ext ω; simp [S']
    rw [heq]
    exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_lt (measurable_const.add (hε'_meas j)) (measurable_const.add (hε'_meas i))
  have hSS' : {ω | ∀ j, j ≠ i → u j + ε j ω < u i + ε i ω} =ᵐ[P] S' := by
    filter_upwards [hε_ae] with ω hω
    exact forall₂_congr fun j _ ↦ by simp only [hω j, hω i]
  have hind_ae :
      {ω | ∀ j, j ≠ i → u j + ε j ω < u i + ε i ω}.indicator (fun _ ↦ (1 : ℝ)) =ᵐ[P]
        S'.indicator (fun _ ↦ (1 : ℝ)) := by
    filter_upwards [hSS'] with ω hω
    by_cases hmem : ω ∈ {ω | ∀ j, j ≠ i → u j + ε j ω < u i + ε i ω}
    · simp [hmem, hω.mp hmem]
    · have hnot : ω ∉ S' := fun h ↦ hmem (hω.mpr h)
      simp [hmem, hnot]
  refine ⟨((integrable_const (1 : ℝ)).indicator hS'_meas).congr hind_ae.symm, ?_⟩
  rw [integral_congr_ae hind_ae, integral_indicator_const 1 hS'_meas, smul_eq_mul, mul_one,
    strictChoiceProb_def, measureReal_def, measureReal_def]
  exact congrArg ENNReal.toReal (measure_congr hSS'.symm)

section WilliamsDalyZachary

variable {ι Ω : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Ω]

/-- **One-sided right derivative of `surplusFun`** (requiring no tie-free hypothesis):
as `t → 0+`, `(surplusFun ε P (Function.update u i (u i + t)) - surplusFun ε P u) / t`
converges to the weak choice probability `choiceProb ε P u i`. -/
theorem tendsto_surplusFun_pos_quotient [DecidableEq ι] {ε : ι → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hε : ∀ j, Integrable (ε j) P) (u : ι → ℝ) (i : ι) :
    Tendsto (fun t : ℝ ↦ (surplusFun ε P (Function.update u i (u i + t)) - surplusFun ε P u) / t)
      (𝓝[>] 0) (𝓝 (choiceProb ε P u i)) := by
  let M : (ι → ℝ) → Ω → ℝ := fun v ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ v j + ε j ω)
  let F : ℝ → Ω → ℝ := fun t ω ↦ (M (Function.update u i (u i + t)) ω - M u ω) / t
  have hF_eq : ∀ t : ℝ, (surplusFun ε P (Function.update u i (u i + t)) - surplusFun ε P u) / t =
      ∫ ω, F t ω ∂P := fun t ↦ by
    simp only [F, M, surplusFun_def, integral_div]
    rw [integral_sub (integrable_sup'_add hε _) (integrable_sup'_add hε u)]
  simp_rw [hF_eq]
  rw [← integral_indicator_eq_choiceProb hε u i]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (Eventually.of_forall fun t ↦ by
      simpa only [F, M, div_eq_mul_inv, Pi.sub_apply] using
        ((aemeasurable_sup'_add_integrable hε _).sub
          (aemeasurable_sup'_add_integrable hε u)).mul_const t⁻¹) ?_ (integrable_const 1) ?_
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    refine Eventually.of_forall fun ω ↦ ?_
    have hlow : 0 ≤ M (Function.update u i (u i + t)) ω - M u ω :=
      sub_nonneg.2 (le_sup'_update_add u i ht.le ω)
    have hup : M (Function.update u i (u i + t)) ω - M u ω ≤ t :=
      sub_le_iff_le_add'.2 (sup'_update_add_le u i ht.le ω)
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg hlow, abs_of_pos ht]
    exact (div_le_one ht).2 hup
  · refine Eventually.of_forall fun ω ↦ ?_
    by_cases hmem : u i + ε i ω = M u ω
    · rw [indicator_of_mem hmem]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have hup := sup'_update_add_le (ε := ε) u i ht.le ω
      have hlow := Finset.le_sup'
        (fun j ↦ Function.update u i (u i + t) j + ε j ω) (Finset.mem_univ i)
      simp only [Function.update_self] at hlow
      have heq : M (Function.update u i (u i + t)) ω - M u ω = t := by
        change Finset.univ.sup' Finset.univ_nonempty _ - M u ω = t; linarith
      simp only [F, heq, div_self ht.ne']
    · rw [indicator_of_notMem hmem]
      have hlt : u i + ε i ω < M u ω :=
        lt_of_le_of_ne (Finset.le_sup' (fun j ↦ u j + ε j ω) (Finset.mem_univ i)) hmem
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hlt)] with t ⟨ht0, htδ⟩
      have hup : M (Function.update u i (u i + t)) ω ≤ M u ω :=
        Finset.sup'_le Finset.univ_nonempty _ fun j hj ↦ by
          by_cases hji : j = i
          · subst hji; simp only [Function.update_self]; linarith
          · simp only [Function.update_of_ne hji]
            exact Finset.le_sup' (fun k ↦ u k + ε k ω) hj
      have heq : M (Function.update u i (u i + t)) ω - M u ω = 0 :=
        le_antisymm (sub_nonpos.2 hup) (sub_nonneg.2 (le_sup'_update_add u i ht0.le ω))
      simp only [F, heq, zero_div]

omit [MeasurableSpace Ω] in
private lemma neg_quotient_eventually_one [DecidableEq ι] {ε : ι → Ω → ℝ} (u : ι → ℝ) (i : ι)
    (ω : Ω) (hmem : ∀ j, j ≠ i → u j + ε j ω < u i + ε i ω) :
    ∀ᶠ t : ℝ in 𝓝[<] 0,
      (Finset.univ.sup' Finset.univ_nonempty (fun j ↦ Function.update u i (u i + t) j + ε j ω) -
        Finset.univ.sup' Finset.univ_nonempty (fun j ↦ u j + ε j ω)) / t = 1 := by
  have himax : Finset.univ.sup' Finset.univ_nonempty (fun j ↦ u j + ε j ω) = u i + ε i ω :=
    le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦
        if h : j = i then h ▸ le_rfl else (hmem j h).le)
      (Finset.le_sup' (fun k ↦ u k + ε k ω) (Finset.mem_univ i))
  by_cases hE : (Finset.univ.erase i).Nonempty
  · set m' : ℝ := (Finset.univ.erase i).sup' hE fun j ↦ u j + ε j ω
    have hm'_lt : m' < u i + ε i ω := by
      obtain ⟨j₀, hj₀, hmj₀⟩ := Finset.exists_mem_eq_sup' hE (fun j ↦ u j + ε j ω)
      exact hmj₀.trans_lt (hmem j₀ (Finset.ne_of_mem_erase hj₀))
    filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.2 (sub_pos.2 hm'_lt))] with t ⟨htδ, ht0⟩
    have heq : Finset.univ.sup' Finset.univ_nonempty
        (fun j ↦ Function.update u i (u i + t) j + ε j ω) = u i + t + ε i ω := by
      refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun j hj ↦ ?_) ?_
      · by_cases hji : j = i
        · subst hji; simp
        · simp only [Function.update_of_ne hji]
          linarith [Finset.le_sup' (fun k ↦ u k + ε k ω) (Finset.mem_erase.2 ⟨hji, hj⟩)]
      · have hle := Finset.le_sup'
          (fun k ↦ Function.update u i (u i + t) k + ε k ω) (Finset.mem_univ i)
        simpa only [Function.update_self] using hle
    rw [heq, himax, show u i + t + ε i ω - (u i + ε i ω) = t by ring, div_self ht0.ne]
  · filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
    have heq : Finset.univ.sup' Finset.univ_nonempty
        (fun j ↦ Function.update u i (u i + t) j + ε j ω) = u i + t + ε i ω := by
      refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun j hj ↦ ?_) ?_
      · by_cases hji : j = i
        · subst hji; simp
        · exact absurd ⟨j, Finset.mem_erase.2 ⟨hji, hj⟩⟩ hE
      · have hle := Finset.le_sup'
          (fun k ↦ Function.update u i (u i + t) k + ε k ω) (Finset.mem_univ i)
        simpa only [Function.update_self] using hle
    rw [heq, himax, show u i + t + ε i ω - (u i + ε i ω) = t by ring, div_self ht.ne]

/-- **One-sided left derivative of `surplusFun`** (requiring no tie-free hypothesis):
as `t → 0-`, `(surplusFun ε P (Function.update u i (u i + t)) - surplusFun ε P u) / t`
converges to the strict choice probability `strictChoiceProb ε P u i`. -/
theorem tendsto_surplusFun_neg_quotient [DecidableEq ι] {ε : ι → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hε : ∀ j, Integrable (ε j) P) (u : ι → ℝ) (i : ι) :
    Tendsto (fun t : ℝ ↦ (surplusFun ε P (Function.update u i (u i + t)) - surplusFun ε P u) / t)
      (𝓝[<] 0) (𝓝 (strictChoiceProb ε P u i)) := by
  let M : (ι → ℝ) → Ω → ℝ := fun v ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ v j + ε j ω)
  let F : ℝ → Ω → ℝ := fun t ω ↦ (M (Function.update u i (u i + t)) ω - M u ω) / t
  have hF_eq : ∀ t : ℝ, (surplusFun ε P (Function.update u i (u i + t)) - surplusFun ε P u) / t =
      ∫ ω, F t ω ∂P := fun t ↦ by
    simp only [F, M, surplusFun_def, integral_div]
    rw [integral_sub (integrable_sup'_add hε _) (integrable_sup'_add hε u)]
  simp_rw [hF_eq]
  rw [← (integrable_and_integral_indicator_strictArgmax hε u i).2]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (Eventually.of_forall fun t ↦ by
      simpa only [F, M, div_eq_mul_inv, Pi.sub_apply] using
        ((aemeasurable_sup'_add_integrable hε _).sub
          (aemeasurable_sup'_add_integrable hε u)).mul_const t⁻¹) ?_ (integrable_const 1) ?_
  · filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
    refine Eventually.of_forall fun ω ↦ ?_
    have hnonpos : M (Function.update u i (u i + t)) ω - M u ω ≤ 0 :=
      sub_nonpos.2 (Finset.sup'_le Finset.univ_nonempty _ fun j hj ↦ by
        by_cases hji : j = i
        · subst hji; simp only [Function.update_self]
          linarith [Finset.le_sup' (fun k ↦ u k + ε k ω) hj]
        · simp only [Function.update_of_ne hji]; exact Finset.le_sup' (fun k ↦ u k + ε k ω) hj)
    have hge_t : t ≤ M (Function.update u i (u i + t)) ω - M u ω := by
      have hu_eq : u = Function.update (Function.update u i (u i + t)) i (u i + t + (-t)) := by
        ext j; by_cases hji : j = i <;> simp [hji]
      have hsup := sup'_update_add_le (ε := ε) (Function.update u i (u i + t)) i
        (neg_nonneg.2 ht.le) ω
      simp only [Function.update_self] at hsup
      rw [← hu_eq] at hsup
      linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg_of_nonpos hnonpos ht.le)]
    exact (div_le_one_of_neg ht).2 hge_t
  · refine Eventually.of_forall fun ω ↦ ?_
    by_cases hmem : ∀ j, j ≠ i → u j + ε j ω < u i + ε i ω
    · rw [indicator_of_mem hmem]
      exact tendsto_const_nhds.congr'
        ((neg_quotient_eventually_one u i ω hmem).mono fun t ht ↦ ht.symm)
    · rw [indicator_of_notMem hmem]
      rw [not_forall] at hmem
      obtain ⟨j₀, hj₀'⟩ := hmem
      rw [not_imp, not_lt] at hj₀'
      obtain ⟨hj₀, hj₀_ge⟩ := hj₀'
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
      have heq : M (Function.update u i (u i + t)) ω = M u ω := le_antisymm
        (Finset.sup'_le Finset.univ_nonempty _ fun j hj ↦ by
          by_cases hji : j = i
          · subst hji; simp only [Function.update_self]
            linarith [Finset.le_sup' (fun k ↦ u k + ε k ω) (Finset.mem_univ j₀)]
          · simp only [Function.update_of_ne hji]; exact Finset.le_sup' (fun k ↦ u k + ε k ω) hj)
        (Finset.sup'_le Finset.univ_nonempty _ fun j hj ↦ by
          by_cases hji : j = i
          · subst hji
            have hle := Finset.le_sup'
              (fun k ↦ Function.update u j (u j + t) k + ε k ω) (Finset.mem_univ j₀)
            simp only [Function.update_of_ne hj₀] at hle; linarith
          · have hle := Finset.le_sup'
              (fun k ↦ Function.update u i (u i + t) k + ε k ω) hj
            simpa only [Function.update_of_ne hji] using hle)
      simp only [F, heq, sub_self, zero_div]

section TieFreeDifferentiability

/-- Under `IsTieFree ε P`, every partial derivative of `surplusFun ε P` at `u` in coordinate `i`
exists and equals `choiceProb ε P u i`. -/
theorem hasDerivAt_surplusFun_add_mul_single [DecidableEq ι] {ε : ι → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hε : ∀ j, Integrable (ε j) P) (htie : IsTieFree ε P)
    (u : ι → ℝ) (i : ι) :
    HasDerivAt (fun t : ℝ ↦ surplusFun ε P (u + t • Pi.single i 1)) (choiceProb ε P u i) 0 := by
  have hfun : (fun t : ℝ ↦ surplusFun ε P (u + t • Pi.single i 1)) =
      fun t : ℝ ↦ surplusFun ε P (Function.update u i (u i + t)) := by
    ext t; congr 1; ext j
    by_cases hji : j = i
    · subst hji; simp
    · simp [Pi.single_eq_of_ne hji, Function.update_of_ne hji]
  rw [hfun, hasDerivAt_iff_tendsto_slope_left_right]
  have hslope : slope (fun t : ℝ ↦ surplusFun ε P (Function.update u i (u i + t))) 0 =
      fun t : ℝ ↦ (surplusFun ε P (Function.update u i (u i + t)) - surplusFun ε P u) / t := by
    ext t; simp [slope, sub_zero, vsub_eq_sub, div_eq_inv_mul]
  rw [hslope]
  refine ⟨?_, tendsto_surplusFun_pos_quotient hε u i⟩
  rw [choiceProb_eq_strictChoiceProb htie u i]
  exact tendsto_surplusFun_neg_quotient hε u i

private lemma abs_sup'_add_sub_le_norm (ε : ι → ℝ) (u h : ι → ℝ) :
    |Finset.univ.sup' Finset.univ_nonempty (fun j ↦ (u + h) j + ε j) -
      Finset.univ.sup' Finset.univ_nonempty (fun j ↦ u j + ε j)| ≤ ‖h‖ := by
  have h1 : Finset.univ.sup' Finset.univ_nonempty (fun j ↦ (u + h) j + ε j) -
      Finset.univ.sup' Finset.univ_nonempty (fun j ↦ u j + ε j) ≤ ‖h‖ := by
    refine sub_le_iff_le_add'.2 (Finset.sup'_le Finset.univ_nonempty _ fun j hj ↦ ?_)
    have hj_le := Finset.le_sup' (fun k ↦ u k + ε k) hj
    have hnj : h j ≤ ‖h‖ := (le_abs_self (h j)).trans (norm_le_pi_norm h j)
    simp only [Pi.add_apply]; linarith
  have h2 : Finset.univ.sup' Finset.univ_nonempty (fun j ↦ u j + ε j) -
      Finset.univ.sup' Finset.univ_nonempty (fun j ↦ (u + h) j + ε j) ≤ ‖h‖ := by
    refine sub_le_iff_le_add'.2 (Finset.sup'_le Finset.univ_nonempty _ fun j hj ↦ ?_)
    have hj_le := Finset.le_sup' (fun k ↦ (u + h) k + ε k) hj
    have hnj : -h j ≤ ‖h‖ := (neg_le_abs (h j)).trans (norm_le_pi_norm h j)
    simp only [Pi.add_apply] at hj_le ⊢; linarith
  exact abs_le.2 ⟨by linarith, h1⟩

private lemma sup'_add_local_linear_of_strict (ε : ι → ℝ) (u : ι → ℝ) {i : ι}
    (hi : ∀ j, j ≠ i → u j + ε j < u i + ε i) :
    ∀ᶠ h : ι → ℝ in 𝓝 (0 : ι → ℝ),
      Finset.univ.sup' Finset.univ_nonempty (fun j ↦ (u + h) j + ε j) -
        Finset.univ.sup' Finset.univ_nonempty (fun j ↦ u j + ε j) = h i := by
  classical
  have hM_u : Finset.univ.sup' Finset.univ_nonempty (fun j ↦ u j + ε j) = u i + ε i :=
    le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦
        if h : j = i then h ▸ le_rfl else (hi j h).le)
      (Finset.le_sup' (fun j ↦ u j + ε j) (Finset.mem_univ i))
  by_cases hE : (Finset.univ.erase i).Nonempty
  · set m' : ℝ := (Finset.univ.erase i).sup' hE fun j ↦ u j + ε j
    have hm'_lt : m' < u i + ε i := by
      obtain ⟨j₀, hj₀, hmj₀⟩ := Finset.exists_mem_eq_sup' hE (fun j ↦ u j + ε j)
      exact hmj₀.trans_lt (hi j₀ (Finset.ne_of_mem_erase hj₀))
    filter_upwards [Metric.ball_mem_nhds (0 : ι → ℝ) (half_pos (sub_pos.2 hm'_lt))] with h hh
    have hnorm : ‖h‖ < (u i + ε i - m') / 2 := by simpa [dist_zero_right] using hh
    have hM_uh : Finset.univ.sup' Finset.univ_nonempty (fun j ↦ (u + h) j + ε j) =
        u i + h i + ε i := by
      refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun j hj ↦ ?_) ?_
      · by_cases hji : j = i
        · subst hji; simp only [Pi.add_apply]; linarith
        · have hle_m' := Finset.le_sup' (fun k ↦ u k + ε k) (Finset.mem_erase.2 ⟨hji, hj⟩)
          have hhj : h j ≤ ‖h‖ := (le_abs_self (h j)).trans (norm_le_pi_norm h j)
          have hhi : -h i ≤ ‖h‖ := (neg_le_abs (h i)).trans (norm_le_pi_norm h i)
          simp only [Pi.add_apply]; linarith
      · simpa only [Pi.add_apply, add_assoc, add_right_comm] using
          Finset.le_sup' (fun j ↦ (u + h) j + ε j) (Finset.mem_univ i)
    rw [hM_uh, hM_u]; ring
  · refine Eventually.of_forall fun h ↦ ?_
    have hM_uh : Finset.univ.sup' Finset.univ_nonempty (fun j ↦ (u + h) j + ε j) =
        u i + h i + ε i := by
      refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun j hj ↦ ?_) ?_
      · by_cases hji : j = i
        · subst hji; simp only [Pi.add_apply]; linarith
        · exact absurd ⟨j, Finset.mem_erase.2 ⟨hji, hj⟩⟩ hE
      · simpa only [Pi.add_apply, add_assoc, add_right_comm] using
          Finset.le_sup' (fun j ↦ (u + h) j + ε j) (Finset.mem_univ i)
    rw [hM_uh, hM_u]; ring

/-- **Williams–Daly–Zachary Theorem (Fréchet derivative form).** Under `IsTieFree ε P` with
integrable noise components on a probability space, `surplusFun ε P` is Fréchet differentiable at
every `u : ι → ℝ` with derivative `∑ j, choiceProb ε P u j • ContinuousLinearMap.proj j`. -/
theorem hasFDerivAt_surplusFun {ε : ι → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hε : ∀ j, Integrable (ε j) P) (htie : IsTieFree ε P) (u : ι → ℝ) :
    HasFDerivAt (surplusFun ε P)
      (∑ j : ι, choiceProb ε P u j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j)
      u := by
  classical
  let L : (ι → ℝ) →L[ℝ] ℝ :=
    ∑ j : ι, choiceProb ε P u j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j
  let M : (ι → ℝ) → Ω → ℝ := fun v ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ v j + ε j ω)
  let S : ι → Set Ω := fun j ↦ {ω | ∀ k, k ≠ j → u k + ε k ω < u j + ε j ω}
  let g : ι → Ω → ℝ := fun j ω ↦ (S j).indicator (fun _ ↦ (1 : ℝ)) ω
  have hS_disj : ∀ ω j₁ j₂, ω ∈ S j₁ → ω ∈ S j₂ → j₁ = j₂ := fun ω j₁ j₂ h₁ h₂ ↦ by
    by_contra hne; exact lt_asymm (h₁ j₂ (Ne.symm hne)) (h₂ j₁ hne)
  have hg_int : ∀ j, Integrable (g j) P :=
    fun j ↦ (integrable_and_integral_indicator_strictArgmax hε u j).1
  have hL_int : ∀ h : ι → ℝ, L h = ∫ ω, (∑ j : ι, g j ω * h j) ∂P := fun h ↦ by
    rw [integral_finsetSum Finset.univ fun j _ ↦ (hg_int j).mul_const (h j)]
    simp only [L, sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_mul_const, choiceProb_eq_strictChoiceProb htie u j,
      ← (integrable_and_integral_indicator_strictArgmax hε u j).2]
  let R : (ι → ℝ) → Ω → ℝ := fun h ω ↦ M (u + h) ω - M u ω - ∑ j : ι, g j ω * h j
  have hR_int : ∀ h : ι → ℝ, Integrable (R h) P := fun h ↦
    ((integrable_sup'_add hε (u + h)).sub (integrable_sup'_add hε u)).sub
      (integrable_finsetSum Finset.univ fun j _ ↦ (hg_int j).mul_const (h j))
  have hR_eq : ∀ h : ι → ℝ, surplusFun ε P (u + h) - surplusFun ε P u - L h = ∫ ω, R h ω ∂P :=
    fun h ↦ by
      rw [hL_int h, surplusFun_def, surplusFun_def]
      have h1 := integral_sub (integrable_sup'_add hε (u + h)) (integrable_sup'_add hε u)
      have h2 := integral_sub ((integrable_sup'_add hε (u + h)).sub (integrable_sup'_add hε u))
        (integrable_finsetSum Finset.univ fun j _ ↦ (hg_int j).mul_const (h j))
      simp only [Pi.sub_apply] at h1 h2
      change ∫ ω, M (u + h) ω ∂P - ∫ ω, M u ω ∂P - ∫ ω, (∑ j, g j ω * h j) ∂P = ∫ ω, R h ω ∂P
      rw [← h1, ← h2]
  let F : (ι → ℝ) → Ω → ℝ := fun h ω ↦ ‖h‖⁻¹ * |R h ω|
  have hF_lim : Tendsto (fun h ↦ ∫ ω, F h ω ∂P) (𝓝[≠] (0 : ι → ℝ)) (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ ω, (0 : ℝ) ∂P by simp]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (2 : ℝ))
      (Eventually.of_forall fun h ↦ (hR_int h).aestronglyMeasurable.norm.const_mul ‖h‖⁻¹) ?_
      (integrable_const 2) ?_
    · filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
      refine Eventually.of_forall fun ω ↦ ?_
      have hg_bound : |∑ j : ι, g j ω * h j| ≤ ‖h‖ := by
        by_cases hex : ∃ j₀, ω ∈ S j₀
        · obtain ⟨j₀, hj₀⟩ := hex
          have hsum_eq : ∑ j : ι, g j ω * h j = h j₀ := by
            rw [Finset.sum_eq_single j₀]
            · simp [g, hj₀]
            · intro j _ hne
              rw [show g j ω = 0 from indicator_of_notMem (fun hm ↦ hne (hS_disj ω j j₀ hm hj₀)) _,
                zero_mul]
            · intro hm; exact absurd (Finset.mem_univ j₀) hm
          exact hsum_eq ▸ norm_le_pi_norm h j₀
        · push Not at hex
          rw [Finset.sum_eq_zero fun j _ ↦ by simp [g, hex j], abs_zero]
          exact norm_nonneg h
      have hR_bound : |R h ω| ≤ 2 * ‖h‖ :=
        (abs_sub _ _).trans (add_le_add (abs_sup'_add_sub_le_norm (fun j ↦ ε j ω) u h)
          hg_bound) |>.trans_eq (by ring)
      have hhpos : 0 < ‖h‖ := norm_pos_iff.2 hh
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (inv_nonneg.2 hhpos.le) (abs_nonneg _))]
      exact (mul_le_mul_of_nonneg_left hR_bound (inv_nonneg.2 hhpos.le)).trans_eq
        (by rw [mul_comm 2 ‖h‖, ← mul_assoc, inv_mul_cancel₀ hhpos.ne', one_mul])
    · filter_upwards [htie.ae_unique_maximizer u] with ω ⟨i, hi⟩
      have hsum_eq : ∀ h : ι → ℝ, ∑ j : ι, g j ω * h j = h i := fun h ↦ by
        rw [Finset.sum_eq_single i]
        · have hm : ω ∈ S i := hi; simp [g, hm]
        · intro j _ hne
          rw [show g j ω = 0 from indicator_of_notMem (fun hm ↦ hne (hS_disj ω j i hm hi)) _,
            zero_mul]
        · intro hm; exact absurd (Finset.mem_univ i) hm
      refine tendsto_const_nhds.congr'
        (((sup'_add_local_linear_of_strict (fun j ↦ ε j ω) u hi).filter_mono
          nhdsWithin_le_nhds).mono fun h hh ↦ ?_)
      have hR0 : R h ω = 0 := by dsimp only [R]; rw [hh, hsum_eq h, sub_self]
      simp [F, hR0]
  rw [hasFDerivAt_iff_tendsto, ← map_add_left_nhds_zero u, tendsto_map'_iff]
  have hfun : ((fun x' : ι → ℝ ↦
        ‖x' - u‖⁻¹ * ‖surplusFun ε P x' - surplusFun ε P u - L (x' - u)‖) ∘
        fun h ↦ u + h) =
      fun h : ι → ℝ ↦ ‖h‖⁻¹ * |surplusFun ε P (u + h) - surplusFun ε P u - L h| :=
    funext fun h ↦ by simp [add_sub_cancel_left]
  rw [hfun, ← nhdsNE_sup_pure (0 : ι → ℝ), tendsto_sup]
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hF_lim
    (fun h ↦ mul_nonneg (inv_nonneg.2 (norm_nonneg h)) (abs_nonneg _)) fun h ↦ ?_,
    tendsto_pure_left.2 fun _ hs ↦ mem_of_mem_nhds (by simpa using hs)⟩
  rw [hR_eq h]
  calc
    ‖h‖⁻¹ * |∫ ω, R h ω ∂P| ≤ ‖h‖⁻¹ * ∫ ω, |R h ω| ∂P :=
      mul_le_mul_of_nonneg_left
        (by simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (R h))
        (inv_nonneg.2 (norm_nonneg h))
    _ = ∫ ω, F h ω ∂P := (integral_const_mul ‖h‖⁻¹ fun ω ↦ |R h ω|).symm

/-- **Williams–Daly–Zachary Theorem (Euclidean gradient form).** Under `IsTieFree ε P` with
integrable noise components on a probability space, the Euclidean-space pullback of `surplusFun ε P`
has gradient `WithLp.toLp 2 (choiceProb ε P (EuclideanSpace.equiv ι ℝ v))` at every `v`. -/
theorem hasGradientAt_surplusFun_euclidean {ε : ι → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hε : ∀ j, Integrable (ε j) P) (htie : IsTieFree ε P)
    (v : EuclideanSpace ℝ ι) :
    HasGradientAt (fun w : EuclideanSpace ℝ ι ↦ surplusFun ε P (EuclideanSpace.equiv ι ℝ w))
      (WithLp.toLp 2 (choiceProb ε P (EuclideanSpace.equiv ι ℝ v))) v := by
  let e : EuclideanSpace ℝ ι ≃L[ℝ] (ι → ℝ) := EuclideanSpace.equiv ι ℝ
  have hcomp : HasFDerivAt (fun w : EuclideanSpace ℝ ι ↦ surplusFun ε P (e w))
      ((∑ j : ι, choiceProb ε P (e v) j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ)
        j).comp e.toContinuousLinearMap) v :=
    (hasFDerivAt_surplusFun hε htie (e v)).comp v e.toContinuousLinearMap.hasFDerivAt
  rw [hasGradientAt_iff_hasFDerivAt]
  have hdual : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)
      (WithLp.toLp 2 (choiceProb ε P (e v))) =
      (∑ j : ι, choiceProb ε P (e v) j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ)
        j).comp e.toContinuousLinearMap := by
    ext w
    rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, ContinuousLinearMap.comp_apply,
      sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      ContinuousLinearEquiv.coe_coe, RCLike.inner_apply, conj_trivial]
    rw [mul_comm]; rfl
  rwa [hdual]

/-- Under `IsTieFree ε P` with integrable noise components on a probability space, `surplusFun ε P`
is everywhere Fréchet differentiable. -/
theorem differentiable_surplusFun {ε : ι → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hε : ∀ j, Integrable (ε j) P) (htie : IsTieFree ε P) :
    Differentiable ℝ (surplusFun ε P) :=
  fun u ↦ (hasFDerivAt_surplusFun hε htie u).differentiableAt

/-- Under `IsTieFree ε P` with integrable noise components on a probability space, `surplusFun ε P`
is continuously differentiable (`ContDiff ℝ 1`). -/
theorem contDiff_one_surplusFun {ε : ι → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hε : ∀ j, Integrable (ε j) P) (htie : IsTieFree ε P) :
    ContDiff ℝ 1 (surplusFun ε P) := by
  let e : EuclideanSpace ℝ ι ≃L[ℝ] (ι → ℝ) := EuclideanSpace.equiv ι ℝ
  let φ : EuclideanSpace ℝ ι → ℝ := fun v ↦ surplusFun ε P (e v)
  have hφ_conv : ConvexOn ℝ Set.univ φ := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simpa only [φ, map_add, map_smul] using
      (convexOn_univ_surplusFun hε).2 (mem_univ (e x)) (mem_univ (e y)) ha hb hab
  have hφ_diff : DifferentiableOn ℝ φ Set.univ :=
    ((differentiable_surplusFun hε htie).comp e.differentiable).differentiableOn
  have hφ_c1 : ContDiff ℝ 1 φ :=
    contDiffOn_univ.1
      (hφ_conv.contDiffOn_one_of_differentiableOn isOpen_univ isOpen_univ Subset.rfl hφ_diff)
  have hcomp : surplusFun ε P = φ ∘ e.symm := by
    ext u; simp only [Function.comp_apply, φ]
    exact congrArg (surplusFun ε P) (e.apply_symm_apply u).symm
  rw [hcomp]
  exact hφ_c1.comp e.symm.contDiff

/-- Under `IsTieFree ε P` with integrable noise components on a probability space, the choice
probability map `u ↦ choiceProb ε P u` is continuous on `ι → ℝ`. -/
theorem continuous_choiceProb {ε : ι → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hε : ∀ j, Integrable (ε j) P) (htie : IsTieFree ε P) :
    Continuous (choiceProb ε P) := by
  classical
  have hfderiv : Continuous (fderiv ℝ (surplusFun ε P)) :=
    (contDiff_one_surplusFun hε htie).continuous_fderiv one_ne_zero
  refine continuous_pi fun i ↦ ?_
  have heq : (fun u : ι → ℝ ↦ choiceProb ε P u i) =
      fun u : ι → ℝ ↦ (fderiv ℝ (surplusFun ε P) u) (Pi.single i 1) := by
    ext u
    rw [(hasFDerivAt_surplusFun hε htie u).fderiv]
    simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hne; simp [Pi.single_eq_of_ne hne]
    · intro hmem; exact absurd (Finset.mem_univ i) hmem
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).continuous.comp hfderiv

end TieFreeDifferentiability

end WilliamsDalyZachary

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Non-vacuity witness:** On `Fin 2` with independent standard uniform noise
`Measure.pi (fun _ : Fin 2 ↦ TauCeti.Probability.uniformMeasure 0 1)`, the coordinate noise
projections are tie-free, the expected surplus is globally `ContDiff ℝ 1`, and the choice
probabilities sum to `1` for every utility vector `u`. -/
theorem fin2_uniform_isTieFree_contDiff :
    IsTieFree (fun j (x : Fin 2 → ℝ) ↦ x j)
        (Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.uniformMeasure 0 1) ∧
      ContDiff ℝ 1
        (surplusFun (fun j (x : Fin 2 → ℝ) ↦ x j)
          (Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.uniformMeasure 0 1)) ∧
      ∀ u : Fin 2 → ℝ,
        ∑ i : Fin 2,
          choiceProb (fun j (x : Fin 2 → ℝ) ↦ x j)
            (Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.uniformMeasure 0 1) u i = 1 := by
  let μ : Measure (Fin 2 → ℝ) :=
    Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.uniformMeasure 0 1
  let ε : Fin 2 → (Fin 2 → ℝ) → ℝ := fun j x ↦ x j
  have hind : iIndepFun ε μ :=
    iIndepFun_pi (X := fun _ : Fin 2 ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
  have hlaw : ∀ j : Fin 2, HasLaw (ε j) (TauCeti.Probability.uniformMeasure 0 1) μ := fun j ↦
    (measurePreserving_eval (fun _ : Fin 2 ↦ TauCeti.Probability.uniformMeasure 0 1) j).hasLaw
  have hno : ∀ j : Fin 2, NullSingletonClass (μ.map (ε j)) := fun j ↦ by
    rw [(hlaw j).map_eq]
    refine ⟨fun x ↦ ?_⟩
    have hvol0 : volume ({x} ∩ Set.Ioc (0 : ℝ) 1) = 0 :=
      measure_mono_null Set.inter_subset_left Real.volume_singleton
    rw [TauCeti.Probability.uniformMeasure_apply, hvol0, mul_zero]
  have htie : IsTieFree ε μ :=
    IsTieFree.of_pairwise_indepFun_noAtoms (fun j ↦ (measurable_pi_apply j).aemeasurable)
      (fun _ _ hij ↦ hind.indepFun hij) hno
  have hint_id : Integrable (id : ℝ → ℝ) (TauCeti.Probability.uniformMeasure 0 1) :=
    TauCeti.Probability.integrable_uniformMeasure
      (continuousOn_id.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
  have hint : ∀ j : Fin 2, Integrable (ε j) μ := fun j ↦ (hlaw j).integrable hint_id
  refine ⟨htie, contDiff_one_surplusFun hint htie, fun u ↦ ?_⟩
  exact sum_choiceProb (fun j ↦ (measurable_pi_apply j).aemeasurable) htie u

/-- **Sharpness witness:** On `Fin 2` with deterministic zero noise under `Measure.dirac ()`,
`surplusFun` reduces to `max (u 0) (u 1)` and fails to be differentiable at `0`, demonstrating
that the tie-free assumption in Williams–Daly–Zachary cannot be dropped. -/
theorem fin2_zero_noise_not_differentiableAt :
    (∀ u : Fin 2 → ℝ,
      surplusFun (fun (_ : Fin 2) (_ : Unit) ↦ (0 : ℝ)) (Measure.dirac ()) u =
        max (u 0) (u 1)) ∧
      ¬ DifferentiableAt ℝ
        (surplusFun (fun (_ : Fin 2) (_ : Unit) ↦ (0 : ℝ)) (Measure.dirac ())) 0 := by
  let ε₀ : Fin 2 → Unit → ℝ := fun _ _ ↦ 0
  let P₀ : Measure Unit := Measure.dirac ()
  have hformula : ∀ u : Fin 2 → ℝ, surplusFun ε₀ P₀ u = max (u 0) (u 1) := fun u ↦ by
    rw [surplusFun_def, integral_dirac]
    simp only [ε₀, add_zero]
    refine le_antisymm ?_ (max_le (Finset.le_sup' u (Finset.mem_univ 0))
      (Finset.le_sup' u (Finset.mem_univ 1)))
    refine Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ ?_
    fin_cases j <;> simp
  refine ⟨hformula, fun hdiff ↦ ?_⟩
  let g : ℝ → (Fin 2 → ℝ) := fun t ↦ ![t, -t]
  have hg_diff : DifferentiableAt ℝ g 0 :=
    differentiableAt_pi.2 fun j ↦ by
      fin_cases j
      · exact differentiableAt_id
      · exact differentiableAt_id.neg
  have hg0 : g 0 = 0 := by ext j; fin_cases j <;> simp [g]
  have hcomp : DifferentiableAt ℝ ((surplusFun ε₀ P₀) ∘ g) 0 :=
    (hg0 ▸ hdiff).comp 0 hg_diff
  have heq : ((surplusFun ε₀ P₀) ∘ g) = (abs : ℝ → ℝ) := by
    ext t
    rw [Function.comp_apply, hformula (g t)]
    simp [g, abs_eq_max_neg]
  rw [heq] at hcomp
  exact not_differentiableAt_abs_zero hcomp

end Witnesses

end ProbabilityTheory
