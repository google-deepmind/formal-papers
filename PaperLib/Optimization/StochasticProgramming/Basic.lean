module

public import PaperLib.Optimization.Benders.Basic
public import TauCeti.Analysis.Convex.FiniteMean

import Mathlib.Analysis.Convex.Jensen

/-!
# Two-Stage Stochastic Programming: Recourse, EVPI, Expected Value Problem, and VSS

Reusable infrastructure over `ℝ` for finite-scenario two-stage stochastic optimization:

1. **Probability weights on finite scenario spaces (`Optimization.IsProbWeights`)**: nonnegativity
   and unit-mass normalization, upper bound `w ω ≤ 1`, automatic scenario nonemptiness, uniform
   weights (`Optimization.uniformWeights`), and Dirac point-mass weights
   (`Optimization.diracWeights`).
2. **Expected recourse and two-stage objectives (`Optimization.recourseObjective`,
   `Optimization.twoStageObjective`)**: specialization of `PaperLib.Optimization.weightedRecourse`
   from `PaperLib.Optimization.Benders.Basic` with additivity, scaling, constant expectation,
   monotonicity, convexity preservation, and exact reduction of uniform-weight recourse to
   `TauCeti.finiteMean` from `TauCeti.Analysis.Convex.FiniteMean`.
3. **Recourse optimum, Wait-and-See, and EVPI (`Optimization.recourseOptVal`,
   `Optimization.waitAndSeeVal`, `Optimization.evpi`, `Optimization.waitAndSeeWithCostVal`)**:
   infimal recourse characterization, feasible-set antitonicity via
   `PaperLib.Optimization.csInf_le_csInf_of_relaxation`, lower-boundedness, the
   perfect-information lower bound `waitAndSeeVal ≤ recourseOptVal`, nonnegativity of the Expected
   Value of Perfect Information (`0 ≤ evpi`), and the deterministic first-stage cost variant.
4. **Scenario expectations, Mean Value Problem, EEV, VSS, and the Birge--Louveaux chain
   (`Optimization.scenarioExpectation`, `Optimization.mvpObjective`, `Optimization.IsMVPOptimal`,
   `Optimization.expectedValueProblemVal`, `Optimization.eevVal`, `Optimization.vss`,
   `Optimization.relVss`)**: finite Jensen's inequality via `ConvexOn.map_sum_le`, nonnegativity
   of the Value of the Stochastic Solution (`0 ≤ vss`) and its relative normalization (`0 ≤ relVss ≤
   1` via `Optimization.relativeOptimalityGap`), convexity of the Wait-and-See value function via
   `PaperLib.Optimization.convexOn_infimalValue`, the Birge--Louveaux inequality chain
   `expectedValueProblemVal ≤ waitAndSeeVal ≤ recourseOptVal ≤ eevVal`, and collapse to equality
   under additively separable linear scenario dependence.
5. **Nontrivial witnesses**: an explicit two-scenario uniform-weight witness on `Set.Icc (0 : ℝ) 10`
   satisfying the strict Birge--Louveaux chain
   `expectedValueProblemVal < waitAndSeeVal < recourseOptVal < eevVal` (`0 < evpi` and `0 < vss`),
   and an affine-in-`ξ` witness where all four quantities coincide (`vss = 0`).

## Main declarations

- **Probability weights**: `IsProbWeights`, `isProbWeights_def`, `isProbWeights_iff`,
  `IsProbWeights.nonneg`, `IsProbWeights.sum_eq_one`, `IsProbWeights.le_one`,
  `IsProbWeights.nonempty`, `uniformWeights`, `uniformWeights_def`, `uniformWeights_apply`,
  `isProbWeights_uniformWeights`, `diracWeights`, `diracWeights_def`, `diracWeights_apply`,
  `diracWeights_self`, `diracWeights_of_ne`, `isProbWeights_dirac`.
- **Recourse & two-stage objectives**: `recourseObjective`, `recourseObjective_def`,
  `recourseObjective_apply`, `recourseObjective_add`, `recourseObjective_const_mul`,
  `recourseObjective_const`, `recourseObjective_mono`, `convexOn_recourseObjective`,
  `recourseObjective_uniformWeights_eq_finiteMean`, `recourseObjective_diracWeights`,
  `twoStageObjective`, `twoStageObjective_def`, `twoStageObjective_apply`,
  `twoStageObjective_eq_recourseObjective`, `convexOn_twoStageObjective`.
- **Recourse optimum, Wait-and-See & EVPI**: `recourseOptVal`, `recourseOptVal_def`,
  `recourseOptVal_apply`, `recourseOptVal_le`, `le_recourseOptVal`,
  `recourseOptVal_eq_of_isMinOn`, `recourseOptVal_antitone`, `waitAndSeeVal`,
  `waitAndSeeVal_def`, `waitAndSeeVal_apply`, `evpi`, `evpi_def`, `evpi_apply`,
  `bddBelow_recourseObjective`, `waitAndSeeVal_le_recourseOptVal`, `evpi_nonneg`,
  `waitAndSeeWithCostVal`, `waitAndSeeWithCostVal_def`, `waitAndSeeWithCostVal_apply`,
  `waitAndSeeWithCostVal_le_recourseOptVal`, `waitAndSeeWithCostVal_le_sInf_twoStageObjective`.
- **Scenario expectations, MVP, EEV, VSS & Birge--Louveaux**: `scenarioExpectation`,
  `scenarioExpectation_def`, `scenarioExpectation_apply`,
  `scenarioExpectation_uniformWeights_eq_finiteMean`, `scenarioExpectation_diracWeights`,
  `scenarioExpectation_const`, `scenarioExpectation_mem_convex`, `mvpObjective`,
  `mvpObjective_def`, `mvpObjective_apply`, `IsMVPOptimal`, `isMVPOptimal_def`,
  `isMVPOptimal_iff`, `IsMVPOptimal.mem`, `IsMVPOptimal.isMinOn`, `expectedValueProblemVal`,
  `expectedValueProblemVal_def`, `expectedValueProblemVal_apply`,
  `expectedValueProblemVal_eq_of_isMVPOptimal`, `eevVal`, `eevVal_def`, `eevVal_apply`, `vss`,
  `vss_def`, `vss_apply`, `relVss`, `relVss_def`, `relVss_apply`,
  `relVss_eq_relativeOptimalityGap`, `recourseOptVal_le_eevVal`, `vss_nonneg`, `relVss_nonneg`,
  `relVss_le_one`, `finite_jensen_scenarioExpectation`, `convexOn_waitAndSee_inf`,
  `expectedValueProblemVal_le_waitAndSeeVal_of_convexOn_inf`,
  `expectedValueProblemVal_le_waitAndSeeVal`, `birge_louveaux_chain`,
  `birge_louveaux_chain_of_convexOn_inf`, `birge_louveaux_eq_of_add_linear`.
- **Witnesses**: `exists_strict_birge_louveaux_chain`, `exists_zero_vss_affine_recourse`.

## References

* Serhat Gul, *Scheduling chemotherapy appointments under uncertainty by considering different
  nursing care delivery schemes*, arXiv:2211.10258 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace Optimization

open PaperLib.Optimization (weightedRecourse weightedRecourse_apply weightedRecourse_add
  weightedRecourse_mono convexOn_weightedRecourse sInf_eq_value_of_isMinOn
  csInf_le_csInf_of_relaxation infimalValue infimalValue_apply convexOn_infimalValue)

/-! ### 1. Probability weights on finite scenario spaces -/

section ProbabilityWeights

variable {Ω : Type*}

/-- Probability weight predicate on a finite scenario space `Ω`: every scenario weight is
nonnegative and the weights sum to `1`. -/
@[expose] def IsProbWeights [Fintype Ω] (w : Ω → ℝ) : Prop :=
  (∀ ω : Ω, 0 ≤ w ω) ∧ ∑ ω : Ω, w ω = 1

lemma isProbWeights_def [Fintype Ω] (w : Ω → ℝ) :
    IsProbWeights w = ((∀ ω : Ω, 0 ≤ w ω) ∧ ∑ ω : Ω, w ω = 1) := rfl

@[simp, grind =] lemma isProbWeights_iff [Fintype Ω] {w : Ω → ℝ} :
    IsProbWeights w ↔ (∀ ω : Ω, 0 ≤ w ω) ∧ ∑ ω : Ω, w ω = 1 := Iff.rfl

/-- Every probability weight `w ω` is nonnegative. -/
theorem IsProbWeights.nonneg [Fintype Ω] {w : Ω → ℝ} (hw : IsProbWeights w) (ω : Ω) :
    0 ≤ w ω :=
  hw.1 ω

/-- The total mass of probability weights on `Ω` equals `1`. -/
theorem IsProbWeights.sum_eq_one [Fintype Ω] {w : Ω → ℝ} (hw : IsProbWeights w) :
    ∑ ω : Ω, w ω = 1 :=
  hw.2

/-- Every individual probability weight is at most `1`. -/
theorem IsProbWeights.le_one [Fintype Ω] {w : Ω → ℝ} (hw : IsProbWeights w) (ω : Ω) :
    w ω ≤ 1 :=
  (Finset.single_le_sum (fun ω' _ ↦ hw.nonneg ω') (Finset.mem_univ ω)).trans_eq hw.sum_eq_one

/-- Any finite scenario space carrying probability weights is nonempty. -/
theorem IsProbWeights.nonempty [Fintype Ω] {w : Ω → ℝ} (hw : IsProbWeights w) : Nonempty Ω := by
  by_contra h
  have hEmpty : IsEmpty Ω := not_nonempty_iff.mp h
  have hSum := hw.sum_eq_one
  rw [Finset.univ_eq_empty_iff.mpr hEmpty, Finset.sum_empty] at hSum
  norm_num at hSum

/-- Uniform probability weights `ω ↦ (Fintype.card Ω : ℝ)⁻¹` on a finite scenario space `Ω`. -/
@[expose] noncomputable def uniformWeights (Ω : Type*) [Fintype Ω] : Ω → ℝ :=
  fun _ ↦ (Fintype.card Ω : ℝ)⁻¹

lemma uniformWeights_def (Ω : Type*) [Fintype Ω] :
    uniformWeights Ω = fun _ ↦ (Fintype.card Ω : ℝ)⁻¹ := rfl

@[simp, grind =] lemma uniformWeights_apply (Ω : Type*) [Fintype Ω] (ω : Ω) :
    uniformWeights Ω ω = (Fintype.card Ω : ℝ)⁻¹ := rfl

/-- On any nonempty finite scenario space `Ω`, `uniformWeights Ω` are probability weights. -/
theorem isProbWeights_uniformWeights (Ω : Type*) [Fintype Ω] [Nonempty Ω] :
    IsProbWeights (uniformWeights Ω) := by
  refine ⟨fun _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _), ?_⟩
  have hNe : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Finset.sum_congr rfl (fun ω _ ↦ uniformWeights_apply Ω ω), Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hNe]

/-- Dirac point-mass weights placing mass `1` on scenario `ω₀ : Ω` and `0` elsewhere. -/
@[expose] noncomputable def diracWeights (ω₀ : Ω) : Ω → ℝ :=
  fun ω ↦ @ite ℝ (ω = ω₀) (Classical.propDecidable _) 1 0

lemma diracWeights_def (ω₀ : Ω) :
    diracWeights ω₀ = fun ω ↦ @ite ℝ (ω = ω₀) (Classical.propDecidable _) 1 0 := rfl

@[simp, grind =] lemma diracWeights_apply (ω₀ ω : Ω) :
    diracWeights ω₀ ω = @ite ℝ (ω = ω₀) (Classical.propDecidable _) 1 0 := rfl

/-- At its support scenario `ω₀`, `diracWeights ω₀ ω₀ = 1`. -/
lemma diracWeights_self (ω₀ : Ω) : diracWeights ω₀ ω₀ = 1 := by
  classical
  simp [diracWeights_apply]

/-- Off its support scenario `ω ≠ ω₀`, `diracWeights ω₀ ω = 0`. -/
lemma diracWeights_of_ne {ω₀ ω : Ω} (h : ω ≠ ω₀) : diracWeights ω₀ ω = 0 := by
  classical
  simp [diracWeights_apply, h]

/-- For every scenario `ω₀ : Ω` in a finite scenario space, `diracWeights ω₀` are probability
weights. -/
theorem isProbWeights_dirac [Fintype Ω] (ω₀ : Ω) : IsProbWeights (diracWeights ω₀) := by
  classical
  refine ⟨fun ω ↦ ?_, ?_⟩
  · by_cases h : ω = ω₀ <;> simp [diracWeights_apply, h]
  · rw [Finset.sum_eq_single ω₀]
    · exact diracWeights_self ω₀
    · intro ω _ hNe
      exact diracWeights_of_ne hNe
    · intro hMem
      exact absurd (Finset.mem_univ ω₀) hMem

end ProbabilityWeights

/-! ### 2. Recourse objective and two-stage objective -/

section RecourseObjective

variable {Ω X : Type*}

/-- Scenario-weighted expected second-stage recourse objective `x ↦ ∑ ω, w ω * q ω x`,
specializing `PaperLib.Optimization.weightedRecourse`. -/
@[expose] def recourseObjective [Fintype Ω] (w : Ω → ℝ) (q : Ω → X → ℝ) (x : X) : ℝ :=
  weightedRecourse w q x

lemma recourseObjective_def [Fintype Ω] (w : Ω → ℝ) (q : Ω → X → ℝ) (x : X) :
    recourseObjective w q x = weightedRecourse w q x := rfl

@[simp, grind =] lemma recourseObjective_apply [Fintype Ω] (w : Ω → ℝ) (q : Ω → X → ℝ) (x : X) :
    recourseObjective w q x = ∑ ω : Ω, w ω * q ω x :=
  weightedRecourse_apply w q x

/-- Additivity of `recourseObjective` in the scenario recourse functions. -/
theorem recourseObjective_add [Fintype Ω] (w : Ω → ℝ) (q₁ q₂ : Ω → X → ℝ) (x : X) :
    recourseObjective w (fun ω y ↦ q₁ ω y + q₂ ω y) x =
      recourseObjective w q₁ x + recourseObjective w q₂ x :=
  weightedRecourse_add w q₁ q₂ x

/-- Homogeneity of `recourseObjective` under scalar multiplication of the scenario recourse
functions. -/
theorem recourseObjective_const_mul [Fintype Ω] (w : Ω → ℝ) (a : ℝ) (q : Ω → X → ℝ) (x : X) :
    recourseObjective w (fun ω y ↦ a * q ω y) x = a * recourseObjective w q x := by
  simp only [recourseObjective_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  ring

/-- Under probability weights `IsProbWeights w`, the expected recourse of a constant `a` equals
`a`. -/
theorem recourseObjective_const [Fintype Ω] {w : Ω → ℝ} (hw : IsProbWeights w) (a : ℝ) (x : X) :
    recourseObjective w (fun _ _ ↦ a) x = a := by
  simp only [recourseObjective_apply, ← Finset.sum_mul, hw.sum_eq_one, one_mul]

/-- Monotonicity of `recourseObjective` under nonnegative weights and scenario-wise domination. -/
theorem recourseObjective_mono [Fintype Ω] {w : Ω → ℝ} {q₁ q₂ : Ω → X → ℝ} {x : X}
    (hw : ∀ ω : Ω, 0 ≤ w ω) (hq : ∀ ω : Ω, q₁ ω x ≤ q₂ ω x) :
    recourseObjective w q₁ x ≤ recourseObjective w q₂ x :=
  weightedRecourse_mono hw hq

/-- Convexity of `recourseObjective w q` on a convex set `S` when all scenario weights are
nonnegative and every scenario recourse `q ω` is convex on `S`. -/
theorem convexOn_recourseObjective [Fintype Ω] [AddCommGroup X] [Module ℝ X]
    {S : Set X} {w : Ω → ℝ} {q : Ω → X → ℝ}
    (hS : Convex ℝ S) (hw : ∀ ω : Ω, 0 ≤ w ω) (hq : ∀ ω : Ω, ConvexOn ℝ S (q ω)) :
    ConvexOn ℝ S (recourseObjective w q) :=
  convexOn_weightedRecourse hS hw hq

/-- Under uniform weights on `Ω`, `recourseObjective (uniformWeights Ω) q x` equals
`TauCeti.finiteMean ℝ (fun ω ↦ q ω x)`. -/
theorem recourseObjective_uniformWeights_eq_finiteMean [Fintype Ω] (q : Ω → X → ℝ) (x : X) :
    recourseObjective (uniformWeights Ω) q x = TauCeti.finiteMean ℝ (fun ω ↦ q ω x) := by
  rw [recourseObjective_apply, TauCeti.finiteMean_eq_inv_smul_sum, smul_eq_mul, Finset.mul_sum]
  rfl

/-- Under Dirac weights at `ω₀`, `recourseObjective (diracWeights ω₀) q x` evaluates `q ω₀ x`. -/
theorem recourseObjective_diracWeights [Fintype Ω] (ω₀ : Ω) (q : Ω → X → ℝ) (x : X) :
    recourseObjective (diracWeights ω₀) q x = q ω₀ x := by
  rw [recourseObjective_apply, Finset.sum_eq_single ω₀]
  · rw [diracWeights_self, one_mul]
  · intro ω _ hNe
    rw [diracWeights_of_ne hNe, zero_mul]
  · intro hMem
    exact absurd (Finset.mem_univ ω₀) hMem

/-- Total two-stage stochastic objective `x ↦ c x + recourseObjective w q x` combining a
deterministic first-stage cost `c : X → ℝ` with the weighted expected recourse. -/
@[expose] def twoStageObjective [Fintype Ω] (c : X → ℝ) (w : Ω → ℝ) (q : Ω → X → ℝ) (x : X) : ℝ :=
  c x + recourseObjective w q x

lemma twoStageObjective_def [Fintype Ω] (c : X → ℝ) (w : Ω → ℝ) (q : Ω → X → ℝ) (x : X) :
    twoStageObjective c w q x = c x + recourseObjective w q x := rfl

@[simp, grind =] lemma twoStageObjective_apply [Fintype Ω] (c : X → ℝ) (w : Ω → ℝ)
    (q : Ω → X → ℝ) (x : X) :
    twoStageObjective c w q x = c x + ∑ ω : Ω, w ω * q ω x := by
  rw [twoStageObjective_def, recourseObjective_apply]

/-- For probability weights `IsProbWeights w`, `twoStageObjective c w q x` equals
`recourseObjective w (fun ω y ↦ c y + q ω y) x`. -/
theorem twoStageObjective_eq_recourseObjective [Fintype Ω] (c : X → ℝ) {w : Ω → ℝ}
    (hw : IsProbWeights w) (q : Ω → X → ℝ) (x : X) :
    twoStageObjective c w q x = recourseObjective w (fun ω y ↦ c y + q ω y) x := by
  rw [twoStageObjective_def, recourseObjective_apply, recourseObjective_apply]
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw.sum_eq_one, one_mul]

/-- Convexity of `twoStageObjective c w q` on a convex set `S` when `c` and each `q ω` are
convex on `S` and all scenario weights are nonnegative. -/
theorem convexOn_twoStageObjective [Fintype Ω] [AddCommGroup X] [Module ℝ X]
    {S : Set X} {c : X → ℝ} {w : Ω → ℝ} {q : Ω → X → ℝ}
    (hS : Convex ℝ S) (hc : ConvexOn ℝ S c) (hw : ∀ ω : Ω, 0 ≤ w ω)
    (hq : ∀ ω : Ω, ConvexOn ℝ S (q ω)) :
    ConvexOn ℝ S (twoStageObjective c w q) :=
  hc.add (convexOn_recourseObjective hS hw hq)

end RecourseObjective

/-! ### 3. Recourse optimal value, Wait-and-See, and EVPI -/

section WaitAndSeeAndEVPI

variable {Ω X : Type*}

/-- Optimal value of the two-stage recourse problem (RP): `sInf (recourseObjective w q '' S)`. -/
@[expose] noncomputable def recourseOptVal [Fintype Ω] (S : Set X) (w : Ω → ℝ) (q : Ω → X → ℝ) :
    ℝ :=
  sInf (recourseObjective w q '' S)

lemma recourseOptVal_def [Fintype Ω] (S : Set X) (w : Ω → ℝ) (q : Ω → X → ℝ) :
    recourseOptVal S w q = sInf (recourseObjective w q '' S) := rfl

@[simp, grind =] lemma recourseOptVal_apply [Fintype Ω] (S : Set X) (w : Ω → ℝ)
    (q : Ω → X → ℝ) :
    recourseOptVal S w q = sInf (recourseObjective w q '' S) := rfl

/-- Any feasible `x ∈ S` provides an upper bound on `recourseOptVal S w q` when the objective
is bounded below on `S`. -/
theorem recourseOptVal_le [Fintype Ω] {S : Set X} {w : Ω → ℝ} {q : Ω → X → ℝ} {x : X}
    (hBdd : BddBelow (recourseObjective w q '' S)) (hx : x ∈ S) :
    recourseOptVal S w q ≤ recourseObjective w q x :=
  csInf_le hBdd ⟨x, hx, rfl⟩

/-- Any uniform lower bound `m` on `recourseObjective w q` over nonempty `S` bounds
`recourseOptVal S w q` below. -/
theorem le_recourseOptVal [Fintype Ω] {S : Set X} {w : Ω → ℝ} {q : Ω → X → ℝ} {m : ℝ}
    (hNe : S.Nonempty) (hLe : ∀ x ∈ S, m ≤ recourseObjective w q x) :
    m ≤ recourseOptVal S w q :=
  le_csInf (hNe.image _) (by rintro _ ⟨x, hx, rfl⟩; exact hLe x hx)

/-- If `x ∈ S` minimizes `recourseObjective w q` on `S`, then `recourseOptVal S w q` equals
`recourseObjective w q x`. -/
theorem recourseOptVal_eq_of_isMinOn [Fintype Ω] {S : Set X} {w : Ω → ℝ} {q : Ω → X → ℝ} {x : X}
    (hMin : IsMinOn (recourseObjective w q) S x) (hx : x ∈ S) :
    recourseOptVal S w q = recourseObjective w q x :=
  sInf_eq_value_of_isMinOn hMin hx

/-- Enlarging the feasible set `S₁ ⊆ S₂` cannot increase `recourseOptVal`, provided `S₁` is
nonempty and `recourseObjective w q '' S₂` is bounded below. -/
theorem recourseOptVal_antitone [Fintype Ω] {S₁ S₂ : Set X} {w : Ω → ℝ} {q : Ω → X → ℝ}
    (hSub : S₁ ⊆ S₂) (hNe : S₁.Nonempty) (hBdd : BddBelow (recourseObjective w q '' S₂)) :
    recourseOptVal S₂ w q ≤ recourseOptVal S₁ w q :=
  csInf_le_csInf_of_relaxation hSub hNe hBdd

/-- Wait-and-See (perfect information) optimal value: `∑ ω, w ω * sInf (q ω '' S)`. -/
@[expose] noncomputable def waitAndSeeVal [Fintype Ω] (S : Set X) (w : Ω → ℝ) (q : Ω → X → ℝ) : ℝ :=
  ∑ ω : Ω, w ω * sInf (q ω '' S)

lemma waitAndSeeVal_def [Fintype Ω] (S : Set X) (w : Ω → ℝ) (q : Ω → X → ℝ) :
    waitAndSeeVal S w q = ∑ ω : Ω, w ω * sInf (q ω '' S) := rfl

@[simp, grind =] lemma waitAndSeeVal_apply [Fintype Ω] (S : Set X) (w : Ω → ℝ) (q : Ω → X → ℝ) :
    waitAndSeeVal S w q = ∑ ω : Ω, w ω * sInf (q ω '' S) := rfl

/-- Expected Value of Perfect Information (`EVPI = RP - WS`). -/
@[expose] noncomputable def evpi [Fintype Ω] (S : Set X) (w : Ω → ℝ) (q : Ω → X → ℝ) : ℝ :=
  recourseOptVal S w q - waitAndSeeVal S w q

lemma evpi_def [Fintype Ω] (S : Set X) (w : Ω → ℝ) (q : Ω → X → ℝ) :
    evpi S w q = recourseOptVal S w q - waitAndSeeVal S w q := rfl

@[simp, grind =] lemma evpi_apply [Fintype Ω] (S : Set X) (w : Ω → ℝ) (q : Ω → X → ℝ) :
    evpi S w q = recourseOptVal S w q - waitAndSeeVal S w q := rfl

/-- If every scenario weight is nonnegative and each scenario objective `q ω '' S` is bounded
below, then `recourseObjective w q '' S` is bounded below. -/
theorem bddBelow_recourseObjective [Fintype Ω] {S : Set X} {w : Ω → ℝ} {q : Ω → X → ℝ}
    (hw : ∀ ω : Ω, 0 ≤ w ω) (hBdd : ∀ ω : Ω, BddBelow (q ω '' S)) :
    BddBelow (recourseObjective w q '' S) := by
  classical
  let m : Ω → ℝ := fun ω ↦ Classical.choose (hBdd ω)
  have hm : ∀ ω : Ω, ∀ y ∈ q ω '' S, m ω ≤ y := fun ω ↦ Classical.choose_spec (hBdd ω)
  refine ⟨∑ ω : Ω, w ω * m ω, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [recourseObjective_apply]
  exact Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left (hm ω _ ⟨x, hx, rfl⟩) (hw ω)

/-- Wait-and-See lower bound: for nonempty `S`, nonnegative weights `w`, and scenario-wise
bounded-below objectives `q ω '' S`, `waitAndSeeVal S w q ≤ recourseOptVal S w q`. -/
theorem waitAndSeeVal_le_recourseOptVal [Fintype Ω] {S : Set X} {w : Ω → ℝ} {q : Ω → X → ℝ}
    (hNe : S.Nonempty) (hw : ∀ ω : Ω, 0 ≤ w ω) (hBdd : ∀ ω : Ω, BddBelow (q ω '' S)) :
    waitAndSeeVal S w q ≤ recourseOptVal S w q := by
  refine le_recourseOptVal hNe fun x hx ↦ ?_
  rw [waitAndSeeVal_apply, recourseObjective_apply]
  exact Finset.sum_le_sum fun ω _ ↦
    mul_le_mul_of_nonneg_left (csInf_le (hBdd ω) ⟨x, hx, rfl⟩) (hw ω)

/-- Nonnegativity of the Expected Value of Perfect Information: `0 ≤ evpi S w q`. -/
theorem evpi_nonneg [Fintype Ω] {S : Set X} {w : Ω → ℝ} {q : Ω → X → ℝ}
    (hNe : S.Nonempty) (hw : ∀ ω : Ω, 0 ≤ w ω) (hBdd : ∀ ω : Ω, BddBelow (q ω '' S)) :
    0 ≤ evpi S w q :=
  sub_nonneg.mpr (waitAndSeeVal_le_recourseOptVal hNe hw hBdd)

/-- Wait-and-See optimal value including a deterministic first-stage cost `c : X → ℝ`, defined
as `∑ ω, w ω * sInf ((fun x ↦ c x + q ω x) '' S)`. -/
@[expose] noncomputable def waitAndSeeWithCostVal [Fintype Ω] (S : Set X) (c : X → ℝ) (w : Ω → ℝ)
    (q : Ω → X → ℝ) : ℝ :=
  ∑ ω : Ω, w ω * sInf ((fun x ↦ c x + q ω x) '' S)

lemma waitAndSeeWithCostVal_def [Fintype Ω] (S : Set X) (c : X → ℝ) (w : Ω → ℝ)
    (q : Ω → X → ℝ) :
    waitAndSeeWithCostVal S c w q = ∑ ω : Ω, w ω * sInf ((fun x ↦ c x + q ω x) '' S) := rfl

@[simp, grind =] lemma waitAndSeeWithCostVal_apply [Fintype Ω] (S : Set X) (c : X → ℝ)
    (w : Ω → ℝ) (q : Ω → X → ℝ) :
    waitAndSeeWithCostVal S c w q = ∑ ω : Ω, w ω * sInf ((fun x ↦ c x + q ω x) '' S) := rfl

/-- Wait-and-See lower bound with first-stage cost: `waitAndSeeWithCostVal S c w q` is at most
`recourseOptVal S w (fun ω x ↦ c x + q ω x)`. -/
theorem waitAndSeeWithCostVal_le_recourseOptVal [Fintype Ω] {S : Set X} {c : X → ℝ} {w : Ω → ℝ}
    {q : Ω → X → ℝ} (hNe : S.Nonempty) (hw : ∀ ω : Ω, 0 ≤ w ω)
    (hBdd : ∀ ω : Ω, BddBelow ((fun x ↦ c x + q ω x) '' S)) :
    waitAndSeeWithCostVal S c w q ≤ recourseOptVal S w (fun ω x ↦ c x + q ω x) :=
  waitAndSeeVal_le_recourseOptVal hNe hw hBdd

/-- Under probability weights `IsProbWeights w`, `waitAndSeeWithCostVal S c w q` is at most
`sInf (twoStageObjective c w q '' S)`. -/
theorem waitAndSeeWithCostVal_le_sInf_twoStageObjective [Fintype Ω] {S : Set X} {c : X → ℝ}
    {w : Ω → ℝ} {q : Ω → X → ℝ} (hNe : S.Nonempty) (hw : IsProbWeights w)
    (hBdd : ∀ ω : Ω, BddBelow ((fun x ↦ c x + q ω x) '' S)) :
    waitAndSeeWithCostVal S c w q ≤ sInf (twoStageObjective c w q '' S) := by
  have hImg : twoStageObjective c w q '' S =
      recourseObjective w (fun ω x ↦ c x + q ω x) '' S := by
    ext y
    simp only [Set.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, (twoStageObjective_eq_recourseObjective c hw q x).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, twoStageObjective_eq_recourseObjective c hw q x⟩
  rw [hImg]
  exact waitAndSeeWithCostVal_le_recourseOptVal hNe hw.nonneg hBdd

end WaitAndSeeAndEVPI

/-! ### 4. Scenario expectations, Mean Value Problem, EEV, VSS, and Birge--Louveaux chain -/

section MVPAndVSS

section ScenarioExpectation

variable {Ω Ξ : Type*}

/-- Weighted expectation `∑ ω, w ω • ξ ω` of a scenario vector `ξ : Ω → Ξ` in a real module `Ξ`. -/
@[expose] def scenarioExpectation [Fintype Ω] [AddCommMonoid Ξ] [Module ℝ Ξ]
    (w : Ω → ℝ) (ξ : Ω → Ξ) : Ξ :=
  ∑ ω : Ω, w ω • ξ ω

lemma scenarioExpectation_def [Fintype Ω] [AddCommMonoid Ξ] [Module ℝ Ξ]
    (w : Ω → ℝ) (ξ : Ω → Ξ) :
    scenarioExpectation w ξ = ∑ ω : Ω, w ω • ξ ω := rfl

@[simp, grind =] lemma scenarioExpectation_apply [Fintype Ω] [AddCommMonoid Ξ] [Module ℝ Ξ]
    (w : Ω → ℝ) (ξ : Ω → Ξ) :
    scenarioExpectation w ξ = ∑ ω : Ω, w ω • ξ ω := rfl

/-- Under uniform weights on `Ω`, `scenarioExpectation (uniformWeights Ω) ξ` coincides with
`TauCeti.finiteMean ℝ ξ`. -/
theorem scenarioExpectation_uniformWeights_eq_finiteMean [Fintype Ω] [AddCommGroup Ξ]
    [Module ℝ Ξ] (ξ : Ω → Ξ) :
    scenarioExpectation (uniformWeights Ω) ξ = TauCeti.finiteMean ℝ ξ := by
  rw [scenarioExpectation_apply, TauCeti.finiteMean_eq_inv_smul_sum, Finset.smul_sum]
  rfl

/-- Under Dirac weights at `ω₀`, `scenarioExpectation (diracWeights ω₀) ξ = ξ ω₀`. -/
theorem scenarioExpectation_diracWeights [Fintype Ω] [AddCommMonoid Ξ] [Module ℝ Ξ]
    (ω₀ : Ω) (ξ : Ω → Ξ) :
    scenarioExpectation (diracWeights ω₀) ξ = ξ ω₀ := by
  rw [scenarioExpectation_apply, Finset.sum_eq_single ω₀]
  · rw [diracWeights_self, one_smul]
  · intro ω _ hNe
    rw [diracWeights_of_ne hNe, zero_smul]
  · intro hMem
    exact absurd (Finset.mem_univ ω₀) hMem

/-- Under probability weights `IsProbWeights w`, the expectation of a constant scenario `ξ₀` is
`ξ₀`. -/
theorem scenarioExpectation_const [Fintype Ω] [AddCommMonoid Ξ] [Module ℝ Ξ]
    {w : Ω → ℝ} (hw : IsProbWeights w) (ξ₀ : Ξ) :
    scenarioExpectation w (fun _ ↦ ξ₀) = ξ₀ := by
  rw [scenarioExpectation_apply, ← Finset.sum_smul, hw.sum_eq_one, one_smul]

/-- The expectation of scenarios lying in a convex set `U` under probability weights belongs to
`U`. -/
theorem scenarioExpectation_mem_convex [Fintype Ω] [AddCommGroup Ξ] [Module ℝ Ξ]
    {U : Set Ξ} (hU : Convex ℝ U) {w : Ω → ℝ} (hw : IsProbWeights w) {ξ : Ω → Ξ}
    (hξ : ∀ ω : Ω, ξ ω ∈ U) :
    scenarioExpectation w ξ ∈ U :=
  hU.sum_mem (fun ω _ ↦ hw.nonneg ω) hw.sum_eq_one (fun ω _ ↦ hξ ω)

/-- Finite Jensen's inequality for `scenarioExpectation`: if `φ : Ξ → ℝ` is convex on `U`,
`IsProbWeights w`, and `ξ ω ∈ U` for all `ω`, then
`φ (scenarioExpectation w ξ) ≤ ∑ ω, w ω * φ (ξ ω)`. -/
theorem finite_jensen_scenarioExpectation [Fintype Ω] [AddCommGroup Ξ] [Module ℝ Ξ]
    {U : Set Ξ} {φ : Ξ → ℝ} (hφ : ConvexOn ℝ U φ) {w : Ω → ℝ} (hw : IsProbWeights w)
    {ξ : Ω → Ξ} (hξ : ∀ ω : Ω, ξ ω ∈ U) :
    φ (scenarioExpectation w ξ) ≤ ∑ ω : Ω, w ω * φ (ξ ω) := by
  simpa [scenarioExpectation_apply, smul_eq_mul] using
    hφ.map_sum_le (fun ω _ ↦ hw.nonneg ω) hw.sum_eq_one (fun ω _ ↦ hξ ω)

end ScenarioExpectation

section MVPAndVSSLemmas

variable {Ω Ξ X : Type*}

/-- Mean Value Problem (MVP) objective obtained by replacing the random parameter with its
weighted expectation `scenarioExpectation w ξ`. -/
@[expose] def mvpObjective [Fintype Ω] [AddCommMonoid Ξ] [Module ℝ Ξ]
    (w : Ω → ℝ) (ξ : Ω → Ξ) (Q : Ξ → X → ℝ) (x : X) : ℝ :=
  Q (scenarioExpectation w ξ) x

lemma mvpObjective_def [Fintype Ω] [AddCommMonoid Ξ] [Module ℝ Ξ]
    (w : Ω → ℝ) (ξ : Ω → Ξ) (Q : Ξ → X → ℝ) (x : X) :
    mvpObjective w ξ Q x = Q (scenarioExpectation w ξ) x := rfl

@[simp, grind =] lemma mvpObjective_apply [Fintype Ω] [AddCommMonoid Ξ] [Module ℝ Ξ]
    (w : Ω → ℝ) (ξ : Ω → Ξ) (Q : Ξ → X → ℝ) (x : X) :
    mvpObjective w ξ Q x = Q (scenarioExpectation w ξ) x := rfl

/-- Optimality predicate for the Mean Value Problem on `S`: `xBar ∈ S` and `xBar` minimizes
`mvpObjective w ξ Q` over `S`. -/
@[expose] def IsMVPOptimal [Fintype Ω] [AddCommMonoid Ξ] [Module ℝ Ξ]
    (S : Set X) (w : Ω → ℝ) (ξ : Ω → Ξ) (Q : Ξ → X → ℝ) (xBar : X) : Prop :=
  xBar ∈ S ∧ IsMinOn (mvpObjective w ξ Q) S xBar

lemma isMVPOptimal_def [Fintype Ω] [AddCommMonoid Ξ] [Module ℝ Ξ]
    (S : Set X) (w : Ω → ℝ) (ξ : Ω → Ξ) (Q : Ξ → X → ℝ) (xBar : X) :
    IsMVPOptimal S w ξ Q xBar = (xBar ∈ S ∧ IsMinOn (mvpObjective w ξ Q) S xBar) := rfl

@[simp, grind =] lemma isMVPOptimal_iff [Fintype Ω] [AddCommMonoid Ξ] [Module ℝ Ξ]
    {S : Set X} {w : Ω → ℝ} {ξ : Ω → Ξ} {Q : Ξ → X → ℝ} {xBar : X} :
    IsMVPOptimal S w ξ Q xBar ↔ xBar ∈ S ∧ IsMinOn (mvpObjective w ξ Q) S xBar := Iff.rfl

/-- Feasibility of an MVP-optimal decision `xBar ∈ S`. -/
theorem IsMVPOptimal.mem [Fintype Ω] [AddCommMonoid Ξ] [Module ℝ Ξ]
    {S : Set X} {w : Ω → ℝ} {ξ : Ω → Ξ} {Q : Ξ → X → ℝ} {xBar : X}
    (h : IsMVPOptimal S w ξ Q xBar) : xBar ∈ S :=
  h.1

/-- Minimality of an MVP-optimal decision `xBar` on `S`. -/
theorem IsMVPOptimal.isMinOn [Fintype Ω] [AddCommMonoid Ξ] [Module ℝ Ξ]
    {S : Set X} {w : Ω → ℝ} {ξ : Ω → Ξ} {Q : Ξ → X → ℝ} {xBar : X}
    (h : IsMVPOptimal S w ξ Q xBar) : IsMinOn (mvpObjective w ξ Q) S xBar :=
  h.2

/-- Optimal value of the Expected Value (Mean Value) Problem: `sInf (mvpObjective w ξ Q '' S)`. -/
@[expose] noncomputable def expectedValueProblemVal [Fintype Ω] [AddCommMonoid Ξ] [Module ℝ Ξ]
    (S : Set X) (w : Ω → ℝ) (ξ : Ω → Ξ) (Q : Ξ → X → ℝ) : ℝ :=
  sInf (mvpObjective w ξ Q '' S)

lemma expectedValueProblemVal_def [Fintype Ω] [AddCommMonoid Ξ] [Module ℝ Ξ]
    (S : Set X) (w : Ω → ℝ) (ξ : Ω → Ξ) (Q : Ξ → X → ℝ) :
    expectedValueProblemVal S w ξ Q = sInf (mvpObjective w ξ Q '' S) := rfl

@[simp, grind =] lemma expectedValueProblemVal_apply [Fintype Ω] [AddCommMonoid Ξ] [Module ℝ Ξ]
    (S : Set X) (w : Ω → ℝ) (ξ : Ω → Ξ) (Q : Ξ → X → ℝ) :
    expectedValueProblemVal S w ξ Q = sInf (mvpObjective w ξ Q '' S) := rfl

/-- At an MVP-optimal solution `xBar`, `expectedValueProblemVal S w ξ Q` equals
`mvpObjective w ξ Q xBar`. -/
theorem expectedValueProblemVal_eq_of_isMVPOptimal [Fintype Ω] [AddCommMonoid Ξ] [Module ℝ Ξ]
    {S : Set X} {w : Ω → ℝ} {ξ : Ω → Ξ} {Q : Ξ → X → ℝ} {xBar : X}
    (hMVP : IsMVPOptimal S w ξ Q xBar) :
    expectedValueProblemVal S w ξ Q = mvpObjective w ξ Q xBar :=
  sInf_eq_value_of_isMinOn hMVP.isMinOn hMVP.mem

/-- Expected performance of the Mean Value Problem decision `xBar` across the actual scenarios:
`EEV = recourseObjective w (fun ω ↦ Q (ξ ω)) xBar`. -/
@[expose] def eevVal [Fintype Ω] (w : Ω → ℝ) (ξ : Ω → Ξ) (Q : Ξ → X → ℝ) (xBar : X) : ℝ :=
  recourseObjective w (fun ω ↦ Q (ξ ω)) xBar

lemma eevVal_def [Fintype Ω] (w : Ω → ℝ) (ξ : Ω → Ξ) (Q : Ξ → X → ℝ) (xBar : X) :
    eevVal w ξ Q xBar = recourseObjective w (fun ω ↦ Q (ξ ω)) xBar := rfl

@[simp, grind =] lemma eevVal_apply [Fintype Ω] (w : Ω → ℝ) (ξ : Ω → Ξ) (Q : Ξ → X → ℝ)
    (xBar : X) :
    eevVal w ξ Q xBar = ∑ ω : Ω, w ω * Q (ξ ω) xBar :=
  recourseObjective_apply w (fun ω ↦ Q (ξ ω)) xBar

/-- Value of the Stochastic Solution (`VSS = EEV - RP`). -/
@[expose] noncomputable def vss [Fintype Ω] (S : Set X) (w : Ω → ℝ) (ξ : Ω → Ξ) (Q : Ξ → X → ℝ)
    (xBar : X) : ℝ :=
  eevVal w ξ Q xBar - recourseOptVal S w (fun ω ↦ Q (ξ ω))

lemma vss_def [Fintype Ω] (S : Set X) (w : Ω → ℝ) (ξ : Ω → Ξ) (Q : Ξ → X → ℝ) (xBar : X) :
    vss S w ξ Q xBar = eevVal w ξ Q xBar - recourseOptVal S w (fun ω ↦ Q (ξ ω)) := rfl

@[simp, grind =] lemma vss_apply [Fintype Ω] (S : Set X) (w : Ω → ℝ) (ξ : Ω → Ξ) (Q : Ξ → X → ℝ)
    (xBar : X) :
    vss S w ξ Q xBar = eevVal w ξ Q xBar - recourseOptVal S w (fun ω ↦ Q (ξ ω)) := rfl

/-- Relative Value of the Stochastic Solution (`(EEV - RP) / EEV`). -/
@[expose] noncomputable def relVss [Fintype Ω] (S : Set X) (w : Ω → ℝ) (ξ : Ω → Ξ) (Q : Ξ → X → ℝ)
    (xBar : X) : ℝ :=
  vss S w ξ Q xBar / eevVal w ξ Q xBar

lemma relVss_def [Fintype Ω] (S : Set X) (w : Ω → ℝ) (ξ : Ω → Ξ) (Q : Ξ → X → ℝ) (xBar : X) :
    relVss S w ξ Q xBar = vss S w ξ Q xBar / eevVal w ξ Q xBar := rfl

@[simp, grind =] lemma relVss_apply [Fintype Ω] (S : Set X) (w : Ω → ℝ) (ξ : Ω → Ξ)
    (Q : Ξ → X → ℝ) (xBar : X) :
    relVss S w ξ Q xBar = vss S w ξ Q xBar / eevVal w ξ Q xBar := rfl

/-- Bridge expressing `relVss` via `Optimization.relativeOptimalityGap` from
`PaperLib.Optimization.IntegerProgramming.BlockFixing`. -/
theorem relVss_eq_relativeOptimalityGap [Fintype Ω] (S : Set X) (w : Ω → ℝ) (ξ : Ω → Ξ)
    (Q : Ξ → X → ℝ) (xBar : X) :
    relVss S w ξ Q xBar =
      relativeOptimalityGap (eevVal w ξ Q xBar) (recourseOptVal S w (fun ω ↦ Q (ξ ω))) := by
  rw [relVss_apply, vss_apply, relativeOptimalityGap_apply]

/-- For any feasible decision `xBar ∈ S` with bounded-below recourse objective,
`recourseOptVal S w (fun ω ↦ Q (ξ ω)) ≤ eevVal w ξ Q xBar`. -/
theorem recourseOptVal_le_eevVal [Fintype Ω] {S : Set X} {w : Ω → ℝ} {ξ : Ω → Ξ}
    {Q : Ξ → X → ℝ} {xBar : X} (hx : xBar ∈ S)
    (hBdd : BddBelow (recourseObjective w (fun ω ↦ Q (ξ ω)) '' S)) :
    recourseOptVal S w (fun ω ↦ Q (ξ ω)) ≤ eevVal w ξ Q xBar := by
  rw [eevVal_def]
  exact recourseOptVal_le hBdd hx

/-- Nonnegativity of the Value of the Stochastic Solution for any feasible decision `xBar ∈ S`
when the recourse objective is bounded below on `S`. -/
theorem vss_nonneg [Fintype Ω] {S : Set X} {w : Ω → ℝ} {ξ : Ω → Ξ} {Q : Ξ → X → ℝ}
    {xBar : X} (hx : xBar ∈ S)
    (hBdd : BddBelow (recourseObjective w (fun ω ↦ Q (ξ ω)) '' S)) :
    0 ≤ vss S w ξ Q xBar :=
  sub_nonneg.mpr (recourseOptVal_le_eevVal hx hBdd)

/-- Nonnegativity of `relVss` when `0 < eevVal w ξ Q xBar`, `xBar ∈ S`, and the recourse
objective is bounded below on `S`. -/
theorem relVss_nonneg [Fintype Ω] {S : Set X} {w : Ω → ℝ} {ξ : Ω → Ξ} {Q : Ξ → X → ℝ}
    {xBar : X} (hx : xBar ∈ S)
    (hBdd : BddBelow (recourseObjective w (fun ω ↦ Q (ξ ω)) '' S))
    (hPos : 0 < eevVal w ξ Q xBar) :
    0 ≤ relVss S w ξ Q xBar := by
  rw [relVss_eq_relativeOptimalityGap]
  exact relativeOptimalityGap_nonneg hPos (recourseOptVal_le_eevVal hx hBdd)

/-- Upper bound `relVss ≤ 1` when `0 < eevVal w ξ Q xBar` and
`0 ≤ recourseOptVal S w (fun ω ↦ Q (ξ ω))`. -/
theorem relVss_le_one [Fintype Ω] {S : Set X} {w : Ω → ℝ} {ξ : Ω → Ξ} {Q : Ξ → X → ℝ}
    {xBar : X} (hPos : 0 < eevVal w ξ Q xBar)
    (hNonneg : 0 ≤ recourseOptVal S w (fun ω ↦ Q (ξ ω))) :
    relVss S w ξ Q xBar ≤ 1 := by
  rw [relVss_apply, vss_apply, div_le_one hPos]
  linarith

/-- If the Wait-and-See scenario optimal value function `u ↦ sInf ((fun x ↦ Q u x) '' S)` is
convex on `U` containing every `ξ ω`, then `expectedValueProblemVal ≤ waitAndSeeVal`. -/
theorem expectedValueProblemVal_le_waitAndSeeVal_of_convexOn_inf [Fintype Ω] [AddCommGroup Ξ]
    [Module ℝ Ξ] {S : Set X} {U : Set Ξ} {w : Ω → ℝ} {ξ : Ω → Ξ} {Q : Ξ → X → ℝ}
    (hw : IsProbWeights w) (hξ : ∀ ω : Ω, ξ ω ∈ U)
    (hConv : ConvexOn ℝ U (fun u ↦ sInf ((fun x ↦ Q u x) '' S))) :
    expectedValueProblemVal S w ξ Q ≤ waitAndSeeVal S w (fun ω ↦ Q (ξ ω)) := by
  have hFun : mvpObjective w ξ Q = fun x ↦ Q (scenarioExpectation w ξ) x := rfl
  rw [expectedValueProblemVal_apply, waitAndSeeVal_apply, hFun]
  exact finite_jensen_scenarioExpectation hConv hw hξ

/-- Convexity of the Wait-and-See scenario optimal value function `u ↦ sInf ((fun x ↦ Q u x) '' S)`
on `U` under joint convexity of `Q` on `U ×ˢ S`, deduced from
`PaperLib.Optimization.convexOn_infimalValue`. -/
theorem convexOn_waitAndSee_inf [AddCommGroup Ξ] [Module ℝ Ξ] [AddCommGroup X] [Module ℝ X]
    {S : Set X} {U : Set Ξ} {Q : Ξ → X → ℝ} (hNe : S.Nonempty)
    (hQ : ConvexOn ℝ (U ×ˢ S) (fun p : Ξ × X ↦ Q p.1 p.2))
    (hBdd : ∀ u ∈ U, BddBelow ((fun x ↦ Q u x) '' S)) :
    ConvexOn ℝ U (fun u ↦ sInf ((fun x ↦ Q u x) '' S)) := by
  have hProj : Prod.fst '' (U ×ˢ S) = U := Set.fst_image_prod U hNe
  have hFiber : ∀ u ∈ U, {x | (u, x) ∈ U ×ˢ S} = S := by
    intro u hu
    ext x
    simp [hu]
  have hBdd' : ∀ u ∈ Prod.fst '' (U ×ˢ S),
      BddBelow ((fun x ↦ Q u x) '' {x | (u, x) ∈ U ×ˢ S}) := by
    intro u hu
    rw [hProj] at hu
    rw [hFiber u hu]
    exact hBdd u hu
  have hInfConv : ConvexOn ℝ U (infimalValue (U ×ˢ S) (fun p : Ξ × X ↦ Q p.1 p.2)) := by
    simpa [hProj] using convexOn_infimalValue hQ.1 hQ hBdd'
  refine hInfConv.congr fun u hu ↦ ?_
  rw [infimalValue_apply, hFiber u hu]

/-- Expected Value Problem lower bound (`EVP ≤ WS`): if `Q` is jointly convex on `U ×ˢ S`, `S` is
nonempty, `w` are probability weights, every `ξ ω ∈ U`, and each `u`-fiber is bounded below, then
`expectedValueProblemVal S w ξ Q ≤ waitAndSeeVal S w (fun ω ↦ Q (ξ ω))`. -/
theorem expectedValueProblemVal_le_waitAndSeeVal [Fintype Ω] [AddCommGroup Ξ] [Module ℝ Ξ]
    [AddCommGroup X] [Module ℝ X] {S : Set X} {U : Set Ξ} {w : Ω → ℝ} {ξ : Ω → Ξ}
    {Q : Ξ → X → ℝ} (hNe : S.Nonempty) (hw : IsProbWeights w) (hξ : ∀ ω : Ω, ξ ω ∈ U)
    (hQ : ConvexOn ℝ (U ×ˢ S) (fun p : Ξ × X ↦ Q p.1 p.2))
    (hBdd : ∀ u ∈ U, BddBelow ((fun x ↦ Q u x) '' S)) :
    expectedValueProblemVal S w ξ Q ≤ waitAndSeeVal S w (fun ω ↦ Q (ξ ω)) :=
  expectedValueProblemVal_le_waitAndSeeVal_of_convexOn_inf hw hξ
    (convexOn_waitAndSee_inf hNe hQ hBdd)

/-- **Birge--Louveaux inequality chain** under convexity of the Wait-and-See optimal value
function `u ↦ sInf ((fun x ↦ Q u x) '' S)` on `U` (without requiring convexity of `X` or `S`):
`EVP ≤ WS ≤ RP ≤ EEV`. -/
theorem birge_louveaux_chain_of_convexOn_inf [Fintype Ω] [AddCommGroup Ξ] [Module ℝ Ξ]
    {S : Set X} {U : Set Ξ} {w : Ω → ℝ} {ξ : Ω → Ξ} {Q : Ξ → X → ℝ} {xBar : X}
    (hw : IsProbWeights w) (hξ : ∀ ω : Ω, ξ ω ∈ U)
    (hConv : ConvexOn ℝ U (fun u ↦ sInf ((fun x ↦ Q u x) '' S)))
    (hBdd : ∀ ω : Ω, BddBelow ((fun x ↦ Q (ξ ω) x) '' S))
    (hMVP : IsMVPOptimal S w ξ Q xBar) :
    expectedValueProblemVal S w ξ Q ≤ waitAndSeeVal S w (fun ω ↦ Q (ξ ω)) ∧
      waitAndSeeVal S w (fun ω ↦ Q (ξ ω)) ≤ recourseOptVal S w (fun ω ↦ Q (ξ ω)) ∧
      recourseOptVal S w (fun ω ↦ Q (ξ ω)) ≤ eevVal w ξ Q xBar := by
  have hNe : S.Nonempty := ⟨xBar, hMVP.mem⟩
  have hEVP_WS : expectedValueProblemVal S w ξ Q ≤ waitAndSeeVal S w (fun ω ↦ Q (ξ ω)) :=
    expectedValueProblemVal_le_waitAndSeeVal_of_convexOn_inf hw hξ hConv
  have hWS_RP : waitAndSeeVal S w (fun ω ↦ Q (ξ ω)) ≤ recourseOptVal S w (fun ω ↦ Q (ξ ω)) :=
    waitAndSeeVal_le_recourseOptVal hNe hw.nonneg hBdd
  have hRP_EEV : recourseOptVal S w (fun ω ↦ Q (ξ ω)) ≤ eevVal w ξ Q xBar :=
    recourseOptVal_le_eevVal hMVP.mem (bddBelow_recourseObjective hw.nonneg hBdd)
  exact ⟨hEVP_WS, hWS_RP, hRP_EEV⟩

/-- **Birge--Louveaux inequality chain** under joint convexity of `Q` on `U ×ˢ S`:
`expectedValueProblemVal ≤ waitAndSeeVal ≤ recourseOptVal ≤ eevVal`. -/
theorem birge_louveaux_chain [Fintype Ω] [AddCommGroup Ξ] [Module ℝ Ξ]
    [AddCommGroup X] [Module ℝ X] {S : Set X} {U : Set Ξ} {w : Ω → ℝ} {ξ : Ω → Ξ}
    {Q : Ξ → X → ℝ} {xBar : X} (hw : IsProbWeights w) (hξ : ∀ ω : Ω, ξ ω ∈ U)
    (hQ : ConvexOn ℝ (U ×ˢ S) (fun p : Ξ × X ↦ Q p.1 p.2))
    (hBdd : ∀ u ∈ U, BddBelow ((fun x ↦ Q u x) '' S))
    (hMVP : IsMVPOptimal S w ξ Q xBar) :
    expectedValueProblemVal S w ξ Q ≤ waitAndSeeVal S w (fun ω ↦ Q (ξ ω)) ∧
      waitAndSeeVal S w (fun ω ↦ Q (ξ ω)) ≤ recourseOptVal S w (fun ω ↦ Q (ξ ω)) ∧
      recourseOptVal S w (fun ω ↦ Q (ξ ω)) ≤ eevVal w ξ Q xBar :=
  birge_louveaux_chain_of_convexOn_inf hw hξ
    (convexOn_waitAndSee_inf ⟨xBar, hMVP.mem⟩ hQ hBdd)
    (fun ω ↦ hBdd (ξ ω) (hξ ω)) hMVP

/-- Collapse of the Birge--Louveaux chain for additively separable linear scenario dependence
`Q u x = f x + L u`: all four values coincide and both `evpi` and `vss` vanish. -/
theorem birge_louveaux_eq_of_add_linear [Fintype Ω] [AddCommMonoid Ξ] [Module ℝ Ξ]
    {S : Set X} {w : Ω → ℝ} {ξ : Ω → Ξ} (f : X → ℝ) (L : Ξ →ₗ[ℝ] ℝ) {xBar : X}
    (hw : IsProbWeights w) (hBdd : BddBelow (f '' S))
    (hMVP : IsMVPOptimal S w ξ (fun u x ↦ f x + L u) xBar) :
    let Q : Ξ → X → ℝ := fun u x ↦ f x + L u
    expectedValueProblemVal S w ξ Q = waitAndSeeVal S w (fun ω ↦ Q (ξ ω)) ∧
      waitAndSeeVal S w (fun ω ↦ Q (ξ ω)) = recourseOptVal S w (fun ω ↦ Q (ξ ω)) ∧
      recourseOptVal S w (fun ω ↦ Q (ξ ω)) = eevVal w ξ Q xBar ∧
      evpi S w (fun ω ↦ Q (ξ ω)) = 0 ∧
      vss S w ξ Q xBar = 0 := by
  intro Q
  have hNe : S.Nonempty := ⟨xBar, hMVP.mem⟩
  have hExpL : ∑ ω : Ω, w ω * L (ξ ω) = L (scenarioExpectation w ξ) := by
    rw [scenarioExpectation_apply, map_sum]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [map_smul, smul_eq_mul]
  have hObjEq : ∀ x : X,
      recourseObjective w (fun ω ↦ Q (ξ ω)) x = mvpObjective w ξ Q x := by
    intro x
    simp only [recourseObjective_apply, mvpObjective_apply, Q, mul_add, Finset.sum_add_distrib,
      ← Finset.sum_mul, hw.sum_eq_one, one_mul, hExpL]
  have hRP_eq_EVP :
      recourseOptVal S w (fun ω ↦ Q (ξ ω)) = expectedValueProblemVal S w ξ Q := by
    have hFun : recourseObjective w (fun ω ↦ Q (ξ ω)) = mvpObjective w ξ Q := funext hObjEq
    rw [recourseOptVal_apply, expectedValueProblemVal_apply, hFun]
  have hInfShift : ∀ c : ℝ, sInf ((fun x ↦ f x + c) '' S) = sInf (f '' S) + c := by
    intro c
    refine le_antisymm ?_ ?_
    · have hBddC : BddBelow ((fun x ↦ f x + c) '' S) := by
        obtain ⟨m, hm⟩ := hBdd
        exact ⟨m + c, by rintro _ ⟨x, hx, rfl⟩; linarith [hm ⟨x, hx, rfl⟩]⟩
      rw [← sub_le_iff_le_add]
      refine le_csInf (hNe.image f) ?_
      rintro _ ⟨x, hx, rfl⟩
      linarith [csInf_le hBddC ⟨x, hx, rfl⟩]
    · refine le_csInf (hNe.image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      linarith [csInf_le hBdd ⟨x, hx, rfl⟩]
  have hF_min : IsMinOn f S xBar := by
    rw [isMinOn_iff]
    intro x hx
    have h := isMinOn_iff.mp hMVP.isMinOn x hx
    simp only [mvpObjective_apply] at h
    dsimp [Q] at h
    linarith
  have hInfF : sInf (f '' S) = f xBar := sInf_eq_value_of_isMinOn hF_min hMVP.mem
  have hEVP_val : expectedValueProblemVal S w ξ Q = f xBar + L (scenarioExpectation w ξ) :=
    expectedValueProblemVal_eq_of_isMVPOptimal hMVP
  have hWS_val : waitAndSeeVal S w (fun ω ↦ Q (ξ ω)) = f xBar + L (scenarioExpectation w ξ) := by
    rw [waitAndSeeVal_apply]
    have hSum : ∑ ω : Ω, w ω * sInf ((fun x ↦ Q (ξ ω) x) '' S) =
        ∑ ω : Ω, w ω * (f xBar + L (ξ ω)) := by
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      dsimp [Q]
      rw [hInfShift (L (ξ ω)), hInfF]
    rw [hSum]
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw.sum_eq_one, one_mul, hExpL]
  have hEEV_val : eevVal w ξ Q xBar = f xBar + L (scenarioExpectation w ξ) := by
    rw [eevVal_def, hObjEq xBar, mvpObjective_apply]
  have hRP_val : recourseOptVal S w (fun ω ↦ Q (ξ ω)) = f xBar + L (scenarioExpectation w ξ) :=
    hRP_eq_EVP.trans hEVP_val
  refine ⟨hEVP_val.trans hWS_val.symm, hWS_val.trans hRP_val.symm, hRP_val.trans hEEV_val.symm,
    ?_, ?_⟩
  · rw [evpi_apply, hRP_val, hWS_val, sub_self]
  · rw [vss_apply, hEEV_val, hRP_val, sub_self]

end MVPAndVSSLemmas

end MVPAndVSS

/-! ### 5. Nontrivial strict Birge--Louveaux and zero-VSS witnesses -/

section Witnesses

private lemma convexOn_strictWitnessQ (S : Set ℝ) (hS : Convex ℝ S) :
    ConvexOn ℝ (Set.univ ×ˢ S)
      (fun p : ℝ × ℝ ↦ p.1 ^ 2 + 4 * max (p.1 - p.2) 0 + max (p.2 - p.1) 0) := by
  refine ⟨convex_univ.prod hS, fun ⟨u₁, x₁⟩ _ ⟨u₂, x₂⟩ _ a b ha hb hab ↦ ?_⟩
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  have hSq : (a * u₁ + b * u₂) ^ 2 ≤ a * u₁ ^ 2 + b * u₂ ^ 2 := by
    have hDiff : a * u₁ ^ 2 + b * u₂ ^ 2 - (a * u₁ + b * u₂) ^ 2 = a * b * (u₁ - u₂) ^ 2 := by
      rw [← one_mul (a * u₁ ^ 2 + b * u₂ ^ 2), ← hab]
      ring
    nlinarith [mul_nonneg ha hb, sq_nonneg (u₁ - u₂)]
  have hMax1 : max ((a * u₁ + b * u₂) - (a * x₁ + b * x₂)) 0 ≤
      a * max (u₁ - x₁) 0 + b * max (u₂ - x₂) 0 :=
    max_le
      (by nlinarith [le_max_left (u₁ - x₁) 0, le_max_left (u₂ - x₂) 0])
      (by nlinarith [le_max_right (u₁ - x₁) 0, le_max_right (u₂ - x₂) 0])
  have hMax2 : max ((a * x₁ + b * x₂) - (a * u₁ + b * u₂)) 0 ≤
      a * max (x₁ - u₁) 0 + b * max (x₂ - u₂) 0 :=
    max_le
      (by nlinarith [le_max_left (x₁ - u₁) 0, le_max_left (x₂ - u₂) 0])
      (by nlinarith [le_max_right (x₁ - u₁) 0, le_max_right (x₂ - u₂) 0])
  linarith

/-- Explicit two-scenario uniform-weight witness on `S = Set.Icc (0 : ℝ) 10` satisfying every
hypothesis of `birge_louveaux_chain` with strict inequalities
`expectedValueProblemVal < waitAndSeeVal < recourseOptVal < eevVal` (`25 < 34 < 37 < 83 / 2`,
so `0 < evpi` and `0 < vss`). -/
theorem exists_strict_birge_louveaux_chain :
    let S : Set ℝ := Set.Icc (0 : ℝ) 10
    let w : Fin 2 → ℝ := uniformWeights (Fin 2)
    let ξ : Fin 2 → ℝ := fun ω ↦ if ω = 0 then 2 else 8
    let Q : ℝ → ℝ → ℝ := fun u x ↦ u ^ 2 + 4 * max (u - x) 0 + max (x - u) 0
    let xBar : ℝ := 5
    IsProbWeights w ∧
      Convex ℝ S ∧
      ConvexOn ℝ (Set.univ ×ˢ S) (fun p : ℝ × ℝ ↦ Q p.1 p.2) ∧
      IsMVPOptimal S w ξ Q xBar ∧
      expectedValueProblemVal S w ξ Q < waitAndSeeVal S w (fun ω ↦ Q (ξ ω)) ∧
      waitAndSeeVal S w (fun ω ↦ Q (ξ ω)) < recourseOptVal S w (fun ω ↦ Q (ξ ω)) ∧
      recourseOptVal S w (fun ω ↦ Q (ξ ω)) < eevVal w ξ Q xBar ∧
      0 < evpi S w (fun ω ↦ Q (ξ ω)) ∧
      0 < vss S w ξ Q xBar := by
  intro S w ξ Q xBar
  have hw : IsProbWeights w := isProbWeights_uniformWeights (Fin 2)
  have hS : Convex ℝ S := convex_Icc (0 : ℝ) 10
  have hQ : ConvexOn ℝ (Set.univ ×ˢ S) (fun p : ℝ × ℝ ↦ Q p.1 p.2) :=
    convexOn_strictWitnessQ S hS
  have hExp : scenarioExpectation w ξ = 5 := by
    rw [scenarioExpectation_apply, Fin.sum_univ_two]
    norm_num [w, uniformWeights_apply, ξ]
  have hMVP : IsMVPOptimal S w ξ Q xBar := by
    refine ⟨⟨by norm_num, by norm_num⟩, isMinOn_iff.mpr fun x _ ↦ ?_⟩
    simp only [mvpObjective_apply, hExp, Q, xBar]
    norm_num
    linarith [le_max_right (5 - x) 0, le_max_right (x - 5) 0]
  have hEVP : expectedValueProblemVal S w ξ Q = 25 := by
    rw [expectedValueProblemVal_eq_of_isMVPOptimal hMVP, mvpObjective_apply, hExp]
    norm_num [Q, xBar]
  have hWS0 : sInf ((fun x ↦ Q (ξ 0) x) '' S) = 4 := by
    have hMin0 : IsMinOn (fun x ↦ Q (ξ 0) x) S 2 := by
      rw [isMinOn_iff]
      intro x _
      simp only [ξ, Q]
      norm_num
      linarith [le_max_right (2 - x) 0, le_max_right (x - 2) 0]
    exact (sInf_eq_value_of_isMinOn hMin0 ⟨by norm_num, by norm_num⟩).trans (by norm_num [ξ, Q])
  have hWS1 : sInf ((fun x ↦ Q (ξ 1) x) '' S) = 64 := by
    have hMin1 : IsMinOn (fun x ↦ Q (ξ 1) x) S 8 := by
      rw [isMinOn_iff]
      intro x _
      simp only [ξ, Q]
      norm_num
      linarith [le_max_right (8 - x) 0, le_max_right (x - 8) 0]
    exact (sInf_eq_value_of_isMinOn hMin1 ⟨by norm_num, by norm_num⟩).trans (by norm_num [ξ, Q])
  have hWS : waitAndSeeVal S w (fun ω ↦ Q (ξ ω)) = 34 := by
    rw [waitAndSeeVal_apply, Fin.sum_univ_two, hWS0, hWS1]
    norm_num [w, uniformWeights_apply]
  have hMinRP : IsMinOn (recourseObjective w (fun ω ↦ Q (ξ ω))) S 8 := by
    rw [isMinOn_iff]
    intro x _
    simp only [recourseObjective_apply, Fin.sum_univ_two, w, uniformWeights_apply, Fintype.card_fin,
      ξ, Q]
    norm_num
    rcases le_total x 2 with hx2 | hx2 <;> rcases le_total x 8 with hx8 | hx8
    · rw [max_eq_left (by linarith), max_eq_right (by linarith),
        max_eq_left (by linarith), max_eq_right (by linarith)]
      linarith
    · exfalso; linarith
    · rw [max_eq_right (by linarith), max_eq_left (by linarith),
        max_eq_left (by linarith), max_eq_right (by linarith)]
      linarith
    · rw [max_eq_right (by linarith), max_eq_left (by linarith),
        max_eq_right (by linarith), max_eq_left (by linarith)]
      linarith
  have hRP : recourseOptVal S w (fun ω ↦ Q (ξ ω)) = 37 := by
    rw [recourseOptVal_eq_of_isMinOn hMinRP ⟨by norm_num, by norm_num⟩]
    simp only [recourseObjective_apply, Fin.sum_univ_two, w, uniformWeights_apply, Fintype.card_fin,
      ξ, Q]
    norm_num
  have hEEV : eevVal w ξ Q xBar = 83 / 2 := by
    simp only [eevVal_apply, Fin.sum_univ_two, w, uniformWeights_apply, Fintype.card_fin, ξ, Q,
      xBar]
    norm_num
  refine ⟨hw, hS, hQ, hMVP, by linarith, by linarith, by linarith, ?_, ?_⟩
  · rw [evpi_apply]
    linarith
  · rw [vss_apply]
    linarith

/-- Explicit two-scenario affine-in-`ξ` recourse witness on `S = Set.Icc (0 : ℝ) 10` where the
Birge--Louveaux chain collapses to equality (`expectedValueProblemVal = waitAndSeeVal =
recourseOptVal = eevVal = 15`) and `vss = 0`. -/
theorem exists_zero_vss_affine_recourse :
    let S : Set ℝ := Set.Icc (0 : ℝ) 10
    let w : Fin 2 → ℝ := uniformWeights (Fin 2)
    let ξ : Fin 2 → ℝ := fun ω ↦ if ω = 0 then 2 else 8
    let Q : ℝ → ℝ → ℝ := fun u x ↦ (x - 2) ^ 2 + 3 * u
    let xBar : ℝ := 2
    IsProbWeights w ∧
      IsMVPOptimal S w ξ Q xBar ∧
      expectedValueProblemVal S w ξ Q = waitAndSeeVal S w (fun ω ↦ Q (ξ ω)) ∧
      waitAndSeeVal S w (fun ω ↦ Q (ξ ω)) = recourseOptVal S w (fun ω ↦ Q (ξ ω)) ∧
      recourseOptVal S w (fun ω ↦ Q (ξ ω)) = eevVal w ξ Q xBar ∧
      vss S w ξ Q xBar = 0 := by
  intro S w ξ Q xBar
  have hw : IsProbWeights w := isProbWeights_uniformWeights (Fin 2)
  have hExp : scenarioExpectation w ξ = 5 := by
    rw [scenarioExpectation_apply, Fin.sum_univ_two]
    norm_num [w, uniformWeights_apply, ξ]
  have hMVP : IsMVPOptimal S w ξ Q xBar := by
    refine ⟨⟨by norm_num, by norm_num⟩, isMinOn_iff.mpr fun x _ ↦ ?_⟩
    simp only [mvpObjective_apply, hExp, Q, xBar]
    nlinarith [sq_nonneg (x - 2)]
  have hBddF : BddBelow ((fun x : ℝ ↦ (x - 2) ^ 2) '' S) :=
    ⟨0, by rintro _ ⟨x, _, rfl⟩; exact sq_nonneg (x - 2)⟩
  let L : ℝ →ₗ[ℝ] ℝ := 3 • LinearMap.id
  have hQEq : (fun u x : ℝ ↦ (x - 2) ^ 2 + L u) = Q := by
    ext u x
    simp [L, Q]
  have hMVP' : IsMVPOptimal S w ξ (fun u x ↦ (x - 2) ^ 2 + L u) xBar := by
    rwa [hQEq]
  have hEq := birge_louveaux_eq_of_add_linear (S := S) (w := w) (ξ := ξ)
    (fun x : ℝ ↦ (x - 2) ^ 2) L hw hBddF hMVP'
  rw [hQEq] at hEq
  exact ⟨hw, hMVP, hEq.1, hEq.2.1, hEq.2.2.1, hEq.2.2.2.2⟩

end Witnesses

end Optimization
