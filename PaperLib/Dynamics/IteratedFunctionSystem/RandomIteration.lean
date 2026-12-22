module

public import PaperLib.Dynamics.IteratedFunctionSystem.Hutchinson
public import Mathlib.Data.Stream.Defs
public import Mathlib.Probability.ProductMeasure
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Complete
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Moment

/-!
# Random Iteration of Iterated Function Systems and Monge–Kantorovich Duality

This module develops the measure-theoretic and topological foundations of iterated function systems
driven by random parameter laws:
1. **Real Monge–Kantorovich duality and compact Wasserstein bridge**: Lipschitz integrability, the
   real supremum formula `Dynamics.wassersteinOne_dist_eq_sSup_abs`, dual upper and lower bounds,
   `Dynamics.homeomorphWassersteinOneOfCompact`, and `Dynamics.mongeKantorovichDist`.
2. **Transfer and Markov operators and Mendivil's theorem**: `Dynamics.iifsTransferOp`,
   `Dynamics.iifsMarkovOp`, Markov–transfer duality, `Dynamics.IsContractiveOnAverageWith`, and
   `Dynamics.mendivilHutchinsonMeasure` with geometric convergence.
3. **Weakly hyperbolic (diameter-diminishing) systems**: `Dynamics.iifsCylinderPrefix`,
   `Dynamics.IsDiameterDiminishing`, `Dynamics.ajsCodingMap`, `Dynamics.ajsAttractor`, and
   `Dynamics.ajsHutchinsonMeasure` (Arbieto–Junqueira–Santiago 2016).

## Main declarations

- `Dynamics.wassersteinOne_dist_eq_sSup_abs`, `Dynamics.abs_integral_sub_le_wassersteinOne_dist`,
  `Dynamics.wassersteinOne_dist_le_of_forall_lipschitzWith_one`,
  `Dynamics.equivWassersteinOneOfCompact`, `Dynamics.homeomorphWassersteinOneOfCompact`,
  `Dynamics.mongeKantorovichDist`, `Dynamics.mongeKantorovichDist_eq_sSup_abs`
- `Dynamics.iifsTransferOp`, `Dynamics.iifsMarkovOp`, `Dynamics.IsContractiveOnAverageWith`,
  `Dynamics.mendivilHutchinsonMeasure`
- `Dynamics.iifsCylinderPrefix`, `Dynamics.IsDiameterDiminishing`, `Dynamics.ajsCodingMap`,
  `Dynamics.ajsAttractor`, `Dynamics.ajsHutchinsonMeasure`

## Source correspondence

- `sec:ifs-random-iteration`: module overview
- `prop:wasserstein-one-mk-dual`: `Dynamics.integrable_of_lipschitzWith_wassersteinOne`,
  `Dynamics.wassersteinOne_dist_eq_sSup_abs`, `Dynamics.abs_integral_sub_le_wassersteinOne_dist`,
  `Dynamics.wassersteinOne_dist_le_of_forall_lipschitzWith_one`
- `thm:compact-prob-wasserstein-homeo`: `Dynamics.hasFiniteMoment_of_compactSpace`,
  `Dynamics.equivWassersteinOneOfCompact`, `Dynamics.homeomorphWassersteinOneOfCompact`,
  `Dynamics.mongeKantorovichDist`, `Dynamics.mongeKantorovichDist_eq_sSup_abs`,
  `Dynamics.tendsto_probabilityMeasure_iff_mongeKantorovichDist_tendsto_zero`
- `def:iifs-transfer-markov`: `Dynamics.iifsTransferOp`, `Dynamics.iifsMarkovOp`,
  `Dynamics.IsContractiveOnAverageWith`
- `lem:iifs-markov-transfer-duality`: `Dynamics.measurable_uncurry_of_continuous`,
  `Dynamics.integral_iifsMarkovOp_boundedContinuousFunction`,
  `Dynamics.integral_iifsMarkovOp_continuousMap`, `Dynamics.continuous_iifsTransferOp`,
  `Dynamics.continuous_iifsMarkovOp`
- `lem:contractive-on-average-of-lipschitz`: `Dynamics.isContractiveOnAverageWith_of_dist_le`,
  `Dynamics.isContractiveOnAverageWith_of_lipschitzWith`
- `thm:mendivil-hutchinson-measure`: `Dynamics.lipschitzWith_iifsTransferOp`,
  `Dynamics.mongeKantorovichDist_iifsMarkovOp_le`, `Dynamics.iifsWassersteinOp`,
  `Dynamics.contractingWith_iifsWassersteinOp`, `Dynamics.mendivilHutchinsonMeasure`,
  `Dynamics.iifsMarkovOp_mendivilHutchinsonMeasure`,
  `Dynamics.eq_mendivilHutchinsonMeasure_of_iifsMarkovOp_eq`,
  `Dynamics.mongeKantorovichDist_iterate_mendivilHutchinsonMeasure_le`,
  `Dynamics.tendsto_iterate_iifsMarkovOp_mendivilHutchinsonMeasure`
- `def:iifs-diameter-diminishing`: `Dynamics.seqCons`, `Dynamics.iifsCylinderPrefix`,
  `Dynamics.IsDiameterDiminishing`
- `lem:hyperbolic-implies-diameter-diminishing`:
  `Dynamics.IsHyperbolicIFSWith.isDiameterDiminishing`
- `prop:ajs-coding-map`: `Dynamics.ajsCodingMap`,
  `Dynamics.dist_iifsCylinderPrefix_ajsCodingMap_le`,
  `Dynamics.tendsto_iifsCylinderPrefix_ajsCodingMap`, `Dynamics.ajsCodingMap_seqCons`,
  `Dynamics.ajsCodingMap_cons`, `Dynamics.continuous_ajsCodingMap`
- `thm:ajs-attractor`: `Dynamics.ajsAttractor`, `Dynamics.iUnion_image_ajsAttractor`,
  `Dynamics.closedHutchinsonOp`, `Dynamics.closedHutchinsonOp_ajsAttractor`,
  `Dynamics.eq_ajsAttractor_of_closedHutchinsonOp_eq`,
  `Dynamics.existsUnique_fixedPoint_closedHutchinsonOp`
- `thm:ajs-hutchinson-measure`: `Dynamics.infinitePi_const_prod_map_seqCons`,
  `Dynamics.ajsHutchinsonMeasure`, `Dynamics.iifsMarkovOp_ajsHutchinsonMeasure`,
  `Dynamics.integral_iterate_succ_iifsMarkovOp`,
  `Dynamics.tendsto_iterate_iifsMarkovOp_ajsHutchinsonMeasure`,
  `Dynamics.eq_ajsHutchinsonMeasure_of_iifsMarkovOp_eq`,
  `Dynamics.support_ajsHutchinsonMeasure`

## References

* Elismar R. Oliveira, *The Hutchinson-Barnsley theory for generalized iterated function systems
  by means of infinite iterated function systems*, arXiv:2204.00373 (2022) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open BoundedContinuousFunction Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Dynamics

/-! ### Part 1: Monge–Kantorovich Dual Formula and Compact Probability Space Bridge -/

section WassersteinOneDual

/-- Every $K$-Lipschitz real-valued function on a pseudometric Borel space is Bochner integrable
against any law in `TauCeti.WassersteinSpace 1 X`. -/
theorem integrable_of_lipschitzWith_wassersteinOne {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : TauCeti.WassersteinSpace 1 X) {K : ℝ≥0}
    {f : X → ℝ} (hf : LipschitzWith K f) :
    Integrable f ((μ : ProbabilityMeasure X) : Measure X) :=
  μ.hasFiniteMoment.integrable_of_lipschitzWith hf

/-- The set of absolute expectation differences over $1$-Lipschitz test functions is nonempty. -/
theorem nonempty_lipschitzWith_one_abs_integral_sub {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] (μ ν : Measure X) :
    {r : ℝ | ∃ f : X → ℝ, LipschitzWith 1 f ∧ r = |∫ x, f x ∂μ - ∫ x, f x ∂ν|}.Nonempty :=
  ⟨0, fun _ ↦ 0, (LipschitzWith.const 0).weaken zero_le_one, by simp⟩

variable {X : Type*} [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

private lemma abs_integral_sub_le_wassersteinOne_dist_of_one
    (μ ν : TauCeti.WassersteinSpace 1 X) {f : X → ℝ} (hf : LipschitzWith 1 f) :
    |∫ x, f x ∂((μ : ProbabilityMeasure X) : Measure X) -
        ∫ x, f x ∂((ν : ProbabilityMeasure X) : Measure X)| ≤ dist μ ν := by
  have hμ := integrable_of_lipschitzWith_wassersteinOne μ hf
  have hν := integrable_of_lipschitzWith_wassersteinOne ν hf
  have hfin := TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist μ ν
  have hpos := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hf hμ hν
  have hneg := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hf.neg hμ.neg hν.neg
  simp only [Pi.neg_apply, integral_neg] at hneg
  have hneg' : ENNReal.ofReal (-(∫ x, f x ∂((μ : ProbabilityMeasure X) : Measure X) -
      ∫ x, f x ∂((ν : ProbabilityMeasure X) : Measure X))) ≤ TauCeti.wassersteinEDist 1
        ((μ : ProbabilityMeasure X) : Measure X) ((ν : ProbabilityMeasure X) : Measure X) := by
    convert hneg using 2; ring
  have habs : ENNReal.ofReal |∫ x, f x ∂((μ : ProbabilityMeasure X) : Measure X) -
      ∫ x, f x ∂((ν : ProbabilityMeasure X) : Measure X)| ≤ TauCeti.wassersteinEDist 1
        ((μ : ProbabilityMeasure X) : Measure X) ((ν : ProbabilityMeasure X) : Measure X) := by
    rcases le_total 0 (∫ x, f x ∂((μ : ProbabilityMeasure X) : Measure X) -
        ∫ x, f x ∂((ν : ProbabilityMeasure X) : Measure X)) with h | h
    · rwa [abs_of_nonneg h]
    · rwa [abs_of_nonpos h]
  rw [TauCeti.WassersteinSpace.dist_def,
    ← ENNReal.toReal_ofReal (abs_nonneg (∫ x, f x ∂((μ : ProbabilityMeasure X) : Measure X) -
      ∫ x, f x ∂((ν : ProbabilityMeasure X) : Measure X)))]
  exact ENNReal.toReal_mono hfin habs

/-- The set of absolute expectation differences over $1$-Lipschitz test functions is bounded above
on `TauCeti.WassersteinSpace 1 X`. -/
theorem bddAbove_lipschitzWith_one_abs_integral_sub (μ ν : TauCeti.WassersteinSpace 1 X) :
    BddAbove {r : ℝ | ∃ f : X → ℝ, LipschitzWith 1 f ∧
      r = |∫ x, f x ∂((μ : ProbabilityMeasure X) : Measure X) -
        ∫ x, f x ∂((ν : ProbabilityMeasure X) : Measure X)|} :=
  ⟨dist μ ν, fun _ ⟨_, hf, hr⟩ ↦ hr ▸ abs_integral_sub_le_wassersteinOne_dist_of_one μ ν hf⟩

/-- **Real Monge–Kantorovich dual formula** on `TauCeti.WassersteinSpace 1 X`. -/
theorem wassersteinOne_dist_eq_sSup_abs (μ ν : TauCeti.WassersteinSpace 1 X) :
    dist μ ν = sSup {r : ℝ | ∃ f : X → ℝ, LipschitzWith 1 f ∧
      r = |∫ x, f x ∂((μ : ProbabilityMeasure X) : Measure X) -
        ∫ x, f x ∂((ν : ProbabilityMeasure X) : Measure X)|} := by
  set S : Set ℝ := {r : ℝ | ∃ f : X → ℝ, LipschitzWith 1 f ∧
    r = |∫ x, f x ∂((μ : ProbabilityMeasure X) : Measure X) -
      ∫ x, f x ∂((ν : ProbabilityMeasure X) : Measure X)|}
  have hne := nonempty_lipschitzWith_one_abs_integral_sub
    ((μ : ProbabilityMeasure X) : Measure X) ((ν : ProbabilityMeasure X) : Measure X)
  have hbdd := bddAbove_lipschitzWith_one_abs_integral_sub μ ν
  refine le_antisymm ?_ (csSup_le hne fun _ ⟨f, hf, hr⟩ ↦
    hr ▸ abs_integral_sub_le_wassersteinOne_dist_of_one μ ν hf)
  have h0le : 0 ≤ sSup S :=
    le_csSup hbdd ⟨fun _ ↦ 0, (LipschitzWith.const 0).weaken zero_le_one, by simp⟩
  have hle : TauCeti.wassersteinEDist 1
      ((μ : ProbabilityMeasure X) : Measure X) ((ν : ProbabilityMeasure X) : Measure X) ≤
      ENNReal.ofReal (sSup S) := by
    rw [TauCeti.wassersteinEDist_one_eq_iSup μ.hasFiniteMoment ν.hasFiniteMoment]
    exact iSup₂_le fun f hf ↦ ENNReal.ofReal_le_ofReal ((le_abs_self _).trans
      (le_csSup hbdd ⟨f, hf, rfl⟩))
  rw [TauCeti.WassersteinSpace.dist_def, ← ENNReal.toReal_ofReal h0le]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hle

/-- Dual Lipschitz upper bound: $|\int f\,d\mu - \int f\,d\nu| \le K \cdot \mathrm{dist}(\mu, \nu)$
for any $K$-Lipschitz $f : X \to \mathbb{R}$. -/
theorem abs_integral_sub_le_wassersteinOne_dist (μ ν : TauCeti.WassersteinSpace 1 X) {K : ℝ≥0}
    {f : X → ℝ} (hf : LipschitzWith K f) :
    |∫ x, f x ∂((μ : ProbabilityMeasure X) : Measure X) -
        ∫ x, f x ∂((ν : ProbabilityMeasure X) : Measure X)| ≤ (K : ℝ) * dist μ ν := by
  obtain ⟨x₀⟩ : Nonempty X := (μ : ProbabilityMeasure X).nonempty
  rcases eq_or_ne K 0 with rfl | hK
  · have hconst : ∀ x : X, f x = f x₀ := fun x ↦ by simpa using hf.dist_le_mul x x₀
    simp [hconst]
  · have hKpos : 0 < (K : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hK)
    have hg : LipschitzWith 1 (fun x ↦ (K : ℝ)⁻¹ * f x) := by
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      rw [NNReal.coe_one, one_mul, Real.dist_eq, ← mul_sub, abs_mul,
        abs_of_pos (inv_pos.2 hKpos), ← Real.dist_eq]
      exact (mul_le_mul_of_nonneg_left (hf.dist_le_mul x y) (inv_nonneg.2 hKpos.le)).trans_eq
        (inv_mul_cancel_left₀ hKpos.ne' _)
    have h1 := abs_integral_sub_le_wassersteinOne_dist_of_one μ ν hg
    simp only [integral_const_mul, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hKpos)] at h1
    exact (inv_mul_le_iff₀ hKpos).1 h1

/-- Dual upper-bound criterion for `TauCeti.WassersteinSpace 1 X`. -/
theorem wassersteinOne_dist_le_of_forall_lipschitzWith_one (μ ν : TauCeti.WassersteinSpace 1 X)
    {c : ℝ}
    (h : ∀ f : X → ℝ, LipschitzWith 1 f →
      |∫ x, f x ∂((μ : ProbabilityMeasure X) : Measure X) -
        ∫ x, f x ∂((ν : ProbabilityMeasure X) : Measure X)| ≤ c) :
    dist μ ν ≤ c := by
  rw [wassersteinOne_dist_eq_sSup_abs]
  exact csSup_le (nonempty_lipschitzWith_one_abs_integral_sub _ _)
    fun _ ⟨f, hf, hr⟩ ↦ hr ▸ h f hf

end WassersteinOneDual

section CompactBridge

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- On a compact metric space, every Borel probability measure has finite $p$-th moment. -/
theorem hasFiniteMoment_of_compactSpace (p : ℝ≥0∞) (μ : ProbabilityMeasure X) :
    TauCeti.HasFiniteMoment p (μ : Measure X) :=
  have : Nonempty X := μ.nonempty; TauCeti.hasFiniteMoment_of_boundedSpace (μ : Measure X)

variable (X) in
/-- Equivalence identifying `MeasureTheory.ProbabilityMeasure X` with
`TauCeti.WassersteinSpace 1 X` when $X$ is a compact metric Borel space. -/
def equivWassersteinOneOfCompact : ProbabilityMeasure X ≃ TauCeti.WassersteinSpace 1 X where
  toFun μ := TauCeti.WassersteinSpace.mk μ (hasFiniteMoment_of_compactSpace 1 μ)
  invFun μ := (μ : ProbabilityMeasure X)
  left_inv μ := TauCeti.WassersteinSpace.coe_mk μ _
  right_inv μ := TauCeti.WassersteinSpace.mk_coe μ

lemma equivWassersteinOneOfCompact_def :
    equivWassersteinOneOfCompact X =
      { toFun := fun μ ↦ TauCeti.WassersteinSpace.mk μ (hasFiniteMoment_of_compactSpace 1 μ)
        invFun := fun μ ↦ (μ : ProbabilityMeasure X)
        left_inv := fun μ ↦ TauCeti.WassersteinSpace.coe_mk μ _
        right_inv := fun μ ↦ TauCeti.WassersteinSpace.mk_coe μ } := rfl

@[simp, grind =] lemma coe_equivWassersteinOneOfCompact (μ : ProbabilityMeasure X) :
    (equivWassersteinOneOfCompact X μ : ProbabilityMeasure X) = μ :=
  TauCeti.WassersteinSpace.coe_mk μ _

@[simp, grind =] lemma equivWassersteinOneOfCompact_symm_apply (μ : TauCeti.WassersteinSpace 1 X) :
    (equivWassersteinOneOfCompact X).symm μ = (μ : ProbabilityMeasure X) := rfl

/-- Continuity of `Dynamics.equivWassersteinOneOfCompact` from the weak topology to $W_1$. -/
theorem continuous_equivWassersteinOneOfCompact : Continuous (equivWassersteinOneOfCompact X) := by
  rcases isEmpty_or_nonempty X with hX | hX
  · have : IsEmpty (ProbabilityMeasure X) := ⟨fun μ ↦ hX.false μ.nonempty.some⟩
    exact continuous_of_discreteTopology
  · obtain ⟨x₀⟩ := hX
    rw [continuous_iff_continuousAt]; intro μ
    rw [ContinuousAt,
      TauCeti.WassersteinSpace.tendsto_iff_tendsto_toProbabilityMeasure_and_lintegral
        ENNReal.one_ne_top x₀]
    simp only [coe_equivWassersteinOneOfCompact, ENNReal.toReal_one, ENNReal.rpow_one]
    refine ⟨tendsto_id, ?_⟩
    have hcont : Continuous (fun ν : ProbabilityMeasure X ↦
        ∫⁻ y, (nnDist x₀ y : ℝ≥0∞) ∂(ν : Measure X)) :=
      ProbabilityMeasure.continuous_lintegral_continuousMap
        (⟨fun y ↦ nnDist x₀ y, continuous_const.nnDist continuous_id⟩ : C(X, ℝ≥0))
    simpa only [eDist_nnDist] using hcont.tendsto μ

/-- Continuity of `(Dynamics.equivWassersteinOneOfCompact X).symm`. -/
theorem continuous_symm_equivWassersteinOneOfCompact :
    Continuous (equivWassersteinOneOfCompact X).symm :=
  TauCeti.WassersteinSpace.continuous_toProbabilityMeasure

variable (X) in
/-- Homeomorphism between `MeasureTheory.ProbabilityMeasure X` and
`TauCeti.WassersteinSpace 1 X` on a compact metric space $X$. -/
def homeomorphWassersteinOneOfCompact : ProbabilityMeasure X ≃ₜ TauCeti.WassersteinSpace 1 X where
  toEquiv := equivWassersteinOneOfCompact X
  continuous_toFun := continuous_equivWassersteinOneOfCompact
  continuous_invFun := continuous_symm_equivWassersteinOneOfCompact

lemma homeomorphWassersteinOneOfCompact_def :
    homeomorphWassersteinOneOfCompact X =
      { toEquiv := equivWassersteinOneOfCompact X
        continuous_toFun := continuous_equivWassersteinOneOfCompact
        continuous_invFun := continuous_symm_equivWassersteinOneOfCompact } := rfl

@[simp, grind =] lemma homeomorphWassersteinOneOfCompact_apply (μ : ProbabilityMeasure X) :
    homeomorphWassersteinOneOfCompact X μ = equivWassersteinOneOfCompact X μ := rfl

@[simp, grind =]
lemma homeomorphWassersteinOneOfCompact_symm_apply (μ : TauCeti.WassersteinSpace 1 X) :
    (homeomorphWassersteinOneOfCompact X).symm μ = (μ : ProbabilityMeasure X) := rfl

/-- The Monge–Kantorovich ($1$-Wasserstein) distance between Borel probability measures on a
compact metric space $X$. -/
def mongeKantorovichDist (μ ν : ProbabilityMeasure X) : ℝ :=
  dist (equivWassersteinOneOfCompact X μ) (equivWassersteinOneOfCompact X ν)

lemma mongeKantorovichDist_def (μ ν : ProbabilityMeasure X) :
    mongeKantorovichDist μ ν =
      dist (equivWassersteinOneOfCompact X μ) (equivWassersteinOneOfCompact X ν) := rfl

@[simp, grind =] lemma mongeKantorovichDist_self (μ : ProbabilityMeasure X) :
    mongeKantorovichDist μ μ = 0 := dist_self _

lemma mongeKantorovichDist_nonneg (μ ν : ProbabilityMeasure X) :
    0 ≤ mongeKantorovichDist μ ν := dist_nonneg

lemma mongeKantorovichDist_comm (μ ν : ProbabilityMeasure X) :
    mongeKantorovichDist μ ν = mongeKantorovichDist ν μ := dist_comm _ _

lemma mongeKantorovichDist_triangle (μ ν ρ : ProbabilityMeasure X) :
    mongeKantorovichDist μ ρ ≤ mongeKantorovichDist μ ν + mongeKantorovichDist ν ρ :=
  dist_triangle _ _ _

@[simp, grind =] lemma mongeKantorovichDist_eq_zero_iff {μ ν : ProbabilityMeasure X} :
    mongeKantorovichDist μ ν = 0 ↔ μ = ν := by
  rw [mongeKantorovichDist_def, dist_eq_zero, (equivWassersteinOneOfCompact X).apply_eq_iff_eq]

/-- Dual supremum formula for `Dynamics.mongeKantorovichDist`. -/
theorem mongeKantorovichDist_eq_sSup_abs (μ ν : ProbabilityMeasure X) :
    mongeKantorovichDist μ ν = sSup {r : ℝ | ∃ f : X → ℝ, LipschitzWith 1 f ∧
      r = |∫ x, f x ∂(μ : Measure X) - ∫ x, f x ∂(ν : Measure X)|} := by
  simpa [mongeKantorovichDist_def] using wassersteinOne_dist_eq_sSup_abs
    (equivWassersteinOneOfCompact X μ) (equivWassersteinOneOfCompact X ν)

/-- Dual Lipschitz upper bound for `Dynamics.mongeKantorovichDist`. -/
theorem abs_integral_sub_le_mongeKantorovichDist (μ ν : ProbabilityMeasure X) {K : ℝ≥0}
    {f : X → ℝ} (hf : LipschitzWith K f) :
    |∫ x, f x ∂(μ : Measure X) - ∫ x, f x ∂(ν : Measure X)| ≤
      (K : ℝ) * mongeKantorovichDist μ ν := by
  simpa [mongeKantorovichDist_def] using abs_integral_sub_le_wassersteinOne_dist
    (equivWassersteinOneOfCompact X μ) (equivWassersteinOneOfCompact X ν) hf

/-- Dual upper-bound criterion for `Dynamics.mongeKantorovichDist`. -/
theorem mongeKantorovichDist_le_of_forall_lipschitzWith_one (μ ν : ProbabilityMeasure X) {c : ℝ}
    (h : ∀ f : X → ℝ, LipschitzWith 1 f →
      |∫ x, f x ∂(μ : Measure X) - ∫ x, f x ∂(ν : Measure X)| ≤ c) :
    mongeKantorovichDist μ ν ≤ c := by
  refine wassersteinOne_dist_le_of_forall_lipschitzWith_one
    (equivWassersteinOneOfCompact X μ) (equivWassersteinOneOfCompact X ν) ?_
  simpa only [coe_equivWassersteinOneOfCompact] using h

/-- Weak convergence in `MeasureTheory.ProbabilityMeasure X` on a compact metric space $X$ is
equivalent to convergence to zero in `Dynamics.mongeKantorovichDist`. -/
theorem tendsto_probabilityMeasure_iff_mongeKantorovichDist_tendsto_zero
    {ι : Type*} {L : Filter ι} {μs : ι → ProbabilityMeasure X} {μ : ProbabilityMeasure X} :
    Tendsto μs L (𝓝 μ) ↔ Tendsto (fun i ↦ mongeKantorovichDist (μs i) μ) L (𝓝 0) := by
  refine ⟨fun h ↦ tendsto_iff_dist_tendsto_zero.1
      (((homeomorphWassersteinOneOfCompact X).continuous.tendsto μ).comp h), fun h ↦ ?_⟩
  simpa [Function.comp_def] using ((homeomorphWassersteinOneOfCompact X).symm.continuous.tendsto
    (equivWassersteinOneOfCompact X μ)).comp (tendsto_iff_dist_tendsto_zero.2 h)

end CompactBridge

/-! ### Part 2: Transfer and Markov Operators and Mendivil's Theorem -/

section TransferAndMarkov

/-- Transfer operator $(\mathcal{L}_{\psi, p} f)(x) = \int_\Theta f(\psi_\theta(x))\,dp(\theta)$. -/
def iifsTransferOp {Θ X : Type*} [MeasurableSpace Θ] (ψ : Θ → X → X) (p : ProbabilityMeasure Θ)
    (f : X → ℝ) (x : X) : ℝ := ∫ θ, f (ψ θ x) ∂(p : Measure Θ)

lemma iifsTransferOp_def {Θ X : Type*} [MeasurableSpace Θ] (ψ : Θ → X → X)
    (p : ProbabilityMeasure Θ) (f : X → ℝ) :
    iifsTransferOp ψ p f = fun x ↦ ∫ θ, f (ψ θ x) ∂(p : Measure Θ) := rfl

@[simp, grind =] lemma iifsTransferOp_apply {Θ X : Type*} [MeasurableSpace Θ] (ψ : Θ → X → X)
    (p : ProbabilityMeasure Θ) (f : X → ℝ) (x : X) :
    iifsTransferOp ψ p f x = ∫ θ, f (ψ θ x) ∂(p : Measure Θ) := rfl

lemma iifsTransferOp_const {Θ X : Type*} [MeasurableSpace Θ] (ψ : Θ → X → X)
    (p : ProbabilityMeasure Θ) (c : ℝ) (x : X) :
    iifsTransferOp ψ p (fun _ ↦ c) x = c := by simp

/-- Joint continuity implies joint measurability of `Function.uncurry ψ` when $\Theta$ has
measurable opens and $X$ is second-countable Borel. -/
theorem measurable_uncurry_of_continuous {Θ X : Type*} [TopologicalSpace Θ]
    [MeasurableSpace Θ] [OpensMeasurableSpace Θ]
    [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {ψ : Θ → X → X} (hcont : Continuous (Function.uncurry ψ)) :
    Measurable (Function.uncurry ψ) := hcont.measurable

/-- Markov pushforward operator $\mathcal{M}_{\psi, p}(\mu) = \Psi_*(p \otimes \mu)$. -/
def iifsMarkovOp {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X] (ψ : Θ → X → X)
    (hψ : Measurable (Function.uncurry ψ)) (p : ProbabilityMeasure Θ)
    (μ : ProbabilityMeasure X) : ProbabilityMeasure X :=
  ⟨((p : Measure Θ).prod (μ : Measure X)).map (Function.uncurry ψ),
    (Measure.isProbabilityMeasure_map_iff hψ.aemeasurable).2 inferInstance⟩

lemma iifsMarkovOp_def {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X] (ψ : Θ → X → X)
    (hψ : Measurable (Function.uncurry ψ)) (p : ProbabilityMeasure Θ)
    (μ : ProbabilityMeasure X) :
    iifsMarkovOp ψ hψ p μ =
      ⟨((p : Measure Θ).prod (μ : Measure X)).map (Function.uncurry ψ),
        (Measure.isProbabilityMeasure_map_iff hψ.aemeasurable).2 inferInstance⟩ := rfl

@[simp, grind =]
lemma coe_iifsMarkovOp {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X] (ψ : Θ → X → X)
    (hψ : Measurable (Function.uncurry ψ)) (p : ProbabilityMeasure Θ)
    (μ : ProbabilityMeasure X) :
    ((iifsMarkovOp ψ hψ p μ : ProbabilityMeasure X) : Measure X) =
      ((p : Measure Θ).prod (μ : Measure X)).map (Function.uncurry ψ) := rfl

/-- **Markov–transfer duality** for bounded continuous real-valued observables. -/
theorem integral_iifsMarkovOp_boundedContinuousFunction {Θ X : Type*} [MeasurableSpace Θ]
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] (ψ : Θ → X → X)
    (hψ : Measurable (Function.uncurry ψ)) (p : ProbabilityMeasure Θ)
    (μ : ProbabilityMeasure X) (f : X →ᵇ ℝ) :
    ∫ y, f y ∂(iifsMarkovOp ψ hψ p μ : Measure X) =
      ∫ x, iifsTransferOp ψ p f x ∂(μ : Measure X) := by
  have hf_meas : Measurable f := f.continuous.measurable
  rw [coe_iifsMarkovOp, integral_map hψ.aemeasurable hf_meas.aestronglyMeasurable]
  exact integral_prod_symm _ (.of_bound (hf_meas.comp hψ).aestronglyMeasurable ‖f‖
    (ae_of_all _ fun q ↦ f.norm_coe_le_norm (ψ q.1 q.2)))

/-- **Markov–transfer duality** for continuous real-valued functions on a compact Borel space. -/
theorem integral_iifsMarkovOp_of_continuous {Θ X : Type*} [MeasurableSpace Θ]
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] (ψ : Θ → X → X)
    (hψ : Measurable (Function.uncurry ψ)) (p : ProbabilityMeasure Θ)
    (μ : ProbabilityMeasure X) {f : X → ℝ} (hf : Continuous f) :
    ∫ y, f y ∂(iifsMarkovOp ψ hψ p μ : Measure X) =
      ∫ x, iifsTransferOp ψ p f x ∂(μ : Measure X) :=
  integral_iifsMarkovOp_boundedContinuousFunction ψ hψ p μ
    (BoundedContinuousFunction.mkOfCompact ⟨f, hf⟩)

/-- **Markov–transfer duality** for `C(X, ℝ)` on a compact Borel space. -/
theorem integral_iifsMarkovOp_continuousMap {Θ X : Type*} [MeasurableSpace Θ]
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] (ψ : Θ → X → X)
    (hψ : Measurable (Function.uncurry ψ)) (p : ProbabilityMeasure Θ)
    (μ : ProbabilityMeasure X) (f : C(X, ℝ)) :
    ∫ y, f y ∂(iifsMarkovOp ψ hψ p μ : Measure X) =
      ∫ x, iifsTransferOp ψ p f x ∂(μ : Measure X) :=
  integral_iifsMarkovOp_of_continuous ψ hψ p μ f.continuous

/-- `Dynamics.iifsTransferOp` preserves continuity on a compact metric space $X$. -/
theorem continuous_iifsTransferOp {Θ X : Type*} [TopologicalSpace Θ] [MeasurableSpace Θ]
    [OpensMeasurableSpace Θ] [MetricSpace X] [CompactSpace X] {ψ : Θ → X → X}
    (hcont : Continuous (Function.uncurry ψ)) (p : ProbabilityMeasure Θ) {f : X → ℝ}
    (hf : Continuous f) : Continuous (iifsTransferOp ψ p f) := by
  let fb : X →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ⟨f, hf⟩
  exact MeasureTheory.continuous_of_dominated
    (fun x ↦ (hf.comp (hcont.comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable)
    (fun x ↦ ae_of_all _ fun θ ↦ fb.norm_coe_le_norm (ψ θ x)) (integrable_const ‖fb‖)
    (ae_of_all _ fun θ ↦ hf.comp (hcont.comp (continuous_const.prodMk continuous_id)))

/-- Weak continuity of `Dynamics.iifsMarkovOp` when $X$ is a compact metric Borel space. -/
theorem continuous_iifsMarkovOp {Θ X : Type*} [TopologicalSpace Θ]
    [MeasurableSpace Θ] [OpensMeasurableSpace Θ] [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {ψ : Θ → X → X}
    (hcont : Continuous (Function.uncurry ψ)) (p : ProbabilityMeasure Θ) :
    Continuous (iifsMarkovOp ψ hcont.measurable p) := by
  rw [ProbabilityMeasure.continuous_iff_forall_continuousMap_continuous_integral]; intro f
  simp_rw [integral_iifsMarkovOp_continuousMap ψ hcont.measurable p _ f]
  exact ProbabilityMeasure.continuous_integral_of_compactSpace
    (⟨iifsTransferOp ψ p f, continuous_iifsTransferOp hcont p f.continuous⟩ : C(X, ℝ))

end TransferAndMarkov

section Mendivil

/-- Average contractivity with factor $r \in [0, 1)$ for a random iterated function system. -/
def IsContractiveOnAverageWith {Θ X : Type*} [MeasurableSpace Θ] [PseudoMetricSpace X]
    (r : ℝ) (ψ : Θ → X → X) (p : ProbabilityMeasure Θ) : Prop :=
  0 ≤ r ∧ r < 1 ∧ (∀ x y : X, Integrable (fun θ ↦ dist (ψ θ x) (ψ θ y)) (p : Measure Θ)) ∧
    ∀ x y : X, (∫ θ, dist (ψ θ x) (ψ θ y) ∂(p : Measure Θ)) ≤ r * dist x y

lemma isContractiveOnAverageWith_def {Θ X : Type*} [MeasurableSpace Θ] [PseudoMetricSpace X]
    (r : ℝ) (ψ : Θ → X → X) (p : ProbabilityMeasure Θ) :
    IsContractiveOnAverageWith r ψ p =
      (0 ≤ r ∧ r < 1 ∧ (∀ x y : X, Integrable (fun θ ↦ dist (ψ θ x) (ψ θ y)) (p : Measure Θ)) ∧
        ∀ x y : X, (∫ θ, dist (ψ θ x) (ψ θ y) ∂(p : Measure Θ)) ≤ r * dist x y) := rfl

@[simp, grind =]
lemma isContractiveOnAverageWith_iff {Θ X : Type*} [MeasurableSpace Θ] [PseudoMetricSpace X]
    {r : ℝ} {ψ : Θ → X → X} {p : ProbabilityMeasure Θ} :
    IsContractiveOnAverageWith r ψ p ↔
      0 ≤ r ∧ r < 1 ∧ (∀ x y : X, Integrable (fun θ ↦ dist (ψ θ x) (ψ θ y)) (p : Measure Θ)) ∧
        ∀ x y : X, (∫ θ, dist (ψ θ x) (ψ θ y) ∂(p : Measure Θ)) ≤ r * dist x y := Iff.rfl

lemma IsContractiveOnAverageWith.nonneg {Θ X : Type*} [MeasurableSpace Θ] [PseudoMetricSpace X]
    {r : ℝ} {ψ : Θ → X → X} {p : ProbabilityMeasure Θ}
    (h : IsContractiveOnAverageWith r ψ p) : 0 ≤ r := h.1

lemma IsContractiveOnAverageWith.lt_one {Θ X : Type*} [MeasurableSpace Θ] [PseudoMetricSpace X]
    {r : ℝ} {ψ : Θ → X → X} {p : ProbabilityMeasure Θ}
    (h : IsContractiveOnAverageWith r ψ p) : r < 1 := h.2.1

lemma IsContractiveOnAverageWith.integrable_dist {Θ X : Type*} [MeasurableSpace Θ]
    [PseudoMetricSpace X] {r : ℝ} {ψ : Θ → X → X} {p : ProbabilityMeasure Θ}
    (h : IsContractiveOnAverageWith r ψ p) (x y : X) :
    Integrable (fun θ ↦ dist (ψ θ x) (ψ θ y)) (p : Measure Θ) := h.2.2.1 x y

lemma IsContractiveOnAverageWith.integral_dist_le {Θ X : Type*} [MeasurableSpace Θ]
    [PseudoMetricSpace X] {r : ℝ} {ψ : Θ → X → X} {p : ProbabilityMeasure Θ}
    (h : IsContractiveOnAverageWith r ψ p) (x y : X) :
    (∫ θ, dist (ψ θ x) (ψ θ y) ∂(p : Measure Θ)) ≤ r * dist x y := h.2.2.2 x y

/-- Pointwise random Lipschitz distance bounds with $\int_\Theta L\,dp < 1$ imply
`Dynamics.IsContractiveOnAverageWith`. -/
theorem isContractiveOnAverageWith_of_dist_le {Θ X : Type*} [TopologicalSpace Θ]
    [MeasurableSpace Θ] [OpensMeasurableSpace Θ] [PseudoMetricSpace X] {ψ : Θ → X → X}
    (hcont : Continuous (Function.uncurry ψ)) {p : ProbabilityMeasure Θ} {L : Θ → ℝ}
    (hL₀ : ∀ θ, 0 ≤ L θ) (hdist : ∀ θ x y, dist (ψ θ x) (ψ θ y) ≤ L θ * dist x y)
    (hint : Integrable L (p : Measure Θ)) (hlt : (∫ θ, L θ ∂(p : Measure Θ)) < 1) :
    IsContractiveOnAverageWith (∫ θ, L θ ∂(p : Measure Θ)) ψ p := by
  have hint_dist : ∀ x y : X, Integrable (fun θ ↦ dist (ψ θ x) (ψ θ y)) (p : Measure Θ) := by
    intro x y
    have hmeas : Continuous (fun θ ↦ dist (ψ θ x) (ψ θ y)) :=
      (hcont.comp (continuous_id.prodMk continuous_const)).dist
        (hcont.comp (continuous_id.prodMk continuous_const))
    refine (hint.mul_const (dist x y)).mono' hmeas.aestronglyMeasurable
      (ae_of_all _ fun θ ↦ ?_)
    rw [Real.norm_eq_abs, abs_dist]; exact hdist θ x y
  refine ⟨integral_nonneg hL₀, hlt, hint_dist, fun x y ↦ ?_⟩
  exact (integral_mono (hint_dist x y) (hint.mul_const (dist x y)) fun θ ↦ hdist θ x y).trans_eq
    (integral_mul_const _ _)

/-- Branchwise `LipschitzWith (K θ) (ψ θ)` with $\int_\Theta K\,dp < 1$ implies
`Dynamics.IsContractiveOnAverageWith`. -/
theorem isContractiveOnAverageWith_of_lipschitzWith {Θ X : Type*} [TopologicalSpace Θ]
    [MeasurableSpace Θ] [OpensMeasurableSpace Θ] [PseudoMetricSpace X] {ψ : Θ → X → X}
    (hcont : Continuous (Function.uncurry ψ)) {p : ProbabilityMeasure Θ} {K : Θ → ℝ≥0}
    (hK : ∀ θ, LipschitzWith (K θ) (ψ θ))
    (hint : Integrable (fun θ ↦ (K θ : ℝ)) (p : Measure Θ))
    (hlt : (∫ θ, (K θ : ℝ) ∂(p : Measure Θ)) < 1) :
    IsContractiveOnAverageWith (∫ θ, (K θ : ℝ) ∂(p : Measure Θ)) ψ p :=
  isContractiveOnAverageWith_of_dist_le hcont (fun θ ↦ (K θ).coe_nonneg)
    (fun θ x y ↦ (hK θ).dist_le_mul x y) hint hlt

/-- Under `Dynamics.IsContractiveOnAverageWith r ψ p` on compact $\Theta$, the transfer operator
maps $K$-Lipschitz functions to $(r K)$-Lipschitz functions. -/
theorem lipschitzWith_iifsTransferOp {Θ X : Type*} [TopologicalSpace Θ] [CompactSpace Θ]
    [MeasurableSpace Θ] [OpensMeasurableSpace Θ] [PseudoMetricSpace X] {r : ℝ} {ψ : Θ → X → X}
    (hcont : Continuous (Function.uncurry ψ)) {p : ProbabilityMeasure Θ}
    (hc : IsContractiveOnAverageWith r ψ p) {K : ℝ≥0} {f : X → ℝ} (hf : LipschitzWith K f) :
    LipschitzWith (Real.toNNReal r * K) (iifsTransferOp ψ p f) := by
  have hint : ∀ x : X, Integrable (fun θ ↦ f (ψ θ x)) (p : Measure Θ) := fun x ↦
    (hf.continuous.comp (hcont.comp (continuous_id.prodMk continuous_const)))
      |>.integrable_of_hasCompactSupport (.of_compactSpace _)
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_mul, Real.coe_toNNReal r hc.nonneg, Real.dist_eq, iifsTransferOp_apply,
    iifsTransferOp_apply, ← integral_sub (hint x) (hint y)]
  calc |∫ θ, (f (ψ θ x) - f (ψ θ y)) ∂(p : Measure Θ)|
      ≤ ∫ θ, |f (ψ θ x) - f (ψ θ y)| ∂(p : Measure Θ) := abs_integral_le_integral_abs
    _ ≤ ∫ θ, (K : ℝ) * dist (ψ θ x) (ψ θ y) ∂(p : Measure Θ) :=
        integral_mono ((hint x).sub (hint y)).abs ((hc.integrable_dist x y).const_mul K) fun θ ↦
          by simpa only [Real.dist_eq] using hf.dist_le_mul (ψ θ x) (ψ θ y)
    _ = (K : ℝ) * ∫ θ, dist (ψ θ x) (ψ θ y) ∂(p : Measure Θ) := integral_const_mul _ _
    _ ≤ (K : ℝ) * (r * dist x y) := mul_le_mul_of_nonneg_left (hc.integral_dist_le x y) K.coe_nonneg
    _ = r * (K : ℝ) * dist x y := by ring

/-- Special case of `Dynamics.lipschitzWith_iifsTransferOp` for $1$-Lipschitz observables. -/
theorem lipschitzWith_iifsTransferOp_of_one {Θ X : Type*} [TopologicalSpace Θ] [CompactSpace Θ]
    [MeasurableSpace Θ] [OpensMeasurableSpace Θ] [PseudoMetricSpace X] {r : ℝ} {ψ : Θ → X → X}
    (hcont : Continuous (Function.uncurry ψ)) {p : ProbabilityMeasure Θ}
    (hc : IsContractiveOnAverageWith r ψ p) {f : X → ℝ} (hf : LipschitzWith 1 f) :
    LipschitzWith (Real.toNNReal r) (iifsTransferOp ψ p f) := by
  simpa using lipschitzWith_iifsTransferOp hcont hc hf

section MendivilCompact

variable {Θ X : Type*} [TopologicalSpace Θ] [MeasurableSpace Θ] [OpensMeasurableSpace Θ]
  [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The Markov operator lifted along `Dynamics.equivWassersteinOneOfCompact` to
`TauCeti.WassersteinSpace 1 X`. -/
def iifsWassersteinOp (ψ : Θ → X → X) (hcont : Continuous (Function.uncurry ψ))
    (p : ProbabilityMeasure Θ) (μ : TauCeti.WassersteinSpace 1 X) :
    TauCeti.WassersteinSpace 1 X :=
  equivWassersteinOneOfCompact X
    (iifsMarkovOp ψ hcont.measurable p ((equivWassersteinOneOfCompact X).symm μ))

lemma iifsWassersteinOp_def (ψ : Θ → X → X) (hcont : Continuous (Function.uncurry ψ))
    (p : ProbabilityMeasure Θ) (μ : TauCeti.WassersteinSpace 1 X) :
    iifsWassersteinOp ψ hcont p μ = equivWassersteinOneOfCompact X
      (iifsMarkovOp ψ hcont.measurable p ((equivWassersteinOneOfCompact X).symm μ)) := rfl

@[simp, grind =]
lemma coe_iifsWassersteinOp (ψ : Θ → X → X) (hcont : Continuous (Function.uncurry ψ))
    (p : ProbabilityMeasure Θ) (μ : TauCeti.WassersteinSpace 1 X) :
    (iifsWassersteinOp ψ hcont p μ : ProbabilityMeasure X) =
      iifsMarkovOp ψ hcont.measurable p (μ : ProbabilityMeasure X) :=
  coe_equivWassersteinOneOfCompact _

@[simp, grind =]
lemma iifsWassersteinOp_equiv (ψ : Θ → X → X) (hcont : Continuous (Function.uncurry ψ))
    (p : ProbabilityMeasure Θ) (μ : ProbabilityMeasure X) :
    iifsWassersteinOp ψ hcont p (equivWassersteinOneOfCompact X μ) =
      equivWassersteinOneOfCompact X (iifsMarkovOp ψ hcont.measurable p μ) := by
  simp [iifsWassersteinOp_def]

lemma iterate_iifsWassersteinOp_equiv (ψ : Θ → X → X) (hcont : Continuous (Function.uncurry ψ))
    (p : ProbabilityMeasure Θ) (k : ℕ) (μ : ProbabilityMeasure X) :
    (iifsWassersteinOp ψ hcont p)^[k] (equivWassersteinOneOfCompact X μ) =
      equivWassersteinOneOfCompact X ((iifsMarkovOp ψ hcont.measurable p)^[k] μ) := by
  induction k generalizing μ with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, iifsWassersteinOp_equiv, ih]

variable [CompactSpace Θ]

/-- **Mendivil's Monge–Kantorovich contraction inequality**. -/
theorem mongeKantorovichDist_iifsMarkovOp_le {r : ℝ} {ψ : Θ → X → X}
    (hcont : Continuous (Function.uncurry ψ)) {p : ProbabilityMeasure Θ}
    (hc : IsContractiveOnAverageWith r ψ p) (μ ν : ProbabilityMeasure X) :
    mongeKantorovichDist (iifsMarkovOp ψ hcont.measurable p μ)
        (iifsMarkovOp ψ hcont.measurable p ν) ≤ r * mongeKantorovichDist μ ν := by
  refine mongeKantorovichDist_le_of_forall_lipschitzWith_one _ _ fun f hf ↦ ?_
  rw [integral_iifsMarkovOp_of_continuous ψ hcont.measurable p μ hf.continuous,
    integral_iifsMarkovOp_of_continuous ψ hcont.measurable p ν hf.continuous]
  simpa only [Real.coe_toNNReal r hc.nonneg] using abs_integral_sub_le_mongeKantorovichDist μ ν
    (lipschitzWith_iifsTransferOp_of_one hcont hc hf)

/-- Under `Dynamics.IsContractiveOnAverageWith r ψ p`, `Dynamics.iifsWassersteinOp` is strictly
contracting on `TauCeti.WassersteinSpace 1 X`. -/
theorem contractingWith_iifsWassersteinOp {r : ℝ} {ψ : Θ → X → X}
    (hcont : Continuous (Function.uncurry ψ)) {p : ProbabilityMeasure Θ}
    (hc : IsContractiveOnAverageWith r ψ p) :
    ContractingWith (Real.toNNReal r) (iifsWassersteinOp ψ hcont p) := by
  refine ⟨by simpa [Real.toNNReal_lt_one] using hc.lt_one,
    LipschitzWith.of_dist_le_mul fun μ ν ↦ ?_⟩
  rw [Real.coe_toNNReal r hc.nonneg, iifsWassersteinOp_def, iifsWassersteinOp_def,
    ← mongeKantorovichDist_def, equivWassersteinOneOfCompact_symm_apply,
    equivWassersteinOneOfCompact_symm_apply]
  have hdist : mongeKantorovichDist (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure X) =
      dist μ ν := by rw [mongeKantorovichDist_def, equivWassersteinOneOfCompact_def]; simp
  rw [← hdist]; exact mongeKantorovichDist_iifsMarkovOp_le hcont hc _ _

variable [Nonempty X]

/-- **Mendivil's stationary Hutchinson measure** (Mendivil 1998). -/
def mendivilHutchinsonMeasure {r : ℝ} {ψ : Θ → X → X}
    (hcont : Continuous (Function.uncurry ψ)) {p : ProbabilityMeasure Θ}
    (hc : IsContractiveOnAverageWith r ψ p) : ProbabilityMeasure X :=
  have : Nonempty (TauCeti.WassersteinSpace 1 X) :=
    ⟨equivWassersteinOneOfCompact X (MeasureTheory.diracProba (Classical.arbitrary X))⟩
  (equivWassersteinOneOfCompact X).symm
    ((contractingWith_iifsWassersteinOp hcont hc).fixedPoint (iifsWassersteinOp ψ hcont p))

lemma mendivilHutchinsonMeasure_def {r : ℝ} {ψ : Θ → X → X}
    (hcont : Continuous (Function.uncurry ψ)) {p : ProbabilityMeasure Θ}
    (hc : IsContractiveOnAverageWith r ψ p) :
    have : Nonempty (TauCeti.WassersteinSpace 1 X) :=
      ⟨equivWassersteinOneOfCompact X (MeasureTheory.diracProba (Classical.arbitrary X))⟩
    mendivilHutchinsonMeasure hcont hc = (equivWassersteinOneOfCompact X).symm
      ((contractingWith_iifsWassersteinOp hcont hc).fixedPoint (iifsWassersteinOp ψ hcont p)) :=
  rfl

/-- `Dynamics.mendivilHutchinsonMeasure` is a fixed point of `Dynamics.iifsMarkovOp`. -/
@[simp, grind =]
theorem iifsMarkovOp_mendivilHutchinsonMeasure {r : ℝ} {ψ : Θ → X → X}
    (hcont : Continuous (Function.uncurry ψ)) {p : ProbabilityMeasure Θ}
    (hc : IsContractiveOnAverageWith r ψ p) :
    iifsMarkovOp ψ hcont.measurable p (mendivilHutchinsonMeasure hcont hc) =
      mendivilHutchinsonMeasure hcont hc := by
  have : Nonempty (TauCeti.WassersteinSpace 1 X) :=
    ⟨equivWassersteinOneOfCompact X (MeasureTheory.diracProba (Classical.arbitrary X))⟩
  simpa [mendivilHutchinsonMeasure_def, iifsWassersteinOp_def] using
    congrArg (equivWassersteinOneOfCompact X).symm
      ((contractingWith_iifsWassersteinOp hcont hc).fixedPoint_isFixedPt)

/-- Uniqueness of Mendivil's stationary measure. -/
theorem eq_mendivilHutchinsonMeasure_of_iifsMarkovOp_eq {r : ℝ} {ψ : Θ → X → X}
    (hcont : Continuous (Function.uncurry ψ)) {p : ProbabilityMeasure Θ}
    (hc : IsContractiveOnAverageWith r ψ p) {μ : ProbabilityMeasure X}
    (hμ : iifsMarkovOp ψ hcont.measurable p μ = μ) :
    μ = mendivilHutchinsonMeasure hcont hc := by
  have : Nonempty (TauCeti.WassersteinSpace 1 X) := ⟨equivWassersteinOneOfCompact X μ⟩
  have hfp : Function.IsFixedPt (iifsWassersteinOp ψ hcont p)
      (equivWassersteinOneOfCompact X μ) := by
    rw [Function.IsFixedPt, iifsWassersteinOp_equiv, hμ]
  exact (equivWassersteinOneOfCompact X).symm_apply_apply μ ▸
    congrArg (equivWassersteinOneOfCompact X).symm
      ((contractingWith_iifsWassersteinOp hcont hc).fixedPoint_unique hfp)

/-- Existence and uniqueness of the invariant measure for an average-contractive system
(Mendivil 1998, Theorem 1). -/
theorem existsUnique_fixedPoint_iifsMarkovOp_of_contractiveOnAverage {r : ℝ} {ψ : Θ → X → X}
    (hcont : Continuous (Function.uncurry ψ)) {p : ProbabilityMeasure Θ}
    (hc : IsContractiveOnAverageWith r ψ p) :
    ∃! μ : ProbabilityMeasure X, iifsMarkovOp ψ hcont.measurable p μ = μ :=
  ⟨mendivilHutchinsonMeasure hcont hc, iifsMarkovOp_mendivilHutchinsonMeasure hcont hc,
    fun _ hμ ↦ eq_mendivilHutchinsonMeasure_of_iifsMarkovOp_eq hcont hc hμ⟩

/-- Geometric Monge–Kantorovich convergence rate toward `Dynamics.mendivilHutchinsonMeasure`. -/
theorem mongeKantorovichDist_iterate_mendivilHutchinsonMeasure_le {r : ℝ} {ψ : Θ → X → X}
    (hcont : Continuous (Function.uncurry ψ)) {p : ProbabilityMeasure Θ}
    (hc : IsContractiveOnAverageWith r ψ p) (ν₀ : ProbabilityMeasure X) (k : ℕ) :
    mongeKantorovichDist ((iifsMarkovOp ψ hcont.measurable p)^[k] ν₀)
        (mendivilHutchinsonMeasure hcont hc) ≤
      r ^ k * mongeKantorovichDist ν₀ (mendivilHutchinsonMeasure hcont hc) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    calc mongeKantorovichDist
          (iifsMarkovOp ψ hcont.measurable p ((iifsMarkovOp ψ hcont.measurable p)^[k] ν₀))
          (mendivilHutchinsonMeasure hcont hc)
        = mongeKantorovichDist
          (iifsMarkovOp ψ hcont.measurable p ((iifsMarkovOp ψ hcont.measurable p)^[k] ν₀))
          (iifsMarkovOp ψ hcont.measurable p (mendivilHutchinsonMeasure hcont hc)) := by
          rw [iifsMarkovOp_mendivilHutchinsonMeasure]
      _ ≤ r * mongeKantorovichDist ((iifsMarkovOp ψ hcont.measurable p)^[k] ν₀)
            (mendivilHutchinsonMeasure hcont hc) :=
          mongeKantorovichDist_iifsMarkovOp_le hcont hc _ _
      _ ≤ r * (r ^ k * mongeKantorovichDist ν₀ (mendivilHutchinsonMeasure hcont hc)) :=
          mul_le_mul_of_nonneg_left ih hc.nonneg
      _ = r ^ (k + 1) * mongeKantorovichDist ν₀ (mendivilHutchinsonMeasure hcont hc) := by ring

/-- Convergence of Markov iterates to `Dynamics.mendivilHutchinsonMeasure` in
`Dynamics.mongeKantorovichDist`. -/
theorem tendsto_mongeKantorovichDist_iterate_mendivilHutchinsonMeasure {r : ℝ} {ψ : Θ → X → X}
    (hcont : Continuous (Function.uncurry ψ)) {p : ProbabilityMeasure Θ}
    (hc : IsContractiveOnAverageWith r ψ p) (ν₀ : ProbabilityMeasure X) :
    Tendsto (fun k ↦ mongeKantorovichDist ((iifsMarkovOp ψ hcont.measurable p)^[k] ν₀)
      (mendivilHutchinsonMeasure hcont hc)) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ ↦ mongeKantorovichDist_nonneg _ _)
    (mongeKantorovichDist_iterate_mendivilHutchinsonMeasure_le hcont hc ν₀) ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc.nonneg hc.lt_one).mul_const
    (mongeKantorovichDist ν₀ (mendivilHutchinsonMeasure hcont hc))

/-- Global weak convergence of Markov iterates to `Dynamics.mendivilHutchinsonMeasure`. -/
theorem tendsto_iterate_iifsMarkovOp_mendivilHutchinsonMeasure {r : ℝ} {ψ : Θ → X → X}
    (hcont : Continuous (Function.uncurry ψ)) {p : ProbabilityMeasure Θ}
    (hc : IsContractiveOnAverageWith r ψ p) (ν₀ : ProbabilityMeasure X) :
    Tendsto (fun k ↦ (iifsMarkovOp ψ hcont.measurable p)^[k] ν₀) atTop
      (𝓝 (mendivilHutchinsonMeasure hcont hc)) :=
  tendsto_probabilityMeasure_iff_mongeKantorovichDist_tendsto_zero.2
    (tendsto_mongeKantorovichDist_iterate_mendivilHutchinsonMeasure hcont hc ν₀)

end MendivilCompact

end Mendivil

/-! ### Part 3: Weakly Hyperbolic (Diameter-Diminishing) Systems (Arbieto–Junqueira–Santiago) -/

section CylinderPrefix

/-- Prepend a head symbol $\theta : \Theta$ to an infinite sequence $\omega : \mathbb{N} \to
\Theta$. -/
def seqCons {Θ : Type*} (θ : Θ) (ω : ℕ → Θ) : ℕ → Θ
  | 0 => θ
  | n + 1 => ω n

lemma seqCons_def {Θ : Type*} (θ : Θ) (ω : ℕ → Θ) : seqCons θ ω = Stream'.cons θ ω := rfl

@[simp, grind =] lemma seqCons_zero {Θ : Type*} (θ : Θ) (ω : ℕ → Θ) : seqCons θ ω 0 = θ := rfl

@[simp, grind =]
lemma seqCons_succ {Θ : Type*} (θ : Θ) (ω : ℕ → Θ) (n : ℕ) : seqCons θ ω (n + 1) = ω n := rfl

lemma seqCons_head_tail {Θ : Type*} (ω : ℕ → Θ) :
    seqCons (ω 0) (fun n ↦ ω (n + 1)) = ω := by ext k; cases k <;> rfl

/-- Joint measurability of `(θ, ω) ↦ seqCons θ ω` into `ℕ → Θ`. -/
theorem measurable_seqCons {Θ : Type*} [MeasurableSpace Θ] :
    Measurable (fun q : Θ × (ℕ → Θ) ↦ seqCons q.1 q.2) := by
  refine measurable_pi_iff.2 fun n ↦ ?_
  cases n with
  | zero => exact measurable_fst
  | succ n => exact (measurable_pi_apply n).comp measurable_snd

/-- Backward cylinder prefix $\psi_{\omega, k} = \psi_{\omega_0} \circ \dots \circ
\psi_{\omega_k}$ along $\omega : \mathbb{N} \to \Theta$. -/
def iifsCylinderPrefix {Θ X : Type*} (ψ : Θ → X → X) (ω : ℕ → Θ) : ℕ → X → X
  | 0 => ψ (ω 0)
  | k + 1 => iifsCylinderPrefix ψ ω k ∘ ψ (ω (k + 1))

lemma iifsCylinderPrefix_def {Θ X : Type*} (ψ : Θ → X → X) (ω : ℕ → Θ) :
    iifsCylinderPrefix ψ ω = Nat.rec (ψ (ω 0)) (fun k ih ↦ ih ∘ ψ (ω (k + 1))) := by
  ext k x; induction k generalizing x with
  | zero => rfl
  | succ k ih => exact ih (ψ (ω (k + 1)) x)

@[simp, grind =] lemma iifsCylinderPrefix_zero {Θ X : Type*} (ψ : Θ → X → X) (ω : ℕ → Θ) (x : X) :
    iifsCylinderPrefix ψ ω 0 x = ψ (ω 0) x := rfl

@[simp, grind =]
lemma iifsCylinderPrefix_succ {Θ X : Type*} (ψ : Θ → X → X) (ω : ℕ → Θ) (k : ℕ) (x : X) :
    iifsCylinderPrefix ψ ω (k + 1) x = iifsCylinderPrefix ψ ω k (ψ (ω (k + 1)) x) := rfl

/-- Prepending $\theta$ via `Dynamics.seqCons` applies $\psi_\theta$ on the outside:
$\psi_{\theta\omega, k+1}(x) = \psi_\theta(\psi_{\omega, k}(x))$. -/
@[grind =]
theorem iifsCylinderPrefix_seqCons_succ {Θ X : Type*} (ψ : Θ → X → X) (θ : Θ) (ω : ℕ → Θ)
    (k : ℕ) (x : X) :
    iifsCylinderPrefix ψ (seqCons θ ω) (k + 1) x = ψ θ (iifsCylinderPrefix ψ ω k x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [iifsCylinderPrefix_succ, seqCons_succ, ih, iifsCylinderPrefix_succ]

lemma range_iifsCylinderPrefix_eq_image_univ {Θ X : Type*} (ψ : Θ → X → X) (ω : ℕ → Θ) (k : ℕ) :
    Set.range (iifsCylinderPrefix ψ ω k) = iifsCylinderPrefix ψ ω k '' Set.univ :=
  Set.image_univ.symm

lemma range_iifsCylinderPrefix_succ_subset {Θ X : Type*} (ψ : Θ → X → X) (ω : ℕ → Θ) (k : ℕ) :
    Set.range (iifsCylinderPrefix ψ ω (k + 1)) ⊆ Set.range (iifsCylinderPrefix ψ ω k) := by
  rintro _ ⟨x, rfl⟩; exact ⟨ψ (ω (k + 1)) x, rfl⟩

/-- Diameter-diminishing (weak hyperbolicity) condition of Arbieto–Junqueira–Santiago (2016). -/
def IsDiameterDiminishing {Θ X : Type*} [PseudoMetricSpace X] (ψ : Θ → X → X) : Prop :=
  ∀ ω : ℕ → Θ, Tendsto (fun k ↦ Metric.diam (Set.range (iifsCylinderPrefix ψ ω k))) atTop (𝓝 0)

lemma isDiameterDiminishing_def {Θ X : Type*} [PseudoMetricSpace X] (ψ : Θ → X → X) :
    IsDiameterDiminishing ψ =
      (∀ ω : ℕ → Θ,
        Tendsto (fun k ↦ Metric.diam (Set.range (iifsCylinderPrefix ψ ω k))) atTop (𝓝 0)) := rfl

@[simp, grind =]
lemma isDiameterDiminishing_iff {Θ X : Type*} [PseudoMetricSpace X] {ψ : Θ → X → X} :
    IsDiameterDiminishing ψ ↔
      ∀ ω : ℕ → Θ,
        Tendsto (fun k ↦ Metric.diam (Set.range (iifsCylinderPrefix ψ ω k))) atTop (𝓝 0) :=
  Iff.rfl

/-- Characterization of `Dynamics.IsDiameterDiminishing` via images of `Set.univ`. -/
theorem isDiameterDiminishing_iff_image_univ {Θ X : Type*} [PseudoMetricSpace X]
    {ψ : Θ → X → X} :
    IsDiameterDiminishing ψ ↔
      ∀ ω : ℕ → Θ,
        Tendsto (fun k ↦ Metric.diam (iifsCylinderPrefix ψ ω k '' Set.univ)) atTop (𝓝 0) := by
  simp_rw [Set.image_univ]; rfl

/-- For a uniformly hyperbolic family with factor $r$, $\psi_{\omega, k}$ is
$r^{k+1}$-Lipschitz. -/
theorem IsHyperbolicIFSWith.lipschitzWith_iifsCylinderPrefix {Θ X : Type*} [PseudoEMetricSpace X]
    {r : ℝ≥0} {ψ : Θ → X → X} (h : IsHyperbolicIFSWith r ψ) (ω : ℕ → Θ) (k : ℕ) :
    LipschitzWith (r ^ (k + 1)) (iifsCylinderPrefix ψ ω k) := by
  induction k with
  | zero => rw [zero_add, pow_one]; exact h.lipschitzWith (ω 0)
  | succ k ih => rw [pow_succ]; exact ih.comp (h.lipschitzWith (ω (k + 1)))

/-- Cylinder diameter bound $\mathrm{diam}(\psi_{\omega, k}(X)) \le r^{k+1}\,\mathrm{diam}(X)$. -/
theorem IsHyperbolicIFSWith.diam_range_iifsCylinderPrefix_le {Θ X : Type*} [PseudoMetricSpace X]
    [BoundedSpace X] {r : ℝ≥0} {ψ : Θ → X → X} (h : IsHyperbolicIFSWith r ψ)
    (ω : ℕ → Θ) (k : ℕ) :
    Metric.diam (Set.range (iifsCylinderPrefix ψ ω k)) ≤
      (r : ℝ) ^ (k + 1) * Metric.diam (Set.univ : Set X) := by
  refine Metric.diam_le_of_forall_dist_le (mul_nonneg (pow_nonneg r.coe_nonneg _)
    Metric.diam_nonneg) ?_
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  calc dist (iifsCylinderPrefix ψ ω k x) (iifsCylinderPrefix ψ ω k y)
      ≤ ((r ^ (k + 1) : ℝ≥0) : ℝ) * dist x y :=
        (h.lipschitzWith_iifsCylinderPrefix ω k).dist_le_mul x y
    _ ≤ (r : ℝ) ^ (k + 1) * Metric.diam (Set.univ : Set X) := by
        rw [NNReal.coe_pow]
        exact mul_le_mul_of_nonneg_left
          (Metric.dist_le_diam_of_mem (Bornology.IsBounded.all _) (mem_univ x) (mem_univ y))
          (pow_nonneg r.coe_nonneg _)

/-- Every uniformly hyperbolic family on a bounded pseudometric space is diameter-diminishing. -/
theorem IsHyperbolicIFSWith.isDiameterDiminishing {Θ X : Type*} [PseudoMetricSpace X]
    [BoundedSpace X] {r : ℝ≥0} {ψ : Θ → X → X} (h : IsHyperbolicIFSWith r ψ) :
    IsDiameterDiminishing ψ := by
  intro ω
  refine squeeze_zero (fun _ ↦ Metric.diam_nonneg) (h.diam_range_iifsCylinderPrefix_le ω) ?_
  have hpow : Tendsto (fun k : ℕ ↦ (r : ℝ) ^ (k + 1)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).2 (tendsto_pow_atTop_nhds_zero_of_lt_one r.coe_nonneg h.lt_one)
  simpa using hpow.mul_const (Metric.diam (Set.univ : Set X))

end CylinderPrefix

section CodingAndAttractor

/-- Joint continuity of $(\omega, x) \mapsto \psi_{\omega, k}(x)$ on $(\mathbb{N} \to \Theta) \times
X$. -/
theorem continuous_iifsCylinderPrefix {Θ X : Type*} [TopologicalSpace Θ] [TopologicalSpace X]
    {ψ : Θ → X → X} (hcont : Continuous (Function.uncurry ψ)) (k : ℕ) :
    Continuous (fun q : (ℕ → Θ) × X ↦ iifsCylinderPrefix ψ q.1 k q.2) := by
  induction k with
  | zero =>
    have h0 : Continuous (fun q : (ℕ → Θ) × X ↦ (q.1 0, q.2)) :=
      ((continuous_apply 0).comp continuous_fst).prodMk continuous_snd
    exact hcont.comp h0
  | succ k ih =>
    have hk : Continuous (fun q : (ℕ → Θ) × X ↦ (q.1 (k + 1), q.2)) :=
      ((continuous_apply (k + 1)).comp continuous_fst).prodMk continuous_snd
    exact ih.comp (continuous_fst.prodMk (hcont.comp hk))

section CodingMap

variable {Θ X : Type*} [TopologicalSpace Θ] [MetricSpace X] [CompactSpace X] [Nonempty X]

/-- Nested compact cylinder images $\psi_{\omega, k}(X)$ intersect in a unique point. -/
theorem existsUnique_mem_iInter_range_iifsCylinderPrefix {ψ : Θ → X → X}
    (hcont : Continuous (Function.uncurry ψ)) (hdim : IsDiameterDiminishing ψ) (ω : ℕ → Θ) :
    ∃! y : X, ∀ k : ℕ, y ∈ Set.range (iifsCylinderPrefix ψ ω k) := by
  let K : ℕ → Set X := fun k ↦ Set.range (iifsCylinderPrefix ψ ω k)
  have hK_comp : ∀ k, IsCompact (K k) := fun k ↦
    isCompact_range ((continuous_iifsCylinderPrefix hcont k).comp
      (continuous_const.prodMk continuous_id))
  obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K
    (range_iifsCylinderPrefix_succ_subset ψ ω) (fun _ ↦ Set.range_nonempty _) (hK_comp 0)
    (fun k ↦ (hK_comp k).isClosed)
  have hy_mem : ∀ k, y ∈ K k := Set.mem_iInter.1 hy
  refine ⟨y, hy_mem, fun z hz ↦ ?_⟩
  have hdist : ∀ k : ℕ, dist z y ≤ Metric.diam (K k) := fun k ↦
    Metric.dist_le_diam_of_mem (hK_comp k).isBounded (hz k) (hy_mem k)
  exact dist_le_zero.1 (le_of_tendsto_of_tendsto tendsto_const_nhds (hdim ω)
    (Eventually.of_forall hdist))

/-- **Arbieto–Junqueira–Santiago symbolic coding map** $\pi : (\mathbb{N} \to \Theta) \to X$. -/
def ajsCodingMap (ψ : Θ → X → X) (hcont : Continuous (Function.uncurry ψ))
    (hdim : IsDiameterDiminishing ψ) (ω : ℕ → Θ) : X :=
  (existsUnique_mem_iInter_range_iifsCylinderPrefix hcont hdim ω).choose

lemma ajsCodingMap_def (ψ : Θ → X → X) (hcont : Continuous (Function.uncurry ψ))
    (hdim : IsDiameterDiminishing ψ) (ω : ℕ → Θ) :
    ajsCodingMap ψ hcont hdim ω =
      (existsUnique_mem_iInter_range_iifsCylinderPrefix hcont hdim ω).choose := rfl

/-- Membership of `Dynamics.ajsCodingMap` in every cylinder image $\psi_{\omega, k}(X)$. -/
theorem ajsCodingMap_mem_range {ψ : Θ → X → X} (hcont : Continuous (Function.uncurry ψ))
    (hdim : IsDiameterDiminishing ψ) (ω : ℕ → Θ) (k : ℕ) :
    ajsCodingMap ψ hcont hdim ω ∈ Set.range (iifsCylinderPrefix ψ ω k) :=
  (existsUnique_mem_iInter_range_iifsCylinderPrefix hcont hdim ω).choose_spec.1 k

/-- Uniqueness characterization of `Dynamics.ajsCodingMap`. -/
theorem eq_ajsCodingMap_of_forall_mem_range {ψ : Θ → X → X}
    (hcont : Continuous (Function.uncurry ψ)) (hdim : IsDiameterDiminishing ψ) {ω : ℕ → Θ}
    {y : X} (hy : ∀ k : ℕ, y ∈ Set.range (iifsCylinderPrefix ψ ω k)) :
    y = ajsCodingMap ψ hcont hdim ω :=
  (existsUnique_mem_iInter_range_iifsCylinderPrefix hcont hdim ω).choose_spec.2 y hy

/-- Uniform cylinder error bound $d(\psi_{\omega, k}(x), \pi(\omega)) \le
\mathrm{diam}(\psi_{\omega, k}(X))$. -/
theorem dist_iifsCylinderPrefix_ajsCodingMap_le {ψ : Θ → X → X}
    (hcont : Continuous (Function.uncurry ψ)) (hdim : IsDiameterDiminishing ψ) (ω : ℕ → Θ)
    (k : ℕ) (x : X) :
    dist (iifsCylinderPrefix ψ ω k x) (ajsCodingMap ψ hcont hdim ω) ≤
      Metric.diam (Set.range (iifsCylinderPrefix ψ ω k)) := by
  have hcomp : IsCompact (Set.range (iifsCylinderPrefix ψ ω k)) :=
    isCompact_range ((continuous_iifsCylinderPrefix hcont k).comp
      (continuous_const.prodMk continuous_id))
  exact Metric.dist_le_diam_of_mem hcomp.isBounded ⟨x, rfl⟩
    (ajsCodingMap_mem_range hcont hdim ω k)

/-- Pointwise convergence $\psi_{\omega, k}(x) \to \pi(\omega)$ as $k \to \infty$. -/
theorem tendsto_iifsCylinderPrefix_ajsCodingMap {ψ : Θ → X → X}
    (hcont : Continuous (Function.uncurry ψ)) (hdim : IsDiameterDiminishing ψ) (ω : ℕ → Θ)
    (x : X) :
    Tendsto (fun k ↦ iifsCylinderPrefix ψ ω k x) atTop (𝓝 (ajsCodingMap ψ hcont hdim ω)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ ↦ dist_nonneg)
    (fun k ↦ dist_iifsCylinderPrefix_ajsCodingMap_le hcont hdim ω k x) (hdim ω)

/-- Shift-cons equivariance $\pi(\theta\omega) = \psi_\theta(\pi(\omega))$ via `Dynamics.seqCons`.
-/
@[simp, grind =]
theorem ajsCodingMap_seqCons {ψ : Θ → X → X} (hcont : Continuous (Function.uncurry ψ))
    (hdim : IsDiameterDiminishing ψ) (θ : Θ) (ω : ℕ → Θ) :
    ajsCodingMap ψ hcont hdim (seqCons θ ω) = ψ θ (ajsCodingMap ψ hcont hdim ω) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have h1 : Tendsto (fun k ↦ iifsCylinderPrefix ψ (seqCons θ ω) (k + 1) x₀) atTop
      (𝓝 (ajsCodingMap ψ hcont hdim (seqCons θ ω))) :=
    (tendsto_add_atTop_iff_nat 1).2
      (tendsto_iifsCylinderPrefix_ajsCodingMap hcont hdim (seqCons θ ω) x₀)
  have hψθ : Continuous (ψ θ) := hcont.comp (continuous_const.prodMk continuous_id)
  have h2 : Tendsto (fun k ↦ ψ θ (iifsCylinderPrefix ψ ω k x₀)) atTop
      (𝓝 (ψ θ (ajsCodingMap ψ hcont hdim ω))) :=
    (hψθ.tendsto _).comp (tendsto_iifsCylinderPrefix_ajsCodingMap hcont hdim ω x₀)
  simp_rw [iifsCylinderPrefix_seqCons_succ] at h1
  exact tendsto_nhds_unique h1 h2

/-- Shift-cons equivariance $\pi(\theta\omega) = \psi_\theta(\pi(\omega))$ via `Stream'.cons`. -/
theorem ajsCodingMap_cons {ψ : Θ → X → X} (hcont : Continuous (Function.uncurry ψ))
    (hdim : IsDiameterDiminishing ψ) (θ : Θ) (ω : ℕ → Θ) :
    ajsCodingMap ψ hcont hdim (Stream'.cons θ ω) = ψ θ (ajsCodingMap ψ hcont hdim ω) :=
  ajsCodingMap_seqCons hcont hdim θ ω

/-- Continuity of `Dynamics.ajsCodingMap` from $\mathbb{N} \to \Theta$ to $X$. -/
theorem continuous_ajsCodingMap {ψ : Θ → X → X} (hcont : Continuous (Function.uncurry ψ))
    (hdim : IsDiameterDiminishing ψ) :
    Continuous (ajsCodingMap ψ hcont hdim) := by
  rw [continuous_iff_continuousAt]
  intro ω; rw [Metric.continuousAt_iff']; intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨k, hk⟩ := ((hdim ω).eventually (gt_mem_nhds hε2)).exists
  set N : Set ((ℕ → Θ) × X) :=
    {q | dist (iifsCylinderPrefix ψ q.1 k q.2) (iifsCylinderPrefix ψ ω k q.2) < ε / 2}
  have hN_open : IsOpen N :=
    isOpen_lt ((continuous_iifsCylinderPrefix hcont k).dist
      ((continuous_iifsCylinderPrefix hcont k).comp (continuous_const.prodMk continuous_snd)))
      continuous_const
  have hsub : ({ω} : Set (ℕ → Θ)) ×ˢ (Set.univ : Set X) ⊆ N := by
    rintro ⟨ω', x⟩ ⟨hω', -⟩; rcases Set.mem_singleton_iff.1 hω' with rfl; simpa [N] using hε2
  obtain ⟨U, V, hU_open, -, hωU, hV_univ, hUVN⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hN_open hsub
  refine Filter.mem_of_superset (hU_open.mem_nhds (hωU (Set.mem_singleton ω))) fun ω' hω' ↦ ?_
  obtain ⟨x', hx'⟩ := ajsCodingMap_mem_range hcont hdim ω' k
  have h1 : dist (ajsCodingMap ψ hcont hdim ω') (iifsCylinderPrefix ψ ω k x') < ε / 2 := by
    rw [← hx']; exact @hUVN (ω', x') ⟨hω', hV_univ (Set.mem_univ x')⟩
  have h2 : dist (iifsCylinderPrefix ψ ω k x') (ajsCodingMap ψ hcont hdim ω) < ε / 2 :=
    (dist_iifsCylinderPrefix_ajsCodingMap_le hcont hdim ω k x').trans_lt hk
  calc dist (ajsCodingMap ψ hcont hdim ω') (ajsCodingMap ψ hcont hdim ω)
      ≤ dist (ajsCodingMap ψ hcont hdim ω') (iifsCylinderPrefix ψ ω k x') +
          dist (iifsCylinderPrefix ψ ω k x') (ajsCodingMap ψ hcont hdim ω) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

end CodingMap

section ClosedHutchinsonOp

/-- Compactness of $\bigcup_{\theta \in \Theta} \psi_\theta(K)$ for compact $K \subseteq X$. -/
theorem isCompact_iUnion_image_of_continuous {Θ X : Type*} [TopologicalSpace Θ] [CompactSpace Θ]
    [TopologicalSpace X] {ψ : Θ → X → X} (hcont : Continuous (Function.uncurry ψ)) {K : Set X}
    (hK : IsCompact K) : IsCompact (⋃ θ : Θ, ψ θ '' K) := by
  have heq : (⋃ θ : Θ, ψ θ '' K) = Function.uncurry ψ '' (Set.univ ×ˢ K) := by ext y; simp
  rw [heq]; exact (isCompact_univ.prod hK).image hcont

/-- Closure idempotence for $\bigcup_{\theta \in \Theta} \psi_\theta(K)$ on Hausdorff $X$. -/
theorem closure_iUnion_image_eq {Θ X : Type*} [TopologicalSpace Θ] [CompactSpace Θ]
    [TopologicalSpace X] [T2Space X] {ψ : Θ → X → X} (hcont : Continuous (Function.uncurry ψ))
    {K : Set X} (hK : IsCompact K) :
    closure (⋃ θ : Θ, ψ θ '' K) = ⋃ θ : Θ, ψ θ '' K :=
  (isCompact_iUnion_image_of_continuous hcont hK).isClosed.closure_eq

/-- The closed Hutchinson operator $K \mapsto \overline{\bigcup_{\theta \in \Theta} \psi_\theta(K)}$
on `TopologicalSpace.NonemptyCompacts X`. -/
def closedHutchinsonOp {Θ X : Type*} [Nonempty Θ] [TopologicalSpace X] [CompactSpace X]
    (ψ : Θ → X → X) (K : TopologicalSpace.NonemptyCompacts X) :
    TopologicalSpace.NonemptyCompacts X :=
  ⟨⟨closure (⋃ θ : Θ, ψ θ '' (K : Set X)), isClosed_closure.isCompact⟩, by
    obtain ⟨θ₀⟩ := ‹Nonempty Θ›; obtain ⟨x₀, hx₀⟩ := K.nonempty
    exact (Set.nonempty_iUnion.2 ⟨θ₀, ⟨ψ θ₀ x₀, mem_image_of_mem _ hx₀⟩⟩).closure⟩

lemma closedHutchinsonOp_def {Θ X : Type*} [Nonempty Θ] [TopologicalSpace X] [CompactSpace X]
    (ψ : Θ → X → X) (K : TopologicalSpace.NonemptyCompacts X) :
    (closedHutchinsonOp ψ K : Set X) = closure (⋃ θ : Θ, ψ θ '' (K : Set X)) := rfl

@[simp, grind =]
lemma coe_closedHutchinsonOp {Θ X : Type*} [Nonempty Θ] [TopologicalSpace X] [CompactSpace X]
    (ψ : Θ → X → X) (K : TopologicalSpace.NonemptyCompacts X) :
    (closedHutchinsonOp ψ K : Set X) = closure (⋃ θ : Θ, ψ θ '' (K : Set X)) := rfl

end ClosedHutchinsonOp

section Attractor

variable {Θ X : Type*} [TopologicalSpace Θ] [CompactSpace Θ] [Nonempty Θ]
  [MetricSpace X] [CompactSpace X] [Nonempty X]

/-- **Arbieto–Junqueira–Santiago compact attractor** $A_* = \pi(\mathbb{N} \to \Theta)$. -/
def ajsAttractor (ψ : Θ → X → X) (hcont : Continuous (Function.uncurry ψ))
    (hdim : IsDiameterDiminishing ψ) : TopologicalSpace.NonemptyCompacts X :=
  ⟨⟨Set.range (ajsCodingMap ψ hcont hdim),
    isCompact_range (continuous_ajsCodingMap hcont hdim)⟩, Set.range_nonempty _⟩

lemma ajsAttractor_def (ψ : Θ → X → X) (hcont : Continuous (Function.uncurry ψ))
    (hdim : IsDiameterDiminishing ψ) :
    ajsAttractor ψ hcont hdim =
      ⟨⟨Set.range (ajsCodingMap ψ hcont hdim),
        isCompact_range (continuous_ajsCodingMap hcont hdim)⟩, Set.range_nonempty _⟩ := rfl

@[simp, grind =] lemma coe_ajsAttractor (ψ : Θ → X → X) (hcont : Continuous (Function.uncurry ψ))
    (hdim : IsDiameterDiminishing ψ) :
    (ajsAttractor ψ hcont hdim : Set X) = Set.range (ajsCodingMap ψ hcont hdim) := rfl

/-- Exact self-covering $\bigcup_{\theta \in \Theta} \psi_\theta(A_*) = A_*$ (AJS 2016, Thm 1). -/
theorem iUnion_image_ajsAttractor {ψ : Θ → X → X} (hcont : Continuous (Function.uncurry ψ))
    (hdim : IsDiameterDiminishing ψ) :
    (⋃ θ : Θ, ψ θ '' (ajsAttractor ψ hcont hdim : Set X)) =
      (ajsAttractor ψ hcont hdim : Set X) := by
  ext y; rw [coe_ajsAttractor, Set.mem_iUnion]
  constructor
  · rintro ⟨θ, _, ⟨ω, rfl⟩, rfl⟩; exact ⟨seqCons θ ω, ajsCodingMap_seqCons hcont hdim θ ω⟩
  · rintro ⟨ω, rfl⟩
    refine ⟨ω 0, ajsCodingMap ψ hcont hdim (fun n ↦ ω (n + 1)), ⟨fun n ↦ ω (n + 1), rfl⟩, ?_⟩
    rw [← ajsCodingMap_seqCons hcont hdim (ω 0) (fun n ↦ ω (n + 1)), seqCons_head_tail]

/-- `Dynamics.ajsAttractor` is fixed by `Dynamics.closedHutchinsonOp`. -/
@[simp, grind =]
theorem closedHutchinsonOp_ajsAttractor {ψ : Θ → X → X}
    (hcont : Continuous (Function.uncurry ψ)) (hdim : IsDiameterDiminishing ψ) :
    closedHutchinsonOp ψ (ajsAttractor ψ hcont hdim) = ajsAttractor ψ hcont hdim := by
  ext y
  rw [coe_closedHutchinsonOp,
    closure_iUnion_image_eq hcont (ajsAttractor ψ hcont hdim).isCompact,
    iUnion_image_ajsAttractor hcont hdim]

/-- Uniqueness of the compact attractor (Arbieto–Junqueira–Santiago 2016, Theorem 1). -/
theorem eq_ajsAttractor_of_closedHutchinsonOp_eq {ψ : Θ → X → X}
    (hcont : Continuous (Function.uncurry ψ)) (hdim : IsDiameterDiminishing ψ)
    {K : TopologicalSpace.NonemptyCompacts X} (hK : closedHutchinsonOp ψ K = K) :
    K = ajsAttractor ψ hcont hdim := by
  have hcov : (⋃ θ : Θ, ψ θ '' (K : Set X)) = (K : Set X) := by
    have h1 := congrArg (fun S : TopologicalSpace.NonemptyCompacts X ↦ (S : Set X)) hK
    rwa [coe_closedHutchinsonOp, closure_iUnion_image_eq hcont K.isCompact] at h1
  apply TopologicalSpace.NonemptyCompacts.ext
  apply Set.Subset.antisymm
  · intro y hy
    have hex : ∀ z : (K : Set X), ∃ q : Θ × (K : Set X), z.val = ψ q.1 q.2.val := fun z ↦ by
      have hz : z.val ∈ ⋃ θ : Θ, ψ θ '' (K : Set X) := hcov.symm ▸ z.property
      obtain ⟨θ, x, hxK, hzx⟩ := Set.mem_iUnion.1 hz |>.imp fun θ hθ ↦ hθ
      exact ⟨(θ, ⟨x, hxK⟩), hzx.symm⟩
    choose step hstep using hex
    let z : ℕ → (K : Set X) := fun n ↦ (fun w ↦ (step w).2)^[n] ⟨y, hy⟩
    let ω : ℕ → Θ := fun n ↦ (step (z n)).1
    have hstep_n : ∀ n : ℕ, (z n).val = ψ (ω n) (z (n + 1)).val := fun n ↦ by
      simpa [z, ω, Function.iterate_succ_apply'] using hstep (z n)
    have hmem : ∀ k : ℕ, y ∈ Set.range (iifsCylinderPrefix ψ ω k) := by
      have hgen : ∀ k n : ℕ,
          (z n).val = iifsCylinderPrefix ψ (fun m ↦ ω (n + m)) k (z (n + k + 1)).val := by
        intro k; induction k with
        | zero => intro n; simpa using hstep_n n
        | succ k ih => intro n; rw [iifsCylinderPrefix_succ, ← add_assoc, ← hstep_n _]; exact ih n
      intro k; have h0 := hgen k 0; simp only [zero_add] at h0
      exact ⟨(z (k + 1)).val, h0.symm⟩
    rw [coe_ajsAttractor, eq_ajsCodingMap_of_forall_mem_range hcont hdim hmem]
    exact Set.mem_range_self ω
  · rintro _ ⟨ω, rfl⟩
    obtain ⟨z₀, hz₀⟩ := K.nonempty
    have hmaps : ∀ k : ℕ, ∀ ω' : ℕ → Θ, ∀ z ∈ (K : Set X),
        iifsCylinderPrefix ψ ω' k z ∈ (K : Set X) := by
      intro k; induction k with
      | zero => intro ω' z hz; rw [← hcov]; exact Set.mem_iUnion.2 ⟨ω' 0, mem_image_of_mem _ hz⟩
      | succ k ih =>
        intro ω' z hz; rw [iifsCylinderPrefix_succ]; refine ih ω' _ ?_
        rw [← hcov]; exact Set.mem_iUnion.2 ⟨ω' (k + 1), mem_image_of_mem _ hz⟩
    exact K.isCompact.isClosed.mem_of_tendsto
      (tendsto_iifsCylinderPrefix_ajsCodingMap hcont hdim ω z₀)
      (Eventually.of_forall fun k ↦ hmaps k ω z₀ hz₀)

/-- Existence and uniqueness of the fixed point of `Dynamics.closedHutchinsonOp` (AJS 2016,
Theorem 1). -/
theorem existsUnique_fixedPoint_closedHutchinsonOp {ψ : Θ → X → X}
    (hcont : Continuous (Function.uncurry ψ)) (hdim : IsDiameterDiminishing ψ) :
    ∃! K : TopologicalSpace.NonemptyCompacts X, closedHutchinsonOp ψ K = K :=
  ⟨ajsAttractor ψ hcont hdim, closedHutchinsonOp_ajsAttractor hcont hdim,
    fun _ hK ↦ eq_ajsAttractor_of_closedHutchinsonOp_eq hcont hdim hK⟩

end Attractor

section HutchinsonMeasure

/-- Prepending a coordinate via `Dynamics.seqCons` preserves
`Measure.infinitePi (fun _ ↦ μ)`. -/
theorem infinitePi_const_prod_map_seqCons {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    [IsProbabilityMeasure μ] :
    (μ.prod (Measure.infinitePi (fun _ : ℕ ↦ μ))).map
        (fun q : Θ × (ℕ → Θ) ↦ seqCons q.1 q.2) =
      Measure.infinitePi (fun _ : ℕ ↦ μ) := by
  classical
  refine Measure.eq_infinitePi (fun _ : ℕ ↦ μ) fun s t ht ↦ ?_
  rw [Measure.map_apply measurable_seqCons
    (MeasurableSet.pi s.countable_toSet fun i hi ↦ ht i hi)]
  let s' : Finset ℕ := s.preimage Nat.succ Nat.succ_injective.injOn
  let A : Set Θ := if 0 ∈ s then t 0 else Set.univ
  let B : Set (ℕ → Θ) := Set.pi s' (fun n ↦ t (n + 1))
  have hpre : (fun q : Θ × (ℕ → Θ) ↦ seqCons q.1 q.2) ⁻¹' Set.pi s t = A ×ˢ B := by
    ext ⟨θ, ω⟩
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, A, B, s',
      Finset.mem_preimage]
    constructor
    · intro h
      refine ⟨?_, fun n hn ↦ h (n + 1) hn⟩
      · by_cases h0 : 0 ∈ s
        · simpa [h0] using h 0 h0
        · simp [h0]
    · rintro ⟨hA, hB⟩ k hk
      cases k with
      | zero =>
        by_cases h0 : 0 ∈ s
        · simpa [A, h0] using hA
        · exact (h0 hk).elim
      | succ n => exact hB n hk
  rw [hpre, Measure.prod_prod,
    Measure.infinitePi_pi _ (fun n hn ↦ ht (n + 1) (by simpa [s'] using hn))]
  have hmap : s.erase 0 = s'.map ⟨Nat.succ, Nat.succ_injective⟩ := by
    ext k; cases k <;> simp [s']
  by_cases h0 : 0 ∈ s
  · have hs_eq : s = insert 0 (s.erase 0) := (Finset.insert_erase h0).symm
    have hA_eq : μ A = μ (t 0) := by simp [A, h0]
    rw [hA_eq, hs_eq, Finset.prod_insert (Finset.notMem_erase 0 s), hmap, Finset.prod_map]; rfl
  · have hs_eq : s = s.erase 0 := (Finset.erase_eq_of_notMem h0).symm
    have hA_eq : μ A = 1 := by simp [A, h0]
    rw [hA_eq, one_mul, hs_eq, hmap, Finset.prod_map]; rfl

/-- An infinite product of open-positive Borel probability measures is open-positive. -/
theorem isOpenPosMeasure_infinitePi {ι : Type*} {Ω : ι → Type*} [∀ i, TopologicalSpace (Ω i)]
    [∀ i, MeasurableSpace (Ω i)] [∀ i, OpensMeasurableSpace (Ω i)]
    (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)] [∀ i, (μ i).IsOpenPosMeasure] :
    (Measure.infinitePi μ).IsOpenPosMeasure := by
  refine ⟨fun W hW ⟨ω, hω⟩ ↦ ?_⟩
  rcases isOpen_pi_iff.mp hW ω hω with ⟨J, V, hV, hJVW⟩
  have hpos : Measure.infinitePi μ (Set.pi J V) ≠ 0 := by
    rw [Measure.infinitePi_pi _ fun i hi ↦ (hV i hi).1.measurableSet]
    exact Finset.prod_ne_zero_iff.2 fun i hi ↦
      (hV i hi).1.measure_ne_zero (μ i) ⟨ω i, (hV i hi).2⟩
  exact fun hW0 ↦ hpos (measure_mono_null hJVW hW0)

section HutchinsonMeasureCore

variable {Θ X : Type*} [TopologicalSpace Θ] [SecondCountableTopology Θ] [MeasurableSpace Θ]
  [BorelSpace Θ] [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- **Arbieto–Junqueira–Santiago Hutchinson measure** $\mu_* = \pi_*(p^{\otimes \mathbb{N}})$
(Arbieto–Junqueira–Santiago 2016, Theorem 2). -/
def ajsHutchinsonMeasure [Nonempty X] (ψ : Θ → X → X) (hcont : Continuous (Function.uncurry ψ))
    (hdim : IsDiameterDiminishing ψ) (p : ProbabilityMeasure Θ) : ProbabilityMeasure X :=
  ⟨(Measure.infinitePi (fun _ : ℕ ↦ (p : Measure Θ))).map (ajsCodingMap ψ hcont hdim),
    (Measure.isProbabilityMeasure_map_iff
      (continuous_ajsCodingMap hcont hdim).measurable.aemeasurable).2 inferInstance⟩

lemma ajsHutchinsonMeasure_def [Nonempty X] (ψ : Θ → X → X)
    (hcont : Continuous (Function.uncurry ψ)) (hdim : IsDiameterDiminishing ψ)
    (p : ProbabilityMeasure Θ) :
    ((ajsHutchinsonMeasure ψ hcont hdim p : ProbabilityMeasure X) : Measure X) =
      (Measure.infinitePi (fun _ : ℕ ↦ (p : Measure Θ))).map (ajsCodingMap ψ hcont hdim) := rfl

@[simp, grind =] lemma coe_ajsHutchinsonMeasure [Nonempty X] (ψ : Θ → X → X)
    (hcont : Continuous (Function.uncurry ψ)) (hdim : IsDiameterDiminishing ψ)
    (p : ProbabilityMeasure Θ) :
    ((ajsHutchinsonMeasure ψ hcont hdim p : ProbabilityMeasure X) : Measure X) =
      (Measure.infinitePi (fun _ : ℕ ↦ (p : Measure Θ))).map (ajsCodingMap ψ hcont hdim) := rfl

/-- `Dynamics.ajsHutchinsonMeasure` is stationary under `Dynamics.iifsMarkovOp`. -/
@[simp, grind =]
theorem iifsMarkovOp_ajsHutchinsonMeasure [Nonempty X] {ψ : Θ → X → X}
    (hcont : Continuous (Function.uncurry ψ)) (hdim : IsDiameterDiminishing ψ)
    (p : ProbabilityMeasure Θ) :
    iifsMarkovOp ψ hcont.measurable p (ajsHutchinsonMeasure ψ hcont hdim p) =
      ajsHutchinsonMeasure ψ hcont hdim p := by
  apply ProbabilityMeasure.toMeasure_injective
  set P : Measure (ℕ → Θ) := Measure.infinitePi (fun _ : ℕ ↦ (p : Measure Θ))
  set π : (ℕ → Θ) → X := ajsCodingMap ψ hcont hdim
  have hπ : Measurable π := (continuous_ajsCodingMap hcont hdim).measurable
  rw [coe_iifsMarkovOp, coe_ajsHutchinsonMeasure]
  have hprod : (p : Measure Θ).prod (P.map π) = ((p : Measure Θ).prod P).map (Prod.map id π) := by
    rw [← Measure.map_prod_map (p : Measure Θ) P measurable_id hπ, Measure.map_id]
  rw [hprod, Measure.map_map hcont.measurable (measurable_id.prodMap hπ)]
  have hcomp : Function.uncurry ψ ∘ Prod.map id π =
      π ∘ (fun q : Θ × (ℕ → Θ) ↦ seqCons q.1 q.2) := by
    ext ⟨θ, ω⟩; exact (ajsCodingMap_seqCons hcont hdim θ ω).symm
  rw [hcomp, ← Measure.map_map hπ measurable_seqCons, infinitePi_const_prod_map_seqCons]

/-- Integral representation of Markov operator iterates via backward cylinder prefixes. -/
theorem integral_iterate_succ_iifsMarkovOp {ψ : Θ → X → X}
    (hcont : Continuous (Function.uncurry ψ)) (p : ProbabilityMeasure Θ)
    (ν₀ : ProbabilityMeasure X) {f : X → ℝ} (hf : Continuous f) (k : ℕ) :
    ∫ y, f y ∂(((iifsMarkovOp ψ hcont.measurable p)^[k + 1] ν₀ : ProbabilityMeasure X) :
        Measure X) =
      ∫ x, (∫ ω, f (iifsCylinderPrefix ψ ω k x)
        ∂Measure.infinitePi (fun _ : ℕ ↦ (p : Measure Θ))) ∂(ν₀ : Measure X) := by
  set P : Measure (ℕ → Θ) := Measure.infinitePi (fun _ : ℕ ↦ (p : Measure Θ))
  induction k generalizing f with
  | zero =>
    rw [Function.iterate_one, integral_iifsMarkovOp_of_continuous ψ hcont.measurable p ν₀ hf]
    congr 1 with x
    have hev : P.map (fun ω : ℕ → Θ ↦ ω 0) = (p : Measure Θ) :=
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ (p : Measure Θ)) 0
    have hfψ : Continuous (fun θ : Θ ↦ f (ψ θ x)) :=
      hf.comp (hcont.comp (continuous_id.prodMk continuous_const))
    rw [iifsTransferOp_apply]; nth_rw 1 [← hev]
    rw [integral_map (measurable_pi_apply 0).aemeasurable hfψ.measurable.aestronglyMeasurable]
    rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',
      integral_iifsMarkovOp_of_continuous ψ hcont.measurable p _ hf,
      ih (continuous_iifsTransferOp hcont p hf)]
    congr 1 with x
    let fb : X →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ⟨f, hf⟩
    have hcont_q : Continuous (fun q : Θ × (ℕ → Θ) ↦
        f (ψ q.1 (iifsCylinderPrefix ψ q.2 k x))) :=
      hf.comp (hcont.comp (continuous_fst.prodMk
        ((continuous_iifsCylinderPrefix hcont k).comp (continuous_snd.prodMk continuous_const))))
    have hint_q : Integrable (fun q : Θ × (ℕ → Θ) ↦
        f (ψ q.1 (iifsCylinderPrefix ψ q.2 k x))) ((p : Measure Θ).prod P) :=
      .of_bound hcont_q.measurable.aestronglyMeasurable ‖fb‖
        (ae_of_all _ fun q ↦ fb.norm_coe_le_norm _)
    have hcont_ω : Continuous (fun ω : ℕ → Θ ↦ f (iifsCylinderPrefix ψ ω (k + 1) x)) :=
      hf.comp ((continuous_iifsCylinderPrefix hcont (k + 1)).comp
        (continuous_id.prodMk continuous_const))
    calc ∫ ω, iifsTransferOp ψ p f (iifsCylinderPrefix ψ ω k x) ∂P
        = ∫ ω, (∫ θ, f (ψ θ (iifsCylinderPrefix ψ ω k x)) ∂(p : Measure Θ)) ∂P := rfl
      _ = ∫ q : Θ × (ℕ → Θ), f (ψ q.1 (iifsCylinderPrefix ψ q.2 k x))
            ∂((p : Measure Θ).prod P) := (integral_prod_symm _ hint_q).symm
      _ = ∫ q : Θ × (ℕ → Θ), f (iifsCylinderPrefix ψ (seqCons q.1 q.2) (k + 1) x)
            ∂((p : Measure Θ).prod P) := by simp_rw [iifsCylinderPrefix_seqCons_succ]
      _ = ∫ ω, f (iifsCylinderPrefix ψ ω (k + 1) x)
            ∂(((p : Measure Θ).prod P).map (fun q : Θ × (ℕ → Θ) ↦ seqCons q.1 q.2)) :=
          (integral_map measurable_seqCons.aemeasurable
            hcont_ω.measurable.aestronglyMeasurable).symm
      _ = ∫ ω, f (iifsCylinderPrefix ψ ω (k + 1) x) ∂P := by rw [infinitePi_const_prod_map_seqCons]

/-- **Global weak convergence to `Dynamics.ajsHutchinsonMeasure`** (AJS 2016, Theorem 2). -/
theorem tendsto_iterate_iifsMarkovOp_ajsHutchinsonMeasure [Nonempty X] {ψ : Θ → X → X}
    (hcont : Continuous (Function.uncurry ψ)) (hdim : IsDiameterDiminishing ψ)
    (p : ProbabilityMeasure Θ) (ν₀ : ProbabilityMeasure X) :
    Tendsto (fun k ↦ (iifsMarkovOp ψ hcont.measurable p)^[k] ν₀) atTop
      (𝓝 (ajsHutchinsonMeasure ψ hcont hdim p)) := by
  rw [← tendsto_add_atTop_iff_nat 1, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  set P : Measure (ℕ → Θ) := Measure.infinitePi (fun _ : ℕ ↦ (p : Measure Θ))
  set π : (ℕ → Θ) → X := ajsCodingMap ψ hcont hdim
  have hπ_cont : Continuous π := continuous_ajsCodingMap hcont hdim
  have heq : ∀ k : ℕ,
      ∫ y, f y ∂(((iifsMarkovOp ψ hcont.measurable p)^[k + 1] ν₀ : ProbabilityMeasure X) :
          Measure X) =
        ∫ z : (ℕ → Θ) × X, f (iifsCylinderPrefix ψ z.1 k z.2) ∂(P.prod (ν₀ : Measure X)) := by
    intro k
    rw [integral_iterate_succ_iifsMarkovOp hcont p ν₀ f.continuous k]
    have hmeas_z : Measurable (fun z : (ℕ → Θ) × X ↦ f (iifsCylinderPrefix ψ z.1 k z.2)) :=
      f.continuous.measurable.comp (continuous_iifsCylinderPrefix hcont k).measurable
    exact (integral_prod_symm _ (.of_bound hmeas_z.aestronglyMeasurable ‖f‖
      (ae_of_all _ fun z ↦ f.norm_coe_le_norm _))).symm
  simp_rw [heq]
  have hlim_val : ∫ y, f y ∂(ajsHutchinsonMeasure ψ hcont hdim p : Measure X) =
      ∫ z : (ℕ → Θ) × X, f (π z.1) ∂(P.prod (ν₀ : Measure X)) := by
    rw [coe_ajsHutchinsonMeasure]; change ∫ y, f y ∂(P.map π) = _
    rw [integral_map hπ_cont.measurable.aemeasurable f.continuous.measurable.aestronglyMeasurable]
    have hint_lim : Integrable (fun z : (ℕ → Θ) × X ↦ f (π z.1)) (P.prod (ν₀ : Measure X)) :=
      .of_bound (f.continuous.comp (hπ_cont.comp continuous_fst)).measurable.aestronglyMeasurable
        ‖f‖ (ae_of_all _ fun z ↦ f.norm_coe_le_norm _)
    rw [integral_prod _ hint_lim]; simp
  rw [hlim_val]
  refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
    (fun k ↦ (f.continuous.comp (continuous_iifsCylinderPrefix hcont k))
      |>.measurable.aestronglyMeasurable)
    (integrable_const ‖f‖) (fun k ↦ ae_of_all _ fun z ↦ f.norm_coe_le_norm _)
    (ae_of_all _ fun z ↦
      (f.continuous.tendsto _).comp (tendsto_iifsCylinderPrefix_ajsCodingMap hcont hdim z.1 z.2))

/-- Global convergence in `Dynamics.mongeKantorovichDist` of Markov iterates to
`Dynamics.ajsHutchinsonMeasure`. -/
theorem tendsto_mongeKantorovichDist_iterate_ajsHutchinsonMeasure [Nonempty X] {ψ : Θ → X → X}
    (hcont : Continuous (Function.uncurry ψ)) (hdim : IsDiameterDiminishing ψ)
    (p : ProbabilityMeasure Θ) (ν₀ : ProbabilityMeasure X) :
    Tendsto (fun k ↦ mongeKantorovichDist ((iifsMarkovOp ψ hcont.measurable p)^[k] ν₀)
      (ajsHutchinsonMeasure ψ hcont hdim p)) atTop (𝓝 0) :=
  tendsto_probabilityMeasure_iff_mongeKantorovichDist_tendsto_zero.1
    (tendsto_iterate_iifsMarkovOp_ajsHutchinsonMeasure hcont hdim p ν₀)

/-- Uniqueness of the stationary Hutchinson measure for a diameter-diminishing system (AJS 2016,
Theorem 2). -/
theorem eq_ajsHutchinsonMeasure_of_iifsMarkovOp_eq [Nonempty X] {ψ : Θ → X → X}
    (hcont : Continuous (Function.uncurry ψ)) (hdim : IsDiameterDiminishing ψ)
    {p : ProbabilityMeasure Θ} {μ : ProbabilityMeasure X}
    (hμ : iifsMarkovOp ψ hcont.measurable p μ = μ) :
    μ = ajsHutchinsonMeasure ψ hcont hdim p := by
  have hconst : Tendsto (fun k ↦ (iifsMarkovOp ψ hcont.measurable p)^[k] μ) atTop (𝓝 μ) := by
    have hiter : ∀ k, (iifsMarkovOp ψ hcont.measurable p)^[k] μ = μ :=
      Function.IsFixedPt.iterate hμ
    simp_rw [hiter]; exact tendsto_const_nhds
  exact tendsto_nhds_unique hconst
    (tendsto_iterate_iifsMarkovOp_ajsHutchinsonMeasure hcont hdim p μ)

/-- Existence and uniqueness of the stationary Hutchinson measure for a diameter-diminishing system
(AJS 2016, Theorem 2). -/
theorem existsUnique_fixedPoint_iifsMarkovOp_of_diameterDiminishing [Nonempty X] {ψ : Θ → X → X}
    (hcont : Continuous (Function.uncurry ψ)) (hdim : IsDiameterDiminishing ψ)
    (p : ProbabilityMeasure Θ) :
    ∃! μ : ProbabilityMeasure X, iifsMarkovOp ψ hcont.measurable p μ = μ :=
  ⟨ajsHutchinsonMeasure ψ hcont hdim p, iifsMarkovOp_ajsHutchinsonMeasure hcont hdim p,
    fun _ hμ ↦ eq_ajsHutchinsonMeasure_of_iifsMarkovOp_eq hcont hdim hμ⟩

end HutchinsonMeasureCore

/-- **Topological support equality** (Arbieto–Junqueira–Santiago 2016, Theorem 2). -/
theorem support_ajsHutchinsonMeasure {Θ X : Type*} [TopologicalSpace Θ] [CompactSpace Θ]
    [Nonempty Θ] [SecondCountableTopology Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [MetricSpace X] [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    {ψ : Θ → X → X} (hcont : Continuous (Function.uncurry ψ)) (hdim : IsDiameterDiminishing ψ)
    (p : ProbabilityMeasure Θ) [(p : Measure Θ).IsOpenPosMeasure] :
    ((ajsHutchinsonMeasure ψ hcont hdim p : ProbabilityMeasure X) : Measure X).support =
      (ajsAttractor ψ hcont hdim : Set X) := by
  set P : Measure (ℕ → Θ) := Measure.infinitePi (fun _ : ℕ ↦ (p : Measure Θ))
  set π : (ℕ → Θ) → X := ajsCodingMap ψ hcont hdim
  have hP_pos : P.IsOpenPosMeasure := isOpenPosMeasure_infinitePi _
  have hπ_cont : Continuous π := continuous_ajsCodingMap hcont hdim
  rw [coe_ajsHutchinsonMeasure, coe_ajsAttractor]
  apply Set.Subset.antisymm
  · refine Measure.support_subset_of_isClosed (isCompact_range hπ_cont).isClosed ?_
    rw [MeasureTheory.mem_ae_iff,
      Measure.map_apply hπ_cont.measurable
        (isCompact_range hπ_cont).isClosed.isOpen_compl.measurableSet]
    have hpre : π ⁻¹' (Set.range π)ᶜ = ∅ := by ext ω; simp
    simp [hpre]
  · rintro _ ⟨ω, rfl⟩
    rw [Measure.support_eq_forall_isOpen]; intro U hπU hU
    rw [Measure.map_apply hπ_cont.measurable hU.measurableSet]
    exact (hU.preimage hπ_cont).measure_pos P ⟨ω, hπU⟩

end HutchinsonMeasure

end CodingAndAttractor

end Dynamics
