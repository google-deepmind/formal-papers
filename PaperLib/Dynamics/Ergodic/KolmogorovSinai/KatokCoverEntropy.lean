module

public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.ErgodicDisintegration
public import PaperLib.Dynamics.TopologicalEntropy.MetricMeanDimension

import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import PaperLib.Dynamics.Ergodic.KolmogorovSinai.ShannonMcMillan
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import TauCeti.MeasureTheory.MeasurableSpace.Finpartition

/-!
# Katok Covering Entropy and Katok's Entropy Formula

This module develops Katok's measure-theoretic covering numbers (by bounded-diameter sets, open
Bowen dynamical balls, and finite dynamical open covers), Katok's lower and upper scale entropies,
sharp diameter–ball and open-cover comparison inequalities (together with boundary sharpness
counterexamples at exact diameter or measure-threshold equality), and Katok's entropy formula
(Katok 1980) for ergodic transformations on compact metric spaces.

## Main declarations

- `MeasureTheory.katokDiamMincard`, `MeasureTheory.katokBallMincard`,
  `MeasureTheory.katokOpenCoverMincard`, `MeasureTheory.katokOpenCoverMincardStrict`:
  Katok's diameter, Bowen-ball, and dynamical-cover minimal covering cardinalities in `ℕ∞`.
- `MeasureTheory.katokLowerScaleEntropy`, `MeasureTheory.katokUpperScaleEntropy`:
  Katok's lower and upper scale entropies `h̲_μ(f, ε, δ)` and `h̄_μ(f, ε, δ)` in `ℝ≥0∞`.
- `MeasureTheory.katokDiamMincard_two_mul_le_katokBallMincard`,
  `MeasureTheory.katokBallMincard_lt_le_katokDiamMincard`:
  sharp diameter–ball covering-number comparison.
- `MeasureTheory.katokDiamMincard_le_katokOpenCoverMincardStrict`,
  `MeasureTheory.katokDiamMincard_le_katokOpenCoverMincard_lt`,
  `MeasureTheory.katokOpenCoverMincardStrict_le_katokBallMincard`,
  `MeasureTheory.katokOpenCoverMincard_le_katokBallMincard`:
  sharp open-cover–ball covering-number comparison.
- `MeasureTheory.katokUpperScaleEntropy_le_kolmogorovSinaiEntropy`,
  `MeasureTheory.exists_pos_le_katokLowerScaleEntropy_of_finpartition`,
  `MeasureTheory.tendsto_katokLowerScaleEntropy_eq_kolmogorovSinaiEntropy`,
  `MeasureTheory.tendsto_katokUpperScaleEntropy_eq_kolmogorovSinaiEntropy`:
  Katok's entropy formula on compact metric spaces.
- `MeasureTheory.exists_katokBallMincard_gt_katokDiamMincard`,
  `MeasureTheory.exists_katokDiamMincard_gt_katokOpenCoverMincard`:
  sharpness counterexamples at exact diameter equality and at exact measure-threshold equality.
-/

@[expose] public section

open Dynamics ExpGrowth Filter Finset Function Set
open scoped ENNReal MeasureTheory Topology

namespace MeasureTheory

/-! ### Section 1: Katok Covering Cardinalities and Scale Entropies -/

section Defs

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Minimum cardinality in `ℕ∞` of a finite collection of subsets of `X`, each of `bowenDist`
diameter at most `ε`, whose union has `μ`-measure strictly greater than `1 - δ` (denoted
$\widetilde{N}_\mu^\delta(n, \varepsilon)$). -/
noncomputable def katokDiamMincard (μ : Measure X) (f : X → X) (n : ℕ) (ε : ℝ) (δ : ℝ≥0∞) : ℕ∞ :=
  ⨅ (𝒜 : Finset (Set X))
    (_ : (∀ A ∈ 𝒜, ∀ x ∈ A, ∀ y ∈ A, bowenDist f n x y ≤ ε) ∧ 1 - δ < μ (⋃ A ∈ 𝒜, A)),
    (𝒜.card : ℕ∞)

/-- Definitional unfolding of `MeasureTheory.katokDiamMincard`. -/
lemma katokDiamMincard_def (μ : Measure X) (f : X → X) (n : ℕ) (ε : ℝ) (δ : ℝ≥0∞) :
    katokDiamMincard μ f n ε δ =
      ⨅ (𝒜 : Finset (Set X))
        (_ : (∀ A ∈ 𝒜, ∀ x ∈ A, ∀ y ∈ A, bowenDist f n x y ≤ ε) ∧ 1 - δ < μ (⋃ A ∈ 𝒜, A)),
        (𝒜.card : ℕ∞) := rfl

/-- Minimum cardinality in `ℕ∞` of a finite set of centers `S : Finset X` whose open `(n, ε)`-Bowen
balls cover a set of `μ`-measure strictly greater than `1 - δ` (denoted
$N_\mu^\delta(n, \varepsilon)$). -/
noncomputable def katokBallMincard (μ : Measure X) (f : X → X) (n : ℕ) (ε : ℝ) (δ : ℝ≥0∞) : ℕ∞ :=
  ⨅ (S : Finset X) (_ : 1 - δ < μ (⋃ x ∈ S, bowenBall f n x ε)), (S.card : ℕ∞)

/-- Definitional unfolding of `MeasureTheory.katokBallMincard`. -/
lemma katokBallMincard_def (μ : Measure X) (f : X → X) (n : ℕ) (ε : ℝ) (δ : ℝ≥0∞) :
    katokBallMincard μ f n ε δ =
      ⨅ (S : Finset X) (_ : 1 - δ < μ (⋃ x ∈ S, bowenBall f n x ε)), (S.card : ℕ∞) := rfl

end Defs

section OpenCoverDefs

variable {X : Type*} [MeasurableSpace X]

/-- Minimum cardinality in `ℕ∞` of a finite subcollection of `dynSetCover f 𝒰 n` whose union has
`μ`-measure at least `1 - δ` (denoted $\mathcal{N}_\mu^\delta(\mathcal{U}^n)$). -/
noncomputable def katokOpenCoverMincard (μ : Measure X) (f : X → X) (n : ℕ)
    (𝒰 : Set (Set X)) (δ : ℝ≥0∞) : ℕ∞ :=
  ⨅ (𝒢 : Finset (Set X))
    (_ : (𝒢 : Set (Set X)) ⊆ dynSetCover f 𝒰 n ∧ 1 - δ ≤ μ (⋃ U ∈ 𝒢, U)), (𝒢.card : ℕ∞)

/-- Definitional unfolding of `MeasureTheory.katokOpenCoverMincard`. -/
lemma katokOpenCoverMincard_def (μ : Measure X) (f : X → X) (n : ℕ)
    (𝒰 : Set (Set X)) (δ : ℝ≥0∞) :
    katokOpenCoverMincard μ f n 𝒰 δ =
      ⨅ (𝒢 : Finset (Set X))
        (_ : (𝒢 : Set (Set X)) ⊆ dynSetCover f 𝒰 n ∧ 1 - δ ≤ μ (⋃ U ∈ 𝒢, U)),
        (𝒢.card : ℕ∞) := rfl

/-- Strict-threshold variant of `MeasureTheory.katokOpenCoverMincard`: minimum cardinality in `ℕ∞`
of a finite subcollection of `dynSetCover f 𝒰 n` whose union has `μ`-measure strictly greater than
`1 - δ`. -/
noncomputable def katokOpenCoverMincardStrict (μ : Measure X) (f : X → X) (n : ℕ)
    (𝒰 : Set (Set X)) (δ : ℝ≥0∞) : ℕ∞ :=
  ⨅ (𝒢 : Finset (Set X))
    (_ : (𝒢 : Set (Set X)) ⊆ dynSetCover f 𝒰 n ∧ 1 - δ < μ (⋃ U ∈ 𝒢, U)), (𝒢.card : ℕ∞)

/-- Definitional unfolding of `MeasureTheory.katokOpenCoverMincardStrict`. -/
lemma katokOpenCoverMincardStrict_def (μ : Measure X) (f : X → X) (n : ℕ)
    (𝒰 : Set (Set X)) (δ : ℝ≥0∞) :
    katokOpenCoverMincardStrict μ f n 𝒰 δ =
      ⨅ (𝒢 : Finset (Set X))
        (_ : (𝒢 : Set (Set X)) ⊆ dynSetCover f 𝒰 n ∧ 1 - δ < μ (⋃ U ∈ 𝒢, U)),
        (𝒢.card : ℕ∞) := rfl

end OpenCoverDefs

section ScaleDefs

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Katok's lower scale entropy $\underline{h}_\mu(f, \varepsilon, \delta) =
\liminf_{n \to \infty} \frac{1}{n} \log N_\mu^\delta(n, \varepsilon)$ in `ℝ≥0∞`. -/
noncomputable def katokLowerScaleEntropy (μ : Measure X) (f : X → X) (ε : ℝ) (δ : ℝ≥0∞) : ℝ≥0∞ :=
  (expGrowthInf fun n ↦ (katokBallMincard μ f n ε δ : ℝ≥0∞)).toENNReal

/-- Definitional unfolding of `MeasureTheory.katokLowerScaleEntropy`. -/
lemma katokLowerScaleEntropy_def (μ : Measure X) (f : X → X) (ε : ℝ) (δ : ℝ≥0∞) :
    katokLowerScaleEntropy μ f ε δ =
      (expGrowthInf fun n ↦ (katokBallMincard μ f n ε δ : ℝ≥0∞)).toENNReal := rfl

/-- Katok's upper scale entropy $\overline{h}_\mu(f, \varepsilon, \delta) =
\limsup_{n \to \infty} \frac{1}{n} \log N_\mu^\delta(n, \varepsilon)$ in `ℝ≥0∞`. -/
noncomputable def katokUpperScaleEntropy (μ : Measure X) (f : X → X) (ε : ℝ) (δ : ℝ≥0∞) : ℝ≥0∞ :=
  (expGrowthSup fun n ↦ (katokBallMincard μ f n ε δ : ℝ≥0∞)).toENNReal

/-- Definitional unfolding of `MeasureTheory.katokUpperScaleEntropy`. -/
lemma katokUpperScaleEntropy_def (μ : Measure X) (f : X → X) (ε : ℝ) (δ : ℝ≥0∞) :
    katokUpperScaleEntropy μ f ε δ =
      (expGrowthSup fun n ↦ (katokBallMincard μ f n ε δ : ℝ≥0∞)).toENNReal := rfl

end ScaleDefs

/-! ### Section 2: Basic Monotonicity and Diameter–Ball–Open-Cover Comparisons -/

section OpenCoverBasic

variable {X : Type*} [MeasurableSpace X]

/-- At tolerance `δ ≥ 1` (in particular `δ = 1`), `1 - δ = 0`, so the empty collection already
covers measure `≥ 1 - δ`, giving `katokOpenCoverMincard μ f n 𝒰 1 = 0`. -/
@[simp] lemma katokOpenCoverMincard_one (μ : Measure X) (f : X → X) (n : ℕ) (𝒰 : Set (Set X)) :
    katokOpenCoverMincard μ f n 𝒰 1 = 0 :=
  nonpos_iff_eq_zero.mp <|
    (iInf₂_le (∅ : Finset (Set X)) ⟨by simp, by simp⟩).trans (by simp)

lemma katokOpenCoverMincard_le_card {μ : Measure X} {f : X → X} {n : ℕ} {𝒰 : Set (Set X)}
    {δ : ℝ≥0∞} {𝒢 : Finset (Set X)} (hsub : (𝒢 : Set (Set X)) ⊆ dynSetCover f 𝒰 n)
    (hcov : 1 - δ ≤ μ (⋃ U ∈ 𝒢, U)) :
    katokOpenCoverMincard μ f n 𝒰 δ ≤ 𝒢.card :=
  iInf₂_le 𝒢 ⟨hsub, hcov⟩

lemma katokOpenCoverMincardStrict_le_card {μ : Measure X} {f : X → X} {n : ℕ} {𝒰 : Set (Set X)}
    {δ : ℝ≥0∞} {𝒢 : Finset (Set X)} (hsub : (𝒢 : Set (Set X)) ⊆ dynSetCover f 𝒰 n)
    (hcov : 1 - δ < μ (⋃ U ∈ 𝒢, U)) :
    katokOpenCoverMincardStrict μ f n 𝒰 δ ≤ 𝒢.card :=
  iInf₂_le 𝒢 ⟨hsub, hcov⟩

/-- `katokOpenCoverMincard` is antitone in tolerance `δ`. -/
theorem katokOpenCoverMincard_anti_delta (μ : Measure X) (f : X → X) (n : ℕ) (𝒰 : Set (Set X))
    {δ₁ δ₂ : ℝ≥0∞} (hδ : δ₁ ≤ δ₂) :
    katokOpenCoverMincard μ f n 𝒰 δ₂ ≤ katokOpenCoverMincard μ f n 𝒰 δ₁ :=
  le_iInf₂ fun _ ⟨hsub, hcov⟩ ↦
    katokOpenCoverMincard_le_card hsub ((tsub_le_tsub_left hδ 1).trans hcov)

/-- `katokOpenCoverMincardStrict` is antitone in tolerance `δ`. -/
theorem katokOpenCoverMincardStrict_anti_delta (μ : Measure X) (f : X → X) (n : ℕ)
    (𝒰 : Set (Set X)) {δ₁ δ₂ : ℝ≥0∞} (hδ : δ₁ ≤ δ₂) :
    katokOpenCoverMincardStrict μ f n 𝒰 δ₂ ≤ katokOpenCoverMincardStrict μ f n 𝒰 δ₁ :=
  le_iInf₂ fun _ ⟨hsub, hcov⟩ ↦
    katokOpenCoverMincardStrict_le_card hsub (lt_of_le_of_lt (tsub_le_tsub_left hδ 1) hcov)

/-- The non-strict open-cover covering number is bounded by the strict-threshold variant. -/
theorem katokOpenCoverMincard_le_strict (μ : Measure X) (f : X → X) (n : ℕ)
    (𝒰 : Set (Set X)) (δ : ℝ≥0∞) :
    katokOpenCoverMincard μ f n 𝒰 δ ≤ katokOpenCoverMincardStrict μ f n 𝒰 δ :=
  le_iInf₂ fun _ ⟨hsub, hcov⟩ ↦ katokOpenCoverMincard_le_card hsub hcov.le

/-- For `δ < δ'`, the strict-threshold open-cover number at `δ'` is bounded by the non-strict
number at `δ`. -/
theorem katokOpenCoverMincardStrict_le_of_lt (μ : Measure X) (f : X → X) (n : ℕ)
    (𝒰 : Set (Set X)) {δ δ' : ℝ≥0∞} (hδ : δ < δ') (hδ1 : δ < 1) :
    katokOpenCoverMincardStrict μ f n 𝒰 δ' ≤ katokOpenCoverMincard μ f n 𝒰 δ := by
  refine le_iInf₂ fun _ ⟨hsub, hcov⟩ ↦ katokOpenCoverMincardStrict_le_card hsub ?_
  have hlt : 1 - δ' < 1 - δ := by
    rcases le_or_gt 1 δ' with h1 | h1
    · rw [tsub_eq_zero_of_le h1]; exact tsub_pos_of_lt hδ1
    · exact ENNReal.sub_lt_of_lt_add h1.le <| by
        calc (1 : ℝ≥0∞) = (1 - δ) + δ := (tsub_add_cancel_of_le hδ1.le).symm
          _ < (1 - δ) + δ' :=
              ENNReal.add_lt_add_left (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self) hδ
  exact lt_of_lt_of_le hlt hcov

end OpenCoverBasic

section BasicComparisons

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

lemma katokDiamMincard_le_card {μ : Measure X} {f : X → X} {n : ℕ} {ε : ℝ} {δ : ℝ≥0∞}
    {𝒜 : Finset (Set X)} (hdiam : ∀ A ∈ 𝒜, ∀ x ∈ A, ∀ y ∈ A, bowenDist f n x y ≤ ε)
    (hcov : 1 - δ < μ (⋃ A ∈ 𝒜, A)) :
    katokDiamMincard μ f n ε δ ≤ 𝒜.card :=
  iInf₂_le 𝒜 ⟨hdiam, hcov⟩

lemma katokBallMincard_le_card {μ : Measure X} {f : X → X} {n : ℕ} {ε : ℝ} {δ : ℝ≥0∞}
    {S : Finset X} (hcov : 1 - δ < μ (⋃ x ∈ S, bowenBall f n x ε)) :
    katokBallMincard μ f n ε δ ≤ S.card :=
  iInf₂_le S hcov

/-- `katokDiamMincard` is monotone in horizon `n`. -/
theorem katokDiamMincard_mono_time (μ : Measure X) (f : X → X) {m n : ℕ} (hmn : m ≤ n)
    (ε : ℝ) (δ : ℝ≥0∞) :
    katokDiamMincard μ f m ε δ ≤ katokDiamMincard μ f n ε δ := by
  refine le_iInf₂ fun _ ⟨hdiam, hcov⟩ ↦
    katokDiamMincard_le_card (fun A hA x hx y hy ↦ ?_) hcov
  exact (bowenDist_monotone_time f x y hmn).trans (hdiam A hA x hx y hy)

/-- `katokDiamMincard` is antitone in diameter bound `ε`. -/
theorem katokDiamMincard_anti_diam (μ : Measure X) (f : X → X) (n : ℕ) {ε₁ ε₂ : ℝ}
    (hε : ε₁ ≤ ε₂) (δ : ℝ≥0∞) :
    katokDiamMincard μ f n ε₂ δ ≤ katokDiamMincard μ f n ε₁ δ :=
  le_iInf₂ fun _ ⟨hdiam, hcov⟩ ↦
    katokDiamMincard_le_card (fun A hA x hx y hy ↦ (hdiam A hA x hx y hy).trans hε) hcov

/-- `katokDiamMincard` is antitone in tolerance `δ`. -/
theorem katokDiamMincard_anti_delta (μ : Measure X) (f : X → X) (n : ℕ) (ε : ℝ) {δ₁ δ₂ : ℝ≥0∞}
    (hδ : δ₁ ≤ δ₂) :
    katokDiamMincard μ f n ε δ₂ ≤ katokDiamMincard μ f n ε δ₁ :=
  le_iInf₂ fun _ ⟨hdiam, hcov⟩ ↦
    katokDiamMincard_le_card hdiam (lt_of_le_of_lt (tsub_le_tsub_left hδ 1) hcov)

/-- `katokBallMincard` is monotone in horizon `n`. -/
theorem katokBallMincard_mono_time (μ : Measure X) (f : X → X) {m n : ℕ} (hmn : m ≤ n)
    (ε : ℝ) (δ : ℝ≥0∞) :
    katokBallMincard μ f m ε δ ≤ katokBallMincard μ f n ε δ := by
  refine le_iInf₂ fun _ hcov ↦ katokBallMincard_le_card (lt_of_lt_of_le hcov (measure_mono ?_))
  refine Set.iUnion₂_mono fun x _ y hy k hk ↦ hy k (lt_of_lt_of_le hk hmn)

/-- `katokBallMincard` is antitone in radius `ε`. -/
theorem katokBallMincard_anti_radius (μ : Measure X) (f : X → X) (n : ℕ) {ε₁ ε₂ : ℝ}
    (hε : ε₁ ≤ ε₂) (δ : ℝ≥0∞) :
    katokBallMincard μ f n ε₂ δ ≤ katokBallMincard μ f n ε₁ δ := by
  refine le_iInf₂ fun _ hcov ↦ katokBallMincard_le_card (lt_of_lt_of_le hcov (measure_mono ?_))
  exact Set.iUnion₂_mono fun x _ y hy k hk ↦ lt_of_lt_of_le (hy k hk) hε

/-- `katokBallMincard` is antitone in tolerance `δ`. -/
theorem katokBallMincard_anti_delta (μ : Measure X) (f : X → X) (n : ℕ) (ε : ℝ) {δ₁ δ₂ : ℝ≥0∞}
    (hδ : δ₁ ≤ δ₂) :
    katokBallMincard μ f n ε δ₂ ≤ katokBallMincard μ f n ε δ₁ :=
  le_iInf₂ fun _ hcov ↦
    katokBallMincard_le_card (lt_of_le_of_lt (tsub_le_tsub_left hδ 1) hcov)

/-- Monotonicity of Katok's lower scale entropy: `katokLowerScaleEntropy ≤ katokUpperScaleEntropy`.
-/
theorem katokLowerScaleEntropy_le_upper (μ : Measure X) (f : X → X) (ε : ℝ) (δ : ℝ≥0∞) :
    katokLowerScaleEntropy μ f ε δ ≤ katokUpperScaleEntropy μ f ε δ :=
  EReal.toENNReal_le_toENNReal expGrowthInf_le_expGrowthSup

/-- `katokLowerScaleEntropy` is antitone in `ε`. -/
theorem katokLowerScaleEntropy_anti_radius (μ : Measure X) (f : X → X) {ε₁ ε₂ : ℝ}
    (hε : ε₁ ≤ ε₂) (δ : ℝ≥0∞) :
    katokLowerScaleEntropy μ f ε₂ δ ≤ katokLowerScaleEntropy μ f ε₁ δ :=
  EReal.toENNReal_le_toENNReal <| expGrowthInf_monotone fun n ↦
    ENat.toENNReal_mono (katokBallMincard_anti_radius μ f n hε δ)

/-- `katokUpperScaleEntropy` is antitone in `ε`. -/
theorem katokUpperScaleEntropy_anti_radius (μ : Measure X) (f : X → X) {ε₁ ε₂ : ℝ}
    (hε : ε₁ ≤ ε₂) (δ : ℝ≥0∞) :
    katokUpperScaleEntropy μ f ε₂ δ ≤ katokUpperScaleEntropy μ f ε₁ δ :=
  EReal.toENNReal_le_toENNReal <| expGrowthSup_monotone fun n ↦
    ENat.toENNReal_mono (katokBallMincard_anti_radius μ f n hε δ)

/-- `katokLowerScaleEntropy` is antitone in `δ`. -/
theorem katokLowerScaleEntropy_anti_delta (μ : Measure X) (f : X → X) (ε : ℝ) {δ₁ δ₂ : ℝ≥0∞}
    (hδ : δ₁ ≤ δ₂) :
    katokLowerScaleEntropy μ f ε δ₂ ≤ katokLowerScaleEntropy μ f ε δ₁ :=
  EReal.toENNReal_le_toENNReal <| expGrowthInf_monotone fun n ↦
    ENat.toENNReal_mono (katokBallMincard_anti_delta μ f n ε hδ)

/-- `katokUpperScaleEntropy` is antitone in `δ`. -/
theorem katokUpperScaleEntropy_anti_delta (μ : Measure X) (f : X → X) (ε : ℝ) {δ₁ δ₂ : ℝ≥0∞}
    (hδ : δ₁ ≤ δ₂) :
    katokUpperScaleEntropy μ f ε δ₂ ≤ katokUpperScaleEntropy μ f ε δ₁ :=
  EReal.toENNReal_le_toENNReal <| expGrowthSup_monotone fun n ↦
    ENat.toENNReal_mono (katokBallMincard_anti_delta μ f n ε hδ)

/-- For any probability measure and `0 < δ`, `katokBallMincard` is bounded above by the full-space
Bowen spanning cardinality `metricSpanMincard f Set.univ n ε`. -/
theorem katokBallMincard_le_metricSpanMincard (μ : Measure X) [IsProbabilityMeasure μ]
    (f : X → X) (n : ℕ) (ε : ℝ) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    katokBallMincard μ f n ε δ ≤ metricSpanMincard f Set.univ n ε := by
  refine le_iInf₂ fun S hS ↦ katokBallMincard_le_card ?_
  have huniv : (⋃ x ∈ S, bowenBall f n x ε) = Set.univ := by
    refine Set.eq_univ_of_forall fun y ↦ ?_
    obtain ⟨x, hxS, hyx⟩ := hS y (Set.mem_univ y)
    exact Set.mem_iUnion₂.mpr ⟨x, hxS, hyx⟩
  rw [huniv, measure_univ]
  exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hδ.ne'

/-- For any probability measure and `0 < δ`, Katok's upper scale entropy is bounded above by the
topological spanning scale entropy `scaleEntropySpan f Set.univ ε`. -/
theorem katokUpperScaleEntropy_le_scaleEntropySpan (μ : Measure X) [IsProbabilityMeasure μ]
    (f : X → X) (ε : ℝ) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    katokUpperScaleEntropy μ f ε δ ≤ scaleEntropySpan f Set.univ ε :=
  EReal.toENNReal_le_toENNReal <| expGrowthSup_monotone fun n ↦
    ENat.toENNReal_mono (katokBallMincard_le_metricSpanMincard μ f n ε hδ)

/-- Diameter-to-ball covering bound: $\widetilde{N}_\mu^\delta(n, 2\varepsilon) \le N_\mu^\delta(n,
\varepsilon)$ for all `ε ≥ 0`. -/
theorem katokDiamMincard_two_mul_le_katokBallMincard (μ : Measure X) (f : X → X) (n : ℕ)
    {ε : ℝ} (hε : 0 ≤ ε) (δ : ℝ≥0∞) :
    katokDiamMincard μ f n (2 * ε) δ ≤ katokBallMincard μ f n ε δ := by
  classical
  refine le_iInf₂ fun S hS ↦ ?_
  let 𝒜 : Finset (Set X) := S.image fun x ↦ bowenBall f n x ε
  have hdiam : ∀ A ∈ 𝒜, ∀ y ∈ A, ∀ z ∈ A, bowenDist f n y z ≤ 2 * ε := by
    intro A hA y hy z hz
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hA
    cases n with
    | zero => rw [bowenDist_zero]; linarith
    | succ m =>
      rw [bowenDist_succ, Finset.sup'_le_iff]
      intro k _
      have hyk := (mem_bowenBall_iff.mp hy) k.val k.isLt
      have hzk := (mem_bowenBall_iff.mp hz) k.val k.isLt
      have htri := dist_triangle (f^[k.val] y) (f^[k.val] x) (f^[k.val] z)
      rw [dist_comm (f^[k.val] x) (f^[k.val] z)] at htri
      linarith
  have hunion : (⋃ A ∈ 𝒜, A) = ⋃ x ∈ S, bowenBall f n x ε := by
    ext y; simp [𝒜]
  exact (katokDiamMincard_le_card hdiam (hunion ▸ hS)).trans (Nat.cast_le.mpr Finset.card_image_le)

/-- Ball-to-diameter covering bound under strict radius increase: for any `ε < ε'`,
$N_\mu^\delta(n, \varepsilon') \le \widetilde{N}_\mu^\delta(n, \varepsilon)$. -/
theorem katokBallMincard_lt_le_katokDiamMincard (μ : Measure X) (f : X → X) (n : ℕ)
    {ε ε' : ℝ} (hε : ε < ε') (δ : ℝ≥0∞) :
    katokBallMincard μ f n ε' δ ≤ katokDiamMincard μ f n ε δ := by
  classical
  refine le_iInf₂ fun 𝒜 ⟨hdiam, hcov⟩ ↦ ?_
  let 𝒜ne := 𝒜.filter fun A ↦ A.Nonempty
  choose pick hpick using fun (A : {A // A ∈ 𝒜ne}) ↦ (Finset.mem_filter.mp A.property).2
  let S : Finset X := 𝒜ne.attach.image pick
  have hsub : (⋃ A ∈ 𝒜, A) ⊆ ⋃ x ∈ S, bowenBall f n x ε' := by
    intro y hy
    obtain ⟨A, hA, hyA⟩ := Set.mem_iUnion₂.mp hy
    have hAne : A ∈ 𝒜ne := Finset.mem_filter.mpr ⟨hA, ⟨y, hyA⟩⟩
    refine Set.mem_iUnion₂.mpr ⟨pick ⟨A, hAne⟩,
      Finset.mem_image_of_mem pick (Finset.mem_attach _ _), ?_⟩
    cases n with
    | zero => simp
    | succ m =>
      rw [mem_bowenBall_iff_bowenDist_lt (Nat.succ_pos m)]
      exact lt_of_le_of_lt (hdiam A hA y hyA (pick ⟨A, hAne⟩) (hpick ⟨A, hAne⟩)) hε
  have hcard : S.card ≤ 𝒜.card :=
    Finset.card_image_le.trans <| by rw [Finset.card_attach]; exact Finset.card_filter_le _ _
  exact (katokBallMincard_le_card (lt_of_lt_of_le hcov (measure_mono hsub))).trans
    (Nat.cast_le.mpr hcard)

/-- Diameter-to-open-cover bound (strict measure threshold): if every `U ∈ 𝒰` has diameter at most
`ε₁` (with `0 ≤ ε₁`), then $\widetilde{N}_\mu^\delta(n, \varepsilon_1) \le
\mathcal{N}_\mu^{\delta,\mathrm{strict}}(\mathcal{U}^n)$. -/
theorem katokDiamMincard_le_katokOpenCoverMincardStrict (μ : Measure X) (f : X → X) (n : ℕ)
    {𝒰 : Set (Set X)} {ε₁ : ℝ} (hε₁ : 0 ≤ ε₁)
    (hdiam : ∀ U ∈ 𝒰, ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ ε₁) (δ : ℝ≥0∞) :
    katokDiamMincard μ f n ε₁ δ ≤ katokOpenCoverMincardStrict μ f n 𝒰 δ := by
  refine le_iInf₂ fun _ ⟨hsub, hcov⟩ ↦
    katokDiamMincard_le_card (fun A hA x hx y hy ↦ ?_) hcov
  cases n with
  | zero => rw [bowenDist_zero]; exact hε₁
  | succ m =>
    obtain ⟨U, hU, rfl⟩ := mem_dynSetCover_succ_iff.mp (hsub (Finset.mem_coe.mpr hA))
    rw [bowenDist_succ, Finset.sup'_le_iff]
    intro k _
    exact hdiam (U k) (hU k) _ (Set.mem_iInter.mp hx k) _ (Set.mem_iInter.mp hy k)

/-- Diameter-to-open-cover bound (non-strict cover threshold with strict tolerance margin): if
every `U ∈ 𝒰` has diameter at most `ε₁` (`0 ≤ ε₁`) and `δ < δ'`, `δ < 1`, then
$\widetilde{N}_\mu^{\delta'}(n, \varepsilon_1) \le \mathcal{N}_\mu^\delta(\mathcal{U}^n)$. -/
theorem katokDiamMincard_le_katokOpenCoverMincard_lt (μ : Measure X) (f : X → X) (n : ℕ)
    {𝒰 : Set (Set X)} {ε₁ : ℝ} (hε₁ : 0 ≤ ε₁)
    (hdiam : ∀ U ∈ 𝒰, ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ ε₁) {δ δ' : ℝ≥0∞}
    (hδ : δ < δ') (hδ1 : δ < 1) :
    katokDiamMincard μ f n ε₁ δ' ≤ katokOpenCoverMincard μ f n 𝒰 δ :=
  (katokDiamMincard_le_katokOpenCoverMincardStrict μ f n hε₁ hdiam δ').trans
    (katokOpenCoverMincardStrict_le_of_lt μ f n 𝒰 hδ hδ1)

/-- Open-cover-to-ball bound (strict measure threshold): if every open ball `Metric.ball x ε₂` is
contained in some `U ∈ 𝒰` (Lebesgue number `≥ ε₂`), then
$\mathcal{N}_\mu^{\delta,\mathrm{strict}}(\mathcal{U}^n) \le N_\mu^\delta(n, \varepsilon_2)$
(and hence $\mathcal{N}_\mu^\delta(\mathcal{U}^n) \le N_\mu^\delta(n, \varepsilon_2)$). -/
theorem katokOpenCoverMincardStrict_le_katokBallMincard (μ : Measure X) (f : X → X) (n : ℕ)
    {𝒰 : Set (Set X)} {ε₂ : ℝ} (hleb : ∀ x : X, ∃ U ∈ 𝒰, Metric.ball x ε₂ ⊆ U) (δ : ℝ≥0∞) :
    katokOpenCoverMincardStrict μ f n 𝒰 δ ≤ katokBallMincard μ f n ε₂ δ := by
  classical
  refine le_iInf₂ fun S hcov ↦ ?_
  cases n with
  | zero =>
    refine (katokOpenCoverMincardStrict_le_card (𝒢 := {Set.univ}) (by simp) ?_).trans ?_
    · refine lt_of_lt_of_le hcov (measure_mono ?_)
      simp
    · by_cases hS : S = ∅
      · exfalso
        rw [hS] at hcov
        simp at hcov
      · have hpos : 1 ≤ S.card := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hS)
        simpa using hpos
  | succ m =>
    choose U hU hball using hleb
    let Φ : X → Set X := fun x ↦ ⋂ k : Fin (m + 1), f^[k.val] ⁻¹' U (f^[k.val] x)
    let 𝒢 : Finset (Set X) := S.image Φ
    have h𝒢sub : (𝒢 : Set (Set X)) ⊆ dynSetCover f 𝒰 (m + 1) := by
      intro E hE
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hE)
      exact mem_dynSetCover_succ_iff.mpr ⟨fun k ↦ U (f^[k.val] x), fun k ↦ hU _, rfl⟩
    have hunion : (⋃ x ∈ S, bowenBall f (m + 1) x ε₂) ⊆ ⋃ E ∈ 𝒢, E := by
      intro y hy
      obtain ⟨x, hxS, hyx⟩ := Set.mem_iUnion₂.mp hy
      refine Set.mem_iUnion₂.mpr ⟨Φ x, Finset.mem_image_of_mem Φ hxS, ?_⟩
      refine Set.mem_iInter.mpr fun k ↦ ?_
      exact hball (f^[k.val] x) (Metric.mem_ball.mpr (mem_bowenBall_iff.mp hyx k.val k.isLt))
    exact (katokOpenCoverMincardStrict_le_card h𝒢sub
      (lt_of_lt_of_le hcov (measure_mono hunion))).trans (Nat.cast_le.mpr Finset.card_image_le)

/-- Open-cover-to-ball bound (non-strict measure threshold): if every open ball of radius `ε₂` lies
in some member of `𝒰`, then $\mathcal{N}_\mu^\delta(\mathcal{U}^n) \le
N_\mu^\delta(n, \varepsilon_2)$. -/
theorem katokOpenCoverMincard_le_katokBallMincard (μ : Measure X) (f : X → X) (n : ℕ)
    {𝒰 : Set (Set X)} {ε₂ : ℝ} (hleb : ∀ x : X, ∃ U ∈ 𝒰, Metric.ball x ε₂ ⊆ U) (δ : ℝ≥0∞) :
    katokOpenCoverMincard μ f n 𝒰 δ ≤ katokBallMincard μ f n ε₂ δ :=
  (katokOpenCoverMincard_le_strict μ f n 𝒰 δ).trans
    (katokOpenCoverMincardStrict_le_katokBallMincard μ f n hleb δ)

end BasicComparisons

/-! ### Section 3: Sharpness Counterexamples at Exact Diameter and Measure Thresholds -/

section BoundaryCounterexamples

private def twoPtSet : Set ℝ := {(0 : ℝ), 1}

private noncomputable def twoPtUniform : Measure twoPtSet :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac ⟨0, Or.inl rfl⟩ + (2 : ℝ≥0∞)⁻¹ • Measure.dirac ⟨1, Or.inr rfl⟩

private lemma twoPtSet_finite : twoPtSet.Finite := (Set.finite_singleton _).insert _

private lemma twoPtUniform_prob : IsProbabilityMeasure twoPtUniform := ⟨by
  simp only [twoPtUniform, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
  rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]⟩

private lemma twoPtUniform_singleton (a : twoPtSet) : twoPtUniform {a} = (2 : ℝ≥0∞)⁻¹ := by
  have hx01 : (⟨0, Or.inl rfl⟩ : twoPtSet) ≠ ⟨1, Or.inr rfl⟩ := fun h ↦ by
    have := congrArg Subtype.val h; norm_num at this
  rcases a.property with ha | ha
  · have ha0 : a = ⟨0, Or.inl rfl⟩ := Subtype.ext ha
    subst ha0
    simp [twoPtUniform, Measure.dirac_apply' _ (measurableSet_singleton _), hx01.symm]
  · have ha1 : a = ⟨1, Or.inr rfl⟩ := Subtype.ext (Set.mem_singleton_iff.mp ha)
    subst ha1
    simp [twoPtUniform, Measure.dirac_apply' _ (measurableSet_singleton _), hx01]

/-- Sharpness counterexample at exact diameter equality ($\varepsilon' = \varepsilon$ in
`katokBallMincard_lt_le_katokDiamMincard`): on `{0, 1} ⊆ ℝ` with the subspace metric and uniform
probability measure, at `n = 1`, `ε = 1`, `δ = 1/3`, the whole space has diameter `≤ 1` so
$\widetilde{N}_\mu^\delta(1, 1) = 1$, whereas every open ball of radius `1` is a singleton of
measure `1/2 ≤ 2/3 = 1 - δ`, forcing $N_\mu^\delta(1, 1) = 2 > 1$. -/
theorem exists_katokBallMincard_gt_katokDiamMincard :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (_ : MeasurableSpace X)
      (_ : BorelSpace X) (μ : Measure X) (_ : IsProbabilityMeasure μ) (f : X → X)
      (n : ℕ) (ε : ℝ) (δ : ℝ≥0∞),
      0 < ε ∧ 0 < δ ∧ δ < 1 ∧
        katokDiamMincard μ f n ε δ < katokBallMincard μ f n ε δ := by
  have hδ0 : (0 : ℝ≥0∞) < (3 : ℝ≥0∞)⁻¹ := ENNReal.inv_pos.mpr (by norm_num)
  have hδ1 : (3 : ℝ≥0∞)⁻¹ < 1 := by rw [ENNReal.inv_lt_one]; norm_num
  have : Nonempty twoPtSet := ⟨⟨0, Or.inl rfl⟩⟩
  have : IsProbabilityMeasure twoPtUniform := twoPtUniform_prob
  refine ⟨twoPtSet, inferInstance, isCompact_iff_compactSpace.mp twoPtSet_finite.isCompact,
    inferInstance, inferInstance, twoPtUniform, twoPtUniform_prob, id, 1, 1, (3 : ℝ≥0∞)⁻¹,
    zero_lt_one, hδ0, hδ1, ?_⟩
  have hdiam_le : katokDiamMincard twoPtUniform id 1 1 (3 : ℝ≥0∞)⁻¹ ≤ 1 := by
    refine (katokDiamMincard_le_card (𝒜 := {Set.univ}) ?_ ?_).trans (by simp)
    · intro _ _ x _ y _
      rw [bowenDist_one, Subtype.dist_eq, Real.dist_eq]
      rcases x.property with hx | hx <;> rcases y.property with hy | hy
      · rw [hx, hy]; norm_num
      · rw [hx, Set.mem_singleton_iff.mp hy]; norm_num
      · rw [Set.mem_singleton_iff.mp hx, hy]; norm_num
      · rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy]; norm_num
    · simp only [Finset.mem_singleton, Set.iUnion_iUnion_eq_left, measure_univ]
      exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hδ0.ne'
  have hball_ge : (2 : ℕ∞) ≤ katokBallMincard twoPtUniform id 1 1 (3 : ℝ≥0∞)⁻¹ := by
    refine le_iInf₂ fun S hcov ↦ by
      have hcard : 2 ≤ S.card := by
        by_contra hlt
        obtain ⟨a, ha⟩ := Finset.card_le_one_iff_subset_singleton.mp (by omega : S.card ≤ 1)
        have hsub : (⋃ x ∈ S, bowenBall id 1 x 1) ⊆ {a} := by
          intro y hy
          obtain ⟨x, hxS, hyx⟩ := Set.mem_iUnion₂.mp hy
          have hxa : x = a := Finset.mem_singleton.mp (ha hxS); subst hxa
          have hd : dist y x < 1 := by simpa using (mem_bowenBall_iff.mp hyx) 0 Nat.zero_lt_one
          rw [Subtype.dist_eq, Real.dist_eq] at hd
          refine Set.mem_singleton_iff.mpr (Subtype.ext ?_)
          rcases y.property with hy' | hy' <;> rcases x.property with hx' | hx'
          · rw [hy', hx']
          · rw [hy', Set.mem_singleton_iff.mp hx'] at hd; norm_num at hd
          · rw [Set.mem_singleton_iff.mp hy', hx'] at hd; norm_num at hd
          · rw [Set.mem_singleton_iff.mp hy', Set.mem_singleton_iff.mp hx']
        have hle_half : twoPtUniform (⋃ x ∈ S, bowenBall id 1 x 1) ≤ (2 : ℝ≥0∞)⁻¹ :=
          (measure_mono hsub).trans_eq (twoPtUniform_singleton a)
        have htwo_thirds : (2 : ℝ≥0∞)⁻¹ < 1 - (3 : ℝ≥0∞)⁻¹ := by
          refine lt_tsub_iff_right.mpr ?_
          have hsum : (2 : ℝ≥0∞)⁻¹ + (3 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (5 / 6) := by
            rw [show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) by
              rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp,
              show (3 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 3) by
              rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp,
              ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
            norm_num
          rw [hsum, ← ENNReal.ofReal_one]
          exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
        exact not_lt_of_ge (hle_half.trans htwo_thirds.le) hcov
      exact Nat.cast_le.mpr hcard
  exact lt_of_le_of_lt hdiam_le (lt_of_lt_of_le (by norm_num : (1 : ℕ∞) < 2) hball_ge)

/-- Sharpness counterexample at exact measure-threshold equality ($\delta' = \delta$ in
`katokDiamMincard_le_katokOpenCoverMincard_lt`): on `{0, 1} ⊆ ℝ` with the subspace metric, uniform
measure, open cover `𝒰 = {{0}, {1}}` of diameter `0`, and `δ = 1/2`, a single cover element has
measure `1/2 = 1 - δ` so $\mathcal{N}_\mu^{1/2}(\mathcal{U}^1) = 1$, whereas covering strictly more
than `1/2` by sets of diameter `0` requires both singletons, so
$\widetilde{N}_\mu^{1/2}(1, 0) = 2 > 1$. -/
theorem exists_katokDiamMincard_gt_katokOpenCoverMincard :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (_ : MeasurableSpace X)
      (_ : BorelSpace X) (μ : Measure X) (_ : IsProbabilityMeasure μ) (f : X → X)
      (𝒰 : Set (Set X)) (n : ℕ) (ε₁ : ℝ) (δ : ℝ≥0∞),
      IsOpenCover Set.univ 𝒰 ∧ 𝒰.Finite ∧ 0 ≤ ε₁ ∧
        (∀ U ∈ 𝒰, ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ ε₁) ∧ 0 < δ ∧ δ < 1 ∧
        katokOpenCoverMincard μ f n 𝒰 δ < katokDiamMincard μ f n ε₁ δ := by
  let _ : Fintype twoPtSet := twoPtSet_finite.fintype
  let x0 : twoPtSet := ⟨0, Or.inl rfl⟩
  let x1 : twoPtSet := ⟨1, Or.inr rfl⟩
  let 𝒰 : Set (Set twoPtSet) := {{x0}, {x1}}
  have hδ0 : (0 : ℝ≥0∞) < (2 : ℝ≥0∞)⁻¹ := ENNReal.inv_pos.mpr (by norm_num)
  have hδ1 : (2 : ℝ≥0∞)⁻¹ < 1 := by rw [ENNReal.inv_lt_one]; norm_num
  have h1sub : (1 : ℝ≥0∞) - (2 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.sub_eq_of_eq_add (by norm_num)]
    rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
  refine ⟨twoPtSet, inferInstance, isCompact_iff_compactSpace.mp twoPtSet_finite.isCompact,
    inferInstance, inferInstance, twoPtUniform, twoPtUniform_prob, id, 𝒰, 1, 0, (2 : ℝ≥0∞)⁻¹, ?_,
    (Set.finite_singleton _).insert _, le_rfl, ?_, hδ0, hδ1, ?_⟩
  · refine ⟨fun U _ ↦ isOpen_discrete U, fun x _ ↦ ?_⟩
    rcases x.property with hx | hx
    · exact Set.mem_sUnion.mpr ⟨{x0}, Or.inl rfl, Subtype.ext hx⟩
    · exact Set.mem_sUnion.mpr ⟨{x1}, Or.inr rfl, Subtype.ext hx⟩
  · intro U hU x hx y hy
    rcases hU with rfl | rfl <;> rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy,
      dist_self]
  · have hcov_le : katokOpenCoverMincard twoPtUniform id 1 𝒰 (2 : ℝ≥0∞)⁻¹ ≤ 1 := by
      refine (katokOpenCoverMincard_le_card (𝒢 := {{x0}}) ?_ ?_).trans (by simp)
      · intro E hE
        rw [Finset.mem_coe, Finset.mem_singleton] at hE
        rw [hE, dynSetCover_one]; exact Or.inl rfl
      · simp only [Finset.mem_singleton, Set.iUnion_iUnion_eq_left, h1sub]
        exact (twoPtUniform_singleton x0).ge
    have hdiam_ge : (2 : ℕ∞) ≤ katokDiamMincard twoPtUniform id 1 0 (2 : ℝ≥0∞)⁻¹ := by
      refine le_iInf₂ fun 𝒜 ⟨hdiam, hcov⟩ ↦ by
        have hcard : 2 ≤ 𝒜.card := by
          by_contra hlt
          obtain ⟨B, hB⟩ := Finset.card_le_one_iff_subset_singleton.mp (by omega : 𝒜.card ≤ 1)
          have hle_half : twoPtUniform (⋃ A ∈ 𝒜, A) ≤ (2 : ℝ≥0∞)⁻¹ := by
            by_cases hBne : B.Nonempty
            · obtain ⟨a, haB⟩ := hBne
              have hsub : (⋃ A ∈ 𝒜, A) ⊆ {a} := by
                intro y hy
                obtain ⟨A, hA, hyA⟩ := Set.mem_iUnion₂.mp hy
                have hAB : A = B := Finset.mem_singleton.mp (hB hA); subst hAB
                have hd : dist y a ≤ 0 := by simpa [bowenDist_one] using hdiam A hA y hyA a haB
                exact Set.mem_singleton_iff.mpr (dist_le_zero.mp hd)
              exact (measure_mono hsub).trans_eq (twoPtUniform_singleton a)
            · have hsub : (⋃ A ∈ 𝒜, A) ⊆ ∅ := fun y hy ↦ by
                obtain ⟨A, hA, hyA⟩ := Set.mem_iUnion₂.mp hy
                rw [Finset.mem_singleton.mp (hB hA), Set.not_nonempty_iff_eq_empty.mp hBne] at hyA
                exact hyA
              rw [Set.subset_empty_iff.mp hsub, measure_empty]; exact zero_le
          rw [h1sub] at hcov
          exact not_lt_of_ge hle_half hcov
        exact Nat.cast_le.mpr hcard
    exact lt_of_le_of_lt hcov_le (lt_of_lt_of_le (by norm_num : (1 : ℕ∞) < 2) hdiam_ge)

end BoundaryCounterexamples

/-! ### Section 4: Katok's Entropy Formula -/

section KatokEntropyFormula

private lemma exists_subset_preimage_of_mem_dynRef {X : Type*} {P : Finpartition (Set.univ : Set X)}
    {f : X → X} : ∀ {n k : ℕ}, k < n → ∀ {A : Set X}, A ∈ (P.dynamicalRefinement f n).parts →
      ∃ C ∈ P.parts, A ⊆ f^[k] ⁻¹' C
  | 0, _, hk, _, _ => absurd hk (Nat.not_lt_zero _)
  | n + 1, k, hk, A, hA => by
      rw [Finpartition.dynamicalRefinement_succ] at hA
      obtain ⟨_, C, D, ⟨hC, _, hB⟩, rfl⟩ := by
        simpa [Finpartition.parts_inf, Set.bot_eq_empty] using hA
      cases k with
      | zero => exact ⟨C, hC, Set.inter_subset_left⟩
      | succ k' =>
        obtain ⟨C', hC', hBC'⟩ :=
          exists_subset_preimage_of_mem_dynRef (Nat.lt_of_succ_lt_succ hk) hB
        refine ⟨C', hC', Set.inter_subset_right.trans fun x hx ↦ ?_⟩
        rw [Set.mem_preimage, Function.iterate_succ_apply]
        exact hBC' hx

private lemma exists_atom_mem_parts {X : Type*} (P : Finpartition (Set.univ : Set X)) (x : X) :
    ∃ A ∈ P.parts, x ∈ A := by
  have hsup : (⋃ A ∈ P.parts, A) = Set.univ := by
    simpa [Finset.sup_id_set_eq_sUnion] using P.sup_parts
  obtain ⟨A, hA, hxA⟩ := Set.mem_iUnion₂.mp (hsup.symm ▸ Set.mem_univ x)
  exact ⟨A, hA, hxA⟩

private lemma eq_of_mem_parts_of_mem {X : Type*} {P : Finpartition (Set.univ : Set X)}
    {A B : Set X} (hA : A ∈ P.parts) (hB : B ∈ P.parts) {x : X} (hxA : x ∈ A) (hxB : x ∈ B) :
    A = B := by
  by_contra hne
  exact Set.disjoint_left.mp (P.disjoint hA hB hne) hxA hxB

private lemma eq_of_forall_mem_preimage_dynRef {X : Type*} {P : Finpartition (Set.univ : Set X)}
    {f : X → X} :
    ∀ (n : ℕ) {A₁ A₂ : Set X},
      A₁ ∈ (P.dynamicalRefinement f n).parts → A₂ ∈ (P.dynamicalRefinement f n).parts →
      (∀ k < n, ∃ C ∈ P.parts, A₁ ⊆ f^[k] ⁻¹' C ∧ A₂ ⊆ f^[k] ⁻¹' C) → A₁ = A₂
  | 0, _, _, h1, h2, _ =>
      (Finset.mem_singleton.mp (Finpartition.parts_top_subset Set.univ h1)).trans
        (Finset.mem_singleton.mp (Finpartition.parts_top_subset Set.univ h2)).symm
  | n + 1, _, _, h1, h2, hall => by
      rw [Finpartition.dynamicalRefinement_succ] at h1 h2
      obtain ⟨h1ne, C₁, B₁, ⟨hC₁, _, hB₁⟩, rfl⟩ := by
        simpa [Finpartition.parts_inf, Set.bot_eq_empty] using h1
      obtain ⟨h2ne, C₂, B₂, ⟨hC₂, _, hB₂⟩, rfl⟩ := by
        simpa [Finpartition.parts_inf, Set.bot_eq_empty] using h2
      obtain ⟨x₁, hx₁C, hx₁D⟩ := h1ne
      obtain ⟨x₂, hx₂C, hx₂D⟩ := h2ne
      have hC_eq : C₁ = C₂ := by
        obtain ⟨C, hC, h1C, h2C⟩ := hall 0 (Nat.zero_lt_succ n)
        exact (eq_of_mem_parts_of_mem hC₁ hC hx₁C (h1C ⟨hx₁C, hx₁D⟩)).trans
          (eq_of_mem_parts_of_mem hC₂ hC hx₂C (h2C ⟨hx₂C, hx₂D⟩)).symm
      have hB_eq : B₁ = B₂ := eq_of_forall_mem_preimage_dynRef n hB₁ hB₂ fun k hk ↦ by
        obtain ⟨C, hC, h1C, h2C⟩ := hall (k + 1) (Nat.succ_lt_succ hk)
        obtain ⟨E₁, hE₁, hBE₁⟩ := exists_subset_preimage_of_mem_dynRef hk hB₁
        obtain ⟨E₂, hE₂, hBE₂⟩ := exists_subset_preimage_of_mem_dynRef hk hB₂
        have he1 : E₁ = C := eq_of_mem_parts_of_mem hE₁ hC (hBE₁ hx₁D)
          (by simpa [Function.iterate_succ_apply] using h1C ⟨hx₁C, hx₁D⟩)
        have he2 : E₂ = C := eq_of_mem_parts_of_mem hE₂ hC (hBE₂ hx₂D)
          (by simpa [Function.iterate_succ_apply] using h2C ⟨hx₂C, hx₂D⟩)
        exact ⟨C, hC, he1 ▸ hBE₁, he2 ▸ hBE₂⟩
      rw [hC_eq, hB_eq]

variable {X : Type*} [MeasurableSpace X]

/-- **SMB good-atom upper bound**: for an ergodic probability system `(f, μ)`, any finite
measurable partition `P`, any `η > 0`, and any `0 < δ`, eventually for all large `n`, the
collection `𝒢_n` of atoms `A ∈ P_f^{(n)}` satisfying `μ(A) ≥ exp(-n(h_μ(f, P) + η))` has union
of measure `> 1 - δ` and cardinality at most `exp(n(h_μ(f, P) + η))`. -/
private lemma eventually_smb_good_atoms {μ : Measure X} [IsProbabilityMeasure μ] {f : X → X}
    (hErg : Ergodic f μ) {P : Finpartition (Set.univ : Set X)}
    (hP : ∀ A ∈ P.parts, MeasurableSet A) {η : ℝ} (hη : 0 < η) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      let 𝒢 := (P.dynamicalRefinement f n).parts.filter fun A ↦
        Real.exp (-(n : ℝ) * (dynamicalPartitionEntropy f μ P + η)) ≤ μ.real A
      1 - δ < μ (⋃ A ∈ 𝒢, A) ∧
        (𝒢.card : ℝ) ≤ Real.exp ((n : ℝ) * (dynamicalPartitionEntropy f μ P + η)) := by
  classical
  let h := dynamicalPartitionEntropy f μ P
  have hSMB := hErg.ae_tendsto_infoFun_dynamicalRefinement_div hP
  let Z : Set X := ⋃ (n : ℕ), ⋃ A ∈ (P.dynamicalRefinement f n).parts.filter (fun A ↦ μ A = 0), A
  have hZ0 : μ Z = 0 := by
    refine measure_iUnion_null fun n ↦ ?_
    refine measure_biUnion_null_iff (Finset.countable_toSet _) |>.mpr fun A hA ↦ ?_
    exact (Finset.mem_filter.mp hA).2
  let E : ℕ → Set X := fun N ↦
    {x : X | x ∉ Z ∧ ∀ n ≥ N, (1 / (n : ℝ)) * infoFun μ (P.dynamicalRefinement f n) x ≤ h + η}
  have hE_mono : Monotone E := fun m n hmn x ⟨hxZ, hx⟩ ↦ ⟨hxZ, fun k hk ↦ hx k (hmn.trans hk)⟩
  have hE_union : μ (⋃ N : ℕ, E N) = 1 := by
    rw [← measure_univ (μ := μ)]
    refine measure_congr (Filter.EventuallyEqSet.symm ?_)
    have hnotZ : ∀ᵐ x ∂μ, x ∉ Z := mem_ae_iff.mpr (by simpa [Set.compl_ofPred] using hZ0)
    filter_upwards [hSMB, hnotZ] with x hx hxZ
    refine ⟨fun _ ↦ Set.mem_iUnion.mpr ?_, fun _ ↦ Set.mem_univ x⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hx.eventually (gt_mem_nhds (lt_add_of_pos_right h hη)))
    exact ⟨N, hxZ, fun n hn ↦ (hN n hn).le⟩
  have htend : Tendsto (fun N ↦ μ (E N)) atTop (𝓝 1) :=
    hE_union ▸ tendsto_measure_iUnion_atTop hE_mono
  have hlt1 : 1 - δ < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hδ.ne'
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (htend.eventually (lt_mem_nhds hlt1))
  refine eventually_atTop.mpr ⟨max N₀ 1, fun n hn ↦ ?_⟩
  have hn0 : N₀ ≤ n := (le_max_left _ _).trans hn
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  let 𝒢 := (P.dynamicalRefinement f n).parts.filter fun A ↦
    Real.exp (-(n : ℝ) * (h + η)) ≤ μ.real A
  have hEsub : E N₀ ⊆ ⋃ A ∈ 𝒢, A := by
    intro x ⟨hxZ, hx⟩
    obtain ⟨A, hA, hxA⟩ := exists_atom_mem_parts (P.dynamicalRefinement f n) x
    refine Set.mem_iUnion₂.mpr ⟨A, Finset.mem_filter.mpr ⟨hA, ?_⟩, hxA⟩
    have hμA_ne : μ A ≠ 0 := fun h0 ↦
      hxZ (Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion₂.mpr ⟨A, Finset.mem_filter.mpr ⟨hA, h0⟩, hxA⟩⟩)
    have hpos : 0 < μ.real A :=
      ENNReal.toReal_pos hμA_ne (measure_ne_top μ A)
    have hinfo := hx n hn0
    rw [infoFun_apply_of_mem μ hA hxA] at hinfo
    have hlog : -Real.log (μ.real A) ≤ (n : ℝ) * (h + η) := by
      have := mul_le_mul_of_nonneg_left hinfo hn_pos.le
      rwa [← mul_assoc, mul_one_div_cancel hn_pos.ne', one_mul] at this
    have hneg : -(n : ℝ) * (h + η) ≤ Real.log (μ.real A) := by linarith
    calc Real.exp (-(n : ℝ) * (h + η)) ≤ Real.exp (Real.log (μ.real A)) :=
          Real.exp_le_exp.mpr hneg
      _ = μ.real A := Real.exp_log hpos
  have hmeas_gt : 1 - δ < μ (⋃ A ∈ 𝒢, A) := lt_of_lt_of_le (hN₀ N₀ le_rfl) (measure_mono hEsub)
  have hcard_le : (𝒢.card : ℝ) ≤ Real.exp ((n : ℝ) * (h + η)) := by
    have hsum_le : ∑ A ∈ 𝒢, μ.real A ≤ 1 := by
      have hdisj : (𝒢 : Set (Set X)).PairwiseDisjoint id := fun A hA B hB hne ↦
        (P.dynamicalRefinement f n).disjoint (Finset.mem_filter.mp hA).1
          (Finset.mem_filter.mp hB).1 hne
      have hmeas : ∀ A ∈ 𝒢, MeasurableSet A := fun A hA ↦
        P.measurableSet_of_mem_dynamicalRefinement hP hErg.measurable n (Finset.mem_filter.mp hA).1
      have hbi := measureReal_biUnion_finset (μ := μ) (f := id) hdisj (fun A hA ↦ hmeas A hA)
      simpa only [id_eq] using hbi.symm.le.trans
        ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
    have hlow : (𝒢.card : ℝ) * Real.exp (-(n : ℝ) * (h + η)) ≤ ∑ A ∈ 𝒢, μ.real A := by
      calc (𝒢.card : ℝ) * Real.exp (-(n : ℝ) * (h + η))
          = ∑ _A ∈ 𝒢, Real.exp (-(n : ℝ) * (h + η)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ A ∈ 𝒢, μ.real A := Finset.sum_le_sum fun A hA ↦ (Finset.mem_filter.mp hA).2
    have hmul : (𝒢.card : ℝ) * Real.exp (-(n : ℝ) * (h + η)) ≤ 1 := hlow.trans hsum_le
    calc (𝒢.card : ℝ) = ((𝒢.card : ℝ) * Real.exp (-(n : ℝ) * (h + η))) *
            Real.exp ((n : ℝ) * (h + η)) := by
          rw [mul_assoc, ← Real.exp_add]; simp
      _ ≤ 1 * Real.exp ((n : ℝ) * (h + η)) :=
          mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le
      _ = Real.exp ((n : ℝ) * (h + η)) := one_mul _
  exact ⟨hmeas_gt, hcard_le⟩

private lemma expGrowthSup_le_of_eventually_card_le_exp {u : ℕ → ℕ∞} {c : ℝ}
    (hc : 0 ≤ c) (hev : ∀ᶠ n : ℕ in atTop, (u n : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (c * n))) :
    (expGrowthSup fun n ↦ (u n : ℝ≥0∞)).toENNReal ≤ ENNReal.ofReal c := by
  have hle : expGrowthSup (fun n ↦ (u n : ℝ≥0∞)) ≤ (c : EReal) := by
    refine Eventually.expGrowthSup_le ?_
    filter_upwards [hev] with n hn
    calc (u n : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (c * n)) := hn
      _ = EReal.exp ((c : EReal) * n) := by
        rw [show (c : EReal) * (n : EReal) = ((c * (n : ℝ) : ℝ) : EReal) by norm_cast,
          EReal.exp_coe]
  calc (expGrowthSup fun n ↦ (u n : ℝ≥0∞)).toENNReal
      ≤ ((c : EReal)).toENNReal := EReal.toENNReal_le_toENNReal hle
    _ = ENNReal.ofReal c := by
        rw [show (c : EReal) = ((ENNReal.ofReal c : ℝ≥0∞) : EReal) by
          rw [EReal.coe_ennreal_ofReal, max_eq_left hc], EReal.toENNReal_coe]

/-- **Katok upper bound by any small-diameter partition**: if `P` is a finite measurable partition
whose parts all have diameter strictly less than `ε`, then for an ergodic system
`(f, μ)` and `0 < δ`, `katokUpperScaleEntropy μ f ε δ ≤ ENNReal.ofReal (h_μ(f, P))`. -/
theorem katokUpperScaleEntropy_le_dynamicalPartitionEntropy_of_diam_lt [PseudoMetricSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {f : X → X} (hErg : Ergodic f μ)
    {P : Finpartition (Set.univ : Set X)} (hP : ∀ A ∈ P.parts, MeasurableSet A)
    {ε : ℝ} (hdiam : ∀ C ∈ P.parts, ∀ x ∈ C, ∀ y ∈ C, dist x y < ε)
    {δ : ℝ≥0∞} (hδ : 0 < δ) :
    katokUpperScaleEntropy μ f ε δ ≤ ENNReal.ofReal (dynamicalPartitionEntropy f μ P) := by
  classical
  let h := dynamicalPartitionEntropy f μ P
  have hh_nn : 0 ≤ h := dynamicalPartitionEntropy_nonneg f P
  refine ENNReal.le_of_forall_pos_le_add fun η_nn hη_pos _ ↦ ?_
  let η : ℝ := (η_nn : ℝ)
  have hη : 0 < η := NNReal.coe_pos.mpr hη_pos
  have hgoal : katokUpperScaleEntropy μ f ε δ ≤ ENNReal.ofReal (h + η) := by
    rw [katokUpperScaleEntropy_def]
    refine expGrowthSup_le_of_eventually_card_le_exp (by linarith) ?_
    filter_upwards [eventually_smb_good_atoms hErg hP hη hδ, eventually_ge_atTop 1]
      with n ⟨hcov, hcard⟩ _
    let 𝒢 := (P.dynamicalRefinement f n).parts.filter fun A ↦
      Real.exp (-(n : ℝ) * (h + η)) ≤ μ.real A
    choose pick hpick using fun (A : {A // A ∈ 𝒢}) ↦ Set.ne_empty_iff_nonempty.mp
      ((P.dynamicalRefinement f n).ne_bot (Finset.mem_filter.mp A.property).1)
    let S : Finset X := 𝒢.attach.image pick
    have hsub : (⋃ A ∈ 𝒢, A) ⊆ ⋃ x ∈ S, bowenBall f n x ε := by
      intro y hy
      obtain ⟨A, hA, hyA⟩ := Set.mem_iUnion₂.mp hy
      refine Set.mem_iUnion₂.mpr ⟨pick ⟨A, hA⟩,
        Finset.mem_image_of_mem pick (Finset.mem_attach _ _), fun k hk ↦ ?_⟩
      obtain ⟨C, hC, hAC⟩ := exists_subset_preimage_of_mem_dynRef hk (Finset.mem_filter.mp hA).1
      exact hdiam C hC _ (hAC hyA) _ (hAC (hpick ⟨A, hA⟩))
    have hball_le : katokBallMincard μ f n ε δ ≤ 𝒢.card :=
      (katokBallMincard_le_card (lt_of_lt_of_le hcov (measure_mono hsub))).trans
        (Nat.cast_le.mpr (Finset.card_image_le.trans (by rw [Finset.card_attach])))
    calc (katokBallMincard μ f n ε δ : ℝ≥0∞)
        ≤ (𝒢.card : ℝ≥0∞) := ENat.toENNReal_mono hball_le
      _ = ENNReal.ofReal (𝒢.card : ℝ) := (ENNReal.ofReal_natCast _).symm
      _ ≤ ENNReal.ofReal (Real.exp ((h + η) * n)) :=
          ENNReal.ofReal_le_ofReal (hcard.trans_eq (by dsimp only [h]; ring_nf))
  calc katokUpperScaleEntropy μ f ε δ
      ≤ ENNReal.ofReal (h + η) := hgoal
    _ = ENNReal.ofReal h + ENNReal.ofReal η := ENNReal.ofReal_add hh_nn hη.le
    _ = ENNReal.ofReal h + η_nn := by rw [ENNReal.ofReal_coe_nnreal]

/-- **Katok upper bound**: on a compact pseudometric space with its Borel `σ`-algebra, for any
ergodic measure `μ`, any `ε > 0`, and any `δ > 0`,
`katokUpperScaleEntropy μ f ε δ ≤ kolmogorovSinaiEntropy f μ`. -/
theorem katokUpperScaleEntropy_le_kolmogorovSinaiEntropy [PseudoMetricSpace X] [CompactSpace X]
    [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {f : X → X} (hErg : Ergodic f μ)
    {ε : ℝ} (hε : 0 < ε) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    katokUpperScaleEntropy μ f ε δ ≤ kolmogorovSinaiEntropy f μ := by
  classical
  obtain ⟨t, ht_fin, ht_cov⟩ :=
    Metric.totallyBounded_iff.mp (isCompact_univ (X := X)).totallyBounded (ε / 2) (half_pos hε)
  let s : Finset X := ht_fin.toFinset
  let e : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let B : Fin s.card → Set X := fun r ↦ Metric.ball (e r).val (ε / 2)
  let D : Fin s.card → Set X := fun r ↦ B r \ ⋃ (j : Fin s.card) (_ : j < r), B j
  have hD_sub : ∀ r, D r ⊆ B r := fun _ ↦ Set.sdiff_subset
  have hD_disj : Pairwise (Disjoint on D) := fun r₁ r₂ hne ↦ by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ hx₂.2 (Set.mem_iUnion₂.mpr ⟨r₁, hlt, hx₁.1⟩)
    · exact Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ hx₁.2 (Set.mem_iUnion₂.mpr ⟨r₂, hgt, hx₂.1⟩)
  have hD_univ : (⋃ r : Fin s.card, D r) = Set.univ := by
    refine Set.eq_univ_of_forall fun x ↦ ?_
    obtain ⟨c, hct, hxc⟩ := Set.mem_iUnion₂.mp (ht_cov (Set.mem_univ x))
    have hex : ∃ n : ℕ, ∃ hn : n < s.card, x ∈ B ⟨n, hn⟩ :=
      ⟨(e.symm ⟨c, ht_fin.mem_toFinset.mpr hct⟩).val,
          (e.symm ⟨c, ht_fin.mem_toFinset.mpr hct⟩).isLt,
        by simpa [B] using hxc⟩
    refine Set.mem_iUnion.mpr ⟨⟨Nat.find hex, (Nat.find_spec hex).1⟩, (Nat.find_spec hex).2, ?_⟩
    simp only [Set.mem_iUnion, not_exists]
    exact fun j hj hxj ↦ Nat.not_lt.mpr (Nat.find_min' hex ⟨j.isLt, hxj⟩) hj
  let P : Finpartition (Set.univ : Set X) :=
    Finpartition.ofErase (Finset.univ.image D)
      (Finset.supIndep_iff_pairwiseDisjoint.mpr fun u hu v hv huv ↦ by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
        exact hD_disj fun h ↦ huv (congrArg D h))
      (by rw [Finset.sup_id_set_eq_sUnion, Finset.coe_image, Finset.coe_univ, Set.image_univ,
        Set.sUnion_range, hD_univ])
  have hP_meas : ∀ A ∈ P.parts, MeasurableSet A := fun A hA ↦ by
    obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hA).2
    exact Metric.isOpen_ball.measurableSet.diff
      (MeasurableSet.biUnion (Set.to_countable _) fun _ _ ↦ Metric.isOpen_ball.measurableSet)
  have hP_diam : ∀ A ∈ P.parts, ∀ x ∈ A, ∀ y ∈ A, dist x y < ε := fun A hA x hx y hy ↦ by
    obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hA).2
    have hxB : dist x (e r).val < ε / 2 := Metric.mem_ball.mp (hD_sub r hx)
    have hyB : dist y (e r).val < ε / 2 := Metric.mem_ball.mp (hD_sub r hy)
    have htri := dist_triangle x (e r).val y
    rw [dist_comm (e r).val y] at htri
    linarith
  exact (katokUpperScaleEntropy_le_dynamicalPartitionEntropy_of_diam_lt
      hErg hP_meas hP_diam hδ).trans
    (le_iSup₂ (f := fun (Q : Finpartition (Set.univ : Set X)) (_ : ∀ A ∈ Q.parts, MeasurableSet A) ↦
      ENNReal.ofReal (dynamicalPartitionEntropy f μ Q)) P hP_meas)

/-- Combinatorial Hamming-ball counting bound: the number of words `w : Fin n → ι` that agree with
a fixed reference word `w₀` outside a subset of at most `⌊γ n⌋` coordinates is at most
`exp(n * (Real.negMulLog γ + Real.negMulLog (1 - γ) + γ * log |ι|))` for `0 < γ < 1/2`. -/
private lemma card_hamming_ball_le_exp {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (n : ℕ) {γ : ℝ} (hγ0 : 0 < γ) (hγhalf : γ < 1 / 2)
    (S : Finset (Fin n → ι))
    (hS : ∀ w ∈ S, ∀ w' ∈ S, ((Finset.univ.filter fun k : Fin n ↦ w k ≠ w' k).card : ℝ) ≤ γ * n) :
    (S.card : ℝ) ≤
      Real.exp ((n : ℝ) * (Real.negMulLog γ + Real.negMulLog (1 - γ) +
        γ * Real.log (Fintype.card ι))) := by
  classical
  by_cases hSne : S.Nonempty
  · obtain ⟨w₀, hw₀S⟩ := hSne
    let K : ℕ := Nat.floor (γ * n)
    have hK_le : (K : ℝ) ≤ γ * n := Nat.floor_le (by positivity)
    let diffSet : (Fin n → ι) → Finset (Fin n) := fun w ↦
      Finset.univ.filter fun k : Fin n ↦ w k ≠ w₀ k
    have hdiff_le : ∀ w ∈ S, (diffSet w).card ≤ K := fun w hw ↦
      Nat.le_floor (hS w hw w₀ hw₀S)
    let subs : Finset (Finset (Fin n)) :=
      (Finset.univ : Finset (Fin n)).powerset.filter (·.card ≤ K)
    have hmaps : ∀ w ∈ S, diffSet w ∈ subs := fun w hw ↦
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hdiff_le w hw⟩
    have hfiber : ∀ J ∈ subs,
        (S.filter fun w ↦ diffSet w = J).card ≤ (Fintype.card ι) ^ J.card := by
      intro J _
      let φ : (Fin n → ι) → (J → ι) := fun w k ↦ w k.val
      have hinj : Set.InjOn φ (S.filter fun w ↦ diffSet w = J : Set (Fin n → ι)) := by
        intro w₁ h₁ w₂ h₂ heq
        have hJ₁ : diffSet w₁ = J := (Finset.mem_filter.mp h₁).2
        have hJ₂ : diffSet w₂ = J := (Finset.mem_filter.mp h₂).2
        ext k
        by_cases hk : k ∈ J
        · exact congrFun heq ⟨k, hk⟩
        · have hk1 : w₁ k = w₀ k := by
            by_contra hne
            exact hk (hJ₁ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩)
          have hk2 : w₂ k = w₀ k := by
            by_contra hne
            exact hk (hJ₂ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩)
          rw [hk1, hk2]
      calc (S.filter fun w ↦ diffSet w = J).card
          ≤ Fintype.card (J → ι) :=
            Finset.card_le_card_of_injOn φ (fun _ _ ↦ Finset.mem_univ _) hinj
        _ = (Fintype.card ι) ^ J.card := by simp
    have hcard_sum : S.card ≤ ∑ J ∈ subs, (Fintype.card ι) ^ J.card := by
      calc S.card = ∑ J ∈ subs, (S.filter fun w ↦ diffSet w = J).card :=
            Finset.card_eq_sum_card_fiberwise hmaps
        _ ≤ ∑ J ∈ subs, (Fintype.card ι) ^ J.card := Finset.sum_le_sum hfiber
    have h1m : 0 < 1 - γ := by linarith
    have hratio_le : γ / (1 - γ) ≤ 1 := (div_le_one h1m).mpr (by linarith)
    have hratio_pos : 0 < γ / (1 - γ) := div_pos hγ0 h1m
    have hcard_pos : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
    have hchernoff : ∑ J ∈ subs, (γ ^ J.card * (1 - γ) ^ (n - J.card)) ≤ 1 := by
      have hfull : ∑ J ∈ (Finset.univ : Finset (Fin n)).powerset,
          γ ^ J.card * (1 - γ) ^ (n - J.card) = (γ + (1 - γ)) ^ n := by
        rw [add_pow]
        have hpart : (Finset.univ : Finset (Fin n)).powerset =
            (Finset.range (n + 1)).biUnion fun j ↦
              (Finset.univ : Finset (Fin n)).powersetCard j := by
          ext J
          simp only [Finset.mem_powerset, Finset.subset_univ, true_iff, Finset.mem_biUnion,
            Finset.mem_range, Finset.mem_powersetCard]
          exact ⟨J.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ J), trivial, rfl⟩
        rw [hpart, Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_congr rfl fun J hJ ↦ by rw [(Finset.mem_powersetCard.mp hJ).2]]
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          ring
        · intro a _ b _ hab
          exact Finset.disjoint_left.mpr fun J hJa hJb ↦
            hab ((Finset.mem_powersetCard.mp hJa).2.symm.trans (Finset.mem_powersetCard.mp hJb).2)
      calc ∑ J ∈ subs, (γ ^ J.card * (1 - γ) ^ (n - J.card))
          ≤ ∑ J ∈ (Finset.univ : Finset (Fin n)).powerset,
              γ ^ J.card * (1 - γ) ^ (n - J.card) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by
              positivity
        _ = (γ + (1 - γ)) ^ n := hfull
        _ = 1 := by simp
    have hterm : ∀ J ∈ subs,
        ((Fintype.card ι : ℝ) ^ J.card) *
          (γ ^ ((γ * n) : ℝ) * (1 - γ) ^ (((1 - γ) * n) : ℝ) *
            ((Fintype.card ι : ℝ) ^ (-(γ * n)))) ≤
          γ ^ J.card * (1 - γ) ^ (n - J.card) := by
      intro J hJ
      have hJle : (J.card : ℝ) ≤ γ * n :=
        (Nat.cast_le.mpr (Finset.mem_filter.mp hJ).2).trans hK_le
      have hJn : J.card ≤ n := by simpa using Finset.card_le_univ J
      have hι_le : (Fintype.card ι : ℝ) ^ J.card * (Fintype.card ι : ℝ) ^ (-(γ * n)) ≤ 1 := by
        rw [← Real.rpow_natCast, ← Real.rpow_add (by positivity)]
        exact Real.rpow_le_one_of_one_le_of_nonpos hcard_pos (by linarith)
      have hpow_le : γ ^ (γ * n) * (1 - γ) ^ ((1 - γ) * n) ≤
          γ ^ J.card * (1 - γ) ^ (n - J.card) := by
        have hrew1 : γ ^ (γ * n) * (1 - γ) ^ ((1 - γ) * n) =
            (1 - γ) ^ (n : ℝ) * (γ / (1 - γ)) ^ (γ * n) := by
          rw [Real.div_rpow hγ0.le h1m.le, div_eq_mul_inv, ← mul_assoc,
            mul_comm ((1 - γ) ^ (n : ℝ)), mul_assoc, ← Real.rpow_neg h1m.le,
            ← Real.rpow_add h1m]
          congr 2; ring
        have hrew2 : γ ^ J.card * (1 - γ) ^ (n - J.card) =
            (1 - γ) ^ (n : ℝ) * (γ / (1 - γ)) ^ (J.card : ℝ) := by
          rw [Real.div_rpow hγ0.le h1m.le, Real.rpow_natCast, Real.rpow_natCast,
            Real.rpow_natCast, div_eq_mul_inv, ← mul_assoc, mul_comm ((1 - γ) ^ n), mul_assoc]
          congr 1
          rw [← pow_sub₀ (1 - γ) h1m.ne' hJn]
        rw [hrew1, hrew2]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge hratio_pos hratio_le hJle) (by positivity)
      calc ((Fintype.card ι : ℝ) ^ J.card) *
            (γ ^ (γ * n) * (1 - γ) ^ ((1 - γ) * n) * (Fintype.card ι : ℝ) ^ (-(γ * n)))
          = ((Fintype.card ι : ℝ) ^ J.card * (Fintype.card ι : ℝ) ^ (-(γ * n))) *
              (γ ^ (γ * n) * (1 - γ) ^ ((1 - γ) * n)) := by ring
        _ ≤ 1 * (γ ^ J.card * (1 - γ) ^ (n - J.card)) :=
            mul_le_mul hι_le hpow_le (by positivity) zero_le_one
        _ = γ ^ J.card * (1 - γ) ^ (n - J.card) := one_mul _
    have hfactor_eq : γ ^ (γ * n) * (1 - γ) ^ ((1 - γ) * n) * (Fintype.card ι : ℝ) ^ (-(γ * n)) =
        Real.exp (-((n : ℝ) * (Real.negMulLog γ + Real.negMulLog (1 - γ) +
          γ * Real.log (Fintype.card ι)))) := by
      rw [Real.rpow_def_of_pos hγ0, Real.rpow_def_of_pos h1m,
        Real.rpow_def_of_pos (by positivity : (0 : ℝ) < Fintype.card ι),
        ← Real.exp_add, ← Real.exp_add]
      congr 1
      simp only [Real.negMulLog]
      ring
    have hsum_cast : (S.card : ℝ) ≤ ∑ J ∈ subs, (Fintype.card ι : ℝ) ^ J.card := by
      exact_mod_cast hcard_sum
    have hmul_le : (S.card : ℝ) *
        Real.exp (-((n : ℝ) * (Real.negMulLog γ + Real.negMulLog (1 - γ) +
          γ * Real.log (Fintype.card ι)))) ≤ 1 := by
      rw [← hfactor_eq]
      calc (S.card : ℝ) * _
          ≤ (∑ J ∈ subs, (Fintype.card ι : ℝ) ^ J.card) * _ :=
            mul_le_mul_of_nonneg_right hsum_cast (by positivity)
        _ = ∑ J ∈ subs, ((Fintype.card ι : ℝ) ^ J.card) * _ := Finset.sum_mul _ _ _
        _ ≤ ∑ J ∈ subs, (γ ^ J.card * (1 - γ) ^ (n - J.card)) := Finset.sum_le_sum hterm
        _ ≤ 1 := hchernoff
    calc (S.card : ℝ)
        = ((S.card : ℝ) * Real.exp (-((n : ℝ) * (Real.negMulLog γ + Real.negMulLog (1 - γ) +
            γ * Real.log (Fintype.card ι))))) *
            Real.exp ((n : ℝ) * (Real.negMulLog γ + Real.negMulLog (1 - γ) +
              γ * Real.log (Fintype.card ι))) := by
          rw [mul_assoc, ← Real.exp_add]; simp
      _ ≤ 1 * Real.exp ((n : ℝ) * (Real.negMulLog γ + Real.negMulLog (1 - γ) +
            γ * Real.log (Fintype.card ι))) :=
          mul_le_mul_of_nonneg_right hmul_le (Real.exp_pos _).le
      _ = Real.exp _ := one_mul _
  · rw [Finset.not_nonempty_iff_eq_empty.mp hSne]; simp [(Real.exp_pos _).le]

/-- **Katok lower bound for any finite measurable partition**: on a compact metric space with
Borel `σ`-algebra, for any ergodic probability system `(f, μ)`, any finite measurable partition `P`,
any `0 < δ < 1`, and any `η > 0`, there exists `ε₀ > 0` such that for all `0 < ε ≤ ε₀`,
`ENNReal.ofReal (h_μ(f, P) - η) ≤ katokLowerScaleEntropy μ f ε δ`. -/
theorem exists_pos_le_katokLowerScaleEntropy_of_finpartition {Y : Type*} [MetricSpace Y]
    [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure Y} [IsProbabilityMeasure μ] {f : Y → Y} (hErg : Ergodic f μ)
    {P : Finpartition (Set.univ : Set Y)} (hP : ∀ A ∈ P.parts, MeasurableSet A)
    {δ : ℝ≥0∞} (hδ1 : δ < 1) {η : ℝ} (hη : 0 < η) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ENNReal.ofReal (dynamicalPartitionEntropy f μ P - η) ≤ katokLowerScaleEntropy μ f ε δ := by
  classical
  let h := dynamicalPartitionEntropy f μ P
  by_cases hhη : h ≤ η
  · refine ⟨1, zero_lt_one, fun _ _ _ ↦ ?_⟩
    rw [ENNReal.ofReal_eq_zero.mpr (by linarith)]
    exact zero_le
  push Not at hhη
  have hcard_pos : 0 < P.parts.card :=
    (P.parts_nonempty (fun h0 ↦ by
      have := measure_univ (μ := μ)
      rw [h0, Set.bot_eq_empty, measure_empty] at this
      exact zero_ne_one this)).card_pos
  have : Nonempty P.parts := Finset.Nonempty.coe_sort (Finset.card_pos.mp hcard_pos)
  let errFn : ℝ → ℝ := fun t ↦
    Real.negMulLog (2 * t) + Real.negMulLog (1 - 2 * t) + (2 * t) * Real.log P.parts.card
  have hcont : Continuous errFn := by dsimp only [errFn]; fun_prop
  have hval0 : errFn 0 = 0 := by simp [errFn]
  have hnhds : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), errFn t < η / 2 :=
    (hcont.continuousAt (x := 0)).eventually (by rw [hval0]; exact gt_mem_nhds (half_pos hη))
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.eventually_nhds_iff.mp hnhds
  let γ : ℝ := min (r₀ / 2) (1 / 8)
  have hγ_pos : 0 < γ := lt_min (half_pos hr₀_pos) (by norm_num)
  have h2γ_half : 2 * γ < 1 / 2 := by
    have : γ ≤ 1 / 8 := min_le_right _ _
    linarith
  have hγ_err : Real.negMulLog (2 * γ) + Real.negMulLog (1 - 2 * γ) +
      (2 * γ) * Real.log P.parts.card < η / 2 := by
    refine hr₀ ?_
    rw [Real.dist_eq, sub_zero, abs_of_pos hγ_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₀_pos)
  have hγ_each_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (γ / (2 * P.parts.card)) :=
    ENNReal.ofReal_pos.mpr (by positivity)
  have hK_ex : ∀ A ∈ P.parts, ∃ K : Set Y, K ⊆ A ∧ IsCompact K ∧
      μ (A \ K) < ENNReal.ofReal (γ / (2 * P.parts.card)) := fun A hA ↦
    (hP A hA).exists_isCompact_sdiff_lt (measure_ne_top μ A) hγ_each_pos.ne'
  choose K hKA hKcomp hKdiff using fun (A : P.parts) ↦ hK_ex A.val A.property
  -- Pairwise positive distance between distinct `K A` and `K B`.
  have hsep_pair : ∀ (A B : P.parts), A ≠ B →
      ∃ dAB : ℝ, 0 < dAB ∧ ∀ x ∈ K A, ∀ y ∈ K B, dAB ≤ dist x y := by
    intro A B hAB
    have hdisj : Disjoint (K A) (K B) :=
      (P.disjoint A.property B.property (fun h ↦ hAB (Subtype.ext h))).mono (hKA A) (hKA B)
    have hopen : IsOpen (K B)ᶜ := (hKcomp B).isClosed.isOpen_compl
    have hsub : K A ⊆ (K B)ᶜ := hdisj.subset_compl_right
    obtain ⟨r, hr_pos, hr_sub⟩ := (hKcomp A).exists_thickening_subset_open hopen hsub
    refine ⟨r, hr_pos, fun x hx y hy ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    have hy_th : y ∈ Metric.thickening r (K A) :=
      Metric.mem_thickening_iff.mpr ⟨x, hx, by rwa [dist_comm]⟩
    exact hr_sub hy_th hy
  let pairs := (Finset.univ : Finset (P.parts × P.parts)).filter fun p ↦ p.1 ≠ p.2
  choose dPair hdPair_pos hdPair_le using fun (p : {p // p ∈ pairs}) ↦
    hsep_pair p.val.1 p.val.2 (Finset.mem_filter.mp p.property).2
  let dMin : ℝ :=
    if hne : pairs.Nonempty then
      (pairs.attach.image dPair).min' (Finset.Nonempty.image (Finset.attach_nonempty_iff.mpr hne) _)
    else 1
  have hdMin_pos : 0 < dMin := by
    dsimp only [dMin]
    split_ifs with hne
    · rw [Finset.lt_min'_iff]
      intro d hd
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hd
      exact hdPair_pos p
    · exact zero_lt_one
  have hdMin_le : ∀ (A B : P.parts), A ≠ B → ∀ x ∈ K A, ∀ y ∈ K B, dMin ≤ dist x y := by
    intro A B hAB x hx y hy
    have hp : (A, B) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAB⟩
    have hne : pairs.Nonempty := ⟨(A, B), hp⟩
    have hle1 : dMin ≤ dPair ⟨(A, B), hp⟩ := by
      dsimp only [dMin]
      split_ifs
      · exact Finset.min'_le _ _ (Finset.mem_image_of_mem dPair (Finset.mem_attach _ _))
    exact hle1.trans (hdPair_le ⟨(A, B), hp⟩ x hx y hy)
  refine ⟨dMin / 3, by linarith, fun ε hε hε_le ↦ ?_⟩
  let Bbad : Set Y := (⋃ A : P.parts, K A)ᶜ
  have hBbad_meas : MeasurableSet Bbad :=
    (MeasurableSet.iUnion fun A : P.parts ↦ (hKcomp A).isClosed.measurableSet).compl
  have hBbad_lt : μ.real Bbad < γ / 2 := by
    have hsub_diff : Bbad ⊆ ⋃ A : P.parts, (A.val \ K A) := fun x hx ↦
      let ⟨A, hA, hxA⟩ := exists_atom_mem_parts P x
      Set.mem_iUnion.mpr ⟨⟨A, hA⟩, hxA, fun hxK ↦ hx (Set.mem_iUnion.mpr ⟨⟨A, hA⟩, hxK⟩)⟩
    have hμ_lt : μ Bbad < ENNReal.ofReal (γ / 2) := by
      have hreal_lt : ∑ A : P.parts, μ.real (A.val \ K A) < γ / 2 := by
        calc ∑ A : P.parts, μ.real (A.val \ K A)
            < ∑ _A : P.parts, (γ / (2 * P.parts.card)) :=
              Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun A _ ↦
                ((ENNReal.toReal_lt_toReal (measure_ne_top μ _) ENNReal.ofReal_ne_top).mpr
                  (hKdiff A)).trans_eq (ENNReal.toReal_ofReal (by positivity))
          _ = (P.parts.card : ℝ) * (γ / (2 * P.parts.card)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
          _ = γ / 2 := by field_simp
      have hsum_eq : (∑ A : P.parts, μ (A.val \ K A)) =
          ENNReal.ofReal (∑ A : P.parts, μ.real (A.val \ K A)) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ measureReal_nonneg)]
        exact Finset.sum_congr rfl fun A _ ↦ (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm
      calc μ Bbad ≤ μ (⋃ A : P.parts, (A.val \ K A)) := measure_mono hsub_diff
        _ ≤ ∑ A : P.parts, μ (A.val \ K A) := measure_iUnion_fintype_le _ _
        _ = ENNReal.ofReal (∑ A : P.parts, μ.real (A.val \ K A)) := hsum_eq
        _ < ENNReal.ofReal (γ / 2) := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hreal_lt
    exact ((ENNReal.toReal_lt_toReal (measure_ne_top μ Bbad) ENNReal.ofReal_ne_top).mpr
      hμ_lt).trans_eq (ENNReal.toReal_ofReal (by positivity))
  have hSMB := hErg.ae_tendsto_infoFun_dynamicalRefinement_div hP
  have hBirk := hErg.ae_tendsto_birkhoffAverage_indicator_prob hBbad_meas
  let η' : ℝ := η / 2 - (Real.negMulLog (2 * γ) + Real.negMulLog (1 - 2 * γ) +
    (2 * γ) * Real.log P.parts.card)
  have hη'_pos : 0 < η' := sub_pos.mpr hγ_err
  let Good : ℕ → Set Y := fun N ↦
    {x : Y | ∀ n ≥ N,
      h - η / 2 ≤ (1 / (n : ℝ)) * infoFun μ (P.dynamicalRefinement f n) x ∧
      birkhoffAverage ℝ f (Bbad.indicator 1) n x ≤ γ}
  have hGood_mono : Monotone Good := fun _ _ hmn _ hx k hk ↦ hx k (hmn.trans hk)
  have hGood_union : μ (⋃ N : ℕ, Good N) = 1 := by
    rw [← measure_univ (μ := μ)]
    refine measure_congr (Filter.EventuallyEqSet.symm ?_)
    filter_upwards [hSMB, hBirk] with x hx1 hx2
    refine ⟨fun _ ↦ Set.mem_iUnion.mpr ?_, fun _ ↦ Set.mem_univ x⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((hx1.eventually (lt_mem_nhds (sub_lt_self h (half_pos hη)))).and
        (hx2.eventually (gt_mem_nhds (hBbad_lt.trans (half_lt_self hγ_pos)))))
    exact ⟨N, fun n hn ↦ ⟨(hN n hn).1.le, (hN n hn).2.le⟩⟩
  have htendG : Tendsto (fun N ↦ μ (Good N)) atTop (𝓝 1) :=
    hGood_union ▸ tendsto_measure_iUnion_atTop hGood_mono
  have hrem_pos : 0 < 1 - δ := tsub_pos_of_lt hδ1
  let τ : ℝ≥0∞ := (1 - δ) / 2
  have hτ_pos : 0 < τ := ENNReal.div_pos hrem_pos.ne' (by norm_num)
  have hτ_le1 : τ ≤ 1 := by
    calc (1 - δ) / 2 ≤ (1 : ℝ≥0∞) / 2 := ENNReal.div_le_div_right tsub_le_self 2
      _ ≤ 1 := ENNReal.div_le_of_le_mul (by norm_num)
  have hτ_ne_top : τ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hτ_le1
  have hτ_lt : 1 - τ < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hτ_pos.ne'
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (htendG.eventually (lt_mem_nhds hτ_lt))
  have hG_gt : 1 - τ < μ (Good N₀) := hN₀ N₀ le_rfl
  rw [katokLowerScaleEntropy_def]
  have hle_ereal : ((h - η : ℝ) : EReal) ≤
      expGrowthInf fun n ↦ (katokBallMincard μ f n ε δ : ℝ≥0∞) := by
    refine Eventually.le_expGrowthInf ?_
    have hτ_real_pos : 0 < τ.toReal := ENNReal.toReal_pos hτ_pos.ne' hτ_ne_top
    have htend_exp : Tendsto (fun n : ℕ ↦ τ.toReal * Real.exp ((n : ℝ) * η')) atTop atTop :=
      Tendsto.const_mul_atTop hτ_real_pos
        (Real.tendsto_exp_atTop.comp (Tendsto.atTop_mul_const hη'_pos tendsto_natCast_atTop_atTop))
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (htend_exp.eventually (eventually_ge_atTop (1 : ℝ)))
    refine eventually_atTop.mpr ⟨max (max N₀ 1) N₁, fun n hn ↦ ?_⟩
    have hn0 : N₀ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
    have hn1 : 1 ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
    have hnN1 : N₁ ≤ n := (le_max_right _ _).trans hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    rw [show ((h - η : ℝ) : EReal) * (n : EReal) = (((h - η) * (n : ℝ) : ℝ) : EReal) by norm_cast,
      EReal.exp_coe]
    have hbound : ∀ S : Finset Y, 1 - δ < μ (⋃ x ∈ S, bowenBall f n x ε) →
        ENNReal.ofReal (Real.exp ((h - η) * n)) ≤ (S.card : ℝ≥0∞) := by
      intro S hScov
      let U : Set Y := (⋃ x ∈ S, bowenBall f n x ε) ∩ Good N₀
      have hGood_meas : MeasurableSet (Good N₀) := by
        have hEq : Good N₀ = ⋂ (m : ℕ), ⋂ (_ : N₀ ≤ m),
            ({x : Y | h - η / 2 ≤ (1 / (m : ℝ)) * infoFun μ (P.dynamicalRefinement f m) x} ∩
             {x : Y | birkhoffAverage ℝ f (Bbad.indicator 1) m x ≤ γ}) := by
          ext x; simp [Good]
        rw [hEq]
        refine MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦ ?_
        have hinfo_meas : Measurable fun x : Y ↦
            (1 / (m : ℝ)) * infoFun μ (P.dynamicalRefinement f m) x := by
          refine measurable_const.mul ?_
          rw [show infoFun μ (P.dynamicalRefinement f m) =
            fun x ↦ ∑ A ∈ (P.dynamicalRefinement f m).parts,
              A.indicator (fun _ ↦ -Real.log (μ.real A)) x from funext (infoFun_def μ _)]
          exact Finset.measurable_sum _ fun A hA ↦
            measurable_const.indicator
              (P.measurableSet_of_mem_dynamicalRefinement hP hErg.measurable m hA)
        have hbirk_meas : Measurable fun x : Y ↦
            birkhoffAverage ℝ f (Bbad.indicator (1 : Y → ℝ)) m x := by
          have hfn : (fun x : Y ↦ birkhoffAverage ℝ f (Bbad.indicator (1 : Y → ℝ)) m x) =
              fun x : Y ↦ (m : ℝ)⁻¹ * ∑ k ∈ Finset.range m,
                Bbad.indicator (1 : Y → ℝ) (f^[k] x) := by
            ext x; simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
          rw [hfn]
          exact measurable_const.mul (Finset.measurable_sum _ fun k _ ↦
            (measurable_const.indicator hBbad_meas).comp (hErg.measurable.iterate k))
        exact (measurableSet_le measurable_const hinfo_meas).inter
          (measurableSet_le hbirk_meas measurable_const)
      have hμU_ge : τ ≤ μ U := by
        have hadd : μ (⋃ x ∈ S, bowenBall f n x ε) ≤ μ U + μ (Good N₀)ᶜ :=
          (measure_mono fun x hx ↦ if hG : x ∈ Good N₀ then Or.inl ⟨hx, hG⟩ else Or.inr hG).trans
            (measure_union_le _ _)
        have hcompl_lt : μ (Good N₀)ᶜ < τ := by
          rw [prob_compl_eq_one_sub hGood_meas]
          exact ENNReal.sub_lt_of_lt_add prob_le_one
            ((add_tsub_cancel_of_le hτ_le1).symm.trans_lt (ENNReal.add_lt_add_left hτ_ne_top hG_gt))
        have h2τ : τ + τ = 1 - δ := by
          dsimp only [τ]; rw [← two_mul, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
        exact ENNReal.le_of_add_le_add_right hτ_ne_top
          (h2τ.le.trans (hScov.le.trans (hadd.trans (add_le_add_right hcompl_lt.le _))))
      -- Partition `U` into atoms of `P_f^{(n)}` that intersect `U`:
      let 𝒜 : Finset (Set Y) := (P.dynamicalRefinement f n).parts.filter fun A ↦ (A ∩ U).Nonempty
      -- Each `A ∈ 𝒜` has `μ(A) ≤ exp(-n(h - η/2))`!
      have hA_meas : ∀ A ∈ 𝒜, μ.real A ≤ Real.exp (-(n : ℝ) * (h - η / 2)) := by
        intro A hA
        obtain ⟨hAp, x, hxA, _, hxG⟩ := Finset.mem_filter.mp hA
        have hinfo := (hxG n hn0).1
        rw [infoFun_apply_of_mem μ hAp hxA] at hinfo
        by_cases hμ0 : μ.real A = 0
        · rw [hμ0]; exact (Real.exp_pos _).le
        · have hpos : 0 < μ.real A := lt_of_le_of_ne measureReal_nonneg (Ne.symm hμ0)
          have hlog : (n : ℝ) * (h - η / 2) ≤ -Real.log (μ.real A) := by
            have := mul_le_mul_of_nonneg_left hinfo hn_pos.le
            rwa [← mul_assoc, mul_one_div_cancel hn_pos.ne', one_mul] at this
          calc μ.real A = Real.exp (Real.log (μ.real A)) := (Real.exp_log hpos).symm
            _ ≤ Real.exp (-(n : ℝ) * (h - η / 2)) := Real.exp_le_exp.mpr (by linarith)
      have hAc_le : ∀ c ∈ S,
          ((𝒜.filter fun A ↦ (A ∩ (bowenBall f n c ε ∩ Good N₀)).Nonempty).card : ℝ) ≤
            Real.exp ((n : ℝ) * (Real.negMulLog (2 * γ) + Real.negMulLog (1 - 2 * γ) +
              (2 * γ) * Real.log P.parts.card)) := by
        intro c _
        let 𝒜c := 𝒜.filter fun A ↦ (A ∩ (bowenBall f n c ε ∩ Good N₀)).Nonempty
        have hitin : ∀ A ∈ 𝒜c, ∀ k : Fin n, ∃ C : P.parts, A ⊆ f^[k.val] ⁻¹' C.val := fun A hA k ↦
          let ⟨C, hC, hAC⟩ := exists_subset_preimage_of_mem_dynRef k.isLt
            (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).1
          ⟨⟨C, hC⟩, hAC⟩
        choose itin hitin_sub using fun (A : {A // A ∈ 𝒜c}) (k : Fin n) ↦ hitin A.val A.property k
        have hinj : Function.Injective itin := fun A₁ A₂ heq ↦ Subtype.ext <|
          eq_of_forall_mem_preimage_dynRef n
            (Finset.mem_filter.mp (Finset.mem_filter.mp A₁.property).1).1
            (Finset.mem_filter.mp (Finset.mem_filter.mp A₂.property).1).1 fun k hk ↦
            ⟨(itin A₁ ⟨k, hk⟩).val, (itin A₁ ⟨k, hk⟩).property, hitin_sub A₁ ⟨k, hk⟩,
              congrFun heq ⟨k, hk⟩ ▸ hitin_sub A₂ ⟨k, hk⟩⟩
        let W : Finset (Fin n → P.parts) := 𝒜c.attach.image itin
        have hWcard : W.card = 𝒜c.card := by
          rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]
        rw [← hWcard]
        -- Any two `w₁, w₂ ∈ W` disagree on at most `2γ n` coordinates!
        have hW_ham : ∀ w₁ ∈ W, ∀ w₂ ∈ W,
            ((Finset.univ.filter fun k : Fin n ↦ w₁ k ≠ w₂ k).card : ℝ) ≤ (2 * γ) * n := by
          intro w₁ hw₁ w₂ hw₂
          obtain ⟨A₁, -, rfl⟩ := Finset.mem_image.mp hw₁
          obtain ⟨A₂, -, rfl⟩ := Finset.mem_image.mp hw₂
          obtain ⟨x₁, hx₁A, hx₁B, hx₁G⟩ := (Finset.mem_filter.mp A₁.property).2
          obtain ⟨x₂, hx₂A, hx₂B, hx₂G⟩ := (Finset.mem_filter.mp A₂.property).2
          -- If `itin A₁ k ≠ itin A₂ k`, then `f^k x₁ ∈ Bbad` or `f^k x₂ ∈ Bbad`!
          have hsub_bad : (Finset.univ.filter fun k : Fin n ↦ itin A₁ k ≠ itin A₂ k) ⊆
              (Finset.univ.filter fun k : Fin n ↦ f^[k.val] x₁ ∈ Bbad) ∪
              (Finset.univ.filter fun k : Fin n ↦ f^[k.val] x₂ ∈ Bbad) := by
            intro k hk
            have hne := (Finset.mem_filter.mp hk).2
            rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
            by_contra hboth
            push Not at hboth
            have h1in : f^[k.val] x₁ ∉ Bbad := fun h ↦ (hboth.1 (Finset.mem_univ k)) h
            have h2in : f^[k.val] x₂ ∉ Bbad := fun h ↦ (hboth.2 (Finset.mem_univ k)) h
            obtain ⟨C₁, h1K⟩ := Set.mem_iUnion.mp (Set.not_notMem.mp h1in)
            obtain ⟨C₂, h2K⟩ := Set.mem_iUnion.mp (Set.not_notMem.mp h2in)
            have hC1eq : C₁ = itin A₁ k := Subtype.ext <|
              eq_of_mem_parts_of_mem C₁.property (itin A₁ k).property (hKA C₁ h1K)
                  (hitin_sub A₁ k hx₁A)
            have hC2eq : C₂ = itin A₂ k := Subtype.ext <|
              eq_of_mem_parts_of_mem C₂.property (itin A₂ k).property (hKA C₂ h2K)
                  (hitin_sub A₂ k hx₂A)
            have hCne : C₁ ≠ C₂ := by rwa [hC1eq, hC2eq]
            have hdist_ge : dMin ≤ dist (f^[k.val] x₁) (f^[k.val] x₂) :=
              hdMin_le C₁ C₂ hCne _ h1K _ h2K
            have hd1 : dist (f^[k.val] x₁) (f^[k.val] c) < ε :=
                mem_bowenBall_iff.mp hx₁B k.val k.isLt
            have hd2 : dist (f^[k.val] x₂) (f^[k.val] c) < ε :=
                mem_bowenBall_iff.mp hx₂B k.val k.isLt
            have htri := dist_triangle (f^[k.val] x₁) (f^[k.val] c) (f^[k.val] x₂)
            rw [dist_comm (f^[k.val] c) (f^[k.val] x₂)] at htri
            linarith
          have hbirk_card : ∀ x : Y, birkhoffAverage ℝ f (Bbad.indicator 1) n x ≤ γ →
              ((Finset.univ.filter fun k : Fin n ↦ f^[k.val] x ∈ Bbad).card : ℝ) ≤ γ * n := by
            intro x hbx
            have hsum_eq : birkhoffSum f (Bbad.indicator (1 : Y → ℝ)) n x =
                ((Finset.univ.filter fun k : Fin n ↦ f^[k.val] x ∈ Bbad).card : ℝ) := by
              rw [birkhoffSum, Finset.sum_range, Finset.card_filter, Nat.cast_sum]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              by_cases hmem : f^[k.val] x ∈ Bbad
              · simp [hmem]
              · simp [hmem]
            have havg : (n : ℝ)⁻¹ * birkhoffSum f (Bbad.indicator (1 : Y → ℝ)) n x ≤ γ := by
              simpa [birkhoffAverage, smul_eq_mul] using hbx
            rw [hsum_eq] at havg
            have := mul_le_mul_of_nonneg_left havg hn_pos.le
            rwa [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul, mul_comm] at this
          have hc1 := hbirk_card x₁ (hx₁G n hn0).2
          have hc2 := hbirk_card x₂ (hx₂G n hn0).2
          have hcard_le : (Finset.univ.filter fun k : Fin n ↦ itin A₁ k ≠ itin A₂ k).card ≤
              (Finset.univ.filter fun k : Fin n ↦ f^[k.val] x₁ ∈ Bbad).card +
              (Finset.univ.filter fun k : Fin n ↦ f^[k.val] x₂ ∈ Bbad).card :=
            (Finset.card_le_card hsub_bad).trans (Finset.card_union_le _ _)
          have hcard_r : ((Finset.univ.filter fun k : Fin n ↦ itin A₁ k ≠ itin A₂ k).card : ℝ) ≤
              ((Finset.univ.filter fun k : Fin n ↦ f^[k.val] x₁ ∈ Bbad).card : ℝ) +
              ((Finset.univ.filter fun k : Fin n ↦ f^[k.val] x₂ ∈ Bbad).card : ℝ) := by
            exact_mod_cast hcard_le
          linarith
        simpa [Fintype.card_coe] using
          card_hamming_ball_le_exp n (by positivity : 0 < 2 * γ) h2γ_half W hW_ham
      have h𝒜_cov : U ⊆ ⋃ A ∈ 𝒜, A := fun x hx ↦ by
        obtain ⟨A, hA, hxA⟩ := exists_atom_mem_parts (P.dynamicalRefinement f n) x
        exact Set.mem_iUnion₂.mpr ⟨A, Finset.mem_filter.mpr ⟨hA, ⟨x, hxA, hx⟩⟩, hxA⟩
      have hτ_le_sum : τ.toReal ≤ ∑ A ∈ 𝒜, μ.real A := by
        have hdisj : (𝒜 : Set (Set Y)).PairwiseDisjoint id := fun A hA B hB hne ↦
          (P.dynamicalRefinement f n).disjoint (Finset.mem_filter.mp hA).1
            (Finset.mem_filter.mp hB).1 hne
        have hmeas : ∀ A ∈ 𝒜, MeasurableSet A := fun A hA ↦
          P.measurableSet_of_mem_dynamicalRefinement hP hErg.measurable n
            (Finset.mem_filter.mp hA).1
        have hbi := measureReal_biUnion_finset (μ := μ) (f := id) hdisj (fun A hA ↦ hmeas A hA)
        have hle1 : τ ≤ μ (⋃ A ∈ 𝒜, A) := hμU_ge.trans (measure_mono h𝒜_cov)
        simpa only [id_eq] using (ENNReal.toReal_mono (measure_ne_top μ _) hle1).trans_eq hbi
      have h𝒜_card_le : (𝒜.card : ℝ) ≤ (S.card : ℝ) *
          Real.exp ((n : ℝ) * (Real.negMulLog (2 * γ) + Real.negMulLog (1 - 2 * γ) +
            (2 * γ) * Real.log P.parts.card)) := by
        have hsub_bi : 𝒜 ⊆ S.biUnion fun c ↦
            𝒜.filter fun A ↦ (A ∩ (bowenBall f n c ε ∩ Good N₀)).Nonempty := by
          intro A hA
          obtain ⟨_, x, hxA, hxS, hxG⟩ := Finset.mem_filter.mp hA
          obtain ⟨c, hcS, hxc⟩ := Set.mem_iUnion₂.mp hxS
          exact Finset.mem_biUnion.mpr ⟨c, hcS, Finset.mem_filter.mpr ⟨hA, ⟨x, hxA, hxc, hxG⟩⟩⟩
        have hnat : 𝒜.card ≤ ∑ c ∈ S,
            (𝒜.filter fun A ↦ (A ∩ (bowenBall f n c ε ∩ Good N₀)).Nonempty).card :=
          (Finset.card_le_card hsub_bi).trans Finset.card_biUnion_le
        calc (𝒜.card : ℝ)
            ≤ ∑ c ∈ S, ((𝒜.filter fun A ↦
                (A ∩ (bowenBall f n c ε ∩ Good N₀)).Nonempty).card : ℝ) := by
              exact_mod_cast hnat
          _ ≤ ∑ _c ∈ S, Real.exp ((n : ℝ) * (Real.negMulLog (2 * γ) + Real.negMulLog (1 - 2 * γ) +
                (2 * γ) * Real.log P.parts.card)) := Finset.sum_le_sum hAc_le
          _ = (S.card : ℝ) * Real.exp _ := by rw [Finset.sum_const, nsmul_eq_mul]
      have hS_real : Real.exp ((h - η) * n) ≤ (S.card : ℝ) := by
        have h1 : τ.toReal ≤ (𝒜.card : ℝ) * Real.exp (-(n : ℝ) * (h - η / 2)) := by
          calc τ.toReal ≤ ∑ A ∈ 𝒜, μ.real A := hτ_le_sum
            _ ≤ ∑ _A ∈ 𝒜, Real.exp (-(n : ℝ) * (h - η / 2)) := Finset.sum_le_sum hA_meas
            _ = (𝒜.card : ℝ) * Real.exp (-(n : ℝ) * (h - η / 2)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        have h2 : τ.toReal ≤ (S.card : ℝ) * Real.exp (-(n : ℝ) * (h - η + η')) := by
          have hexp_eq : Real.exp ((n : ℝ) * (Real.negMulLog (2 * γ) + Real.negMulLog (1 - 2 * γ) +
              (2 * γ) * Real.log P.parts.card)) * Real.exp (-(n : ℝ) * (h - η / 2)) =
              Real.exp (-(n : ℝ) * (h - η + η')) := by
            rw [← Real.exp_add]; congr 1; dsimp only [η']; ring
          calc τ.toReal ≤ (𝒜.card : ℝ) * Real.exp (-(n : ℝ) * (h - η / 2)) := h1
            _ ≤ ((S.card : ℝ) * Real.exp ((n : ℝ) * (Real.negMulLog (2 * γ) +
                  Real.negMulLog (1 - 2 * γ) + (2 * γ) * Real.log P.parts.card))) *
                  Real.exp (-(n : ℝ) * (h - η / 2)) :=
                mul_le_mul_of_nonneg_right h𝒜_card_le (Real.exp_pos _).le
            _ = (S.card : ℝ) * Real.exp (-(n : ℝ) * (h - η + η')) := by rw [mul_assoc, hexp_eq]
        have h3 : (1 : ℝ) ≤ τ.toReal * Real.exp ((n : ℝ) * η') := hN₁ n hnN1
        calc Real.exp ((h - η) * n) = 1 * Real.exp ((h - η) * n) := (one_mul _).symm
          _ ≤ (τ.toReal * Real.exp ((n : ℝ) * η')) * Real.exp ((h - η) * n) :=
              mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
          _ = τ.toReal * Real.exp ((n : ℝ) * (h - η + η')) := by
              rw [mul_assoc, ← Real.exp_add]; congr 2; ring
          _ ≤ ((S.card : ℝ) * Real.exp (-(n : ℝ) * (h - η + η'))) *
                Real.exp ((n : ℝ) * (h - η + η')) :=
              mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
          _ = (S.card : ℝ) := by rw [mul_assoc, ← Real.exp_add]; simp
      calc ENNReal.ofReal (Real.exp ((h - η) * n))
          ≤ ENNReal.ofReal (S.card : ℝ) := ENNReal.ofReal_le_ofReal hS_real
        _ = (S.card : ℝ≥0∞) := ENNReal.ofReal_natCast S.card
    -- Convert `katokBallMincard` lower bound from `ℕ∞` to `ℝ≥0∞`.
    have hcard_enat : (Nat.ceil (Real.exp ((h - η) * n)) : ℕ∞) ≤
        katokBallMincard μ f n ε δ := by
      refine le_iInf₂ fun S hScov ↦ Nat.cast_le.mpr (Nat.ceil_le.mpr ?_)
      have h1 := hbound S hScov
      rw [← ENNReal.ofReal_natCast] at h1
      exact (ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg _)).mp h1
    calc ENNReal.ofReal (Real.exp ((h - η) * n))
        ≤ ENNReal.ofReal (Nat.ceil (Real.exp ((h - η) * n)) : ℝ) :=
          ENNReal.ofReal_le_ofReal (Nat.le_ceil _)
      _ = ((Nat.ceil (Real.exp ((h - η) * n)) : ℕ∞) : ℝ≥0∞) := by
          rw [ENNReal.ofReal_natCast, ENat.toENNReal_coe]
      _ ≤ (katokBallMincard μ f n ε δ : ℝ≥0∞) := ENat.toENNReal_mono hcard_enat
  calc ENNReal.ofReal (h - η) = ((ENNReal.ofReal (h - η) : ℝ≥0∞) : EReal).toENNReal :=
        EReal.toENNReal_coe.symm
    _ = ((h - η : ℝ) : EReal).toENNReal := by
        rw [EReal.coe_ennreal_ofReal, max_eq_left (by linarith)]
    _ ≤ (expGrowthInf fun n ↦ (katokBallMincard μ f n ε δ : ℝ≥0∞)).toENNReal :=
        EReal.toENNReal_le_toENNReal hle_ereal

/-- **Katok's Entropy Formula (lower scale entropy)**: on a compact metric space with its Borel
`σ`-algebra, for any ergodic probability system `(f, μ)` and any `0 < δ < 1`,
$\lim_{\varepsilon \to 0^+} \underline{h}_\mu(f, \varepsilon, \delta) = h_\mu(f)$ in `ℝ≥0∞`. -/
theorem tendsto_katokLowerScaleEntropy_eq_kolmogorovSinaiEntropy {Y : Type*} [MetricSpace Y]
    [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure Y} [IsProbabilityMeasure μ] {f : Y → Y} (hErg : Ergodic f μ)
    {δ : ℝ≥0∞} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Tendsto (fun ε : ℝ ↦ katokLowerScaleEntropy μ f ε δ) (𝓝[>] 0)
      (𝓝 (kolmogorovSinaiEntropy f μ)) := by
  have hsup : ⨆ ε ∈ Set.Ioi (0 : ℝ), katokLowerScaleEntropy μ f ε δ =
      kolmogorovSinaiEntropy f μ := by
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun ε hε ↦ (katokLowerScaleEntropy_le_upper μ f ε δ).trans
        (katokUpperScaleEntropy_le_kolmogorovSinaiEntropy hErg hε hδ0)
    · rw [kolmogorovSinaiEntropy_def]
      refine iSup₂_le fun P hP ↦ ?_
      refine ENNReal.le_of_forall_pos_le_add fun η_nn hη_pos _ ↦ ?_
      let η : ℝ := (η_nn : ℝ)
      have hη : 0 < η := NNReal.coe_pos.mpr hη_pos
      obtain ⟨ε₀, hε₀, hlow⟩ :=
        exists_pos_le_katokLowerScaleEntropy_of_finpartition hErg hP hδ1 hη
      have h1 : ENNReal.ofReal (dynamicalPartitionEntropy f μ P - η) ≤
          ⨆ ε ∈ Set.Ioi (0 : ℝ), katokLowerScaleEntropy μ f ε δ :=
        (hlow ε₀ hε₀ le_rfl).trans
          (le_iSup₂ (f := fun ε (_ : ε ∈ Set.Ioi (0 : ℝ)) ↦ katokLowerScaleEntropy μ f ε δ) ε₀ hε₀)
      calc ENNReal.ofReal (dynamicalPartitionEntropy f μ P)
          ≤ ENNReal.ofReal ((dynamicalPartitionEntropy f μ P - η) + η) :=
            ENNReal.ofReal_le_ofReal (by linarith)
        _ ≤ ENNReal.ofReal (dynamicalPartitionEntropy f μ P - η) + ENNReal.ofReal η :=
            ENNReal.ofReal_add_le
        _ ≤ (⨆ ε ∈ Set.Ioi (0 : ℝ), katokLowerScaleEntropy μ f ε δ) + η_nn := by
            rw [ENNReal.ofReal_coe_nnreal]; exact add_le_add_left h1 _
  have hanti : Antitone fun ε : ℝ ↦ katokLowerScaleEntropy μ f ε δ :=
    fun _ _ h ↦ katokLowerScaleEntropy_anti_radius μ f h δ
  have ht := hanti.tendsto_nhdsGT (0 : ℝ)
  simpa only [sSup_image, hsup] using ht

/-- **Katok's Entropy Formula (upper scale entropy)**: on a compact metric space with its Borel
`σ`-algebra, for any ergodic probability system `(f, μ)` and any `0 < δ < 1`,
$\lim_{\varepsilon \to 0^+} \overline{h}_\mu(f, \varepsilon, \delta) = h_\mu(f)$ in `ℝ≥0∞`. -/
theorem tendsto_katokUpperScaleEntropy_eq_kolmogorovSinaiEntropy {Y : Type*} [MetricSpace Y]
    [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure Y} [IsProbabilityMeasure μ] {f : Y → Y} (hErg : Ergodic f μ)
    {δ : ℝ≥0∞} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Tendsto (fun ε : ℝ ↦ katokUpperScaleEntropy μ f ε δ) (𝓝[>] 0)
      (𝓝 (kolmogorovSinaiEntropy f μ)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_katokLowerScaleEntropy_eq_kolmogorovSinaiEntropy hErg hδ0 hδ1)
    tendsto_const_nhds
    (Eventually.of_forall fun ε ↦ katokLowerScaleEntropy_le_upper μ f ε δ) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact katokUpperScaleEntropy_le_kolmogorovSinaiEntropy hErg hε hδ0

end KatokEntropyFormula

end MeasureTheory
