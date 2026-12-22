module

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Process.HittingTime
public import Mathlib.Probability.Process.LocalProperty
public import Mathlib.Topology.EMetricSpace.VariationOnFromTo

import PaperLib.Probability.FunctionalLimit.Donsker
import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.QuadraticVariation.Uniqueness
import TauCeti.Probability.BrownianMotion.Martingale
import TauCeti.Probability.BrownianMotion.QuadraticVariation.Basic
import TauCeti.Probability.BrownianMotion.QuadraticVariation.Directional
import TauCeti.Probability.BrownianMotion.QuadraticVariation.Uniform
import TauCeti.Probability.Martingale.Local.Congruence
import TauCeti.Probability.Process.ExitExhaustion
import TauCeti.Probability.Process.HittingTime
import TauCeti.Probability.Process.Variation

/-!
# Special Semimartingales, Canonical Decompositions, and $L^2$ Supremum Regularity

Continuous- and discrete-time pathwise total variation processes, canonical special and
$L^2$-special semimartingale decompositions on raw filtrations, predictable and bounded-variation
martingale vanishing, canonical decomposition uniqueness, multidimensional $L^2$ supremum
regularity via Doob's maximal inequality, closed exit-time prelocalization, and `[Nontrivial]`
positive and negative witnesses.

## Main declarations

* `PaperLib.MeasureTheory.totalVariationProcess`,
  `PaperLib.MeasureTheory.discreteTotalVariation`, and APIs.
* `PaperLib.ProbabilityTheory.IsSpecialSemimartingaleDecomp`,
  `PaperLib.ProbabilityTheory.IsL2SpecialSemimartingaleDecomp`,
  `PaperLib.ProbabilityTheory.isSpecialSemimartingaleDecomp_of_isL2`, projections, and closure.
* `PaperLib.ProbabilityTheory.ae_eq_of_discrete_semimartingale_decomp`,
  `PaperLib.ProbabilityTheory.ae_eq_zero_of_locally_martingale_of_continuous_bv_Icc`,
  `PaperLib.ProbabilityTheory.ae_eq_of_isSpecialSemimartingaleDecomp_of_martingale`,
  `PaperLib.ProbabilityTheory.ae_eq_of_isSpecialSemimartingaleDecomp_of_continuous`.
* `PaperLib.ProbabilityTheory.memLp_sSup_sum_sq_Icc_of_isL2SpecialSemimartingaleDecomp`,
  `PaperLib.ProbabilityTheory.integral_sSup_sum_sq_Icc_le_of_isL2SpecialSemimartingaleDecomp`,
  `PaperLib.ProbabilityTheory.isStoppingTime_hittingAfter_sum_sq`,
  `PaperLib.ProbabilityTheory.sum_sq_le_of_le_hittingAfter`,
  `PaperLib.ProbabilityTheory.sum_sq_stoppedProcess_le_of_hittingAfter`,
  `PaperLib.ProbabilityTheory.tendsto_hittingAfter_sum_sq_top`.
* `PaperLib.ProbabilityTheory.exists_nontrivial_isL2SpecialSemimartingaleDecomp`,
  `PaperLib.ProbabilityTheory.exists_nontrivial_active_isL2SpecialSemimartingaleDecomp`,
  `PaperLib.ProbabilityTheory.exists_nontrivial_isSpecialSemimartingaleDecomp_not_isL2`,
  `PaperLib.ProbabilityTheory.exists_nontrivial_martingale_not_isStronglyPredictable`.
-/

public section
noncomputable section
open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

private lemma bvOn_Icc {f : ℝ≥0 → ℝ} (hf : LocallyBoundedVariationOn f Set.univ) (a b : ℝ≥0) :
    BoundedVariationOn f (Set.Icc a b) := by
  simpa only [Set.univ_inter] using hf a b (Set.mem_univ _) (Set.mem_univ _)

private lemma eVariationOn_const_mul {f : ℝ≥0 → ℝ} (c : ℝ) (s : Set ℝ≥0) :
    eVariationOn (fun t ↦ c * f t) s = ENNReal.ofReal |c| * eVariationOn f s := by
  have he (x y : ℝ≥0) : edist (c * f x) (c * f y) = ENNReal.ofReal |c| * edist (f x) (f y) := by
    rw [edist_dist, Real.dist_eq, ← mul_sub, abs_mul, ENNReal.ofReal_mul (abs_nonneg c),
      ← Real.dist_eq, ← edist_dist]
  by_cases hc : c = 0
  · subst hc; simp only [zero_mul, abs_zero, ENNReal.ofReal_zero]
    exact eVariationOn.constant_on (fun _ ⟨_, _, hx⟩ _ ⟨_, _, hy⟩ ↦ hx.symm.trans hy)
  · simp only [eVariationOn, he, ← Finset.mul_sum, ENNReal.mul_iSup]

/-! ### Total variation processes in continuous and discrete time -/

namespace PaperLib.MeasureTheory

section TotalVariationProcess
variable {Ω : Type*}

/-- Pathwise signed total variation process of `X : ℝ≥0 → Ω → ℝ` from `t₀` to `t`. -/
@[expose] def totalVariationProcess (X : ℝ≥0 → Ω → ℝ) (t₀ t : ℝ≥0) (ω : Ω) : ℝ :=
  _root_.variationOnFromTo (fun s ↦ X s ω) Set.univ t₀ t

/-- Definitional unfolding lemma for `PaperLib.MeasureTheory.totalVariationProcess`. -/
theorem totalVariationProcess_def (X : ℝ≥0 → Ω → ℝ) :
    totalVariationProcess X =
      fun t₀ t ω ↦ _root_.variationOnFromTo (fun s ↦ X s ω) Set.univ t₀ t := rfl

@[grind =]
theorem totalVariationProcess_apply (X : ℝ≥0 → Ω → ℝ) (t₀ t : ℝ≥0) (ω : Ω) :
    totalVariationProcess X t₀ t ω = _root_.variationOnFromTo (fun s ↦ X s ω) Set.univ t₀ t := rfl

/-- Total variation from `t₀` to itself vanishes identically. -/
theorem totalVariationProcess_self (X : ℝ≥0 → Ω → ℝ) (t₀ : ℝ≥0) (ω : Ω) :
    totalVariationProcess X t₀ t₀ ω = 0 := _root_.variationOnFromTo.self (fun s ↦ X s ω) Set.univ t₀

/-- Total variation from `t₀` to `t` is nonnegative whenever `t₀ ≤ t`. -/
theorem totalVariationProcess_nonneg (X : ℝ≥0 → Ω → ℝ) {t₀ t : ℝ≥0} (ht : t₀ ≤ t) (ω : Ω) :
    0 ≤ totalVariationProcess X t₀ t ω := _root_.variationOnFromTo.nonneg_of_le _ Set.univ ht

/-- For `t₀ ≤ t`, `totalVariationProcess X t₀ t ω` equals `(eVariationOn ... (Icc t₀ t)).toReal`. -/
theorem totalVariationProcess_eq_toReal_eVariationOn (X : ℝ≥0 → Ω → ℝ) {t₀ t : ℝ≥0}
    (ht : t₀ ≤ t) (ω : Ω) :
    totalVariationProcess X t₀ t ω = (eVariationOn (fun s ↦ X s ω) (Set.Icc t₀ t)).toReal := by
  rw [totalVariationProcess_apply, _root_.variationOnFromTo.eq_of_le _ _ ht, Set.univ_inter]

/-- Monotonicity of `t ↦ totalVariationProcess X t₀ t ω` along locally bounded-variation paths. -/
theorem totalVariationProcess_mono {X : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hX : LocallyBoundedVariationOn (fun s ↦ X s ω) Set.univ) (t₀ : ℝ≥0)
    {s t : ℝ≥0} (hst : s ≤ t) :
    totalVariationProcess X t₀ s ω ≤ totalVariationProcess X t₀ t ω :=
  _root_.variationOnFromTo.monotoneOn hX (Set.mem_univ t₀) (Set.mem_univ s) (Set.mem_univ t) hst

/-- Scaling a process by `c : ℝ` scales its total variation process by `|c|`. -/
theorem totalVariationProcess_const_mul (c : ℝ) (X : ℝ≥0 → Ω → ℝ) (t₀ t : ℝ≥0) (ω : Ω) :
    totalVariationProcess (fun s ω' ↦ c * X s ω') t₀ t ω =
      |c| * totalVariationProcess X t₀ t ω := by
  by_cases ht : t₀ ≤ t
  · simp only [totalVariationProcess_apply, _root_.variationOnFromTo.eq_of_le _ _ ht,
      eVariationOn_const_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg c)]
  · simp only [totalVariationProcess_apply, _root_.variationOnFromTo.eq_of_ge _ _ (le_of_not_ge ht),
      eVariationOn_const_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg c), mul_neg]

/-- Triangle inequality for `totalVariationProcess` of a sum on bounded-variation paths. -/
theorem totalVariationProcess_add_le {X Y : ℝ≥0 → Ω → ℝ} {t₀ t : ℝ≥0} {ω : Ω}
    (ht : t₀ ≤ t) (hX : BoundedVariationOn (fun s ↦ X s ω) (Set.Icc t₀ t))
    (hY : BoundedVariationOn (fun s ↦ Y s ω) (Set.Icc t₀ t)) :
    totalVariationProcess (X + Y) t₀ t ω ≤
      totalVariationProcess X t₀ t ω + totalVariationProcess Y t₀ t ω := by
  rw [totalVariationProcess_eq_toReal_eVariationOn _ ht,
    totalVariationProcess_eq_toReal_eVariationOn _ ht,
    totalVariationProcess_eq_toReal_eVariationOn _ ht, ← ENNReal.toReal_add hX hY]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hX, hY⟩)
    (_root_.eVariationOn.add_le (f := fun s ↦ X s ω) (g := fun s ↦ Y s ω) (s := Set.Icc t₀ t))

/-- On `[t₀, t]` of bounded variation, `|X s ω - X t₀ ω| ≤ totalVariationProcess X t₀ t ω`. -/
theorem abs_sub_le_totalVariationProcess_of_mem_Icc {X : ℝ≥0 → Ω → ℝ} {t₀ s t : ℝ≥0} {ω : Ω}
    (hs : s ∈ Set.Icc t₀ t) (hX : BoundedVariationOn (fun u ↦ X u ω) (Set.Icc t₀ t)) :
    |X s ω - X t₀ ω| ≤ totalVariationProcess X t₀ t ω := by
  rw [totalVariationProcess_eq_toReal_eVariationOn X (hs.1.trans hs.2) ω, ← Real.dist_eq]
  exact hX.dist_le hs ⟨le_rfl, hs.1.trans hs.2⟩

/-- Under bounded variation on `[t₀, t]`, `|X t ω - X t₀ ω| ≤ totalVariationProcess X t₀ t ω`. -/
theorem abs_sub_le_totalVariationProcess {X : ℝ≥0 → Ω → ℝ} {t₀ t : ℝ≥0} {ω : Ω}
    (ht : t₀ ≤ t) (hX : BoundedVariationOn (fun s ↦ X s ω) (Set.Icc t₀ t)) :
    |X t ω - X t₀ ω| ≤ totalVariationProcess X t₀ t ω :=
  abs_sub_le_totalVariationProcess_of_mem_Icc ⟨ht, le_rfl⟩ hX

/-- The total variation process of a continuous strongly adapted process is strongly adapted. -/
theorem StronglyAdapted.totalVariationProcess {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ} (hX : StronglyAdapted ℱ X)
    (hc : ∀ ω, Continuous (fun t ↦ X t ω)) :
    StronglyAdapted ℱ (fun t ω ↦ PaperLib.MeasureTheory.totalVariationProcess X 0 t ω) :=
  hX.variationOnFromTo hc

/-- The total variation process of a continuous locally BV adapted process is predictable. -/
theorem StronglyAdapted.isStronglyPredictable_totalVariationProcess {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ} (hX : StronglyAdapted ℱ X)
    (hc : ∀ ω, Continuous (fun t ↦ X t ω))
    (hv : ∀ ω, LocallyBoundedVariationOn (fun t ↦ X t ω) Set.univ) :
    IsStronglyPredictable ℱ (fun t ω ↦ PaperLib.MeasureTheory.totalVariationProcess X 0 t ω) :=
  hX.isStronglyPredictable_variationOnFromTo hc hv

/-- `totalVariationProcess A 0 T` is `AEStronglyMeasurable` for adapted `P`-a.s. continuous `A`. -/
theorem aestronglyMeasurable_totalVariationProcess_of_ae_continuous {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {A : ℝ≥0 → Ω → ℝ} (T : ℝ≥0)
    (hA : StronglyAdapted ℱ A)
    (hc : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ A t ω) (Set.Icc 0 T)) :
    AEStronglyMeasurable (totalVariationProcess A 0 T) P := by
  classical
  let B : Set Ω := {ω | ContinuousOn (fun t ↦ A t ω) (Set.Icc 0 T)}ᶜ
  let N : Set Ω := toMeasurable P B
  let A' : ℝ≥0 → Ω → ℝ := fun t ω ↦ if ω ∈ N then 0 else A t ω
  refine (Measurable.eVariationOn_Icc (X := A') (a := 0) (b := T) (fun t _ ↦
    Measurable.ite (measurableSet_toMeasurable P B) measurable_const
      ((hA t).mono (ℱ.le t)).measurable) (fun ω ↦ by
    by_cases hω : ω ∈ N
    · exact continuousOn_const.congr fun _ _ ↦ ite_eq_left hω
    · exact (by by_contra hnc; exact hω (subset_toMeasurable P B hnc) :
        ContinuousOn (fun t ↦ A t ω) (Set.Icc 0 T)).congr fun _ _ ↦ ite_eq_right hω)
    ).ennreal_toReal.aestronglyMeasurable.congr ?_
  filter_upwards [compl_mem_ae_iff.mpr (by rw [measure_toMeasurable]; exact mem_ae_iff.mp hc)]
    with ω hω
  rw [totalVariationProcess_eq_toReal_eVariationOn A zero_le ω]
  exact congrArg ENNReal.toReal (eVariationOn.congr fun _ _ ↦ ite_eq_right hω)

end TotalVariationProcess

section DiscreteTotalVariation
variable {Ω : Type*}

/-- Discrete-time cumulative total variation of `A : ℕ → Ω → ℝ` up to step `n`. -/
@[expose] def discreteTotalVariation (A : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range n, |A (k + 1) ω - A k ω|

/-- Definitional unfolding lemma for `PaperLib.MeasureTheory.discreteTotalVariation`. -/
theorem discreteTotalVariation_def (A : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    discreteTotalVariation A n ω = ∑ k ∈ Finset.range n, |A (k + 1) ω - A k ω| := rfl

@[simp, grind =]
theorem discreteTotalVariation_zero (A : ℕ → Ω → ℝ) (ω : Ω) :
    discreteTotalVariation A 0 ω = 0 := by simp [discreteTotalVariation_def]

/-- Step-recurrence formula for `discreteTotalVariation`. -/
theorem discreteTotalVariation_succ (A : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    discreteTotalVariation A (n + 1) ω =
      discreteTotalVariation A n ω + |A (n + 1) ω - A n ω| := by
  simp [discreteTotalVariation_def, Finset.sum_range_succ]

/-- Discrete total variation is nonnegative. -/
theorem discreteTotalVariation_nonneg (A : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    0 ≤ discreteTotalVariation A n ω := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Discrete total variation is nondecreasing in `n`. -/
theorem discreteTotalVariation_mono (A : ℕ → Ω → ℝ) {m n : ℕ} (hmn : m ≤ n) (ω : Ω) :
    discreteTotalVariation A m ω ≤ discreteTotalVariation A n ω :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn) fun _ _ _ ↦ abs_nonneg _

/-- Discrete increment bound from time `0`: `|A n ω - A 0 ω| ≤ discreteTotalVariation A n ω`. -/
theorem abs_sub_zero_le_discreteTotalVariation (A : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    |A n ω - A 0 ω| ≤ discreteTotalVariation A n ω := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [discreteTotalVariation_succ]
    have htri := abs_add_le (A (k + 1) ω - A k ω) (A k ω - A 0 ω)
    rw [sub_add_sub_cancel] at htri; linarith

/-- Discrete total variation of a strongly adapted process is strongly adapted. -/
theorem StronglyAdapted.discreteTotalVariation {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {A : ℕ → Ω → ℝ} (hA : StronglyAdapted ℱ A) :
    StronglyAdapted ℱ (PaperLib.MeasureTheory.discreteTotalVariation A) := fun _ ↦
  Finset.stronglyMeasurable_fun_sum _ fun _ hk ↦
    ((hA.stronglyMeasurable_le (Finset.mem_range.mp hk)).sub
      (hA.stronglyMeasurable_le (Nat.le_of_lt (Finset.mem_range.mp hk)))).norm

end DiscreteTotalVariation
end PaperLib.MeasureTheory

/-! ### Canonical special semimartingale decompositions and closure -/

namespace PaperLib.ProbabilityTheory
open PaperLib.MeasureTheory

section SpecialSemimartingaleDecomp
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
variable {X Y : ℝ≥0 → Ω → ℝ} {X₀ Y₀ : Ω → ℝ} {M A M₁ M₂ A₁ A₂ : ℝ≥0 → Ω → ℝ}

/-- Canonical special semimartingale decomposition `X_t = X₀ + M_t + A_t` on `[0, T]` relative to
`(ℱ, P)`: `X₀` is `ℱ 0`-strongly measurable, `M` is an `(ℱ, P)`-local martingale started at `0`,
and `A` is strongly predictable, started at `0`, with pathwise locally bounded variation. -/
@[expose] def IsSpecialSemimartingaleDecomp (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0)
    (X : ℝ≥0 → Ω → ℝ) (X₀ : Ω → ℝ) (M A : ℝ≥0 → Ω → ℝ) : Prop :=
  StronglyMeasurable[ℱ 0] X₀ ∧ Locally (fun Y ↦ Martingale Y ℱ P) ℱ M P ∧
    (M 0 =ᵐ[P] 0) ∧ IsStronglyPredictable ℱ A ∧ (A 0 =ᵐ[P] 0) ∧
    (∀ ω, LocallyBoundedVariationOn (fun t ↦ A t ω) Set.univ) ∧
    ∀ t ∈ Set.Icc 0 T, X t =ᵐ[P] fun ω ↦ X₀ ω + M t ω + A t ω

@[grind =]
theorem isSpecialSemimartingaleDecomp_iff :
    IsSpecialSemimartingaleDecomp ℱ P T X X₀ M A ↔
      StronglyMeasurable[ℱ 0] X₀ ∧ Locally (fun Y ↦ Martingale Y ℱ P) ℱ M P ∧
        (M 0 =ᵐ[P] 0) ∧ IsStronglyPredictable ℱ A ∧ (A 0 =ᵐ[P] 0) ∧
        (∀ ω, LocallyBoundedVariationOn (fun t ↦ A t ω) Set.univ) ∧
        ∀ t ∈ Set.Icc 0 T, X t =ᵐ[P] fun ω ↦ X₀ ω + M t ω + A t ω := Iff.rfl

/-- Initial `ℱ 0`-measurability of `X₀`. -/
theorem IsSpecialSemimartingaleDecomp.stronglyMeasurable_init
    (h : IsSpecialSemimartingaleDecomp ℱ P T X X₀ M A) : StronglyMeasurable[ℱ 0] X₀ := h.1

/-- Local-martingale component `M`. -/
theorem IsSpecialSemimartingaleDecomp.locally_martingale
    (h : IsSpecialSemimartingaleDecomp ℱ P T X X₀ M A) :
    Locally (fun Y ↦ Martingale Y ℱ P) ℱ M P := h.2.1

/-- Almost sure vanishing `M 0 =ᵐ[P] 0`. -/
theorem IsSpecialSemimartingaleDecomp.martingale_zero
    (h : IsSpecialSemimartingaleDecomp ℱ P T X X₀ M A) : M 0 =ᵐ[P] 0 := h.2.2.1

/-- Strong predictability of the drift component `A`. -/
theorem IsSpecialSemimartingaleDecomp.isStronglyPredictable_drift
    (h : IsSpecialSemimartingaleDecomp ℱ P T X X₀ M A) : IsStronglyPredictable ℱ A := h.2.2.2.1

/-- Almost sure vanishing `A 0 =ᵐ[P] 0`. -/
theorem IsSpecialSemimartingaleDecomp.drift_zero
    (h : IsSpecialSemimartingaleDecomp ℱ P T X X₀ M A) : A 0 =ᵐ[P] 0 := h.2.2.2.2.1

/-- Pathwise locally bounded variation of `A`. -/
theorem IsSpecialSemimartingaleDecomp.locallyBoundedVariationOn_drift
    (h : IsSpecialSemimartingaleDecomp ℱ P T X X₀ M A) (ω : Ω) :
    LocallyBoundedVariationOn (fun t ↦ A t ω) Set.univ := h.2.2.2.2.2.1 ω

/-- Almost sure decomposition identity `X t =ᵐ[P] X₀ + M t + A t` on `[0, T]`. -/
theorem IsSpecialSemimartingaleDecomp.ae_eq_add
    (h : IsSpecialSemimartingaleDecomp ℱ P T X X₀ M A) {t : ℝ≥0} (ht : t ∈ Set.Icc 0 T) :
    X t =ᵐ[P] fun ω ↦ X₀ ω + M t ω + A t ω := h.2.2.2.2.2.2 t ht

/-- `L^2`-special semimartingale decomposition on `[0, T]`: strengthens
`IsSpecialSemimartingaleDecomp` with `X₀ ∈ L²(P)`, true `(ℱ, P)`-martingale `M` in `L²(P)` on
`[0, T]`, and `totalVariationProcess A 0 T ∈ L²(P)`. -/
@[expose] def IsL2SpecialSemimartingaleDecomp (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0)
    (X : ℝ≥0 → Ω → ℝ) (X₀ : Ω → ℝ) (M A : ℝ≥0 → Ω → ℝ) : Prop :=
  StronglyMeasurable[ℱ 0] X₀ ∧ MemLp X₀ 2 P ∧ Martingale M ℱ P ∧
    (∀ t ∈ Set.Icc 0 T, MemLp (M t) 2 P) ∧ (M 0 =ᵐ[P] 0) ∧
    IsStronglyPredictable ℱ A ∧ (A 0 =ᵐ[P] 0) ∧
    (∀ ω, LocallyBoundedVariationOn (fun t ↦ A t ω) Set.univ) ∧
    MemLp (totalVariationProcess A 0 T) 2 P ∧
    ∀ t ∈ Set.Icc 0 T, X t =ᵐ[P] fun ω ↦ X₀ ω + M t ω + A t ω

@[grind =]
theorem isL2SpecialSemimartingaleDecomp_iff :
    IsL2SpecialSemimartingaleDecomp ℱ P T X X₀ M A ↔
      StronglyMeasurable[ℱ 0] X₀ ∧ MemLp X₀ 2 P ∧ Martingale M ℱ P ∧
        (∀ t ∈ Set.Icc 0 T, MemLp (M t) 2 P) ∧ (M 0 =ᵐ[P] 0) ∧
        IsStronglyPredictable ℱ A ∧ (A 0 =ᵐ[P] 0) ∧
        (∀ ω, LocallyBoundedVariationOn (fun t ↦ A t ω) Set.univ) ∧
        MemLp (totalVariationProcess A 0 T) 2 P ∧
        ∀ t ∈ Set.Icc 0 T, X t =ᵐ[P] fun ω ↦ X₀ ω + M t ω + A t ω := Iff.rfl

/-- Every `L^2`-special semimartingale decomposition is a special semimartingale decomposition. -/
theorem isSpecialSemimartingaleDecomp_of_isL2
    (h : IsL2SpecialSemimartingaleDecomp ℱ P T X X₀ M A) :
    IsSpecialSemimartingaleDecomp ℱ P T X X₀ M A :=
  ⟨h.1, Locally.of_prop h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩

/-- Square-integrability of `X₀`. -/
theorem IsL2SpecialSemimartingaleDecomp.memLp_init
    (h : IsL2SpecialSemimartingaleDecomp ℱ P T X X₀ M A) : MemLp X₀ 2 P := h.2.1

/-- True `(ℱ, P)`-martingality of `M`. -/
theorem IsL2SpecialSemimartingaleDecomp.martingale
    (h : IsL2SpecialSemimartingaleDecomp ℱ P T X X₀ M A) : Martingale M ℱ P := h.2.2.1

/-- Square-integrability of `M t` on `[0, T]`. -/
theorem IsL2SpecialSemimartingaleDecomp.memLp_martingale
    (h : IsL2SpecialSemimartingaleDecomp ℱ P T X X₀ M A) {t : ℝ≥0} (ht : t ∈ Set.Icc 0 T) :
    MemLp (M t) 2 P := h.2.2.2.1 t ht

/-- Square-integrability of `totalVariationProcess A 0 T`. -/
theorem IsL2SpecialSemimartingaleDecomp.memLp_totalVariation
    (h : IsL2SpecialSemimartingaleDecomp ℱ P T X X₀ M A) :
    MemLp (totalVariationProcess A 0 T) 2 P := h.2.2.2.2.2.2.2.2.1

private lemma locallyBV_const_mul {f : ℝ≥0 → ℝ} {s : Set ℝ≥0} (c : ℝ)
    (hf : LocallyBoundedVariationOn f s) : LocallyBoundedVariationOn (fun t ↦ c * f t) s :=
  fun a b ha hb ↦ by
    rw [BoundedVariationOn, eVariationOn_const_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hf a b ha hb)

private lemma locally_martingale_const_mul (c : ℝ)
    (hM : Locally (fun Y ↦ Martingale Y ℱ P) ℱ M P) :
    Locally (fun Y ↦ Martingale Y ℱ P) ℱ (fun t ω ↦ c * M t ω) P := by
  refine ⟨hM.localSeq, hM.isLocalizingSequence_localSeq, fun n ↦ ?_⟩
  convert (hM.stoppedProcess_localSeq n).smul c using 1
  ext t ω; simp only [Pi.smul_apply, smul_eq_mul, stoppedProcess_indicator_comm',
    Set.indicator_apply, Set.mem_ofPred_eq, stoppedProcess]; split_ifs <;> simp

private lemma locally_martingale_add_of_continuous [IsFiniteMeasure P] {N : ℝ≥0 → Ω → ℝ}
    (hM_sa : StronglyAdapted ℱ M) (hN_sa : StronglyAdapted ℱ N)
    (hM_cont : ∀ ω, Continuous (fun t ↦ M t ω)) (hN_cont : ∀ ω, Continuous (fun t ↦ N t ω))
    (hM_loc : Locally (fun Y ↦ Martingale Y ℱ P) ℱ M P)
    (hN_loc : Locally (fun Y ↦ Martingale Y ℱ P) ℱ N P) :
    Locally (fun Y ↦ Martingale Y ℱ P) ℱ (M + N) P := by
  let τM := hM_loc.localSeq; let τN := hN_loc.localSeq; let σ := τM ⊓ τN
  have hσ_loc := hM_loc.isLocalizingSequence_localSeq.min hN_loc.isLocalizingSequence_localSeq
  have hstop {U : ℝ≥0 → Ω → ℝ} (hUc : ∀ ω, Continuous (fun t ↦ U t ω))
      (hUl : Locally (fun Y ↦ Martingale Y ℱ P) ℱ U P)
      {η : Ω → WithTop ℝ≥0} (hη : IsStoppingTime ℱ η) (n : ℕ) :=
    (hUl.stoppedProcess_localSeq n).stoppedProcess_of_continuous (fun ω ↦ by
      simp_rw [fun t ↦ congrFun₂ (stoppedProcess_indicator_comm'
        (s := {ω' | (⊥ : WithTop ℝ≥0) < hUl.localSeq n ω'}) (u := U) (τ := hUl.localSeq n)) t ω]
      by_cases hp : ω ∈ {ω' | (⊥ : WithTop ℝ≥0) < hUl.localSeq n ω'}
      · exact (continuous_stoppedProcess (hUc ω) _).congr fun _ ↦ (Set.indicator_of_mem hp _).symm
      · exact continuous_const.congr fun _ ↦ (Set.indicator_of_notMem hp _).symm) hη
  let ind (τ : Ω → WithTop ℝ≥0) (U : ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ :=
    fun s ↦ {ω | (⊥ : WithTop ℝ≥0) < τ ω}.indicator (U s)
  refine ((hM_sa.add hN_sa).isStronglyPredictable_of_continuous
    (fun ω ↦ (hM_cont ω).add (hN_cont ω))).isStronglyProgressive.locally_martingale_of_ae_stopped_eq
    hσ_loc (Z := fun n t ω ↦ {ω' | (⊥ : WithTop ℝ≥0) < σ n ω'}.indicator (fun ω' ↦
      stoppedProcess (stoppedProcess (ind (τM n) M) (τM n)) (τN n) t ω' +
      stoppedProcess (stoppedProcess (ind (τN n) N) (τN n)) (τM n) t ω') ω)
    (fun n ↦ ((hstop hM_cont hM_loc (hN_loc.isLocalizingSequence_localSeq.isStoppingTime n) n
      ).add (hstop hN_cont hN_loc (hM_loc.isLocalizingSequence_localSeq.isStoppingTime n) n)
      ).indicator (fun t ↦ ℱ.mono bot_le _ ((hσ_loc.isStoppingTime n).measurableSet_gt ⊥)))
    (fun n t ↦ .of_forall fun ω ↦ ?_)
  change {ω' | (⊥ : WithTop ℝ≥0) < σ n ω'}.indicator _ ω =
    {ω' | (⊥ : WithTop ℝ≥0) < σ n ω'}.indicator (stoppedProcess (M + N) (σ n) t) ω
  by_cases hp : ω ∈ {ω' | (⊥ : WithTop ℝ≥0) < σ n ω'}
  · have hp' : (⊥ : WithTop ℝ≥0) < σ n ω := hp
    rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp, stoppedProcess_stoppedProcess,
      stoppedProcess_stoppedProcess, inf_comm (τN n)]
    have h1 := congrFun₂ (stoppedProcess_indicator_comm'
      (s := {ω' | (⊥ : WithTop ℝ≥0) < τM n ω'}) (u := M) (τ := σ n)) t ω
    have h2 := congrFun₂ (stoppedProcess_indicator_comm'
      (s := {ω' | (⊥ : WithTop ℝ≥0) < τN n ω'}) (u := N) (τ := σ n)) t ω
    change stoppedProcess _ (σ n) t ω + stoppedProcess _ (σ n) t ω = _
    rw [h1, h2, Set.indicator_of_mem (hp'.trans_le inf_le_left),
      Set.indicator_of_mem (hp'.trans_le inf_le_right)]; rfl
  · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp]

/-- Scaling a special semimartingale decomposition by `c : ℝ`. -/
theorem IsSpecialSemimartingaleDecomp.const_mul (c : ℝ)
    (h : IsSpecialSemimartingaleDecomp ℱ P T X X₀ M A) :
    IsSpecialSemimartingaleDecomp ℱ P T (fun t ω ↦ c * X t ω) (fun ω ↦ c * X₀ ω)
      (fun t ω ↦ c * M t ω) (fun t ω ↦ c * A t ω) :=
  ⟨h.stronglyMeasurable_init.const_mul c, locally_martingale_const_mul c h.locally_martingale,
    h.martingale_zero.mono fun _ hω ↦ by simp [hω], h.isStronglyPredictable_drift.const_mul c,
    h.drift_zero.mono fun _ hω ↦ by simp [hω],
    fun ω ↦ locallyBV_const_mul c (h.locallyBoundedVariationOn_drift ω),
    fun t ht ↦ (h.ae_eq_add ht).mono fun _ hω ↦ by dsimp only; rw [hω]; ring⟩

/-- Adding two continuous-martingale special semimartingale decompositions. -/
theorem IsSpecialSemimartingaleDecomp.add_of_continuous [IsFiniteMeasure P]
    (h₁ : IsSpecialSemimartingaleDecomp ℱ P T X X₀ M₁ A₁)
    (h₂ : IsSpecialSemimartingaleDecomp ℱ P T Y Y₀ M₂ A₂)
    (hM₁_sa : StronglyAdapted ℱ M₁) (hM₂_sa : StronglyAdapted ℱ M₂)
    (hM₁_cont : ∀ ω, Continuous (fun t ↦ M₁ t ω))
    (hM₂_cont : ∀ ω, Continuous (fun t ↦ M₂ t ω)) :
    IsSpecialSemimartingaleDecomp ℱ P T (X + Y) (X₀ + Y₀) (M₁ + M₂) (A₁ + A₂) := by
  refine ⟨h₁.stronglyMeasurable_init.add h₂.stronglyMeasurable_init,
    locally_martingale_add_of_continuous hM₁_sa hM₂_sa hM₁_cont hM₂_cont
      h₁.locally_martingale h₂.locally_martingale,
    h₁.martingale_zero.add h₂.martingale_zero |>.mono (fun _ h ↦ by simpa using h),
    h₁.isStronglyPredictable_drift.add h₂.isStronglyPredictable_drift,
    h₁.drift_zero.add h₂.drift_zero |>.mono (fun _ h ↦ by simpa using h),
    fun ω ↦ (h₁.locallyBoundedVariationOn_drift ω).add (h₂.locallyBoundedVariationOn_drift ω),
    fun t ht ↦ ?_⟩
  filter_upwards [h₁.ae_eq_add ht, h₂.ae_eq_add ht] with ω hω₁ hω₂
  dsimp only [Pi.add_apply] at hω₁ hω₂ ⊢; linarith

/-- Scaling an `L^2`-special semimartingale decomposition by `c : ℝ`. -/
theorem IsL2SpecialSemimartingaleDecomp.const_mul (c : ℝ)
    (h : IsL2SpecialSemimartingaleDecomp ℱ P T X X₀ M A) :
    IsL2SpecialSemimartingaleDecomp ℱ P T (fun t ω ↦ c * X t ω) (fun ω ↦ c * X₀ ω)
      (fun t ω ↦ c * M t ω) (fun t ω ↦ c * A t ω) := by
  have hs := isSpecialSemimartingaleDecomp_of_isL2 h
  refine ⟨hs.stronglyMeasurable_init.const_mul c, h.memLp_init.const_mul c, h.martingale.smul c,
    fun t ht ↦ (h.memLp_martingale ht).const_mul c,
    hs.martingale_zero.mono fun _ hω ↦ by simp [hω], hs.isStronglyPredictable_drift.const_mul c,
    hs.drift_zero.mono fun _ hω ↦ by simp [hω],
    fun ω ↦ locallyBV_const_mul c (hs.locallyBoundedVariationOn_drift ω), ?_,
    fun t ht ↦ (hs.ae_eq_add ht).mono fun _ hω ↦ by dsimp only; rw [hω]; ring⟩
  convert h.memLp_totalVariation.const_mul |c| using 1
  ext ω; exact totalVariationProcess_const_mul c A 0 T ω

/-- Adding two `L^2`-special semimartingale decompositions with `P`-a.s. continuous drifts. -/
theorem IsL2SpecialSemimartingaleDecomp.add
    (h₁ : IsL2SpecialSemimartingaleDecomp ℱ P T X X₀ M₁ A₁)
    (h₂ : IsL2SpecialSemimartingaleDecomp ℱ P T Y Y₀ M₂ A₂)
    (hA₁_cont : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ A₁ t ω) (Set.Icc 0 T))
    (hA₂_cont : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ A₂ t ω) (Set.Icc 0 T)) :
    IsL2SpecialSemimartingaleDecomp ℱ P T (X + Y) (X₀ + Y₀) (M₁ + M₂) (A₁ + A₂) := by
  have hs₁ := isSpecialSemimartingaleDecomp_of_isL2 h₁
  have hs₂ := isSpecialSemimartingaleDecomp_of_isL2 h₂
  have hmeas := aestronglyMeasurable_totalVariationProcess_of_ae_continuous T
    (hs₁.isStronglyPredictable_drift.add hs₂.isStronglyPredictable_drift).stronglyAdapted
    (by filter_upwards [hA₁_cont, hA₂_cont] with ω hc₁ hc₂; exact hc₁.add hc₂)
  refine ⟨hs₁.stronglyMeasurable_init.add hs₂.stronglyMeasurable_init,
    h₁.memLp_init.add h₂.memLp_init, h₁.martingale.add h₂.martingale,
    fun t ht ↦ (h₁.memLp_martingale ht).add (h₂.memLp_martingale ht),
    hs₁.martingale_zero.add hs₂.martingale_zero |>.mono (fun _ h ↦ by simpa using h),
    hs₁.isStronglyPredictable_drift.add hs₂.isStronglyPredictable_drift,
    hs₁.drift_zero.add hs₂.drift_zero |>.mono (fun _ h ↦ by simpa using h),
    fun ω ↦ (hs₁.locallyBoundedVariationOn_drift ω).add (hs₂.locallyBoundedVariationOn_drift ω),
    ?_, fun t ht ↦ ?_⟩
  · refine (h₁.memLp_totalVariation.add h₂.memLp_totalVariation).mono hmeas (.of_forall fun ω ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (totalVariationProcess_nonneg (A₁ + A₂) (zero_le : (0 : ℝ≥0) ≤ T) ω),
      Real.norm_of_nonneg (add_nonneg
        (totalVariationProcess_nonneg A₁ (zero_le : (0 : ℝ≥0) ≤ T) ω)
        (totalVariationProcess_nonneg A₂ (zero_le : (0 : ℝ≥0) ≤ T) ω))]
    exact totalVariationProcess_add_le zero_le
      (bvOn_Icc (hs₁.locallyBoundedVariationOn_drift ω) 0 T)
      (bvOn_Icc (hs₂.locallyBoundedVariationOn_drift ω) 0 T)
  · filter_upwards [hs₁.ae_eq_add ht, hs₂.ae_eq_add ht] with ω hω₁ hω₂
    dsimp only [Pi.add_apply] at hω₁ hω₂ ⊢; linarith

end SpecialSemimartingaleDecomp

/-! ### Predictable/BV martingale vanishing and canonical decomposition uniqueness -/

section DiscretePredictableVanishing
variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}

/-- **Uniqueness of discrete-time Doob–Meyer decompositions**. -/
theorem ae_eq_of_discrete_semimartingale_decomp
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [SigmaFiniteFiltration P ℱ]
    {X : ℕ → Ω → E} {X₀ X₀' : Ω → E} {M₁ M₂ A₁ A₂ : ℕ → Ω → E}
    (hM₁ : Martingale M₁ ℱ P) (hM₂ : Martingale M₂ ℱ P)
    (hM₁_zero : M₁ 0 =ᵐ[P] 0) (hM₂_zero : M₂ 0 =ᵐ[P] 0)
    (hA₁ : IsStronglyPredictable ℱ A₁) (hA₂ : IsStronglyPredictable ℱ A₂)
    (hA₁_zero : A₁ 0 =ᵐ[P] 0) (hA₂_zero : A₂ 0 =ᵐ[P] 0)
    (hX₁ : ∀ n, X n =ᵐ[P] fun ω ↦ X₀ ω + M₁ n ω + A₁ n ω)
    (hX₂ : ∀ n, X n =ᵐ[P] fun ω ↦ X₀' ω + M₂ n ω + A₂ n ω) :
    (X₀ =ᵐ[P] X₀') ∧ (∀ n, M₁ n =ᵐ[P] M₂ n) ∧ (∀ n, A₁ n =ᵐ[P] A₂ n) := by
  have hinit : X₀ =ᵐ[P] X₀' := by
    filter_upwards [hX₁ 0, hX₂ 0, hM₁_zero, hM₂_zero, hA₁_zero, hA₂_zero]
      with ω h1 h2 hm1 hm2 ha1 ha2
    simp only [Pi.zero_apply] at hm1 hm2 ha1 ha2
    rw [hm1, ha1, add_zero, add_zero] at h1; rw [hm2, ha2, add_zero, add_zero] at h2
    exact h1.symm.trans h2
  have hD_eq (n : ℕ) : (M₁ - M₂) n =ᵐ[P] (A₂ - A₁) n := by
    filter_upwards [hX₁ n, hX₂ n, hinit] with ω h1 h2 h0
    have h12 : X₀ ω + M₁ n ω + A₁ n ω = X₀' ω + M₂ n ω + A₂ n ω := h1.symm.trans h2
    rw [h0, add_assoc, add_assoc] at h12
    exact sub_eq_sub_iff_add_eq_add.mpr ((add_left_cancel h12).trans (add_comm _ _))
  have hB_pred : IsStronglyPredictable ℱ (A₂ - A₁) :=
    IsStronglyPredictable.of_measurable_add_one
      ((hA₂.stronglyAdapted 0).sub (hA₁.stronglyAdapted 0))
      (fun n ↦ (hA₂.measurable_add_one n).sub (hA₁.measurable_add_one n))
  have hB_vanish (n : ℕ) : (A₂ - A₁) n =ᵐ[P] 0 :=
    (((hM₁.sub hM₂).congr hB_pred.stronglyAdapted hD_eq).eq_zero_of_predictable' hB_pred n).trans
      (by filter_upwards [hA₁_zero, hA₂_zero] with ω h1 h2; simp [Pi.sub_apply, h1, h2])
  refine ⟨hinit, fun n ↦ ?_, fun n ↦ ?_⟩
  · filter_upwards [hD_eq n, hB_vanish n] with ω hd hb; exact sub_eq_zero.mp (hd.trans hb)
  · filter_upwards [hB_vanish n] with ω hb; exact (sub_eq_zero.mp hb).symm

end DiscretePredictableVanishing

section ContinuousBVVanishingAndUniqueness
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
variable {X : ℝ≥0 → Ω → ℝ} {X₀ X₀' : Ω → ℝ} {M M₁ M₂ A₁ A₂ : ℝ≥0 → Ω → ℝ}

/-- Clamping a native `(ℱ, P)`-local martingale at horizon `T` preserves local martingality. -/
theorem locally_martingale_const_min [SigmaFiniteFiltration P ℱ]
    (hM : Locally (fun Y ↦ Martingale Y ℱ P) ℱ M P) (T : ℝ≥0) :
    Locally (fun Y ↦ Martingale Y ℱ P) ℱ (fun t ω ↦ M (min t T) ω) P := by
  refine ⟨hM.localSeq, hM.isLocalizingSequence_localSeq, fun n ↦ ?_⟩
  convert (hM.stoppedProcess_localSeq n).const_min T using 1
  ext t ω; simp only [stoppedProcess_indicator_comm', Set.indicator_apply, Set.mem_ofPred_eq]
  split_ifs with hp
  · cases hτ : hM.localSeq n ω with
    | top => simp only [stoppedProcess, hτ, min_top_right]; exact congrArg (M · ω) (min_comm t T)
    | coe u =>
      simp only [stoppedProcess, hτ, ← WithTop.coe_min]
      exact congrArg (M · ω) (show min (min t u) T = min (min T t) u by
        rw [min_assoc, min_comm u T, ← min_assoc, min_comm t T])
  · simp

/-- **Continuous bounded-variation local martingale vanishing on `[0, T]`**. -/
theorem ae_eq_zero_of_locally_martingale_of_continuous_bv_Icc [IsFiniteMeasure P]
    (hM : Locally (fun Y ↦ Martingale Y ℱ P) ℱ (fun t ω ↦ M (min t T) ω) P)
    (hM0 : M 0 =ᵐ[P] 0)
    (hM_path : ∀ᵐ ω ∂P,
      ContinuousOn (fun t ↦ M t ω) (Set.Icc 0 T) ∧
        BoundedVariationOn (fun t ↦ M t ω) (Set.Icc 0 T))
    {t : ℝ≥0} (ht : t ∈ Set.Icc 0 T) : M t =ᵐ[P] 0 := by
  have hclamped : ∀ᵐ ω ∂P, Continuous (fun s ↦ M (min s T) ω) ∧
      LocallyBoundedVariationOn (fun s ↦ M (min s T) ω) Set.univ :=
    hM_path.mono fun ω ⟨hc, hbv⟩ ↦ by
      have hbv_u : BoundedVariationOn (fun s ↦ M (min s T) ω) Set.univ :=
        ne_top_of_le_ne_top hbv (eVariationOn.comp_le_of_monotoneOn (fun u ↦ M u ω)
          (fun s ↦ min s T) (fun _ _ _ _ hle ↦ min_le_min_right T hle)
          fun _ _ ↦ ⟨zero_le, min_le_right _ _⟩)
      exact ⟨hc.comp_continuous (continuous_id.min continuous_const)
        fun _ ↦ ⟨zero_le, min_le_right _ _⟩, hbv_u.locallyBoundedVariationOn⟩
  filter_upwards [indist_zero_of_locally_martingale_of_locallyBoundedVariationOn hM
    (by simpa only [min_eq_left zero_le] using hM0) hclamped] with ω hω
  simpa only [min_eq_left ht.2, Pi.zero_apply] using hω t

private lemma ae_eq_init_of_isSpecialSemimartingaleDecomp
    (h₁ : IsSpecialSemimartingaleDecomp ℱ P T X X₀ M₁ A₁)
    (h₂ : IsSpecialSemimartingaleDecomp ℱ P T X X₀' M₂ A₂) : X₀ =ᵐ[P] X₀' := by
  have h0 : (0 : ℝ≥0) ∈ Set.Icc 0 T := ⟨le_rfl, zero_le⟩
  filter_upwards [h₁.ae_eq_add h0, h₂.ae_eq_add h0, h₁.martingale_zero, h₂.martingale_zero,
    h₁.drift_zero, h₂.drift_zero] with ω hx1 hx2 hm1 hm2 ha1 ha2
  dsimp only [Pi.zero_apply] at hm1 hm2 ha1 ha2; linarith

/-- **Canonical special semimartingale decomposition uniqueness (true-martingale case)**. -/
theorem ae_eq_of_isSpecialSemimartingaleDecomp_of_martingale [IsFiniteMeasure P]
    (h₁ : IsSpecialSemimartingaleDecomp ℱ P T X X₀ M₁ A₁)
    (h₂ : IsSpecialSemimartingaleDecomp ℱ P T X X₀' M₂ A₂)
    (hM_mart : Martingale (M₁ - M₂) ℱ P)
    (hA_cont : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ A₁ t ω - A₂ t ω) (Set.Icc 0 T)) :
    (X₀ =ᵐ[P] X₀') ∧ (∀ t ∈ Set.Icc 0 T, M₁ t =ᵐ[P] M₂ t) ∧
      (∀ t ∈ Set.Icc 0 T, A₁ t =ᵐ[P] A₂ t) := by
  have hinit := ae_eq_init_of_isSpecialSemimartingaleDecomp h₁ h₂
  let B : ℝ≥0 → Ω → ℝ := A₂ - A₁
  have hB_ae (t : ℝ≥0) : (M₁ - M₂) (min T t) =ᵐ[P] B (min T t) := by
    have ht : min T t ∈ Set.Icc 0 T := ⟨zero_le, min_le_left _ _⟩
    filter_upwards [h₁.ae_eq_add ht, h₂.ae_eq_add ht, hinit] with ω hx1 hx2 h0
    dsimp only [B, Pi.sub_apply]; linarith
  have hB_mart_min : Martingale (fun t ω ↦ B (min t T) ω) ℱ P := by
    have hB_sa := h₂.isStronglyPredictable_drift.stronglyAdapted.sub
      h₁.isStronglyPredictable_drift.stronglyAdapted
    simpa only [min_comm T _] using (hM_mart.const_min T).congr
      (fun t ↦ (hB_sa (min T t)).mono (ℱ.mono (min_le_right T t))) hB_ae
  have hB_zero {t : ℝ≥0} (ht : t ∈ Set.Icc 0 T) : B t =ᵐ[P] 0 :=
    ae_eq_zero_of_locally_martingale_of_continuous_bv_Icc (Locally.of_prop hB_mart_min)
      (by filter_upwards [h₁.drift_zero, h₂.drift_zero] with ω ha1 ha2
          dsimp only [B, Pi.sub_apply, Pi.zero_apply] at ha1 ha2 ⊢; linarith)
      (hA_cont.mono fun ω hc ↦ ⟨hc.neg.congr (fun _ _ ↦ by dsimp [B]; ring),
        (bvOn_Icc (h₂.locallyBoundedVariationOn_drift ω) 0 T).sub
          (bvOn_Icc (h₁.locallyBoundedVariationOn_drift ω) 0 T)⟩) ht
  refine ⟨hinit, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · filter_upwards [hB_ae t, hB_zero ht] with ω hba hb
    rw [min_comm T t, min_eq_left ht.2] at hba
    dsimp only [B, Pi.sub_apply, Pi.zero_apply] at hba hb; exact sub_eq_zero.mp (hba.trans hb)
  · filter_upwards [hB_zero ht] with ω hb
    dsimp only [B, Pi.sub_apply, Pi.zero_apply] at hb; linarith

/-- **Canonical special semimartingale decomposition uniqueness (continuous case)**. -/
theorem ae_eq_of_isSpecialSemimartingaleDecomp_of_continuous [IsFiniteMeasure P]
    (h₁ : IsSpecialSemimartingaleDecomp ℱ P T X X₀ M₁ A₁)
    (h₂ : IsSpecialSemimartingaleDecomp ℱ P T X X₀' M₂ A₂)
    (hM_loc : Locally (fun Y ↦ Martingale Y ℱ P) ℱ (M₁ - M₂) P)
    (hM_cont : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ M₁ t ω - M₂ t ω) (Set.Icc 0 T))
    (hA_cont : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ A₁ t ω - A₂ t ω) (Set.Icc 0 T)) :
    (X₀ =ᵐ[P] X₀') ∧ (∀ t ∈ Set.Icc 0 T, M₁ t =ᵐ[P] M₂ t) ∧
      (∀ t ∈ Set.Icc 0 T, A₁ t =ᵐ[P] A₂ t) := by
  have hinit := ae_eq_init_of_isSpecialSemimartingaleDecomp h₁ h₂
  let Mdiff : ℝ≥0 → Ω → ℝ := fun t ω ↦ (M₁ - M₂) (min t T) ω
  let Bdiff : ℝ≥0 → Ω → ℝ := fun t ω ↦ (A₂ - A₁) (min t T) ω
  have hMc : ∀ᵐ ω ∂P, Continuous (fun t ↦ Mdiff t ω) := hM_cont.mono fun ω hc ↦
    hc.comp_continuous (continuous_id.min continuous_const) fun _ ↦ ⟨zero_le, min_le_right _ _⟩
  have hBc : ∀ᵐ ω ∂P, Continuous (fun t ↦ Bdiff t ω) := hA_cont.mono fun ω hc ↦
    (show ContinuousOn (fun t ↦ (A₂ - A₁) t ω) (Set.Icc 0 T) from
      hc.neg.congr fun _ _ ↦ by dsimp only [Pi.sub_apply, Pi.neg_apply]; ring).comp_continuous
      (continuous_id.min continuous_const) fun _ ↦ ⟨zero_le, min_le_right _ _⟩
  have hind : Mdiff ≡ᵐ[P] Bdiff := (indist_iff_forall_ae_eq hMc hBc).mpr fun t ↦ by
    have ht : min t T ∈ Set.Icc 0 T := ⟨zero_le, min_le_right _ _⟩
    filter_upwards [h₁.ae_eq_add ht, h₂.ae_eq_add ht, hinit] with ω hx1 hx2 h0
    dsimp only [Mdiff, Bdiff, Pi.sub_apply]; linarith
  have hM_zero {t : ℝ≥0} (ht : t ∈ Set.Icc 0 T) : (M₁ - M₂) t =ᵐ[P] 0 :=
    ae_eq_zero_of_locally_martingale_of_continuous_bv_Icc (locally_martingale_const_min hM_loc T)
      (by filter_upwards [h₁.martingale_zero, h₂.martingale_zero] with ω h1 h2
          simp [Pi.sub_apply, h1, h2])
      (by filter_upwards [hM_cont, hind] with ω hmc hind_ω
          refine ⟨hmc, ((bvOn_Icc (h₂.locallyBoundedVariationOn_drift ω) 0 T).sub
            (bvOn_Icc (h₁.locallyBoundedVariationOn_drift ω) 0 T)).congr fun s hs ↦ ?_⟩
          have := hind_ω s; simp only [Mdiff, Bdiff, min_eq_left hs.2] at this; exact this.symm) ht
  refine ⟨hinit, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · filter_upwards [hM_zero ht] with ω hω; exact sub_eq_zero.mp hω
  · filter_upwards [h₁.ae_eq_add ht, h₂.ae_eq_add ht, hinit, hM_zero ht] with ω hx1 hx2 h0 hm
    dsimp only [Pi.sub_apply, Pi.zero_apply] at hm; linarith

end ContinuousBVVanishingAndUniqueness

/-! ### Multidimensional $L^2$ supremum regularity and hitting-time prelocalization -/

section MultidimL2SupremumAndHitting
variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω}

private lemma bddAbove_image_Icc_of_continuousOn {T : ℝ≥0} {g : ℝ≥0 → ℝ}
    (hg : ContinuousOn g (Set.Icc 0 T)) : BddAbove (g '' Set.Icc 0 T) := by
  rw [show g '' Set.Icc 0 T = (fun t : Set.Icc (0 : ℝ≥0) T ↦ g t.val) '' Set.univ by ext y; simp]
  exact (isCompact_univ.image
    (hg.comp_continuous continuous_subtypeVal fun t ↦ t.property)).bddAbove

private lemma aestronglyMeasurable_sSup_Icc {P : Measure Ω} (T : ℝ≥0)
    {f : ℝ≥0 → Ω → ℝ} (hf_aem : ∀ t ∈ Set.Icc 0 T, AEMeasurable (f t) P)
    (hf_cont : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ f t ω) (Set.Icc 0 T))
    (hf_nn : ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc 0 T, 0 ≤ f t ω) :
    AEStronglyMeasurable (fun ω ↦ sSup ((fun t ↦ f t ω) '' Set.Icc 0 T)) P := by
  let S (ω : Ω) : ℝ := sSup ((fun t ↦ f t ω) '' Set.Icc 0 T)
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (Set.Icc (0 : ℝ≥0) T)
  have : Countable D := hDc.to_subtype
  have : Nonempty (Set.Icc (0 : ℝ≥0) T) := ⟨⟨0, le_rfl, zero_le⟩⟩
  have : Nonempty D := hDd.nonempty.to_subtype
  have hsup_eq : (fun ω ↦ ENNReal.ofReal (S ω)) =ᵐ[P]
      fun ω ↦ ⨆ d : D, ENNReal.ofReal (f d.val.val ω) := by
    filter_upwards [hf_cont, hf_nn] with ω hω h0
    let g : Set.Icc (0 : ℝ≥0) T → ℝ := fun t ↦ f t.val ω
    have hbdd := bddAbove_image_Icc_of_continuousOn hω
    have hbdd_D : BddAbove (Set.range fun d : D ↦ g d.val) :=
      let ⟨M, hM⟩ := hbdd; ⟨M, by rintro _ ⟨d, rfl⟩; exact hM ⟨d.val.val, d.val.property, rfl⟩⟩
    have hs_eq : S ω = ⨆ d : D, g d.val := le_antisymm
      (csSup_le ⟨f 0 ω, 0, ⟨le_rfl, zero_le⟩, rfl⟩ fun _ ⟨t, ht, htx⟩ ↦
        htx ▸ isClosed_Iic.closure_subset_iff.mpr
          (by rintro _ ⟨d, hd, rfl⟩; exact le_ciSup hbdd_D ⟨d, hd⟩)
          (image_closure_subset_closure_image
            (hω.comp_continuous continuous_subtypeVal fun u ↦ u.property)
            ⟨⟨t, ht⟩, by rw [hDd.closure_eq]; exact Set.mem_univ _, rfl⟩))
      (ciSup_le fun d ↦ le_csSup hbdd ⟨d.val.val, d.val.property, rfl⟩)
    have htop : (⨆ e : D, ENNReal.ofReal (g e.val)) ≠ ∞ :=
      ne_top_of_le_ne_top (b := ENNReal.ofReal (S ω)) ENNReal.ofReal_ne_top
        (iSup_le fun e : D ↦ ENNReal.ofReal_le_ofReal
          (le_csSup hbdd ⟨e.val.val, e.val.property, rfl⟩))
    refine le_antisymm ?_
      (iSup_le fun d : D ↦ ENNReal.ofReal_le_ofReal
        (le_csSup hbdd ⟨d.val.val, d.val.property, rfl⟩))
    rw [hs_eq, ENNReal.ofReal_le_iff_le_toReal htop]
    refine ciSup_le fun d : D ↦ ?_
    have hgd : 0 ≤ g d.val := h0 d.val.val d.val.property
    rw [← ENNReal.toReal_ofReal hgd]
    exact ENNReal.toReal_mono htop (le_iSup (fun e : D ↦ ENNReal.ofReal (g e.val)) d)
  have hm_ofReal := (AEMeasurable.iSup fun d : D ↦
    (hf_aem d.val.val d.val.property).ennreal_ofReal).congr hsup_eq.symm
  exact (hm_ofReal.ennreal_toReal.congr (by
    filter_upwards [hf_cont, hf_nn] with ω hω h0
    exact ENNReal.toReal_ofReal ((h0 0 ⟨le_rfl, zero_le⟩).trans
      (le_csSup (bddAbove_image_Icc_of_continuousOn hω) ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩)))
    ).aestronglyMeasurable

private lemma memLp_and_integral_sSup_sum_sq_Icc_le [Fintype ι]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P] {T : ℝ≥0}
    {X : ι → ℝ≥0 → Ω → ℝ} {X₀ : ι → Ω → ℝ} {M A : ι → ℝ≥0 → Ω → ℝ}
    (hX : ∀ i, IsL2SpecialSemimartingaleDecomp ℱ P T (X i) (X₀ i) (M i) (A i))
    (hM_cont : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ M i t ω))
    (hA_cont : ∀ i, ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ A i t ω) (Set.Icc 0 T))
    (hX_eq : ∀ i, ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc 0 T, X i t ω = X₀ i ω + M i t ω + A i t ω) :
    MemLp (fun ω ↦ sSup ((fun t ↦ ∑ i, (X i t ω) ^ 2) '' Set.Icc 0 T)) 1 P ∧
      ∫ ω, sSup ((fun t ↦ ∑ i, (X i t ω) ^ 2) '' Set.Icc 0 T) ∂P ≤
        3 * ∑ i, (∫ ω, (X₀ i ω) ^ 2 ∂P + 4 * ∫ ω, (M i T ω) ^ 2 ∂P +
          ∫ ω, (totalVariationProcess (A i) 0 T ω) ^ 2 ∂P) := by
  have hs (i : ι) := isSpecialSemimartingaleDecomp_of_isL2 (hX i)
  let S (ω : Ω) : ℝ := sSup ((fun t ↦ ∑ i, (X i t ω) ^ 2) '' Set.Icc 0 T)
  let SM (i : ι) (ω : Ω) : ℝ := sSup ((fun t ↦ |M i t ω|) '' Set.Icc 0 T)
  let R (ω : Ω) : ℝ := 3 * ∑ i, ((X₀ i ω) ^ 2 + (SM i ω) ^ 2 +
    (totalVariationProcess (A i) 0 T ω) ^ 2)
  have hX_cont_ae : ∀ᵐ ω ∂P, ∀ i, ContinuousOn (fun t ↦ X i t ω) (Set.Icc 0 T) :=
    ae_all_iff.mpr fun i ↦ by
      filter_upwards [hM_cont i, hA_cont i, hX_eq i] with ω hm ha heq
      exact ((continuousOn_const.add hm.continuousOn).add ha).congr fun t ht ↦ heq t ht
  have hS_aem : AEStronglyMeasurable S P := aestronglyMeasurable_sSup_Icc T
    (fun t ht ↦ Finset.aemeasurable_fun_sum _ fun i _ ↦
      ((((((hs i).stronglyMeasurable_init.mono (ℱ.le 0)).add
        (((hX i).martingale.stronglyAdapted t).mono (ℱ.le t))).add
        (((hs i).isStronglyPredictable_drift.stronglyAdapted t).mono (ℱ.le t))
        ).aestronglyMeasurable.congr ((hs i).ae_eq_add ht).symm).aemeasurable).pow_const 2)
    (hX_cont_ae.mono fun ω hω ↦ continuousOn_finsetSum _ fun i _ ↦ (hω i).pow 2)
    (.of_forall fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hS_bounds : ∀ᵐ ω ∂P, 0 ≤ S ω ∧ S ω ≤ R ω := by
    filter_upwards [ae_all_iff.mpr fun i ↦ (hs i).drift_zero, ae_all_iff.mpr hX_eq,
      ae_all_iff.mpr hM_cont, hX_cont_ae] with ω hA0 hXeq hMc hXc
    have hbdd_X : BddAbove ((fun t ↦ ∑ i, (X i t ω) ^ 2) '' Set.Icc 0 T) :=
      bddAbove_image_Icc_of_continuousOn
        (continuousOn_finsetSum Finset.univ fun i _ ↦ (hXc i).pow 2)
    refine ⟨(Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).trans
      (le_csSup hbdd_X ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩),
      csSup_le ⟨_, 0, ⟨le_rfl, zero_le⟩, rfl⟩ ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    refine (Finset.sum_le_sum fun i _ ↦ ?_).trans_eq (Finset.mul_sum _ _ _).symm
    have h3 : (X i t ω) ^ 2 ≤ 3 * ((X₀ i ω) ^ 2 + (M i t ω) ^ 2 + (A i t ω) ^ 2) := by
      rw [hXeq i t ht]; nlinarith [sq_nonneg (X₀ i ω - M i t ω),
        sq_nonneg (M i t ω - A i t ω), sq_nonneg (A i t ω - X₀ i ω)]
    have hM_le : (M i t ω) ^ 2 ≤ (SM i ω) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
        (le_csSup (isCompact_Icc.image (hMc i).abs).bddAbove ⟨t, ht, rfl⟩) 2
    have hA_le : (A i t ω) ^ 2 ≤ (totalVariationProcess (A i) 0 T ω) ^ 2 := by
      have habs : |A i t ω| ≤ totalVariationProcess (A i) 0 T ω := by
        simpa only [show A i 0 ω = 0 from hA0 i, sub_zero] using
          abs_sub_le_totalVariationProcess_of_mem_Icc ht
            (bvOn_Icc ((hs i).locallyBoundedVariationOn_drift ω) 0 T)
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
    linarith
  have hSM_lp (i : ι) :=
    (hX i).martingale.memLp_sSup_abs_Icc (hM_cont i) T ((hX i).memLp_martingale ⟨zero_le, le_rfl⟩)
  have hterm_int (i : ι) : Integrable (fun ω ↦
      (X₀ i ω) ^ 2 + (SM i ω) ^ 2 + (totalVariationProcess (A i) 0 T ω) ^ 2) P :=
    ((hX i).memLp_init.integrable_sq.add (hSM_lp i).integrable_sq).add
      (hX i).memLp_totalVariation.integrable_sq
  have hR_int : Integrable R P := (integrable_finsetSum _ fun i _ ↦ hterm_int i).const_mul 3
  have hS_int : Integrable S P :=
    hR_int.mono' hS_aem (hS_bounds.mono fun _ ⟨h0, hle⟩ ↦ by rwa [Real.norm_of_nonneg h0])
  refine ⟨memLp_one_iff_integrable.mpr hS_int, ?_⟩
  calc ∫ ω, S ω ∂P
      ≤ ∫ ω, R ω ∂P := integral_mono_ae hS_int hR_int (hS_bounds.mono fun _ h ↦ h.2)
    _ = 3 * ∑ i, (∫ ω, (X₀ i ω) ^ 2 ∂P + ∫ ω, (SM i ω) ^ 2 ∂P +
          ∫ ω, (totalVariationProcess (A i) 0 T ω) ^ 2 ∂P) := by
        dsimp only [R]; rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hterm_int i]
        congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
        have h12 : Integrable (fun ω ↦ (X₀ i ω) ^ 2 + (SM i ω) ^ 2) P :=
          (hX i).memLp_init.integrable_sq.add (hSM_lp i).integrable_sq
        rw [integral_add h12 (hX i).memLp_totalVariation.integrable_sq,
          integral_add (hX i).memLp_init.integrable_sq (hSM_lp i).integrable_sq]
    _ ≤ 3 * ∑ i, (∫ ω, (X₀ i ω) ^ 2 ∂P + 4 * ∫ ω, (M i T ω) ^ 2 ∂P +
          ∫ ω, (totalVariationProcess (A i) 0 T ω) ^ 2 ∂P) := by
        gcongr with i; exact (hX i).martingale.integral_sq_sSup_abs_Icc_le (hM_cont i) T
          ((hX i).memLp_martingale ⟨zero_le, le_rfl⟩)

/-- **Multidimensional $L^2$ supremum regularity (`Eq. (10)`)**: running squared Euclidean norm
over `Set.Icc 0 T` belongs to `L^1(P)`. -/
theorem memLp_sSup_sum_sq_Icc_of_isL2SpecialSemimartingaleDecomp [Fintype ι]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P] {T : ℝ≥0}
    {X : ι → ℝ≥0 → Ω → ℝ} {X₀ : ι → Ω → ℝ} {M A : ι → ℝ≥0 → Ω → ℝ}
    (hX : ∀ i, IsL2SpecialSemimartingaleDecomp ℱ P T (X i) (X₀ i) (M i) (A i))
    (hM_cont : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ M i t ω))
    (hA_cont : ∀ i, ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ A i t ω) (Set.Icc 0 T))
    (hX_eq : ∀ i, ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc 0 T, X i t ω = X₀ i ω + M i t ω + A i t ω) :
    MemLp (fun ω ↦ sSup ((fun t ↦ ∑ i, (X i t ω) ^ 2) '' Set.Icc 0 T)) 1 P :=
  (memLp_and_integral_sSup_sum_sq_Icc_le hX hM_cont hA_cont hX_eq).1

/-- **Multidimensional $L^2$ supremum bound (`Eq. (10)`)**: Doob's maximal inequality yields the
explicit `L^1` expectation bound on the running squared Euclidean norm over `Set.Icc 0 T`. -/
theorem integral_sSup_sum_sq_Icc_le_of_isL2SpecialSemimartingaleDecomp [Fintype ι]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P] {T : ℝ≥0}
    {X : ι → ℝ≥0 → Ω → ℝ} {X₀ : ι → Ω → ℝ} {M A : ι → ℝ≥0 → Ω → ℝ}
    (hX : ∀ i, IsL2SpecialSemimartingaleDecomp ℱ P T (X i) (X₀ i) (M i) (A i))
    (hM_cont : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ M i t ω))
    (hA_cont : ∀ i, ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ A i t ω) (Set.Icc 0 T))
    (hX_eq : ∀ i, ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc 0 T, X i t ω = X₀ i ω + M i t ω + A i t ω) :
    ∫ ω, sSup ((fun t ↦ ∑ i, (X i t ω) ^ 2) '' Set.Icc 0 T) ∂P ≤
      3 * ∑ i, (∫ ω, (X₀ i ω) ^ 2 ∂P + 4 * ∫ ω, (M i T ω) ^ 2 ∂P +
        ∫ ω, (totalVariationProcess (A i) 0 T ω) ^ 2 ∂P) :=
  (memLp_and_integral_sSup_sum_sq_Icc_le hX hM_cont hA_cont hX_eq).2

/-- **Raw-filtration hitting-time measurability** of the closed exit time from the `c`-ball. -/
theorem isStoppingTime_hittingAfter_sum_sq [Fintype ι] {ℱ : Filtration ℝ≥0 mΩ}
    {X : ι → ℝ≥0 → Ω → ℝ} (hX : ∀ i, StronglyAdapted ℱ (X i))
    (hc : ∀ i, ∀ ω, Continuous (fun t ↦ X i t ω)) (c : ℝ) :
    IsStoppingTime ℱ
      (fun ω ↦ Function.hittingAfter (fun t ↦ ∑ i, (X i t ω) ^ 2) (Set.Ici (c ^ 2)) 0) :=
  (show StronglyAdapted ℱ (fun t ω ↦ ∑ i, (X i t ω) ^ 2) from
    fun t ↦ Finset.stronglyMeasurable_fun_sum _ fun i _ ↦ (hX i t).pow 2
    ).adapted.isStoppingTime_hittingAfter_of_isClosed
    (fun ω ↦ continuous_finsetSum _ fun i _ ↦ (hc i ω).pow 2) isClosed_Ici 0

private lemma sum_sq_lt_of_lt_hittingAfter [Fintype ι] {X : ι → ℝ≥0 → Ω → ℝ} (c : ℝ)
    {t : ℝ≥0} {ω : Ω}
    (ht : (t : WithTop ℝ≥0) <
      Function.hittingAfter (fun s ↦ ∑ i, (X i s ω) ^ 2) (Set.Ici (c ^ 2)) 0) :
    ∑ i, (X i t ω) ^ 2 < c ^ 2 := by
  simpa only [Set.mem_Ici, not_le] using Function.notMem_of_lt_hittingAfter zero_le ht

/-- Up to and including the closed exit time, a continuous path started inside the `c`-ball
satisfies `∑ i, (X i t ω) ^ 2 ≤ c ^ 2`. -/
theorem sum_sq_le_of_le_hittingAfter [Fintype ι] {X : ι → ℝ≥0 → Ω → ℝ} {c : ℝ} {t : ℝ≥0}
    {ω : Ω} (hc : ∀ i, Continuous (fun s ↦ X i s ω)) (h0 : ∑ i, (X i 0 ω) ^ 2 ≤ c ^ 2)
    (ht : (t : WithTop ℝ≥0) ≤
      Function.hittingAfter (fun s ↦ ∑ i, (X i s ω) ^ 2) (Set.Ici (c ^ 2)) 0) :
    ∑ i, (X i t ω) ^ 2 ≤ c ^ 2 := by
  rcases lt_or_eq_of_le ht with hlt | heq
  · exact (sum_sq_lt_of_lt_hittingAfter c hlt).le
  · by_cases ht0 : t = 0
    · simpa only [ht0] using h0
    · have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.mpr ht0⟩
      have hlt_nhds : ∀ᶠ s in 𝓝[<] t, ∑ i, (X i s ω) ^ 2 ≤ c ^ 2 := by
        filter_upwards [self_mem_nhdsWithin] with s (hst : s < t)
        exact (sum_sq_lt_of_lt_hittingAfter c ((WithTop.coe_lt_coe.mpr hst).trans_eq heq)).le
      exact le_of_tendsto ((continuous_finsetSum _ fun i _ ↦ (hc i).pow 2).continuousAt.tendsto
        |>.mono_left nhdsWithin_le_nhds) hlt_nhds

/-- Stopped trajectories of a continuous process started inside the `c`-ball remain bounded by
`c ^ 2` uniformly in time at the closed exit time. -/
theorem sum_sq_stoppedProcess_le_of_hittingAfter [Fintype ι] {X : ι → ℝ≥0 → Ω → ℝ} {c : ℝ}
    {ω : Ω} (hc : ∀ i, Continuous (fun s ↦ X i s ω)) (h0 : ∑ i, (X i 0 ω) ^ 2 ≤ c ^ 2)
    (t : ℝ≥0) :
    ∑ i, (stoppedProcess (X i)
      (fun ω' ↦ Function.hittingAfter (fun s ↦ ∑ i, (X i s ω') ^ 2) (Set.Ici (c ^ 2)) 0)
      t ω) ^ 2 ≤ c ^ 2 := by
  let τ := fun ω' ↦ Function.hittingAfter (fun s ↦ ∑ i, (X i s ω') ^ 2) (Set.Ici (c ^ 2)) 0
  change ∑ i, (stoppedProcess (X i) τ t ω) ^ 2 ≤ c ^ 2
  rcases le_or_gt (t : WithTop ℝ≥0) (τ ω) with ht | ht
  · simp_rw [stoppedProcess_eq_of_le ht]; exact sum_sq_le_of_le_hittingAfter hc h0 ht
  · obtain ⟨u, hu, _, _⟩ := isClosed_Ici.exists_hittingAfter_eq_of_isRightContinuous
      (X := fun s ω' ↦ ∑ i, (X i s ω') ^ 2)
      (continuous_finsetSum _ fun i _ ↦ (hc i).pow 2).isRightContinuous ht.ne_top
    have hstop (i : ι) : stoppedProcess (X i) τ t ω = X i u ω := by
      rw [stoppedProcess_eq_of_ge ht.le, show τ ω = u from hu]; rfl
    simp_rw [hstop]; exact sum_sq_le_of_le_hittingAfter hc h0 (show τ ω = u from hu).symm.le

/-- **Prelocalization exhaustion**: along any nondecreasing `c : ℕ → ℝ` with `0 ≤ c n` and
`Tendsto c atTop atTop`, the closed exit times diverge to `⊤`. -/
theorem tendsto_hittingAfter_sum_sq_top [Fintype ι] {X : ι → ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hc : ∀ i, Continuous (fun t ↦ X i t ω)) {c : ℕ → ℝ} (hc_nn : ∀ n, 0 ≤ c n)
    (hc_mono : Monotone c) (hc_top : Tendsto c atTop atTop) :
    Tendsto
      (fun n ↦ Function.hittingAfter (fun t ↦ ∑ i, (X i t ω) ^ 2) (Set.Ici ((c n) ^ 2)) 0)
      atTop (𝓝 ⊤) := by
  let Z : ℝ≥0 → Ω → ℝ := fun t ω' ↦ ∑ i, (X i t ω') ^ 2
  have hsq_top := (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hc_top
  change Tendsto (fun n ↦ Function.hittingAfter (Z · ω) (Set.Ici ((c n) ^ 2)) 0) atTop (𝓝 ⊤)
  simp_rw [show ∀ n, Function.hittingAfter (Z · ω) (Set.Ici ((c n) ^ 2)) 0 =
      Function.hittingAfter (Z · ω) (Set.Iio ((c n) ^ 2))ᶜ 0 from fun n ↦ by simp [Set.compl_Iio]]
  refine (continuous_finsetSum _ fun i _ ↦ (hc i).pow 2).tendsto_hittingAfter_compl
    (fun _ ↦ isOpen_Iio)
    (fun m n hmn x hx ↦ lt_of_lt_of_le hx (pow_le_pow_left₀ (hc_nn m) (hc_mono hmn) 2))
    fun t ↦ (hsq_top.eventually (eventually_gt_atTop (Z t ω))).exists

end MultidimL2SupremumAndHitting

/-! ### Domain-authentic `[Nontrivial]` positive and negative witnesses -/

section Witnesses

private lemma totalVariationProcess_coe_unit {Ω : Type*} (ω : Ω) :
    totalVariationProcess (fun (t : ℝ≥0) (_ : Ω) ↦ (t : ℝ)) 0 1 ω = 1 := by
  rw [totalVariationProcess_apply, _root_.variationOnFromTo.eq_of_le _ _ zero_le,
    (NNReal.coe_mono.monotoneOn _).eVariationOn_eq (Set.mem_univ 0) (Set.mem_univ 1),
    NNReal.coe_zero, NNReal.coe_one, sub_zero, ENNReal.toReal_ofReal zero_le_one]

/-- **Positive witness (deterministic linear drift)**: `X t ω = (t : ℝ)` with `X₀ = 0`, `M = 0`,
`A t ω = (t : ℝ)` on `(ℝ, gaussianReal 0 1)`. -/
theorem exists_nontrivial_isL2SpecialSemimartingaleDecomp :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ)
      (X : ℝ≥0 → Ω → ℝ) (X₀ : Ω → ℝ) (M A : ℝ≥0 → Ω → ℝ),
      Nontrivial Ω ∧ X = (fun (t : ℝ≥0) (_ : Ω) ↦ (t : ℝ)) ∧ X₀ = 0 ∧ M = 0 ∧
      A = (fun (t : ℝ≥0) (_ : Ω) ↦ (t : ℝ)) ∧
      IsL2SpecialSemimartingaleDecomp ℱ P 1 X X₀ M A ∧
      IsSpecialSemimartingaleDecomp ℱ P 1 X X₀ M A := by
  let mℝ : MeasurableSpace ℝ := inferInstance
  let ℱ : Filtration ℝ≥0 mℝ := ⟨fun _ ↦ mℝ, fun _ _ _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  have hL2 : IsL2SpecialSemimartingaleDecomp ℱ (gaussianReal 0 1) 1
      (fun t _ ↦ (t : ℝ)) 0 0 (fun t _ ↦ (t : ℝ)) :=
    ⟨stronglyMeasurable_zero, MemLp.zero, martingale_zero ℝ ℱ _, fun _ _ ↦ MemLp.zero, .rfl,
      (NNReal.continuous_coe.measurable.comp ℱ.measurable_fst_predictable).stronglyMeasurable,
      .of_forall fun _ ↦ by simp, fun _ ↦ (NNReal.coe_mono.monotoneOn _).locallyBoundedVariationOn,
      (memLp_const (1 : ℝ)).ae_eq (.of_forall fun ω ↦ (totalVariationProcess_coe_unit ω).symm),
      fun _ _ ↦ .of_forall fun _ ↦ by simp⟩
  exact ⟨ℝ, mℝ, gaussianReal 0 1, inferInstance, ℱ, fun t _ ↦ (t : ℝ), 0, 0, fun t _ ↦ (t : ℝ),
    inferInstance, rfl, rfl, rfl, rfl, hL2, isSpecialSemimartingaleDecomp_of_isL2 hL2⟩

/-- **Active positive witness (Brownian martingale + linear drift)** on Wiener space. -/
theorem exists_nontrivial_active_isL2SpecialSemimartingaleDecomp :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ)
      (X : ℝ≥0 → Ω → ℝ) (X₀ : Ω → ℝ) (M A : ℝ≥0 → Ω → ℝ),
      Nontrivial Ω ∧ IsL2SpecialSemimartingaleDecomp ℱ P 1 X X₀ M A ∧
      ∫ ω, (M 1 ω) ^ 2 ∂P = 1 ∧ (∀ ω, totalVariationProcess A 0 1 ω = 1) := by
  have hm := fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  let ℱ := Filtration.natural gluedWienerProcess hm
  have hW := isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hm
  refine ⟨ℕ → C(unitInterval, ℝ), inferInstance, stdWienerInfinitePi, inferInstance, ℱ,
    fun t ω ↦ 1 + gluedWienerProcess t ω + (t : ℝ), 1, gluedWienerProcess, fun t _ ↦ (t : ℝ),
    ⟨0, fun _ ↦ ContinuousMap.const unitInterval 1,
      fun h ↦ zero_ne_one (congrArg (fun f : ℕ → C(unitInterval, ℝ) ↦ f 0 0) h)⟩,
    ⟨stronglyMeasurable_const, memLp_const 1, hW.martingale,
      fun t _ ↦ hW.toIsPreBrownianReal.memLp_eval t (by simp), .of_forall gluedWienerProcess_zero,
      (NNReal.continuous_coe.measurable.comp ℱ.measurable_fst_predictable).stronglyMeasurable,
      .of_forall fun _ ↦ by simp, fun _ ↦ (NNReal.coe_mono.monotoneOn _).locallyBoundedVariationOn,
      (memLp_const (1 : ℝ)).ae_eq (.of_forall fun ω ↦ (totalVariationProcess_coe_unit ω).symm),
      fun _ _ ↦ .of_forall fun _ ↦ rfl⟩,
    by simpa [gluedWienerProcess_zero] using
      hW.toIsPreBrownianReal.integral_sq_sub_of_le (zero_le : (0 : ℝ≥0) ≤ 1),
    totalVariationProcess_coe_unit⟩

/-- **Negative witness separating special and $L^2$-special decompositions** on Gaussian space. -/
theorem exists_nontrivial_isSpecialSemimartingaleDecomp_not_isL2 :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ)
      (X : ℝ≥0 → Ω → ℝ) (X₀ : Ω → ℝ) (M A : ℝ≥0 → Ω → ℝ),
      Nontrivial Ω ∧ IsSpecialSemimartingaleDecomp ℱ P 1 X X₀ M A ∧
      ¬ IsL2SpecialSemimartingaleDecomp ℱ P 1 X X₀ M A := by
  let mℝ : MeasurableSpace ℝ := inferInstance
  let ℱ : Filtration ℝ≥0 mℝ := ⟨fun _ ↦ mℝ, fun _ _ _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  let A : ℝ≥0 → ℝ → ℝ := fun t ω ↦ (t : ℝ) * Real.exp (ω ^ 2 / 4)
  have hA_mono (ω : ℝ) : Monotone (fun t ↦ A t ω) := fun _ _ hst ↦
    mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr hst) (Real.exp_pos _).le
  have hTV_eq (ω : ℝ) : totalVariationProcess A 0 1 ω = Real.exp (ω ^ 2 / 4) := by
    rw [totalVariationProcess_apply, _root_.variationOnFromTo.eq_of_le _ _ zero_le,
      (hA_mono ω).monotoneOn _ |>.eVariationOn_eq (Set.mem_univ 0) (Set.mem_univ 1)]
    simp [A, (Real.exp_pos _).le]
  refine ⟨ℝ, mℝ, gaussianReal 0 1, inferInstance, ℱ, A, 0, 0, A, inferInstance,
    ⟨stronglyMeasurable_zero, Locally.of_prop (martingale_zero ℝ ℱ _), .rfl,
      (show StronglyAdapted ℱ A from fun _ ↦ (measurable_const.mul
        (measurable_id.pow_const 2 |>.div_const 4).exp).stronglyMeasurable
        ).isStronglyPredictable_of_continuous fun _ ↦ NNReal.continuous_coe.mul continuous_const,
      .of_forall fun _ ↦ by simp [A], fun ω ↦ ((hA_mono ω).monotoneOn _).locallyBoundedVariationOn,
      fun _ _ ↦ .of_forall fun _ ↦ by simp⟩, fun hL2 ↦ ?_⟩
  have hint_sq : Integrable (fun ω : ℝ ↦ Real.exp (ω ^ 2 / 2))
      (volume.withDensity (gaussianPDF 0 1)) := by
    rw [← gaussianReal_of_var_ne_zero 0 one_ne_zero]
    exact ((funext hTV_eq) ▸ hL2.memLp_totalVariation).integrable_sq.congr
      (.of_forall fun ω ↦ by dsimp only; rw [← Real.exp_natCast_mul]; congr 1; ring)
  have hint_vol : Integrable (fun _ : ℝ ↦ (√(2 * Real.pi))⁻¹) volume :=
    ((integrable_withDensity_iff (measurable_gaussianPDF 0 1)
      (.of_forall fun _ ↦ gaussianPDF_lt_top)).mp hint_sq).congr (.of_forall fun x ↦ by
        simp only [gaussianPDF_def]
        rw [ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 x), gaussianPDFReal_def]
        simp only [NNReal.coe_one, mul_one, sub_zero]
        rw [mul_comm, mul_assoc, ← Real.exp_add,
          show -x ^ 2 / (2 : ℝ) + x ^ 2 / 2 = 0 by ring, Real.exp_zero, mul_one])
  rcases (integrable_const_iff (μ := (volume : Measure ℝ))).mp hint_vol with hc0 | hvol
  · exact (inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne') hc0
  · exact lt_irrefl ∞ (Real.volume_univ ▸ hvol.measure_univ_lt_top)

/-- **Negative witness separating adaptedness from discrete predictability** on `Bool`. -/
theorem exists_nontrivial_martingale_not_isStronglyPredictable :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ),
      Nontrivial Ω ∧ StronglyAdapted ℱ M ∧ Martingale M ℱ P ∧ M 0 = 0 ∧
      ¬ (M 1 =ᵐ[P] 0) ∧ ¬ IsStronglyPredictable ℱ M := by
  let P : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
  have hP : IsProbabilityMeasure P := ⟨by
    simp [P, add_apply, smul_apply, ENNReal.inv_two_add_inv_two]⟩
  have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac true) := ⟨by simp [smul_apply]⟩
  have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac false) := ⟨by simp [smul_apply]⟩
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool) :=
    ⟨fun n ↦ if n = 0 then ⊥ else ⊤, fun m n hmn ↦ by
      rcases m with rfl | m <;> rcases n with rfl | n; exacts [le_rfl, bot_le, by omega, le_rfl],
      fun n ↦ by rcases n with rfl | n; exacts [bot_le, le_top]⟩
  let M : ℕ → Bool → ℝ := fun n b ↦ if n = 0 then 0 else if b then 1 else -1
  have hM_sa : StronglyAdapted ℱ M := fun n ↦ by
    rcases n with rfl | n
    · exact stronglyMeasurable_const
    · change StronglyMeasurable[if n + 1 = 0 then ⊥ else ⊤] (M (n + 1))
      rw [ite_eq_right (Nat.succ_ne_zero n)]; exact Measurable.stronglyMeasurable fun _ _ ↦ trivial
  have hM_mart : Martingale M ℱ P := ⟨hM_sa, fun {i j} hij ↦ by
    rcases i with rfl | i
    · rcases j with rfl | j
      · simp [condExp_of_stronglyMeasurable (ℱ.le 0) (hM_sa 0) Integrable.of_finite]
      · refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le 0) Integrable.of_finite
          (fun _ _ _ ↦ Integrable.of_finite) (fun s hs _ ↦ ?_)
          (hM_sa 0).aestronglyMeasurable).symm
        rcases MeasurableSpace.measurableSet_bot_iff.mp (by simpa [ℱ] using hs) with rfl | rfl
        · simp
        · simp only [M, Nat.succ_ne_zero, ↓reduceIte, Measure.restrict_univ, integral_zero]
          change 0 = ∫ x : Bool, (if x = true then (1 : ℝ) else -1) ∂P
          rw [integral_add_measure Integrable.of_finite Integrable.of_finite,
            integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]; simp
    · have hj : j ≠ 0 := by omega
      rw [show M j = M (i + 1) by ext b; simp [M, hj],
        condExp_of_stronglyMeasurable (ℱ.le (i + 1)) (hM_sa (i + 1)) Integrable.of_finite]⟩
  refine ⟨Bool, inferInstance, P, hP, ℱ, M, inferInstance, hM_sa, hM_mart,
    by ext b; simp [M], fun h ↦ ?_, fun hpred ↦ ?_⟩
  · have htrue : P {true} = 0 := measure_mono_null (fun b hb ↦ by
      simp only [Set.mem_singleton_iff] at hb; subst hb; simp [M]) (ae_iff.mp h)
    simp [P] at htrue
  · have hset : M 1 ⁻¹' {1} = ({true} : Set Bool) := by ext b; cases b <;> simp [M]; norm_num
    rcases MeasurableSpace.measurableSet_bot_iff.mp (show MeasurableSet[⊥] ({true} : Set Bool) by
      simpa [ℱ, hset] using (hpred.measurable_add_one 0).measurable (measurableSet_singleton 1))
      with he | hu
    exacts [absurd (Set.ext_iff.mp he true) (by simp), absurd (Set.ext_iff.mp hu false) (by simp)]

end Witnesses
end PaperLib.ProbabilityTheory
end
end
