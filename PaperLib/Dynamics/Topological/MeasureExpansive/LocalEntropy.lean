module

public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.ShannonMcMillan
public import PaperLib.Dynamics.Topological.MeasureExpansive.Basic
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import PaperLib.Dynamics.Ergodic.KolmogorovSinai.Bernoulli
import PaperLib.Dynamics.Ergodic.SkewShiftMixing
import Mathlib.Analysis.PSeries
import Mathlib.Probability.Independence.InfinitePi

/-!
# Symmetric Brin–Katok Local Entropy, Two-Sided SMB, and Arbieto–Morales Measure Expansivity

Develops symmetric two-sided closed Bowen balls, extended-real negative log-measures, symmetric
Brin–Katok lower local entropy, the two-sided Shannon–McMillan–Breiman limit, the Hamming binomial
bound, the symmetric Brin–Katok lower local entropy theorem, and Arbieto–Morales's positive- and
infinite-entropy measure-expansivity criterion. All results are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions
- `PaperLib.Dynamics.symmBowenClosedBall`, `PaperLib.Dynamics.negLogMeasure`,
  `PaperLib.Dynamics.symmLowerLocalEntropy`, `PaperLib.Finpartition.symmDynamicalRefinement`.

## Main results
- `PaperLib.Dynamics.symmLowerLocalEntropy_anti`,
  `PaperLib.Dynamics.tendsto_symmLowerLocalEntropy_nhdsGT_zero`,
  `PaperLib.Dynamics.measurable_symmLowerLocalEntropy`,
  `PaperLib.Ergodic.ae_tendsto_infoFun_symmDynamicalRefinement_div`,
  `PaperLib.Dynamics.sum_choose_le_exp_binEntropy`,
  `PaperLib.Dynamics.tendsto_binEntropy_nhdsGT_zero`.
- `PaperLib.Ergodic.ae_le_symmLowerLocalEntropy_of_finpartition`,
  `PaperLib.Ergodic.ae_kolmogorovSinaiEntropy_le_iSup_symmLowerLocalEntropy`,
  `PaperLib.Ergodic.noAtoms_of_kolmogorovSinaiEntropy_pos`,
  `PaperLib.Ergodic.measure_setOf_iSup_symmLowerLocalEntropy_eq_top`,
  `PaperLib.Dynamics.isMeasureExpansive_of_ergodic_kolmogorovSinaiEntropy_pos`,
  `PaperLib.Dynamics.isMeasureExpansive_of_ergodic_kolmogorovSinaiEntropy_eq_top`,
  `PaperLib.Dynamics.not_isMeasureExpansive_refl_dirac_ergodic_zero_entropy`,
  `PaperLib.Dynamics.exists_ergodic_kolmogorovSinaiEntropy_pos_isMeasureExpansive`.

## References
- Peter Walters, *An Introduction to Ergodic Theory*, Graduate Texts in Mathematics **79**,
  Springer-Verlag, New York, 1982, `doi:10.1007/978-1-4612-5775-2`.
- Michael Brin and Anatoly Katok, *On local entropy*, in *Geometric Dynamics* (Rio de Janeiro,
  1981), Lecture Notes in Mathematics **1007**, Springer, Berlin, 1983, 30–38,
  `doi:10.1007/bfb0061408`.
- Michael Hochman and Pablo Shmerkin, *Local entropy averages and projections of fractal
  measures*, Ann. of Math. (2) **175** (2012), no. 3, 1001–1059,
  `doi:10.4007/annals.2012.175.3.1`.
- Alfonso Artigue and Dante Carrasco-Olivera, *A note on measure-expansive diffeomorphisms*,
  J. Math. Anal. Appl. **428** (2015), 713–716, `doi:10.1016/j.jmaa.2015.02.052`.
* Gabriel Lacerda, *Typical expansive measures for infinite-dimensional maps*, arXiv:2610.09482
  (2026) (CC BY 4.0).
-/

open Set Filter Topology MeasureTheory
open _root_.Dynamics
open scoped NNReal ENNReal

public section

/-! ## Section 1: Symmetric Two-Sided Closed Bowen Balls and Symmetric Lower Local Entropy -/

namespace PaperLib.Dynamics

section SymmBowenClosedBall
variable {X : Type*} [PseudoMetricSpace X]

/-- Symmetric two-sided closed Bowen dynamical ball `B[x, n, δ]` of order `n` and radius `δ`
around `x` under `f : X ≃ₜ X`: `{y : X | ∀ i : ℤ, |i| < n → dist ((f ^ i) x) ((f ^ i) y) ≤ δ}`. -/
@[expose] def symmBowenClosedBall (f : X ≃ₜ X) (x : X) (n : ℕ) (δ : ℝ) : Set X :=
  {y : X | ∀ i : ℤ, |i| < (n : ℤ) → dist ((f ^ i) x) ((f ^ i) y) ≤ δ}
/-- Definitional unfolding of `PaperLib.Dynamics.symmBowenClosedBall`. -/
lemma symmBowenClosedBall_def (f : X ≃ₜ X) (x : X) (n : ℕ) (δ : ℝ) :
    symmBowenClosedBall f x n δ =
      {y : X | ∀ i : ℤ, |i| < (n : ℤ) → dist ((f ^ i) x) ((f ^ i) y) ≤ δ} := rfl
@[grind =] lemma mem_symmBowenClosedBall_iff {f : X ≃ₜ X} {x y : X} {n : ℕ} {δ : ℝ} :
    y ∈ symmBowenClosedBall f x n δ ↔
      ∀ i : ℤ, |i| < (n : ℤ) → dist ((f ^ i) x) ((f ^ i) y) ≤ δ := Iff.rfl
/-- At order `n = 0`, the symmetric two-sided closed Bowen ball is `Set.univ`. -/
@[simp] theorem symmBowenClosedBall_zero (f : X ≃ₜ X) (x : X) (δ : ℝ) :
    symmBowenClosedBall f x 0 δ = Set.univ := by
  ext y; simp only [mem_symmBowenClosedBall_iff, Nat.cast_zero, mem_univ, iff_true]
  exact fun i hi ↦ absurd hi (not_lt_of_ge (abs_nonneg i))
/-- Interval characterization of membership in `PaperLib.Dynamics.symmBowenClosedBall`, rewriting
`|i| < (n : ℤ)` as `-(n : ℤ) + 1 ≤ i ∧ i ≤ (n : ℤ) - 1`. -/
theorem mem_symmBowenClosedBall_iff_Icc {f : X ≃ₜ X} {x y : X} {n : ℕ} {δ : ℝ} :
    y ∈ symmBowenClosedBall f x n δ ↔
      ∀ i : ℤ, -(n : ℤ) + 1 ≤ i ∧ i ≤ (n : ℤ) - 1 → dist ((f ^ i) x) ((f ^ i) y) ≤ δ := by
  rw [mem_symmBowenClosedBall_iff]
  exact forall_congr' fun i ↦ imp_congr_left (by rw [abs_lt]; omega)
/-- Every point belongs to its own symmetric two-sided closed Bowen ball of nonnegative radius. -/
theorem mem_symmBowenClosedBall_self {f : X ≃ₜ X} {x : X} {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) :
    x ∈ symmBowenClosedBall f x n δ := fun _ _ ↦ by rw [dist_self]; exact hδ
/-- Symmetry of membership in `PaperLib.Dynamics.symmBowenClosedBall` with respect to center and
point. -/
theorem mem_symmBowenClosedBall_comm {f : X ≃ₜ X} {x y : X} {n : ℕ} {δ : ℝ} :
    y ∈ symmBowenClosedBall f x n δ ↔ x ∈ symmBowenClosedBall f y n δ :=
  forall_congr' fun _ ↦ imp_congr_right fun _ ↦ by rw [dist_comm]
/-- Every symmetric two-sided closed Bowen ball is closed in `X`. -/
theorem isClosed_symmBowenClosedBall {f : X ≃ₜ X} {x : X} {n : ℕ} {δ : ℝ} :
    IsClosed (symmBowenClosedBall f x n δ) := by
  have heq : symmBowenClosedBall f x n δ =
      ⋂ (i : ℤ) (_ : |i| < (n : ℤ)), {y : X | dist ((f ^ i) x) ((f ^ i) y) ≤ δ} := by
    ext y; simp [symmBowenClosedBall_def]
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
    isClosed_le (continuous_const.dist (f ^ i).continuous) continuous_const
/-- Measurability of `PaperLib.Dynamics.symmBowenClosedBall` under an opens-measurable σ-algebra. -/
theorem measurableSet_symmBowenClosedBall [MeasurableSpace X] [OpensMeasurableSpace X]
    {f : X ≃ₜ X} {x : X} {n : ℕ} {δ : ℝ} :
    MeasurableSet (symmBowenClosedBall f x n δ) := isClosed_symmBowenClosedBall.measurableSet
/-- Antitonicity of `PaperLib.Dynamics.symmBowenClosedBall` in the order `n`. -/
theorem symmBowenClosedBall_anti_order {f : X ≃ₜ X} {x : X} {δ : ℝ} :
    Antitone fun n : ℕ ↦ symmBowenClosedBall f x n δ :=
  fun _ _ hmn _ hy i hi ↦ hy i (hi.trans_le (Int.ofNat_le.mpr hmn))
/-- Monotonicity of `PaperLib.Dynamics.symmBowenClosedBall` in the radius `δ`. -/
theorem symmBowenClosedBall_mono_radius {f : X ≃ₜ X} {x : X} {n : ℕ} {δ₁ δ₂ : ℝ}
    (hδ : δ₁ ≤ δ₂) : symmBowenClosedBall f x n δ₁ ⊆ symmBowenClosedBall f x n δ₂ :=
  fun _ hy i hi ↦ (hy i hi).trans hδ
/-- Triangle inclusion: if `x ∈ symmBowenClosedBall f z n δ`, then
`symmBowenClosedBall f x n δ ⊆ symmBowenClosedBall f z n (2 * δ)`. -/
theorem symmBowenClosedBall_subset_two_mul_of_mem {f : X ≃ₜ X} {x z : X} {n : ℕ} {δ : ℝ}
    (hx : x ∈ symmBowenClosedBall f z n δ) :
    symmBowenClosedBall f x n δ ⊆ symmBowenClosedBall f z n (2 * δ) :=
  fun y hy i hi ↦ by linarith [dist_triangle ((f ^ i) z) ((f ^ i) x) ((f ^ i) y), hx i hi, hy i hi]
/-- Nonempty intersection of two `δ`-balls of order `n` puts one center in the `(2 * δ)`-ball of
the other. -/
theorem mem_symmBowenClosedBall_two_mul_of_nonempty_inter {f : X ≃ₜ X} {x z : X} {n : ℕ} {δ : ℝ}
    (h : (symmBowenClosedBall f x n δ ∩ symmBowenClosedBall f z n δ).Nonempty) :
    x ∈ symmBowenClosedBall f z n (2 * δ) :=
  let ⟨_, hwx, hwz⟩ := h
  symmBowenClosedBall_subset_two_mul_of_mem hwz (mem_symmBowenClosedBall_comm.mp hwx)
/-- Intersection over all `n : ℕ` of `symmBowenClosedBall f x n δ` recovers
`twoSidedBowenClosedBall f δ x`. -/
theorem iInter_symmBowenClosedBall_eq_twoSidedBowenClosedBall (f : X ≃ₜ X) (x : X) (δ : ℝ) :
    (⋂ n : ℕ, symmBowenClosedBall f x n δ) = twoSidedBowenClosedBall f δ x := by
  ext y; simp only [mem_iInter, mem_symmBowenClosedBall_iff, mem_twoSidedBowenClosedBall_iff]
  refine ⟨fun h i ↦ h (i.natAbs + 1) i ?_, fun h _ i _ ↦ h i⟩
  rw [Int.abs_eq_natAbs]; exact_mod_cast Nat.lt_succ_self i.natAbs
/-- Intersection over all `n ≥ 1` of `symmBowenClosedBall f x n δ` recovers
`twoSidedBowenClosedBall f δ x`. -/
theorem biInter_Ici_one_symmBowenClosedBall_eq_twoSidedBowenClosedBall (f : X ≃ₜ X) (x : X)
    (δ : ℝ) :
    (⋂ n ∈ Set.Ici (1 : ℕ), symmBowenClosedBall f x n δ) = twoSidedBowenClosedBall f δ x := by
  ext y
  simp only [mem_iInter, mem_Ici, mem_symmBowenClosedBall_iff, mem_twoSidedBowenClosedBall_iff]
  refine ⟨fun h i ↦ h (i.natAbs + 1) (by omega) i ?_, fun h _ _ i _ ↦ h i⟩
  rw [Int.abs_eq_natAbs]; exact_mod_cast Nat.lt_succ_self i.natAbs

private lemma exists_isOpen_symmBowenClosedBall_subset [CompactSpace X] {f : X ≃ₜ X} {x : X}
    {n : ℕ} {δ : ℝ} {U : Set X} (hU : IsOpen U) (hsub : symmBowenClosedBall f x n δ ⊆ U) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ ∀ x' ∈ V, symmBowenClosedBall f x' n δ ⊆ U := by
  let K : ℕ → Set X := fun N ↦ symmBowenClosedBall f x n (δ + 1 / (N + 1 : ℝ)) ∩ Uᶜ
  have hK_closed (N : ℕ) : IsClosed (K N) := isClosed_symmBowenClosedBall.inter hU.isClosed_compl
  have hK_anti : Antitone K := fun M N hMN _ hy ↦
    ⟨symmBowenClosedBall_mono_radius (add_le_add_right (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hMN 1)) δ) hy.1, hy.2⟩
  have h_empty : (⋂ N : ℕ, K N) = ∅ := eq_empty_iff_forall_notMem.mpr fun y hy ↦
    (mem_iInter.mp hy 0).2 <| hsub fun i hi ↦ le_of_forall_pos_le_add fun ε hε ↦ by
      obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
      exact ((mem_iInter.mp hy M).1 i hi).trans (by linarith)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subfamily_closed K hK_closed
    (by rw [h_empty]; exact disjoint_bot_right)
  let N : ℕ := t.sup id
  have hKN : K N = ∅ := eq_empty_iff_forall_notMem.mpr fun y hy ↦
    disjoint_left.mp ht (mem_univ y)
      (mem_iInter₂.mpr fun m hm ↦ hK_anti (Finset.le_sup (f := id) hm) hy)
  refine ⟨⋂ i ∈ Finset.Ioo (-(n : ℤ)) (n : ℤ),
      {x' : X | dist ((f ^ i) x) ((f ^ i) x') < 1 / (N + 1 : ℝ)},
    isOpen_biInter_finset fun i _ ↦
      isOpen_lt (continuous_const.dist (f ^ i).continuous) continuous_const,
    mem_iInter₂.mpr fun i _ ↦ by change dist _ _ < _; rw [dist_self]; positivity,
    fun x' hx' y hy ↦ by_contra fun hyU ↦ ?_⟩
  have hyK : y ∈ K N := ⟨fun i hi ↦ by
    have hx'i : dist ((f ^ i) x) ((f ^ i) x') < 1 / (N + 1 : ℝ) :=
      mem_iInter₂.mp hx' i (Finset.mem_Ioo.mpr (abs_lt.mp hi))
    linarith [dist_triangle ((f ^ i) x) ((f ^ i) x') ((f ^ i) y), hy i hi], hyU⟩
  rw [hKN] at hyK; exact hyK

private lemma upperSemicontinuous_measure_symmBowenClosedBall [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {f : X ≃ₜ X} {n : ℕ} {δ : ℝ} {μ : Measure X}
    [IsFiniteMeasure μ] :
    UpperSemicontinuous (fun x : X ↦ μ (symmBowenClosedBall f x n δ)) := fun x r hr ↦ by
  have htend := tendsto_measure_thickening_of_isClosed (μ := μ)
    ⟨1, zero_lt_one, measure_ne_top μ _⟩
    (isClosed_symmBowenClosedBall (f := f) (x := x) (n := n) (δ := δ))
  obtain ⟨ε, hlt, hε⟩ := ((htend.eventually (gt_mem_nhds hr)).and self_mem_nhdsWithin).exists
  obtain ⟨V, hVo, hxV, hVs⟩ := exists_isOpen_symmBowenClosedBall_subset Metric.isOpen_thickening
    (Metric.self_subset_thickening hε (symmBowenClosedBall f x n δ))
  exact Filter.mem_of_superset (hVo.mem_nhds hxV) fun x' hx' ↦
    (measure_mono (hVs x' hx')).trans_lt hlt

end SymmBowenClosedBall

section NegLogMeasureAndLocalEntropy

/-- Guarded extended-real negative log-measure `negLogMeasure μ s ∈ ℝ≥0∞`: equals `⊤` when
`μ s = 0` (guarding `Real.log 0 = 0` so `-log 0 = ∞`), and `ENNReal.ofReal (-Real.log (μ.real s))`
otherwise. -/
@[expose] noncomputable def negLogMeasure {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (s : Set X) : ℝ≥0∞ := if μ s = 0 then ⊤ else ENNReal.ofReal (-Real.log (μ.real s))
/-- Definitional unfolding of `PaperLib.Dynamics.negLogMeasure`. -/
lemma negLogMeasure_def {X : Type*} [MeasurableSpace X] (μ : Measure X) (s : Set X) :
    negLogMeasure μ s = if μ s = 0 then ⊤ else ENNReal.ofReal (-Real.log (μ.real s)) := rfl
@[simp] theorem negLogMeasure_of_measure_eq_zero {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {s : Set X} (hs : μ s = 0) : negLogMeasure μ s = ⊤ := by simp [negLogMeasure_def, hs]
/-- Evaluation of `PaperLib.Dynamics.negLogMeasure` on a set of nonzero measure. -/
theorem negLogMeasure_of_measure_ne_zero {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {s : Set X} (hs : μ s ≠ 0) :
    negLogMeasure μ s = ENNReal.ofReal (-Real.log (μ.real s)) := by simp [negLogMeasure_def, hs]
/-- Antitonicity of `PaperLib.Dynamics.negLogMeasure` with respect to set measure for a finite
measure. -/
theorem negLogMeasure_anti {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {s₁ s₂ : Set X} (h : μ s₁ ≤ μ s₂) :
    negLogMeasure μ s₂ ≤ negLogMeasure μ s₁ := by
  by_cases hs₁ : μ s₁ = 0
  · rw [negLogMeasure_of_measure_eq_zero hs₁]; exact le_top
  · have hs₂ : μ s₂ ≠ 0 := fun h0 ↦ hs₁ (le_antisymm (h.trans_eq h0) zero_le)
    rw [negLogMeasure_of_measure_ne_zero hs₁, negLogMeasure_of_measure_ne_zero hs₂]
    exact ENNReal.ofReal_le_ofReal <| neg_le_neg <| Real.log_le_log
      (ENNReal.toReal_pos hs₁ (measure_ne_top μ s₁))
      (ENNReal.toReal_mono (measure_ne_top μ s₂) h)
private lemma ofReal_neg_log_le_negLogMeasure {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {s : Set X} {r : ℝ} (hr : 0 < r) (hs : μ s ≤ ENNReal.ofReal r) :
    ENNReal.ofReal (-Real.log r) ≤ negLogMeasure μ s := by
  by_cases hs0 : μ s = 0
  · rw [negLogMeasure_of_measure_eq_zero hs0]; exact le_top
  · rw [negLogMeasure_of_measure_ne_zero hs0]
    have hle : μ.real s ≤ r := by
      rw [measureReal_def, ← ENNReal.toReal_ofReal hr.le]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hs
    exact ENNReal.ofReal_le_ofReal <| neg_le_neg <|
      Real.log_le_log (ENNReal.toReal_pos hs0 (measure_ne_top μ s)) hle
/-- Symmetric Brin–Katok lower local entropy `φ_δ(x)` of `μ` at scale `δ` under `f : X ≃ₜ X`:
`liminf_{n → ∞} negLogMeasure μ (symmBowenClosedBall f x n δ) / (2 * n - 1)`. -/
@[expose] noncomputable def symmLowerLocalEntropy {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] (f : X ≃ₜ X) (μ : Measure X) (δ : ℝ) (x : X) : ℝ≥0∞ :=
  Filter.liminf
    (fun n : ℕ ↦ negLogMeasure μ (symmBowenClosedBall f x n δ) / ((2 * n - 1 : ℕ) : ℝ≥0∞))
    Filter.atTop
/-- Definitional unfolding of `PaperLib.Dynamics.symmLowerLocalEntropy`. -/
lemma symmLowerLocalEntropy_def {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (f : X ≃ₜ X) (μ : Measure X) (δ : ℝ) (x : X) :
    symmLowerLocalEntropy f μ δ x =
      Filter.liminf
        (fun n : ℕ ↦ negLogMeasure μ (symmBowenClosedBall f x n δ) / ((2 * n - 1 : ℕ) : ℝ≥0∞))
        Filter.atTop := rfl
/-- Antitonicity of `PaperLib.Dynamics.symmLowerLocalEntropy` in the radius `δ` for a finite
measure. -/
theorem symmLowerLocalEntropy_anti {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {f : X ≃ₜ X} {μ : Measure X} [IsFiniteMeasure μ] {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) (x : X) :
    symmLowerLocalEntropy f μ δ₂ x ≤ symmLowerLocalEntropy f μ δ₁ x :=
  Filter.liminf_le_liminf <| Eventually.of_forall fun _ ↦
    ENNReal.div_le_div_right
      (negLogMeasure_anti (measure_mono (symmBowenClosedBall_mono_radius hδ))) _
/-- Right-hand limit of `δ ↦ symmLowerLocalEntropy f μ δ x` at `0⁺` equals the supremum over
`δ > 0`. -/
theorem tendsto_symmLowerLocalEntropy_nhdsGT_zero {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] (f : X ≃ₜ X) (μ : Measure X) [IsFiniteMeasure μ] (x : X) :
    Tendsto (fun δ : ℝ ↦ symmLowerLocalEntropy f μ δ x) (𝓝[>] 0)
      (𝓝 (⨆ δ ∈ Set.Ioi (0 : ℝ), symmLowerLocalEntropy f μ δ x)) := by
  rw [show (⨆ δ ∈ Set.Ioi (0 : ℝ), symmLowerLocalEntropy f μ δ x) =
    sSup ((fun δ : ℝ ↦ symmLowerLocalEntropy f μ δ x) '' Set.Ioi (0 : ℝ)) by rw [sSup_image]]
  have hanti : Antitone (fun δ : ℝ ↦ symmLowerLocalEntropy f μ δ x) :=
    fun _ _ h ↦ symmLowerLocalEntropy_anti h x
  exact (hanti.antitoneOn (Set.Ioi (0 : ℝ))).tendsto_nhdsGT (OrderTop.bddAbove _)
/-- Borel measurability of `x ↦ symmLowerLocalEntropy f μ δ x` on a compact pseudometric space with
an opens-measurable σ-algebra and a finite measure `μ`. -/
theorem measurable_symmLowerLocalEntropy {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (f : X ≃ₜ X) (μ : Measure X)
    [IsFiniteMeasure μ] (δ : ℝ) :
    Measurable (symmLowerLocalEntropy f μ δ) := by
  let φ : ℝ≥0∞ → ℝ≥0∞ :=
    Set.piecewise {0} (fun _ ↦ ⊤) (fun s ↦ ENNReal.ofReal (-Real.log s.toReal))
  have hφ : Measurable φ := Measurable.piecewise (measurableSet_singleton 0) measurable_const
    (ENNReal.measurable_ofReal.comp (Real.measurable_log.comp ENNReal.measurable_toReal).neg)
  have hterm (n : ℕ) : Measurable (fun x : X ↦
      negLogMeasure μ (symmBowenClosedBall f x n δ) / ((2 * n - 1 : ℕ) : ℝ≥0∞)) := by
    have heq : (fun x : X ↦ negLogMeasure μ (symmBowenClosedBall f x n δ) /
        ((2 * n - 1 : ℕ) : ℝ≥0∞)) =
        fun x : X ↦ φ (μ (symmBowenClosedBall f x n δ)) / ((2 * n - 1 : ℕ) : ℝ≥0∞) := by
      ext x; simp [φ, Set.piecewise, negLogMeasure_def, measureReal_def]
    rw [heq]
    exact (hφ.comp upperSemicontinuous_measure_symmBowenClosedBall.measurable).div_const _
  exact Measurable.liminf hterm
end NegLogMeasureAndLocalEntropy
end PaperLib.Dynamics

/-! ## Section 2: Two-Sided Shannon–McMillan–Breiman Limit and Hamming Binomial Bound -/

namespace PaperLib.Finpartition
/-- Symmetric two-sided `n`-step dynamical refinement `Q_{-(n-1)}^{n-1}` of a finite partition `Q`
under `e : X ≃ X`: `(Q.dynamicalRefinement (⇑e) (2 * n - 1)).preimage ((⇑e.symm)^[n - 1])`. -/
@[expose] noncomputable def symmDynamicalRefinement {X : Type*}
    (Q : Finpartition (Set.univ : Set X)) (e : X ≃ X) (n : ℕ) : Finpartition (Set.univ : Set X) :=
  (Q.dynamicalRefinement (⇑e) (2 * n - 1)).preimage ((⇑e.symm)^[n - 1])
/-- Definitional unfolding of `PaperLib.Finpartition.symmDynamicalRefinement`. -/
lemma symmDynamicalRefinement_def {X : Type*} (Q : Finpartition (Set.univ : Set X)) (e : X ≃ X)
    (n : ℕ) :
    symmDynamicalRefinement Q e n =
      (Q.dynamicalRefinement (⇑e) (2 * n - 1)).preimage ((⇑e.symm)^[n - 1]) := rfl
@[simp] theorem symmDynamicalRefinement_zero {X : Type*} (Q : Finpartition (Set.univ : Set X))
    (e : X ≃ X) : symmDynamicalRefinement Q e 0 = ⊤ := by simp [symmDynamicalRefinement_def]
@[simp] theorem symmDynamicalRefinement_one {X : Type*} (Q : Finpartition (Set.univ : Set X))
    (e : X ≃ X) : symmDynamicalRefinement Q e 1 = Q := by
  rw [symmDynamicalRefinement_def, show 2 * 1 - 1 = 1 by rfl, show 1 - 1 = 0 by rfl,
    _root_.Finpartition.dynamicalRefinement_one, Function.iterate_zero,
    _root_.Finpartition.preimage_id]
/-- Every part of `symmDynamicalRefinement Q e.toEquiv n` is measurable when `Q` is measurable and
`e : X ≃ᵐ X` is a measurable equivalence. -/
theorem measurableSet_of_mem_symmDynamicalRefinement {X : Type*} [MeasurableSpace X]
    {Q : Finpartition (Set.univ : Set X)} (hQ : ∀ A ∈ Q.parts, MeasurableSet A) (e : X ≃ᵐ X)
    (n : ℕ) {B : Set X} (hB : B ∈ (symmDynamicalRefinement Q e.toEquiv n).parts) :
    MeasurableSet B := by
  rw [symmDynamicalRefinement_def] at hB
  exact _root_.Finpartition.measurableSet_of_mem_preimage
    (fun _ hC ↦ Q.measurableSet_of_mem_dynamicalRefinement hQ e.measurable (2 * n - 1) hC)
    (e.symm.measurable.iterate (n - 1)) hB
end PaperLib.Finpartition

end

section RatioHelpers
private lemma tendsto_nat_div_two_mul_sub_one :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / (2 * (n : ℝ) - 1)) atTop (𝓝 (1 / 2)) := by
  have h0 : Tendsto (fun n : ℕ ↦ 1 / (2 - 1 / (n : ℝ))) atTop (𝓝 (1 / (2 - 0))) :=
    tendsto_const_nhds.div
      (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop))
      (by norm_num)
  rw [sub_zero] at h0
  refine h0.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only; field_simp
private lemma tendsto_pred_div_two_mul_sub_one :
    Tendsto (fun n : ℕ ↦ ((n - 1 : ℕ) : ℝ) / (2 * (n : ℝ) - 1)) atTop (𝓝 (1 / 2)) := by
  have h0 : Tendsto (fun n : ℕ ↦ (1 - 1 / (n : ℝ)) / (2 - 1 / (n : ℝ))) atTop
      (𝓝 ((1 - 0) / (2 - 0))) :=
    (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)).div
      (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop))
      (by norm_num)
  rw [sub_zero, sub_zero] at h0
  refine h0.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only; rw [Nat.cast_sub hn, Nat.cast_one]; field_simp
end RatioHelpers

public section

namespace PaperLib.Ergodic
private lemma measurableEquiv_iterate_symm_iterate {X : Type*} [MeasurableSpace X] (e : X ≃ᵐ X)
    (m : ℕ) (x : X) : (⇑e)^[m] ((⇑e.symm)^[m] x) = x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply', e.apply_symm_apply, ih]
private lemma measurableEquiv_iterate_sub_symm_iterate {X : Type*} [MeasurableSpace X] (e : X ≃ᵐ X)
    {k m : ℕ} (hkm : k ≤ m) (x : X) :
    (⇑e)^[k] ((⇑e.symm)^[m] x) = (⇑e.symm)^[m - k] x := by
  have hm : m = k + (m - k) := (Nat.add_sub_of_le hkm).symm
  conv_lhs => rw [hm, Function.iterate_add_apply]
  exact measurableEquiv_iterate_symm_iterate e k _

/-- **Two-Sided Shannon–McMillan–Breiman Theorem**: for an invertible bimeasurable transformation
`e : X ≃ᵐ X` that is ergodic with respect to a probability measure `μ`, and any finite measurable
partition `Q` of `X`,
`(1 / (2 * n - 1)) * I_μ(Q_{-(n-1)}^{n-1})(x) → h_μ(e, Q)` for `μ`-almost every `x : X`. -/
theorem ae_tendsto_infoFun_symmDynamicalRefinement_div {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {e : X ≃ᵐ X} {Q : Finpartition (Set.univ : Set X)}
    (he : Ergodic e μ) (hQ : ∀ A ∈ Q.parts, MeasurableSet A) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ (1 / (2 * (n : ℝ) - 1)) *
      MeasureTheory.infoFun μ (PaperLib.Finpartition.symmDynamicalRefinement Q e.toEquiv n) x)
      atTop (𝓝 (MeasureTheory.dynamicalPartitionEntropy e μ Q)) := by
  have hmp := he.toMeasurePreserving
  have he_symm := he.symm
  have hmp_symm := he_symm.toMeasurePreserving
  let fn : ℕ → X → ℝ := fun k ↦ MeasureTheory.condInfoFun (MeasureTheory.futureSigma (⇑e) Q k) μ Q
  let fInf : X → ℝ := MeasureTheory.condInfoFun (⨆ k : ℕ, MeasureTheory.futureSigma (⇑e) Q k) μ Q
  let M : X → ℝ≥0∞ := fun x ↦ ⨆ k : ℕ, ENNReal.ofReal (fn k x)
  have hf_meas (k : ℕ) : Measurable (fn k) :=
    MeasureTheory.measurable_condInfoFun μ hQ (MeasureTheory.futureSigma_le hQ hmp.measurable k)
  have hfInf_meas : Measurable fInf := MeasureTheory.measurable_condInfoFun μ hQ
    (iSup_le (MeasureTheory.futureSigma_le hQ hmp.measurable))
  have hM_int := MeasureTheory.integrable_sup_condInfoFun (μ := μ) hmp.measurable hQ
  have hM_lt_top : ∀ᵐ x ∂μ, M x < ⊤ := by
    have h0 : Tendsto (fun k : ℕ ↦ ENNReal.ofReal ((Q.parts.card : ℝ) * Real.exp (-(k : ℝ))))
        atTop (𝓝 (ENNReal.ofReal ((Q.parts.card : ℝ) * 0))) :=
      ENNReal.continuous_ofReal.tendsto _ |>.comp (tendsto_const_nhds.mul
        (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)))
    rw [mul_zero, ENNReal.ofReal_zero] at h0
    have htail : Tendsto (fun k : ℕ ↦ μ {x : X | (k : ℝ≥0∞) < M x}) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ ↦ zero_le) fun k ↦ by
        have hset : {x : X | (k : ℝ≥0∞) < M x} ⊆ {x : X | ∃ m : ℕ, (k : ℝ) < fn m x} :=
          fun x hx ↦ let ⟨m, hm⟩ := lt_iSup_iff.mp (show (k : ℝ≥0∞) < M x from hx)
            ⟨m, by_contra fun hle ↦ (ENNReal.ofReal_le_ofReal (not_lt.mp hle)).not_gt
              (by simpa [← ENNReal.ofReal_natCast] using hm)⟩
        exact (measure_mono hset).trans
          (MeasureTheory.chung_maximal_tail_le hmp.measurable hQ (Nat.cast_nonneg k))
    have hnull : μ {x : X | M x = ⊤} = 0 := le_antisymm
      (ge_of_tendsto htail <| Eventually.of_forall fun k ↦ measure_mono fun _ hx ↦ by
        change (k : ℝ≥0∞) < _; rw [hx]; exact ENNReal.natCast_lt_top k) zero_le
    rw [ae_iff]; simpa [lt_top_iff_ne_top] using hnull
  have hfInf_int := MeasureTheory.integrable_condInfoFun_iSup (μ := μ) hmp.measurable hQ
  let gEnn : ℕ → X → ℝ≥0∞ := fun N x ↦ ⨆ m : ℕ, ENNReal.ofReal |fn (N + m) x - fInf x|
  let g : ℕ → X → ℝ := fun N x ↦ (gEnn N x).toReal
  have hg_meas (N : ℕ) : Measurable (g N) := ENNReal.measurable_toReal.comp <|
    Measurable.iSup fun m ↦ ENNReal.measurable_ofReal.comp
      (continuous_abs.measurable.comp ((hf_meas (N + m)).sub hfInf_meas))
  have hgEnn_le (N : ℕ) (x : X) : gEnn N x ≤ M x + ENNReal.ofReal (fInf x) := iSup_le fun m ↦ by
    have h1 := MeasureTheory.condInfoFun_nonneg (MeasureTheory.futureSigma (⇑e) Q (N + m)) μ Q x
    have h2 := MeasureTheory.condInfoFun_nonneg (⨆ k, MeasureTheory.futureSigma (⇑e) Q k) μ Q x
    exact (ENNReal.ofReal_le_ofReal (abs_le.mpr ⟨by linarith, by linarith⟩)).trans
      ((ENNReal.ofReal_add h1 h2).trans_le
        (add_le_add (le_iSup (fun k ↦ ENNReal.ofReal (fn k x)) (N + m)) le_rfl))
  have hgEnn_lt_top (N : ℕ) : ∀ᵐ x ∂μ, gEnn N x < ⊤ := by
    filter_upwards [hM_lt_top] with x hx
    exact (hgEnn_le N x).trans_lt (ENNReal.add_lt_top.mpr ⟨hx, ENNReal.ofReal_lt_top⟩)
  have hg_bound (N : ℕ) : ∀ᵐ x ∂μ, ‖g N x‖ ≤ (M x).toReal + fInf x := by
    filter_upwards [hM_lt_top] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact (ENNReal.toReal_mono (ENNReal.add_lt_top.mpr ⟨hx, ENNReal.ofReal_lt_top⟩).ne
      (hgEnn_le N x)).trans_eq (by
        rw [ENNReal.toReal_add hx.ne ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal (MeasureTheory.condInfoFun_nonneg _ _ _ _)])
  have hg_int (N : ℕ) : Integrable (g N) μ :=
    (hM_int.add hfInf_int).mono' (hg_meas N).aestronglyMeasurable (hg_bound N)
  have hg_int_zero : Tendsto (fun N : ℕ ↦ ∫ x, g N x ∂μ) atTop (𝓝 0) := by
    have hg0 : ∀ᵐ x ∂μ, Tendsto (fun N : ℕ ↦ g N x) atTop (𝓝 0) := by
      filter_upwards [MeasureTheory.ae_tendsto_condInfoFun_futureSigma hmp.measurable hQ] with x hx
      rw [Metric.tendsto_atTop] at hx ⊢
      intro ε hε; obtain ⟨N, hN⟩ := hx (ε / 2) (half_pos hε)
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
      have hle : gEnn n x ≤ ENNReal.ofReal (ε / 2) := iSup_le fun m ↦ ENNReal.ofReal_le_ofReal
        (by simpa [Real.dist_eq] using (hN (n + m) (by omega)).le)
      linarith [ENNReal.toReal_le_of_le_ofReal (half_pos hε).le hle]
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
      (fun x ↦ (M x).toReal + fInf x) (fun N ↦ (hg_meas N).aestronglyMeasurable)
      (hM_int.add hfInf_int) hg_bound hg0
  have htel_pos : ∀ᵐ x ∂μ, ∀ n : ℕ, 2 ≤ n →
      MeasureTheory.infoFun μ (PaperLib.Finpartition.symmDynamicalRefinement Q e.toEquiv n) x =
        MeasureTheory.infoFun μ (Q.dynamicalRefinement (⇑e) n) x +
          ∑ j ∈ Finset.range (n - 1), fn (n + j) (((⇑e.symm)^[j + 1]) x) := by
    have h1 : ∀ᵐ x ∂μ, ∀ n : ℕ,
        MeasureTheory.infoFun μ (Q.dynamicalRefinement (⇑e) n) x =
          ∑ r ∈ Finset.range n, fn (n - 1 - r) (((⇑e)^[r]) x) :=
      ae_all_iff.mpr fun n ↦ hmp.infoFun_dynamicalRefinement_ae_eq hQ n
    have h2 : ∀ᵐ x ∂μ, ∀ n : ℕ,
        MeasureTheory.infoFun μ (Q.dynamicalRefinement (⇑e) (2 * n - 1)) (((⇑e.symm)^[n - 1]) x) =
          ∑ k ∈ Finset.range (2 * n - 1),
            fn (2 * n - 1 - 1 - k) (((⇑e)^[k]) (((⇑e.symm)^[n - 1]) x)) :=
      ae_all_iff.mpr fun n ↦ (hmp_symm.iterate (n - 1)).quasiMeasurePreserving.ae_eq_comp
        (hmp.infoFun_dynamicalRefinement_ae_eq hQ (2 * n - 1))
    filter_upwards [h1, h2] with x hx1 hx2 n hn
    rw [PaperLib.Finpartition.symmDynamicalRefinement_def]
    change MeasureTheory.infoFun μ
      ((Q.dynamicalRefinement (⇑e) (2 * n - 1)).preimage ((⇑e.symm)^[n - 1])) x = _
    rw [(hmp_symm.iterate (n - 1)).infoFun_preimage
      (fun _ hC ↦ Q.measurableSet_of_mem_dynamicalRefinement hQ hmp.measurable (2 * n - 1) hC),
      hx2 n, hx1 n, show 2 * n - 1 = (n - 1) + n by omega, Finset.sum_range_add, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hr_lt := Finset.mem_range.mp hr
      rw [show n - 1 + n - 1 - (n - 1 + r) = n - 1 - r by omega, add_comm (n - 1) r,
        Function.iterate_add_apply, measurableEquiv_iterate_symm_iterate e (n - 1) x]
    · rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt := Finset.mem_range.mp hj
      rw [show n - 1 + n - 1 - (n - 1 - 1 - j) = n + j by omega,
        measurableEquiv_iterate_sub_symm_iterate e (by omega : n - 1 - 1 - j ≤ n - 1) x,
        show n - 1 - (n - 1 - 1 - j) = j + 1 by omega]
  have hbirk_fInf : ∀ᵐ x ∂μ, Tendsto
      (fun m : ℕ ↦ birkhoffAverage ℝ (⇑e.symm) fInf m (e.symm x)) atTop
      (𝓝 (MeasureTheory.dynamicalPartitionEntropy e μ Q)) := by
    have hb := hmp_symm.quasiMeasurePreserving.ae
      (he_symm.ae_tendsto_birkhoffAverage_integral hfInf_int)
    rwa [hmp.integral_condInfoFun_iSup_eq_dynamicalPartitionEntropy hQ] at hb
  have hbirk_g := ae_all_iff.mpr fun N ↦ hmp_symm.quasiMeasurePreserving.ae
    (he_symm.ae_tendsto_birkhoffAverage_integral (hg_int N))
  have horb_fin : ∀ᵐ x ∂μ, ∀ (N j : ℕ), gEnn N (((⇑e.symm)^[j + 1]) x) < ⊤ :=
    ae_all_iff.mpr fun N ↦ ae_all_iff.mpr fun j ↦
      (hmp_symm.iterate (j + 1)).quasiMeasurePreserving.ae (hgEnn_lt_top N)
  filter_upwards [htel_pos, he.ae_tendsto_infoFun_dynamicalRefinement_div hQ, hbirk_fInf,
    hbirk_g, horb_fin] with x htel hsmb hb_fInf hb_g hfin
  have hneg_avg : Tendsto (fun n : ℕ ↦
      (1 / ((n - 1 : ℕ) : ℝ)) * ∑ j ∈ Finset.range (n - 1), fn (n + j) (((⇑e.symm)^[j + 1]) x))
      atTop (𝓝 (MeasureTheory.dynamicalPartitionEntropy e μ Q)) := by
    suffices hdiff : Tendsto (fun n : ℕ ↦
        (1 / ((n - 1 : ℕ) : ℝ)) * ∑ j ∈ Finset.range (n - 1), fn (n + j) (((⇑e.symm)^[j + 1]) x) -
          birkhoffAverage ℝ (⇑e.symm) fInf (n - 1) (e.symm x)) atTop (𝓝 0) by
      simpa only [Function.comp_apply, zero_add, sub_add_cancel] using
        hdiff.add (hb_fInf.comp (tendsto_sub_atTop_nat 1))
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN_int⟩ := Metric.tendsto_atTop.mp hg_int_zero (ε / 2) (half_pos hε)
    have hint_lt : ∫ y, g N y ∂μ < ε / 2 := by
      have h := hN_int N le_rfl
      rwa [Real.dist_eq, sub_zero,
        abs_of_nonneg (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg)] at h
    have hev : ∀ᶠ n : ℕ in atTop, birkhoffAverage ℝ (⇑e.symm) (g N) (n - 1) (e.symm x) < ε :=
      ((hb_g N).comp (tendsto_sub_atTop_nat 1)).eventually (Iio_mem_nhds (by linarith))
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hev.and (eventually_ge_atTop (max N 2)))
    refine ⟨M₀, fun n hn ↦ ?_⟩
    obtain ⟨hbn, hn_max⟩ := hM₀ n hn
    have hnN : N ≤ n := (le_max_left N 2).trans hn_max
    have hn2 : 2 ≤ n := (le_max_right N 2).trans hn_max
    have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [Real.dist_eq, sub_zero, birkhoffAverage, birkhoffSum, smul_eq_mul, one_div, ← mul_sub,
      ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (inv_nonneg.mpr hn1_pos.le)]
    have hbn' : (((n - 1 : ℕ) : ℝ))⁻¹ * birkhoffSum (⇑e.symm) (g N) (n - 1) (e.symm x) < ε := by
      rwa [birkhoffAverage, smul_eq_mul] at hbn
    refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
      (inv_nonneg.mpr hn1_pos.le)).trans_lt hbn'
    rw [birkhoffSum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [← Function.iterate_succ_apply (⇑e.symm) j x, show n + j = N + (n - N + j) by omega,
      ← ENNReal.toReal_ofReal (abs_nonneg _)]
    exact ENNReal.toReal_mono (hfin N j).ne (le_iSup (fun m ↦ ENNReal.ofReal
      |fn (N + m) (((⇑e.symm)^[j + 1]) x) - fInf (((⇑e.symm)^[j + 1]) x)|) (n - N + j))
  have hcomb := (tendsto_nat_div_two_mul_sub_one.mul hsmb).add
    (tendsto_pred_div_two_mul_sub_one.mul hneg_avg)
  rw [show (1 / 2 : ℝ) * MeasureTheory.dynamicalPartitionEntropy e μ Q +
    (1 / 2 : ℝ) * MeasureTheory.dynamicalPartitionEntropy e μ Q =
    MeasureTheory.dynamicalPartitionEntropy e μ Q by ring] at hcomb
  refine hcomb.congr' ((eventually_ge_atTop 2).mono fun n hn ↦ ?_)
  dsimp only
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1_ne : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have : 2 * (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [htel n hn]; field_simp

end PaperLib.Ergodic

namespace PaperLib.Dynamics

/-- Right-hand limit `lim_{α → 0⁺} Real.binEntropy α = 0`. -/
theorem tendsto_binEntropy_nhdsGT_zero : Tendsto Real.binEntropy (𝓝[>] 0) (𝓝 0) := by
  simpa only [Real.binEntropy_zero] using
    (Real.binEntropy_continuous.tendsto 0).mono_left nhdsWithin_le_nhds

/-- **Hamming binomial sum bound**: for every `α ∈ (0, 1 / 2)` and `m ≥ 1`,
`∑_{r = 0}^{⌊α m⌋} m.choose r ≤ exp(Real.binEntropy α * m)`. -/
theorem sum_choose_le_exp_binEntropy {α : ℝ} {m : ℕ} (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hm : 1 ≤ m) :
    (∑ r ∈ Finset.range (⌊α * (m : ℝ)⌋₊ + 1), (m.choose r : ℝ)) ≤
      Real.exp (Real.binEntropy α * (m : ℝ)) := by
  obtain ⟨hα0, hα2⟩ := hα
  have h1α : 0 < 1 - α := by linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let R : ℕ := ⌊α * (m : ℝ)⌋₊
  have hR_le : (R : ℝ) ≤ α * (m : ℝ) := Nat.floor_le (by positivity)
  have hR_lt_m : R < m := by exact_mod_cast (by nlinarith : (R : ℝ) < (m : ℝ))
  have hterm : ∀ r ∈ Finset.range (R + 1),
      Real.exp (-Real.binEntropy α * (m : ℝ)) * (m.choose r : ℝ) ≤
        α ^ r * (1 - α) ^ (m - r) * (m.choose r : ℝ) := fun r hr ↦ by
    have hr_le_R : r ≤ R := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    rw [← Real.exp_log (by positivity : 0 < α ^ r * (1 - α) ^ (m - r)), Real.exp_le_exp,
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Nat.cast_sub (hr_le_R.trans hR_lt_m.le)]
    have hmul := mul_le_mul_of_nonpos_right ((Nat.cast_le.mpr hr_le_R).trans hR_le)
      (sub_nonpos.mpr (Real.log_le_log hα0 (by linarith : α ≤ 1 - α)))
    have hbin : -Real.binEntropy α = α * Real.log α + (1 - α) * Real.log (1 - α) := by
      rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]; ring
    linarith [show -Real.binEntropy α * (m : ℝ) =
      (m : ℝ) * Real.log (1 - α) + α * (m : ℝ) * (Real.log α - Real.log (1 - α)) by
        rw [hbin]; ring]
  have hsum : Real.exp (-Real.binEntropy α * (m : ℝ)) *
      (∑ r ∈ Finset.range (R + 1), (m.choose r : ℝ)) ≤ 1 := by
    calc Real.exp (-Real.binEntropy α * (m : ℝ)) * ∑ r ∈ Finset.range (R + 1), (m.choose r : ℝ)
        ≤ ∑ r ∈ Finset.range (R + 1), α ^ r * (1 - α) ^ (m - r) * (m.choose r : ℝ) :=
          (Finset.mul_sum _ _ _).trans_le (Finset.sum_le_sum hterm)
      _ ≤ ∑ r ∈ Finset.range (m + 1), α ^ r * (1 - α) ^ (m - r) * (m.choose r : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono (Nat.add_le_add_right hR_lt_m.le 1)) (fun _ _ _ ↦ by positivity)
      _ = 1 := by rw [← add_pow α (1 - α) m]; ring
  have hmul := mul_le_mul_of_nonneg_left hsum (Real.exp_pos (Real.binEntropy α * (m : ℝ))).le
  rwa [← mul_assoc, ← Real.exp_add, show Real.binEntropy α * (m : ℝ) +
    -Real.binEntropy α * (m : ℝ) = 0 by ring, Real.exp_zero, one_mul, mul_one] at hmul
end PaperLib.Dynamics

/-! ## Section 3: Brin–Katok Lower Local Entropy and Arbieto–Morales Measure Expansivity -/

section BrinKatokHelpers
private lemma mem_part_dynamicalRefinement_of_forall_lt {X : Type*}
    (Q : Finpartition (Set.univ : Set X)) (T : X → X) {m : ℕ} {w₁ w₂ : X}
    (h : ∀ k < m, ∀ B ∈ Q.parts, T^[k] w₁ ∈ B → T^[k] w₂ ∈ B) :
    ∀ C ∈ (Q.dynamicalRefinement T m).parts, w₁ ∈ C → w₂ ∈ C := by
  induction m generalizing w₁ w₂ with
  | zero =>
    intro C hC _; rw [Finset.mem_singleton.mp (Finpartition.parts_top_subset Set.univ hC)]
    exact mem_univ w₂
  | succ m ih =>
    intro C hC hw₁
    rw [Finpartition.dynamicalRefinement_succ, Finpartition.parts_inf, Finset.mem_erase,
      Finset.mem_image] at hC
    obtain ⟨_, ⟨B, D⟩, hBD, rfl⟩ := hC; rw [Finset.mem_product] at hBD
    obtain ⟨_, E, hE, rfl⟩ := Finpartition.mem_parts_preimage_iff.mp hBD.2
    refine ⟨h 0 (Nat.zero_lt_succ m) B hBD.1 hw₁.1, ih (fun k hk B' hB' hw ↦ ?_) E hE hw₁.2⟩
    rw [← Function.iterate_succ_apply] at hw ⊢
    exact h (k + 1) (Nat.add_lt_add_right hk 1) B' hB' hw
private lemma eq_part_symmDynamicalRefinement_of_forall_abs_lt {X : Type*} [TopologicalSpace X]
    (Q : Finpartition (Set.univ : Set X)) (f : X ≃ₜ X) {n : ℕ} (hn : 1 ≤ n) {y₁ y₂ : X}
    (h : ∀ i : ℤ, |i| < (n : ℤ) → ∀ B ∈ Q.parts, (f ^ i) y₁ ∈ B → (f ^ i) y₂ ∈ B)
    {C₁ C₂ : Set X} (hC₁ : C₁ ∈ (PaperLib.Finpartition.symmDynamicalRefinement Q f.toEquiv n).parts)
    (hC₂ : C₂ ∈ (PaperLib.Finpartition.symmDynamicalRefinement Q f.toEquiv n).parts)
    (hy₁ : y₁ ∈ C₁) (hy₂ : y₂ ∈ C₂) : C₁ = C₂ := by
  suffices hy₂_in : y₂ ∈ C₁ from by_contra fun hne ↦ Set.disjoint_left.mp
    ((PaperLib.Finpartition.symmDynamicalRefinement Q f.toEquiv n).disjoint hC₁ hC₂ hne) hy₂_in hy₂
  rw [PaperLib.Finpartition.symmDynamicalRefinement_def] at hC₁
  obtain ⟨_, D, hD, rfl⟩ := Finpartition.mem_parts_preimage_iff.mp hC₁
  refine mem_part_dynamicalRefinement_of_forall_lt Q (⇑f.toEquiv) (fun k hk B hB hw₁ ↦ ?_) D hD hy₁
  have hiter (y : X) : ((⇑f.toEquiv)^[k]) (((⇑f.toEquiv.symm)^[n - 1]) y) =
      (f ^ ((k : ℤ) - ((n - 1 : ℕ) : ℤ))) y := by
    change ((⇑f)^[k]) (((⇑f.symm)^[n - 1]) y) = _
    rw [← homeomorph_zpow_natCast_eq_iterate, ← homeomorph_zpow_natCast_eq_iterate,
      homeomorph_symm_zpow_apply, ← homeomorph_zpow_add_apply, sub_eq_add_neg]
  rw [hiter y₁] at hw₁; rw [hiter y₂]; exact h _ (by rw [abs_lt]; omega) B hB hw₁
private lemma card_filter_powerset_le_eq_sum_choose (I : Finset ℤ) (R : ℕ) :
    (I.powerset.filter (fun J ↦ J.card ≤ R)).card =
      ∑ r ∈ Finset.range (R + 1), I.card.choose r := by
  have heq : I.powerset.filter (fun J ↦ J.card ≤ R) =
      (Finset.range (R + 1)).biUnion (fun r ↦ I.powersetCard r) := by
    ext J; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_powersetCard]
    exact ⟨fun ⟨hJI, hJ⟩ ↦ ⟨J.card, Nat.lt_succ_of_le hJ, hJI, rfl⟩,
      fun ⟨r, hr, hJI, hcard⟩ ↦ ⟨hJI, hcard ▸ Nat.lt_succ_iff.mp hr⟩⟩
  rw [heq, Finset.card_biUnion fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
    hne ((Finset.mem_powersetCard.mp h₁).2.symm.trans (Finset.mem_powersetCard.mp h₂).2)]
  exact Finset.sum_congr rfl fun r _ ↦ Finset.card_powersetCard r I
private lemma exists_finset_maximal_disjoint {X : Type*} {D : Set X} {ball : X → Set X}
    (hne : ∀ x ∈ D, (ball x).Nonempty) {B : ℕ}
    (hcard : ∀ S : Finset X, (S : Set X) ⊆ D → (S : Set X).PairwiseDisjoint ball → S.card ≤ B) :
    ∃ E : Finset X, (E : Set X) ⊆ D ∧ (E : Set X).PairwiseDisjoint ball ∧ E.card ≤ B ∧
      ∀ x ∈ D, ∃ u ∈ E, (ball x ∩ ball u).Nonempty := by
  classical
  have hext (S : Finset X) (hSD : (S : Set X) ⊆ D) (hSdisj : (S : Set X).PairwiseDisjoint ball)
      (hnot : ¬ ∀ x ∈ D, ∃ u ∈ S, (ball x ∩ ball u).Nonempty) :
      ∃ S' : Finset X, (S' : Set X) ⊆ D ∧ (S' : Set X).PairwiseDisjoint ball ∧
        S'.card = S.card + 1 := by
    push Not at hnot; obtain ⟨x, hxD, hx_emp⟩ := hnot
    have hx_not : x ∉ S := fun hxS ↦ (hne x hxD).ne_empty (by simpa using hx_emp x hxS)
    refine ⟨insert x S, ?_, ?_, Finset.card_insert_of_notMem hx_not⟩
    · rw [Finset.coe_insert]; exact Set.insert_subset hxD hSD
    · rw [Finset.coe_insert]
      exact hSdisj.insert fun u hu _ ↦ Set.disjoint_iff_inter_eq_empty.mpr (hx_emp u hu)
  suffices hstep : ∀ (rem : ℕ) (S : Finset X), (S : Set X) ⊆ D →
      (S : Set X).PairwiseDisjoint ball → B - S.card ≤ rem →
      ∃ E : Finset X, (E : Set X) ⊆ D ∧ (E : Set X).PairwiseDisjoint ball ∧ E.card ≤ B ∧
        ∀ x ∈ D, ∃ u ∈ E, (ball x ∩ ball u).Nonempty from
    hstep B ∅ (by simp) (by simp) (by omega)
  intro rem; induction rem with
  | zero =>
    intro S hSD hSdisj hrem
    by_cases hcov : ∀ x ∈ D, ∃ u ∈ S, (ball x ∩ ball u).Nonempty
    · exact ⟨S, hSD, hSdisj, hcard S hSD hSdisj, hcov⟩
    · obtain ⟨S', hSD', hdisj', _⟩ := hext S hSD hSdisj hcov
      have := hcard S' hSD' hdisj'; omega
  | succ rem ih =>
    intro S hSD hSdisj hrem
    by_cases hcov : ∀ x ∈ D, ∃ u ∈ S, (ball x ∩ ball u).Nonempty
    · exact ⟨S, hSD, hSdisj, hcard S hSD hSdisj, hcov⟩
    · obtain ⟨S', hSD', hdisj', _⟩ := hext S hSD hSdisj hcov
      have := hcard S' hSD' hdisj'; exact ih S' hSD' hdisj' (by omega)
private lemma exists_pos_forall_closedBall_inter_compact_unique {X : Type*} [MetricSpace X]
    {ι : Type*} [Finite ι] {K : ι → Set X} (hK : ∀ i, IsCompact (K i))
    (hdisj : Pairwise fun i j ↦ Disjoint (K i) (K j)) :
    ∃ δ₀ > 0, ∀ (z : X) (i j : ι), (Metric.closedBall z δ₀ ∩ K i).Nonempty →
      (Metric.closedBall z δ₀ ∩ K j).Nonempty → i = j := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  rcases isEmpty_or_nonempty ι with _ | _
  · exact ⟨1, zero_lt_one, fun _ i ↦ isEmptyElim i⟩
  have hpair (p : ι × ι) : ∃ d > 0, p.1 ≠ p.2 → ∀ u ∈ K p.1, ∀ v ∈ K p.2, d ≤ dist u v := by
    by_cases hp : p.1 = p.2
    · exact ⟨1, zero_lt_one, fun h ↦ absurd hp h⟩
    · rcases (K p.1).eq_empty_or_nonempty with he₁ | hne₁
      · exact ⟨1, zero_lt_one, fun _ _ hu ↦ absurd (he₁ ▸ hu) (notMem_empty _)⟩
      · rcases (K p.2).eq_empty_or_nonempty with he₂ | hne₂
        · exact ⟨1, zero_lt_one, fun _ _ _ _ hv ↦ absurd (he₂ ▸ hv) (notMem_empty _)⟩
        · obtain ⟨u₀, hu₀, hmin⟩ :=
            (hK p.1).exists_isMinOn hne₁ (Metric.continuous_infDist_pt (K p.2)).continuousOn
          exact ⟨Metric.infDist u₀ (K p.2), ((hK p.2).isClosed.notMem_iff_infDist_pos hne₂).mp
            (Set.disjoint_left.mp (hdisj hp) hu₀),
            fun _ u hu _ hv ↦ (hmin hu).trans (Metric.infDist_le_dist_of_mem hv)⟩
  choose d hd_pos hd_le using hpair
  let dmin : ℝ := Finset.univ.inf' Finset.univ_nonempty d
  have hdmin : 0 < dmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun p _ ↦ hd_pos p
  refine ⟨dmin / 3, by positivity, fun z i j ⟨u, huz, hui⟩ ⟨v, hvz, hvj⟩ ↦ by_contra fun hij ↦ ?_⟩
  have h1 := (Finset.inf'_le d (Finset.mem_univ (i, j))).trans (hd_le (i, j) hij u hui v hvj)
  linarith [dist_triangle_right u v z, Metric.mem_closedBall.mp huz, Metric.mem_closedBall.mp hvz]
private lemma sum_erase_empty_image_parts {α X : Type*} (s : Finset α) (φ : α → Set X)
    (hdisj : (s : Set α).PairwiseDisjoint φ) (g : Set X → ℝ) (hg : g ∅ = 0) :
    ∑ B ∈ (s.image φ).erase ∅, g B = ∑ a ∈ s, g (φ a) := by
  classical
  have heq : (s.image φ).erase ∅ = (s.filter fun a ↦ φ a ≠ ∅).image φ := by
    ext B; simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_filter]
    exact ⟨fun ⟨hB, a, ha, h⟩ ↦ ⟨a, ⟨ha, h ▸ hB⟩, h⟩,
      fun ⟨a, ⟨ha, hne⟩, h⟩ ↦ ⟨h ▸ hne, a, ha, h⟩⟩
  have hinj : Set.InjOn φ ↑(s.filter fun a ↦ φ a ≠ ∅) := fun a₁ h₁ a₂ h₂ h12 ↦ by
    simp only [Finset.mem_coe, Finset.mem_filter] at h₁ h₂; by_contra hne
    have hd : Disjoint (φ a₁) (φ a₂) := hdisj h₁.1 h₂.1 hne
    exact h₁.2 (Set.bot_eq_empty ▸ disjoint_self.mp (h12 ▸ hd))
  rw [heq, Finset.sum_image hinj, ← Finset.sum_filter_add_sum_filter_not s (fun a ↦ φ a ≠ ∅),
    Finset.sum_eq_zero (s := s.filter fun a ↦ ¬φ a ≠ ∅) fun a ha ↦ by
      rw [Classical.not_not.mp (Finset.mem_filter.mp ha).2, hg], add_zero]

private lemma exists_compact_partition_condPartitionEntropy_lt {X : Type*} [MetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {P : Finpartition (Set.univ : Set X)} (hP : ∀ A ∈ P.parts, MeasurableSet A)
    (hk : 2 ≤ P.parts.card) {α : ℝ} (hα : 0 < α) :
    ∃ (K : P.parts → Set X) (K₀ : Set X) (Q : Finpartition (Set.univ : Set X)),
      (∀ A : P.parts, IsCompact (K A)) ∧
      Pairwise (fun A₁ A₂ : P.parts ↦ Disjoint (K A₁) (K A₂)) ∧
      MeasurableSet K₀ ∧ μ.real K₀ < α ∧ K₀ = (⋃ A : P.parts, K A)ᶜ ∧
      (∀ x : X, x ∈ K₀ → K₀ ∈ Q.parts) ∧
      (∀ (A : P.parts) (x : X), x ∈ K A → K A ∈ Q.parts) ∧
      (∀ B ∈ Q.parts, MeasurableSet B) ∧
      MeasureTheory.condPartitionEntropy μ P Q < α * Real.log (P.parts.card : ℝ) := by
  classical
  have hk_pos : (0 : ℝ) < (P.parts.card : ℝ) := by exact_mod_cast (by omega : 0 < P.parts.card)
  have hαk_pos : 0 < α / (P.parts.card : ℝ) := div_pos hα hk_pos
  choose K hK_sub hK_comp hK_sdiff using fun A : P.parts ↦
    (hP A.val A.property).exists_isCompact_sdiff_lt (measure_ne_top μ A.val)
      (ENNReal.ofReal_ne_zero_iff.mpr hαk_pos)
  have hK_disj : Pairwise fun A₁ A₂ : P.parts ↦ Disjoint (K A₁) (K A₂) := fun A₁ A₂ hne ↦
    (P.disjoint A₁.property A₂.property (Subtype.coe_ne_coe.mpr hne)).mono (hK_sub A₁) (hK_sub A₂)
  let K₀ : Set X := (⋃ A : P.parts, K A)ᶜ
  have hK₀_meas : MeasurableSet K₀ :=
    (MeasurableSet.iUnion fun A ↦ (hK_comp A).isClosed.measurableSet).compl
  have hsupP : (⋃ A ∈ P.parts, A) = Set.univ := by
    simpa [Finset.sup_id_set_eq_sUnion] using P.sup_parts
  have hK₀_lt : μ.real K₀ < α := by
    have hK₀_sub : K₀ ⊆ ⋃ A : P.parts, (A.val \ K A) := fun x hx ↦
      let ⟨A, hA, hxA⟩ := mem_iUnion₂.mp (hsupP.symm ▸ mem_univ x)
      mem_iUnion.mpr ⟨⟨A, hA⟩, hxA, fun hxK ↦ hx (mem_iUnion.mpr ⟨⟨A, hA⟩, hxK⟩)⟩
    have hne_univ : (Finset.univ : Finset P.parts).Nonempty := by
      rw [Finset.univ_nonempty_iff, ← Fintype.card_pos_iff, Fintype.card_coe]; omega
    calc μ.real K₀
        ≤ μ.real (⋃ A ∈ (Finset.univ : Finset P.parts), (A.val \ K A)) := by
          simpa using measureReal_mono hK₀_sub
      _ ≤ ∑ A ∈ (Finset.univ : Finset P.parts), μ.real (A.val \ K A) :=
          measureReal_biUnion_finset_le _ _
      _ < ∑ _A ∈ (Finset.univ : Finset P.parts), (α / (P.parts.card : ℝ)) :=
          Finset.sum_lt_sum_of_nonempty hne_univ fun A _ ↦ by
            rw [measureReal_def, ← ENNReal.toReal_ofReal hαk_pos.le]
            exact (ENNReal.toReal_lt_toReal (measure_ne_top μ _) ENNReal.ofReal_ne_top).mpr
              (hK_sdiff A)
      _ = α := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
            mul_div_cancel₀ _ hk_pos.ne']
  let raw : Finset (Set X) := insert K₀ (Finset.univ.image K)
  have hraw_ind : raw.SupIndep id := Finset.supIndep_iff_pairwiseDisjoint.mpr fun s hs t ht hst ↦ by
    simp only [Finset.mem_coe, raw, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
      true_and] at hs ht
    rcases hs with rfl | ⟨A₁, rfl⟩ <;> rcases ht with rfl | ⟨A₂, rfl⟩
    · exact absurd rfl hst
    · exact disjoint_left.mpr fun _ hx₀ hxK ↦ hx₀ (mem_iUnion.mpr ⟨A₂, hxK⟩)
    · exact disjoint_left.mpr fun _ hxK hx₀ ↦ hx₀ (mem_iUnion.mpr ⟨A₁, hxK⟩)
    · exact hK_disj fun h12 ↦ hst (congrArg K h12)
  have hraw_sup : raw.sup id = (Set.univ : Set X) := by
    rw [Finset.sup_id_set_eq_sUnion]; ext x
    simp only [Set.mem_sUnion, Finset.mem_coe, raw, Finset.mem_insert, Finset.mem_image,
      Finset.mem_univ, true_and, mem_univ, iff_true]
    by_cases hx : x ∈ K₀
    · exact ⟨K₀, Or.inl rfl, hx⟩
    · simp only [K₀, mem_compl_iff, mem_iUnion, not_exists] at hx
      push Not at hx; obtain ⟨A, hxA⟩ := hx
      exact ⟨K A, Or.inr ⟨A, rfl⟩, hxA⟩
  let Q : Finpartition (Set.univ : Set X) := Finpartition.ofErase raw hraw_ind hraw_sup
  have hQ_parts : Q.parts = raw.erase ∅ := rfl
  have hQ_meas : ∀ B ∈ Q.parts, MeasurableSet B := fun B hB ↦ by
    rw [hQ_parts, Finset.mem_erase, Finset.mem_insert, Finset.mem_image] at hB
    rcases hB.2 with rfl | ⟨A, _, rfl⟩
    · exact hK₀_meas
    · exact (hK_comp A).isClosed.measurableSet
  have hcond_le :
      MeasureTheory.condPartitionEntropy μ P Q ≤ μ.real K₀ * Real.log (P.parts.card : ℝ) := by
    rw [MeasureTheory.condPartitionEntropy_def, MeasureTheory.partitionEntropy_def,
      MeasureTheory.partitionEntropy_def, Finpartition.parts_inf, Set.bot_eq_empty]
    have hinf_disj : ((P.parts ×ˢ Q.parts : Finset _) : Set (Set X × Set X)).PairwiseDisjoint
        (fun p ↦ p.1 ∩ p.2) := fun p₁ h₁ p₂ h₂ hne ↦ by
      rcases ne_or_eq p₁.1 p₂.1 with h1 | h1
      · exact (P.disjoint (Finset.mem_product.mp h₁).1 (Finset.mem_product.mp h₂).1 h1).mono
          inter_subset_left inter_subset_left
      · exact (Q.disjoint (Finset.mem_product.mp h₁).2 (Finset.mem_product.mp h₂).2
          fun h2 ↦ hne (Prod.ext h1 h2)).mono inter_subset_right inter_subset_right
    rw [sum_erase_empty_image_parts (P.parts ×ˢ Q.parts) (fun p ↦ p.1 ∩ p.2) hinf_disj
      (fun C ↦ Real.negMulLog (μ.real C)) (by simp), Finset.sum_product, Finset.sum_comm,
      ← Finset.sum_sub_distrib]
    have hterm_KA (B : Set X) (hBK : B ∈ Finset.univ.image K) :
        (∑ A ∈ P.parts, Real.negMulLog (μ.real (A ∩ B))) - Real.negMulLog (μ.real B) = 0 := by
      obtain ⟨A₀, _, rfl⟩ := Finset.mem_image.mp hBK
      rw [Finset.sum_eq_single A₀.val]
      · rw [inter_eq_right.mpr (hK_sub A₀), sub_self]
      · intro A hA hne
        have hemp : A ∩ K A₀ = ∅ := Set.disjoint_iff_inter_eq_empty.mp
          ((P.disjoint hA A₀.property hne).mono (fun _ hx ↦ hx) (hK_sub A₀))
        rw [hemp, measureReal_empty, Real.negMulLog_zero]
      · exact fun h ↦ absurd A₀.property h
    have hterm_K₀ :
        (∑ A ∈ P.parts, Real.negMulLog (μ.real (A ∩ K₀))) - Real.negMulLog (μ.real K₀) ≤
          μ.real K₀ * Real.log (P.parts.card : ℝ) := by
      by_cases h0 : μ.real K₀ = 0
      · have hA0 (A : Set X) : μ.real (A ∩ K₀) = 0 :=
          le_antisymm ((measureReal_mono inter_subset_right).trans_eq h0) measureReal_nonneg
        rw [Finset.sum_eq_zero fun A _ ↦ by rw [hA0 A, Real.negMulLog_zero], h0,
          Real.negMulLog_zero, sub_self, zero_mul]
      · have hunion : (⋃ A ∈ P.parts, A ∩ K₀) = K₀ := Subset.antisymm
          (iUnion₂_subset fun _ _ ↦ inter_subset_right) fun x hxK ↦
            let ⟨A, hA, hxA⟩ := mem_iUnion₂.mp (hsupP.symm ▸ mem_univ x)
            mem_iUnion₂.mpr ⟨A, hA, hxA, hxK⟩
        have hsum_inter : ∑ A ∈ P.parts, μ.real (A ∩ K₀) = μ.real K₀ := by
          conv_rhs => rw [← hunion]
          exact (measureReal_biUnion_finset
            (fun _ h₁ _ h₂ hne ↦ (P.disjoint h₁ h₂ hne).mono inter_subset_left inter_subset_left)
            fun A hA ↦ (hP A hA).inter hK₀_meas).symm
        have hexp (A : Set X) (_ : A ∈ P.parts) : Real.negMulLog (μ.real (A ∩ K₀)) =
            (μ.real (A ∩ K₀) / μ.real K₀) * Real.negMulLog (μ.real K₀) +
              μ.real K₀ * Real.negMulLog (μ.real (A ∩ K₀) / μ.real K₀) := by
          conv_lhs => rw [show μ.real (A ∩ K₀) = μ.real K₀ * (μ.real (A ∩ K₀) / μ.real K₀) from
            (mul_div_cancel₀ _ h0).symm]
          exact Real.negMulLog_mul _ _
        rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div,
          hsum_inter, div_self h0, one_mul, add_sub_cancel_left, ← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
        have hj := Real.concaveOn_negMulLog.le_map_sum
          (t := P.parts) (w := fun _ ↦ (P.parts.card : ℝ)⁻¹)
          (p := fun A ↦ μ.real (A ∩ K₀) / μ.real K₀) (fun _ _ ↦ inv_nonneg.mpr hk_pos.le)
          (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hk_pos.ne'])
          (fun _ _ ↦ div_nonneg measureReal_nonneg measureReal_nonneg)
        simp only [smul_eq_mul, ← Finset.mul_sum, ← Finset.sum_div, hsum_inter, div_self h0,
          mul_one] at hj
        rw [Real.negMulLog, Real.log_inv, mul_neg, neg_mul, neg_neg] at hj
        exact (mul_le_mul_iff_of_pos_left (inv_pos.mpr hk_pos)).mp hj
    by_cases hK₀_in : K₀ ∈ Q.parts
    · rw [← Finset.add_sum_erase _ _ hK₀_in,
        Finset.sum_eq_zero (s := Q.parts.erase K₀) fun B hB ↦ by
          obtain ⟨hBK₀, hBQ⟩ := Finset.mem_erase.mp hB
          rw [hQ_parts, Finset.mem_erase, Finset.mem_insert] at hBQ
          exact hterm_KA B (hBQ.2.resolve_left hBK₀), add_zero]
      exact hterm_K₀
    · rw [Finset.sum_eq_zero fun B hB ↦ by
        have hBK₀ : B ≠ K₀ := fun h ↦ hK₀_in (h ▸ hB)
        rw [hQ_parts, Finset.mem_erase, Finset.mem_insert] at hB
        exact hterm_KA B (hB.2.resolve_left hBK₀)]
      exact mul_nonneg measureReal_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ _)))
  have hlog_pos : 0 < Real.log (P.parts.card : ℝ) := Real.log_pos (by exact_mod_cast hk)
  refine ⟨K, K₀, Q, hK_comp, hK_disj, hK₀_meas, hK₀_lt, rfl,
    fun x hx ↦ Finset.mem_erase.mpr ⟨Set.ne_empty_iff_nonempty.mpr ⟨x, hx⟩,
      Finset.mem_insert_self _ _⟩,
    fun A x hx ↦ Finset.mem_erase.mpr ⟨Set.ne_empty_iff_nonempty.mpr ⟨x, hx⟩,
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem K (Finset.mem_univ A))⟩,
    hQ_meas, hcond_le.trans_lt (mul_lt_mul_of_pos_right hK₀_lt hlog_pos)⟩

private lemma ae_tendsto_symm_indicator_avg {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] {f : X ≃ₜ X} {μ : Measure X} [IsProbabilityMeasure μ] (hf : Ergodic f μ)
    {K₀ : Set X} (hK₀ : MeasurableSet K₀) :
    ∀ᵐ z ∂μ, Tendsto (fun n : ℕ ↦
      (1 / (2 * (n : ℝ) - 1)) *
        ∑ i ∈ Finset.Ioo (-(n : ℤ)) (n : ℤ), K₀.indicator (1 : X → ℝ) ((f ^ i) z))
      atTop (𝓝 (μ.real K₀)) := by
  let e : X ≃ᵐ X := f.toMeasurableEquiv
  have he : Ergodic e μ := hf
  have hb_fwd := hf.ae_tendsto_birkhoffAverage_indicator_prob hK₀
  have hb_bwd : ∀ᵐ z ∂μ, Tendsto
      (fun m : ℕ ↦ birkhoffAverage ℝ (⇑f.symm) (K₀.indicator 1) m (f.symm z))
      atTop (𝓝 (μ.real K₀)) :=
    he.symm.toMeasurePreserving.quasiMeasurePreserving.ae
      (he.symm.ae_tendsto_birkhoffAverage_indicator_prob hK₀)
  filter_upwards [hb_fwd, hb_bwd] with z hz_fwd hz_bwd
  have hcomb := (tendsto_nat_div_two_mul_sub_one.mul hz_fwd).add
    (tendsto_pred_div_two_mul_sub_one.mul (hz_bwd.comp (tendsto_sub_atTop_nat 1)))
  simp only [Function.comp_apply,
    show (1 / 2 : ℝ) * μ.real K₀ + (1 / 2 : ℝ) * μ.real K₀ = μ.real K₀ by ring] at hcomb
  refine hcomb.congr' ((eventually_ge_atTop 2).mono fun n hn ↦ ?_)
  dsimp only
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1_ne : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have : 2 * (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  let s₁ := (Finset.range n).image (fun k : ℕ ↦ (k : ℤ))
  let s₂ := (Finset.range (n - 1)).image (fun j : ℕ ↦ -((j + 1 : ℕ) : ℤ))
  have hsplit : Finset.Ioo (-(n : ℤ)) (n : ℤ) = s₁ ∪ s₂ := by
    ext i; simp only [s₁, s₂, Finset.mem_Ioo, Finset.mem_union, Finset.mem_image, Finset.mem_range]
    refine ⟨fun hi ↦ if h0 : 0 ≤ i then Or.inl ⟨i.toNat, by omega, by omega⟩
      else Or.inr ⟨(-i - 1).toNat, by omega, by omega⟩, ?_⟩
    rintro (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) <;> omega
  have hdisj : Disjoint s₁ s₂ := Finset.disjoint_left.mpr fun i h1 h2 ↦ by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨_, _, hj⟩ := Finset.mem_image.mp h2; omega
  have hsum_eq : ∑ i ∈ Finset.Ioo (-(n : ℤ)) (n : ℤ), K₀.indicator (1 : X → ℝ) ((f ^ i) z) =
      birkhoffSum (⇑f) (K₀.indicator 1) n z +
        birkhoffSum (⇑f.symm) (K₀.indicator 1) (n - 1) (f.symm z) := by
    rw [hsplit, Finset.sum_union hdisj]
    congr 1
    · dsimp only [s₁]
      rw [Finset.sum_image (fun _ _ _ _ h ↦ Nat.cast_injective (R := ℤ) h), birkhoffSum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [homeomorph_zpow_natCast_eq_iterate]
    · dsimp only [s₂]
      rw [Finset.sum_image (fun _ _ _ _ h ↦ by omega), birkhoffSum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [← homeomorph_symm_zpow_apply, homeomorph_zpow_natCast_eq_iterate,
          Function.iterate_succ_apply]
  rw [hsum_eq, birkhoffAverage, birkhoffAverage, smul_eq_mul, smul_eq_mul]; field_simp

private lemma tendsto_log_div_two_mul_sub_one :
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (2 * (n : ℝ) - 1)) atTop (𝓝 0) := by
  have hup : Tendsto (fun n : ℕ ↦ 2 / Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    ((eventually_ge_atTop 1).mono fun n hn ↦ ?_) ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact div_nonneg (Real.log_nonneg hn1) (by linarith)
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by linarith)
    have hlog : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
      have h1 := (Real.log_le_sub_one_of_pos hsq_pos).trans (by linarith : _ ≤ Real.sqrt (n : ℝ))
      have h2 : Real.log (n : ℝ) = 2 * Real.log (Real.sqrt (n : ℝ)) := by
        conv_lhs => rw [← Real.sq_sqrt (by linarith : (0 : ℝ) ≤ n), Real.log_pow]
        push_cast; ring
      linarith
    calc Real.log (n : ℝ) / (2 * (n : ℝ) - 1)
        ≤ (2 * Real.sqrt (n : ℝ)) / (n : ℝ) := div_le_div₀ (by positivity) hlog (by linarith)
          (by linarith)
      _ = (2 * Real.sqrt (n : ℝ)) / (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by
          rw [Real.mul_self_sqrt (by linarith)]
      _ = 2 / Real.sqrt (n : ℝ) := by field_simp

private lemma measure_symmBowenClosedBall_inter_le {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {f : X ≃ₜ X} {μ : Measure X} {P Q : Finpartition (Set.univ : Set X)}
    {K : P.parts → Set X} {K₀ : Set X} (hK₀_eq : K₀ = (⋃ A : P.parts, K A)ᶜ)
    (hmem_K₀ : ∀ x : X, x ∈ K₀ → K₀ ∈ Q.parts)
    (hmem_KA : ∀ (A : P.parts) (x : X), x ∈ K A → K A ∈ Q.parts) {δ₀ : ℝ}
    (hδ₀_uniq : ∀ (z : X) (A₁ A₂ : P.parts),
      (Metric.closedBall z δ₀ ∩ K A₁).Nonempty →
      (Metric.closedBall z δ₀ ∩ K A₂).Nonempty → A₁ = A₂)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 2)) {hQ_val : ℝ} {n : ℕ} (hn : 1 ≤ n) {S_set : Set X}
    (hS_occ : ∀ z ∈ S_set,
      (∑ i ∈ Finset.Ioo (-(n : ℤ)) (n : ℤ), K₀.indicator (1 : X → ℝ) ((f ^ i) z)) ≤
        α * (2 * (n : ℝ) - 1))
    (hS_atom : ∀ z ∈ S_set,
      ∀ C ∈ (PaperLib.Finpartition.symmDynamicalRefinement Q f.toEquiv n).parts, z ∈ C →
        μ C ≤ ENNReal.ofReal (Real.exp (-(hQ_val - α) * (2 * (n : ℝ) - 1))))
    (x : X) :
    μ (PaperLib.Dynamics.symmBowenClosedBall f x n δ₀ ∩ S_set) ≤
      ENNReal.ofReal (Real.exp (-(hQ_val - α - Real.binEntropy α) * (2 * (n : ℝ) - 1))) := by
  classical
  let In : Finset ℤ := Finset.Ioo (-(n : ℤ)) (n : ℤ)
  have hIn_eq : In = (Finset.range (2 * n - 1)).image
      (fun k : ℕ ↦ (k : ℤ) - ((n - 1 : ℕ) : ℤ)) := by
    ext i; simp only [In, Finset.mem_Ioo, Finset.mem_image, Finset.mem_range]
    exact ⟨fun _ ↦ ⟨(i + ((n - 1 : ℕ) : ℤ)).toNat, by omega, by omega⟩,
      by rintro ⟨_, _, rfl⟩; omega⟩
  have hIn_card : In.card = 2 * n - 1 := by
    rw [hIn_eq, Finset.card_image_of_injective _ (fun _ _ h ↦ by omega), Finset.card_range]
  have h2n_cast : ((2 * n - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  let R : ℕ := ⌊α * ((2 * n - 1 : ℕ) : ℝ)⌋₊
  let Φ : X → Finset ℤ := fun y ↦ In.filter (fun i ↦ (f ^ i) y ∈ K₀)
  have hΦ_mem : ∀ y ∈ S_set, Φ y ∈ In.powerset.filter (fun J ↦ J.card ≤ R) := fun y hy ↦ by
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), Nat.le_floor ?_⟩
    have hcard_eq : ((Φ y).card : ℝ) = ∑ i ∈ In, K₀.indicator (1 : X → ℝ) ((f ^ i) y) := by
      rw [Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : (f ^ i) y ∈ K₀ <;> simp [hi]
    rw [hcard_eq, h2n_cast]; exact hS_occ y hy
  let ℬ : Finset (Set X) :=
    (PaperLib.Finpartition.symmDynamicalRefinement Q f.toEquiv n).parts.filter fun C ↦
      (C ∩ (PaperLib.Dynamics.symmBowenClosedBall f x n δ₀ ∩ S_set)).Nonempty
  have hcov : PaperLib.Dynamics.symmBowenClosedBall f x n δ₀ ∩ S_set ⊆ ⋃ C ∈ ℬ, C := fun y hy ↦ by
    have hsup : (⋃ C ∈ (PaperLib.Finpartition.symmDynamicalRefinement Q f.toEquiv n).parts, C) =
        Set.univ := by
      simpa [Finset.sup_id_set_eq_sUnion] using
        (PaperLib.Finpartition.symmDynamicalRefinement Q f.toEquiv n).sup_parts
    obtain ⟨C, hC, hyC⟩ := mem_iUnion₂.mp (hsup.symm ▸ mem_univ y)
    exact mem_iUnion₂.mpr ⟨C, Finset.mem_filter.mpr ⟨hC, ⟨y, hyC, hy⟩⟩, hyC⟩
  choose yWit hyWit_C hyWit_B hyWit_S using fun C : ℬ ↦
    show ∃ y, y ∈ C.val ∧ y ∈ PaperLib.Dynamics.symmBowenClosedBall f x n δ₀ ∧ y ∈ S_set from
      let ⟨y, hyC, hyB, hyS⟩ := (Finset.mem_filter.mp C.property).2; ⟨y, hyC, hyB, hyS⟩
  let ψ : ℬ → In.powerset.filter (fun J ↦ J.card ≤ R) :=
    fun C ↦ ⟨Φ (yWit C), hΦ_mem (yWit C) (hyWit_S C)⟩
  have hψ_inj : Function.Injective ψ := fun C₁ C₂ h12 ↦ by
    have hΦ_eq : Φ (yWit C₁) = Φ (yWit C₂) := Subtype.ext_iff.mp h12
    apply Subtype.ext
    refine eq_part_symmDynamicalRefinement_of_forall_abs_lt Q f hn (fun i hi B hB h1 ↦ ?_)
      (Finset.mem_filter.mp C₁.property).1 (Finset.mem_filter.mp C₂.property).1 (hyWit_C C₁)
          (hyWit_C C₂)
    have hi_In : i ∈ In := Finset.mem_Ioo.mpr (abs_lt.mp hi)
    by_cases hiK₀ : (f ^ i) (yWit C₁) ∈ K₀
    · have hi1 : i ∈ Φ (yWit C₁) := Finset.mem_filter.mpr ⟨hi_In, hiK₀⟩
      rw [hΦ_eq] at hi1
      have hBK₀ : B = K₀ := by_contra fun hne ↦
        Set.disjoint_left.mp (Q.disjoint hB (hmem_K₀ _ hiK₀) hne) h1 hiK₀
      exact hBK₀ ▸ (Finset.mem_filter.mp hi1).2
    · have hiK₀2 : (f ^ i) (yWit C₂) ∉ K₀ := fun h2 ↦ by
        have hi2 : i ∈ Φ (yWit C₂) := Finset.mem_filter.mpr ⟨hi_In, h2⟩
        rw [← hΦ_eq] at hi2
        exact hiK₀ (Finset.mem_filter.mp hi2).2
      obtain ⟨A₁, hKA₁⟩ : ∃ A₁ : P.parts, (f ^ i) (yWit C₁) ∈ K A₁ := by
        rwa [hK₀_eq, mem_compl_iff, not_not, mem_iUnion] at hiK₀
      obtain ⟨A₂, hKA₂⟩ : ∃ A₂ : P.parts, (f ^ i) (yWit C₂) ∈ K A₂ := by
        rwa [hK₀_eq, mem_compl_iff, not_not, mem_iUnion] at hiK₀2
      have hd₁ : (f ^ i) (yWit C₁) ∈ Metric.closedBall ((f ^ i) x) δ₀ := by
        rw [Metric.mem_closedBall, dist_comm]; exact hyWit_B C₁ i hi
      have hd₂ : (f ^ i) (yWit C₂) ∈ Metric.closedBall ((f ^ i) x) δ₀ := by
        rw [Metric.mem_closedBall, dist_comm]; exact hyWit_B C₂ i hi
      have hA_eq : A₁ = A₂ := hδ₀_uniq ((f ^ i) x) A₁ A₂
        ⟨(f ^ i) (yWit C₁), hd₁, hKA₁⟩ ⟨(f ^ i) (yWit C₂), hd₂, hKA₂⟩
      have hB_eq : B = K A₁ := by_contra fun hne ↦
        Set.disjoint_left.mp (Q.disjoint hB (hmem_KA A₁ _ hKA₁) hne) h1 hKA₁
      exact hB_eq ▸ hA_eq ▸ hKA₂
  have hℬ_card : (ℬ.card : ℝ) ≤ Real.exp (Real.binEntropy α * (2 * (n : ℝ) - 1)) := by
    have hnat : ℬ.card ≤ (In.powerset.filter (fun J ↦ J.card ≤ R)).card := by
      simpa only [Fintype.card_coe] using Fintype.card_le_of_injective ψ hψ_inj
    calc (ℬ.card : ℝ) ≤ ((In.powerset.filter (fun J ↦ J.card ≤ R)).card : ℝ) :=
          Nat.cast_le.mpr hnat
      _ = ∑ r ∈ Finset.range (R + 1), ((2 * n - 1).choose r : ℝ) := by
          rw [card_filter_powerset_le_eq_sum_choose, hIn_card, Nat.cast_sum]
      _ ≤ Real.exp (Real.binEntropy α * (2 * (n : ℝ) - 1)) := by
          rw [← h2n_cast]; exact PaperLib.Dynamics.sum_choose_le_exp_binEntropy hα (by omega)
  calc μ (PaperLib.Dynamics.symmBowenClosedBall f x n δ₀ ∩ S_set)
      ≤ ∑ C ∈ ℬ, μ C := (measure_mono hcov).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ _C ∈ ℬ, ENNReal.ofReal (Real.exp (-(hQ_val - α) * (2 * (n : ℝ) - 1))) :=
        Finset.sum_le_sum fun C hC ↦
          hS_atom (yWit ⟨C, hC⟩) (hyWit_S ⟨C, hC⟩) C (Finset.mem_filter.mp hC).1 (hyWit_C ⟨C, hC⟩)
    _ = (ℬ.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(hQ_val - α) * (2 * (n : ℝ) - 1))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ENNReal.ofReal (Real.exp (Real.binEntropy α * (2 * (n : ℝ) - 1))) *
          ENNReal.ofReal (Real.exp (-(hQ_val - α) * (2 * (n : ℝ) - 1))) := by
        gcongr; rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal hℬ_card
    _ = ENNReal.ofReal (Real.exp (-(hQ_val - α - Real.binEntropy α) * (2 * (n : ℝ) - 1))) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring

private lemma ae_mem_le_symmLowerLocalEntropy_of_inter_bound {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {f : X ≃ₜ X} {μ : Measure X}
    [IsProbabilityMeasure μ] {δ₀ : ℝ} (hδ₀ : 0 < δ₀) {M : ℕ} (hM : 1 ≤ M) {A_M : Set X}
    {γ : ℝ} (hball : ∀ n : ℕ, M ≤ n → ∀ x : X,
      μ (PaperLib.Dynamics.symmBowenClosedBall f x n δ₀ ∩ A_M) ≤
        ENNReal.ofReal (Real.exp (-γ * (2 * (n : ℝ) - 1)))) :
    ∀ᵐ x ∂μ, x ∈ A_M →
      ENNReal.ofReal γ ≤ PaperLib.Dynamics.symmLowerLocalEntropy f μ (δ₀ / 2) x := by
  let δ : ℝ := δ₀ / 2
  have hδ_pos : 0 < δ := half_pos hδ₀
  let c : ℕ → ℝ := fun n ↦ Real.exp (-γ * (2 * (n : ℝ) - 1))
  let D : ℕ → Set X := fun n ↦ if M ≤ n then
    {x : X | x ∈ A_M ∧ ENNReal.ofReal ((n : ℝ) ^ 2 * c n) <
      μ (PaperLib.Dynamics.symmBowenClosedBall f x n δ)} else ∅
  have hD_le (n : ℕ) : μ (D n) ≤ ENNReal.ofReal (1 / (n : ℝ) ^ 2) := by
    by_cases hMn : M ≤ n
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (hM.trans hMn)
      have hnc_pos : 0 < (n : ℝ) ^ 2 * c n := mul_pos (sq_pos_of_pos hn_pos) (Real.exp_pos _)
      have hDn : D n = {x : X | x ∈ A_M ∧ ENNReal.ofReal ((n : ℝ) ^ 2 * c n) <
          μ (PaperLib.Dynamics.symmBowenClosedBall f x n δ)} := by
        simp [D, hMn]
      have hpack : ∀ S : Finset X, (S : Set X) ⊆ D n →
          (S : Set X).PairwiseDisjoint (fun u ↦ PaperLib.Dynamics.symmBowenClosedBall f u n δ) →
          S.card ≤ ⌊1 / ((n : ℝ) ^ 2 * c n)⌋₊ := fun S hSD hSdisj ↦ by
        have hsum_le : (S.card : ℝ≥0∞) * ENNReal.ofReal ((n : ℝ) ^ 2 * c n) ≤ 1 := by
          calc (S.card : ℝ≥0∞) * ENNReal.ofReal ((n : ℝ) ^ 2 * c n)
              = ∑ _u ∈ S, ENNReal.ofReal ((n : ℝ) ^ 2 * c n) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ u ∈ S, μ (PaperLib.Dynamics.symmBowenClosedBall f u n δ) :=
                Finset.sum_le_sum fun u hu ↦ (hDn ▸ hSD hu).2.le
            _ = μ (⋃ u ∈ S, PaperLib.Dynamics.symmBowenClosedBall f u n δ) :=
                (measure_biUnion_finset hSdisj fun _ _ ↦
                  PaperLib.Dynamics.measurableSet_symmBowenClosedBall).symm
            _ ≤ 1 := prob_le_one
        have htr := ENNReal.toReal_mono ENNReal.one_ne_top hsum_le
        rw [ENNReal.toReal_one, ENNReal.toReal_mul, ENNReal.toReal_natCast,
          ENNReal.toReal_ofReal hnc_pos.le] at htr
        exact Nat.le_floor ((le_div_iff₀ hnc_pos).mpr htr)
      obtain ⟨E, _, _, hE_card, hE_cov⟩ := exists_finset_maximal_disjoint
        (ball := fun u ↦ PaperLib.Dynamics.symmBowenClosedBall f u n δ)
        (fun x _ ↦ ⟨x, PaperLib.Dynamics.mem_symmBowenClosedBall_self hδ_pos.le⟩) hpack
      have hsub_E : D n ⊆ ⋃ u ∈ E, (PaperLib.Dynamics.symmBowenClosedBall f u n δ₀ ∩ A_M) := by
        intro x hxD
        obtain ⟨u, huE, hne_i⟩ := hE_cov x hxD
        have hx2δ := PaperLib.Dynamics.mem_symmBowenClosedBall_two_mul_of_nonempty_inter hne_i
        rw [show 2 * δ = δ₀ from mul_div_cancel₀ δ₀ two_ne_zero] at hx2δ
        exact mem_iUnion₂.mpr ⟨u, huE, hx2δ, (hDn ▸ hxD).1⟩
      have hE_real : (E.card : ℝ) ≤ 1 / ((n : ℝ) ^ 2 * c n) :=
        (Nat.cast_le.mpr hE_card).trans (Nat.floor_le (by positivity))
      calc μ (D n)
          ≤ ∑ u ∈ E, μ (PaperLib.Dynamics.symmBowenClosedBall f u n δ₀ ∩ A_M) :=
            (measure_mono hsub_E).trans (measure_biUnion_finset_le _ _)
        _ ≤ ∑ _u ∈ E, ENNReal.ofReal (c n) := Finset.sum_le_sum fun u _ ↦ hball n hMn u
        _ = (E.card : ℝ≥0∞) * ENNReal.ofReal (c n) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ENNReal.ofReal (1 / ((n : ℝ) ^ 2 * c n)) * ENNReal.ofReal (c n) := by
            gcongr; rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal hE_real
        _ = ENNReal.ofReal (1 / (n : ℝ) ^ 2) := by
            rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
            have hc_ne : c n ≠ 0 := (Real.exp_pos _).ne'; field_simp
    · simp [D, hMn]
  have hbc : μ (Filter.limsup D atTop) = 0 := by
    have hsum : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr one_lt_two
    have htop : (∑' n : ℕ, ENNReal.ofReal (1 / (n : ℝ) ^ 2)) < ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum]; exact ENNReal.ofReal_lt_top
    exact MeasureTheory.measure_limsup_atTop_eq_zero
      (ne_top_of_le_ne_top htop.ne (tsum_le_tsum hD_le))
  have hae_not_D : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∉ D n := by
    have hae : ∀ᵐ x ∂μ, x ∉ Filter.limsup D atTop := by rw [ae_iff]; simpa using hbc
    filter_upwards [hae] with x hx; rwa [Filter.mem_limsup_iff_frequently_mem, not_frequently] at hx
  filter_upwards [hae_not_D] with x hx_ev hxAM
  have hv_lim : Tendsto (fun n : ℕ ↦
      ENNReal.ofReal (γ - 2 * (Real.log (n : ℝ) / (2 * (n : ℝ) - 1)))) atTop
      (𝓝 (ENNReal.ofReal γ)) := by
    have hr := tendsto_const_nhds (x := γ).sub
      (tendsto_const_nhds (x := (2 : ℝ)).mul tendsto_log_div_two_mul_sub_one)
    rw [mul_zero, sub_zero] at hr; exact (ENNReal.continuous_ofReal.tendsto γ).comp hr
  rw [PaperLib.Dynamics.symmLowerLocalEntropy_def, ← hv_lim.liminf_eq]
  refine Filter.liminf_le_liminf ?_
  filter_upwards [hx_ev, eventually_ge_atTop M] with n hx_notD hMn
  have hn1 : 1 ≤ n := hM.trans hMn
  have hn1_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have h2n_pos : 0 < 2 * (n : ℝ) - 1 := by linarith
  have h2n_cast : ((2 * n - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have hDn : D n = {x : X | x ∈ A_M ∧ ENNReal.ofReal ((n : ℝ) ^ 2 * c n) <
      μ (PaperLib.Dynamics.symmBowenClosedBall f x n δ)} := by
    simp [D, hMn]
  have hμ_le : μ (PaperLib.Dynamics.symmBowenClosedBall f x n δ) ≤
      ENNReal.ofReal ((n : ℝ) ^ 2 * c n) := by
    by_contra hgt; rw [not_le] at hgt; exact hx_notD (hDn ▸ ⟨hxAM, hgt⟩)
  refine le_trans ?_ (ENNReal.div_le_div_right (PaperLib.Dynamics.ofReal_neg_log_le_negLogMeasure
    (mul_pos (sq_pos_of_pos hn_pos) (Real.exp_pos _)) hμ_le) ((2 * n - 1 : ℕ) : ℝ≥0∞))
  have hlog_val : -Real.log ((n : ℝ) ^ 2 * c n) / (2 * (n : ℝ) - 1) =
      γ - 2 * (Real.log (n : ℝ) / (2 * (n : ℝ) - 1)) := by
    dsimp only [c]
    rw [Real.log_mul (sq_pos_of_pos hn_pos).ne' (Real.exp_pos _).ne', Real.log_pow, Real.log_exp]
    field_simp; ring
  rw [show ((2 * n - 1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal (2 * (n : ℝ) - 1) by
    rw [← h2n_cast, ENNReal.ofReal_natCast], ← ENNReal.ofReal_div_of_pos h2n_pos, hlog_val]
end BrinKatokHelpers

namespace PaperLib.Ergodic
private lemma ae_exists_symm_good_level {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] {f : X ≃ₜ X} {μ : Measure X} [IsProbabilityMeasure μ]
    {Q : Finpartition (Set.univ : Set X)} {K₀ : Set X} {α : ℝ} (hf : Ergodic f μ)
    (hK₀_meas : MeasurableSet K₀) (hK₀_lt : μ.real K₀ < α)
    (hQ_meas : ∀ B ∈ Q.parts, MeasurableSet B) (hα_pos : 0 < α) :
    ∀ᵐ z ∂μ, ∃ M : ℕ, 1 ≤ M ∧ ∀ n : ℕ, M ≤ n →
      (∑ i ∈ Finset.Ioo (-(n : ℤ)) (n : ℤ), K₀.indicator (1 : X → ℝ) ((f ^ i) z)) ≤
        α * (2 * (n : ℝ) - 1) ∧
      ∀ C ∈ (PaperLib.Finpartition.symmDynamicalRefinement Q f.toEquiv n).parts, z ∈ C →
        μ C ≤ ENNReal.ofReal (Real.exp
          (-(MeasureTheory.dynamicalPartitionEntropy f μ Q - α) * (2 * (n : ℝ) - 1))) := by
  let hQ_val : ℝ := MeasureTheory.dynamicalPartitionEntropy f μ Q
  have hsmb := ae_tendsto_infoFun_symmDynamicalRefinement_div (e := f.toMeasurableEquiv) hf hQ_meas
  have hpos_atom : ∀ᵐ z ∂μ, ∀ n : ℕ,
      ∀ C ∈ ((PaperLib.Finpartition.symmDynamicalRefinement Q f.toEquiv n).parts : Set (Set X)),
        z ∈ C → μ C ≠ 0 := by
    rw [ae_all_iff]; intro n; rw [ae_ball_iff (Finset.countable_toSet _)]; intro C _
    by_cases hC0 : μ C = 0
    · have hae : ∀ᵐ z ∂μ, z ∉ C := by rw [ae_iff]; simpa only [not_not, ofPred_mem_eq] using hC0
      filter_upwards [hae] with _ hz hzC using absurd hzC hz
    · exact Eventually.of_forall fun _ _ ↦ hC0
  filter_upwards [ae_tendsto_symm_indicator_avg hf hK₀_meas, hsmb, hpos_atom]
    with z hz_occ hz_smb hz_pos
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp <| (hz_occ.eventually (Iio_mem_nhds hK₀_lt)).and <|
    (hz_smb.eventually (Ioi_mem_nhds (sub_lt_self hQ_val hα_pos))).and (eventually_ge_atTop 1)
  refine ⟨max M₀ 1, le_max_right M₀ 1, fun n hn ↦ ?_⟩
  obtain ⟨h1, h2, hn1⟩ := hM₀ n ((le_max_left M₀ 1).trans hn)
  have h2n_pos : 0 < 2 * (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    linarith
  refine ⟨?_, fun C hC hzC ↦ ?_⟩
  · have hmul := mul_lt_mul_of_pos_right h1 h2n_pos
    linarith [show ((1 / (2 * (n : ℝ) - 1)) * ∑ i ∈ Finset.Ioo (-(n : ℤ)) (n : ℤ),
      K₀.indicator (1 : X → ℝ) ((f ^ i) z)) * (2 * (n : ℝ) - 1) =
      ∑ i ∈ Finset.Ioo (-(n : ℤ)) (n : ℤ), K₀.indicator (1 : X → ℝ) ((f ^ i) z) by field_simp]
  · have hCreal_pos : 0 < μ.real C := ENNReal.toReal_pos (hz_pos n C hC hzC) (measure_ne_top μ C)
    rw [show f.toMeasurableEquiv.toEquiv = f.toEquiv from rfl,
      MeasureTheory.infoFun_apply_of_mem μ hC hzC] at h2
    have hmul := mul_lt_mul_of_pos_right h2 h2n_pos
    have hlog_lt : Real.log (μ.real C) < -(hQ_val - α) * (2 * (n : ℝ) - 1) := by
      linarith [show (1 / (2 * (n : ℝ) - 1)) * (-Real.log (μ.real C)) * (2 * (n : ℝ) - 1) =
        -Real.log (μ.real C) by field_simp]
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (((Real.log_lt_iff_lt_exp hCreal_pos).mp hlog_lt).le)
/-- **Symmetric Brin–Katok lower local entropy bound (single-partition form)**: on a compact metric
Borel space `X`, for any self-homeomorphism `f : X ≃ₜ X`, ergodic `f`-invariant Borel probability
measure `μ`, finite measurable partition `P` of `X`, and `ε > 0`, there exists a scale `δ > 0`
such that `ENNReal.ofReal (dynamicalPartitionEntropy f μ P - ε) ≤ symmLowerLocalEntropy f μ δ x`
for `μ`-almost every `x : X`. -/
theorem ae_le_symmLowerLocalEntropy_of_finpartition {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {f : X ≃ₜ X} {μ : Measure X} [IsProbabilityMeasure μ]
    {P : Finpartition (Set.univ : Set X)} {ε : ℝ} (hf : Ergodic f μ)
    (hP : ∀ A ∈ P.parts, MeasurableSet A) (hε : 0 < ε) :
    ∃ δ > 0, ∀ᵐ x ∂μ,
      ENNReal.ofReal (MeasureTheory.dynamicalPartitionEntropy f μ P - ε) ≤
        PaperLib.Dynamics.symmLowerLocalEntropy f μ δ x := by
  by_cases hk : P.parts.card ≤ 1
  · refine ⟨1, zero_lt_one, Eventually.of_forall fun _ ↦ ?_⟩
    have hlog0 : Real.log (P.parts.card : ℝ) = 0 := by interval_cases P.parts.card <;> simp
    have hent_le := (hf.toMeasurePreserving.dynamicalPartitionEntropy_le_partitionEntropy hP).trans
      ((MeasureTheory.partitionEntropy_le_log_card hP).trans_eq hlog0)
    rw [ENNReal.ofReal_eq_zero.mpr (by linarith)]; exact zero_le
  · push Not at hk
    obtain ⟨α, hα_lt, ⟨hα_pos, hα_lt4⟩⟩ :
        ∃ α : ℝ, α * Real.log (P.parts.card : ℝ) + α + Real.binEntropy α < ε ∧
          α ∈ Set.Ioo (0 : ℝ) (1 / 4) := by
      have h0 : Tendsto (fun α : ℝ ↦ α * Real.log (P.parts.card : ℝ) + α + Real.binEntropy α)
          (𝓝 0) (𝓝 (0 * Real.log (P.parts.card : ℝ) + 0 + Real.binEntropy 0)) :=
        ((continuous_id.mul continuous_const).add continuous_id).add
          Real.binEntropy_continuous |>.tendsto 0
      have htend : Tendsto (fun α : ℝ ↦ α * Real.log (P.parts.card : ℝ) + α + Real.binEntropy α)
          (𝓝[>] 0) (𝓝 0) := by
        simpa only [zero_mul, zero_add, Real.binEntropy_zero] using h0.mono_left nhdsWithin_le_nhds
      exact ((htend.eventually (Iio_mem_nhds hε)).and
        (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4))).exists
    obtain ⟨K, K₀, Q, hK_comp, hK_disj, hK₀_meas, hK₀_lt, hK₀_eq, hmem_K₀, hmem_KA, hQ_meas,
      hcond_lt⟩ := exists_compact_partition_condPartitionEntropy_lt μ hP hk hα_pos
    have hQ_ent_gt :
        MeasureTheory.dynamicalPartitionEntropy f μ P - α * Real.log (P.parts.card : ℝ) <
          MeasureTheory.dynamicalPartitionEntropy f μ Q := by
      linarith [hf.toMeasurePreserving.dynamicalPartitionEntropy_le_add hQ_meas hP]
    obtain ⟨δ₀, hδ₀_pos, hδ₀_uniq⟩ :=
      exists_pos_forall_closedBall_inter_compact_unique hK_comp hK_disj
    let hQ_val : ℝ := MeasureTheory.dynamicalPartitionEntropy f μ Q
    let A : ℕ → Set X := fun M ↦ {z : X | ∀ n : ℕ, M ≤ n →
      (∑ i ∈ Finset.Ioo (-(n : ℤ)) (n : ℤ), K₀.indicator (1 : X → ℝ) ((f ^ i) z)) ≤
        α * (2 * (n : ℝ) - 1) ∧
      ∀ C ∈ (PaperLib.Finpartition.symmDynamicalRefinement Q f.toEquiv n).parts, z ∈ C →
        μ C ≤ ENNReal.ofReal (Real.exp (-(hQ_val - α) * (2 * (n : ℝ) - 1)))}
    have hae_ex_M : ∀ᵐ z ∂μ, ∃ M : ℕ, 1 ≤ M ∧ z ∈ A M :=
      ae_exists_symm_good_level hf hK₀_meas hK₀_lt hQ_meas hα_pos
    have hae_all_M : ∀ᵐ x ∂μ, ∀ k : ℕ, x ∈ A (k + 1) →
        ENNReal.ofReal (hQ_val - α - Real.binEntropy α) ≤
          PaperLib.Dynamics.symmLowerLocalEntropy f μ (δ₀ / 2) x :=
      ae_all_iff.mpr fun k ↦ ae_mem_le_symmLowerLocalEntropy_of_inter_bound hδ₀_pos
        (by omega : 1 ≤ k + 1) fun n hkn x ↦
          measure_symmBowenClosedBall_inter_le hK₀_eq hmem_K₀ hmem_KA hδ₀_uniq
            ⟨hα_pos, by linarith⟩ (by omega) (fun z hz ↦ (hz n hkn).1) (fun z hz ↦ (hz n hkn).2) x
    refine ⟨δ₀ / 2, half_pos hδ₀_pos, ?_⟩
    filter_upwards [hae_ex_M, hae_all_M] with x ⟨M, hM1, hxM⟩ hx_all
    exact (ENNReal.ofReal_le_ofReal (by linarith)).trans
      (hx_all (M - 1) (by rwa [Nat.sub_add_cancel hM1]))
/-- **Symmetric Brin–Katok lower local entropy theorem**: on a compact metric Borel space `X`, for
any self-homeomorphism `f : X ≃ₜ X` and ergodic `f`-invariant Borel probability measure `μ`,
`kolmogorovSinaiEntropy f μ ≤ ⨆ δ ∈ Set.Ioi 0, symmLowerLocalEntropy f μ δ x` for `μ`-almost every
`x : X`. -/
theorem ae_kolmogorovSinaiEntropy_le_iSup_symmLowerLocalEntropy {X : Type*} [MetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {f : X ≃ₜ X} {μ : Measure X}
    [IsProbabilityMeasure μ] (hf : Ergodic f μ) :
    ∀ᵐ x ∂μ, MeasureTheory.kolmogorovSinaiEntropy f μ ≤
      ⨆ δ ∈ Set.Ioi (0 : ℝ), PaperLib.Dynamics.symmLowerLocalEntropy f μ δ x := by
  have hrat : ∀ᵐ x ∂μ, ∀ q : ℚ,
      ENNReal.ofReal (q : ℝ) < MeasureTheory.kolmogorovSinaiEntropy f μ →
        ENNReal.ofReal (q : ℝ) ≤
          ⨆ δ ∈ Set.Ioi (0 : ℝ), PaperLib.Dynamics.symmLowerLocalEntropy f μ δ x := by
    rw [ae_all_iff]; intro q
    by_cases hq : ENNReal.ofReal (q : ℝ) < MeasureTheory.kolmogorovSinaiEntropy f μ
    · have hq_sup := hq; rw [MeasureTheory.kolmogorovSinaiEntropy_def] at hq_sup
      obtain ⟨P, hlt_P1⟩ := lt_iSup_iff.mp hq_sup
      obtain ⟨hP, hlt_P⟩ := lt_iSup_iff.mp hlt_P1
      have hP_pos : 0 < MeasureTheory.dynamicalPartitionEntropy f μ P := by_contra fun hle ↦ by
        rw [ENNReal.ofReal_eq_zero.mpr (not_lt.mp hle)] at hlt_P; exact not_lt_zero hlt_P
      obtain ⟨δ, hδ_pos, hae_δ⟩ := ae_le_symmLowerLocalEntropy_of_finpartition hf hP
        (sub_pos.mpr ((ENNReal.ofReal_lt_ofReal_iff hP_pos).mp hlt_P))
      filter_upwards [hae_δ] with x hx _
      rw [sub_sub_cancel] at hx
      exact hx.trans (le_iSup₂ (f := fun η (_ : η ∈ Set.Ioi (0 : ℝ)) ↦
        PaperLib.Dynamics.symmLowerLocalEntropy f μ η x) δ hδ_pos)
    · exact Eventually.of_forall fun _ hlt ↦ absurd hlt hq
  filter_upwards [hrat] with x hx
  by_contra! hlt
  set B := ⨆ δ ∈ Set.Ioi (0 : ℝ), PaperLib.Dynamics.symmLowerLocalEntropy f μ δ x
  have hne_top : B ≠ ⊤ := (hlt.trans_le le_top).ne
  by_cases hA_top : MeasureTheory.kolmogorovSinaiEntropy f μ = ⊤
  · obtain ⟨q, hq_gt⟩ := exists_rat_gt B.toReal
    have hle := hx q (hA_top ▸ ENNReal.ofReal_lt_top)
    rw [← ENNReal.ofReal_toReal hne_top] at hle
    exact hle.not_gt ((ENNReal.ofReal_lt_ofReal_iff
      (lt_of_le_of_lt ENNReal.toReal_nonneg hq_gt)).mpr hq_gt)
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn ((ENNReal.toReal_lt_toReal hne_top hA_top).mpr hlt)
    have hq_pos : 0 < (q : ℝ) := lt_of_le_of_lt ENNReal.toReal_nonneg hq1
    have hq_lt_A : ENNReal.ofReal (q : ℝ) < MeasureTheory.kolmogorovSinaiEntropy f μ := by
      rw [← ENNReal.ofReal_toReal hA_top]
      exact (ENNReal.ofReal_lt_ofReal_iff (hq_pos.trans hq2)).mpr hq2
    have hle := hx q hq_lt_A
    rw [← ENNReal.ofReal_toReal hne_top] at hle
    exact hle.not_gt ((ENNReal.ofReal_lt_ofReal_iff hq_pos).mpr hq1)

/-- **Infinite-entropy local entropy divergence**: on a compact metric Borel space `X`, if `μ` is an
ergodic `f`-invariant Borel probability measure with `kolmogorovSinaiEntropy f μ = ⊤`, then
`μ {x : X | (⨆ δ ∈ Set.Ioi 0, symmLowerLocalEntropy f μ δ x) = ⊤} = 1`. -/
theorem measure_setOf_iSup_symmLowerLocalEntropy_eq_top {X : Type*} [MetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {f : X ≃ₜ X} {μ : Measure X}
    [IsProbabilityMeasure μ] (hf : Ergodic f μ)
    (hent : MeasureTheory.kolmogorovSinaiEntropy f μ = ⊤) :
    μ {x : X | (⨆ δ ∈ Set.Ioi (0 : ℝ),
      PaperLib.Dynamics.symmLowerLocalEntropy f μ δ x) = ⊤} = 1 := by
  let E : Set X := {x : X |
    (⨆ δ ∈ Set.Ioi (0 : ℝ), PaperLib.Dynamics.symmLowerLocalEntropy f μ δ x) = ⊤}
  have hae : ∀ᵐ x ∂μ, x ∈ E := by
    filter_upwards [ae_kolmogorovSinaiEntropy_le_iSup_symmLowerLocalEntropy hf] with _ hx
    exact top_unique (hent ▸ hx)
  have hcompl : μ Eᶜ = 0 := ae_iff.mp hae
  refine le_antisymm prob_le_one ?_
  calc (1 : ℝ≥0∞) = μ (E ∪ Eᶜ) := by rw [union_compl_self, measure_univ]
    _ ≤ μ E + μ Eᶜ := measure_union_le E Eᶜ
    _ = μ E := by rw [hcompl, add_zero]

end PaperLib.Ergodic

namespace PaperLib.Dynamics

/-- **Arbieto–Morales positive-entropy measure-expansivity theorem**: on a compact metric Borel
space `X`, every ergodic `f`-invariant Borel probability measure `μ` with strictly positive
Kolmogorov–Sinai entropy (`0 < kolmogorovSinaiEntropy f μ`) is an expansive measure for `f`. -/
theorem isMeasureExpansive_of_ergodic_kolmogorovSinaiEntropy_pos {X : Type*} [MetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {f : X ≃ₜ X} {μ : Measure X}
    [IsProbabilityMeasure μ] (hf : Ergodic f μ)
    (hpos : 0 < MeasureTheory.kolmogorovSinaiEntropy f μ) :
    IsMeasureExpansive f μ := by
  let L_enn : ℝ≥0∞ := min 1 (MeasureTheory.kolmogorovSinaiEntropy f μ) / 2
  have hmin_ne0 : min 1 (MeasureTheory.kolmogorovSinaiEntropy f μ) ≠ 0 :=
    (lt_min zero_lt_one hpos).ne'
  have hmin_netop : min 1 (MeasureTheory.kolmogorovSinaiEntropy f μ) ≠ ⊤ :=
    ((min_le_left _ _).trans_lt ENNReal.one_lt_top).ne
  have hL_enn_pos : 0 < L_enn := ENNReal.div_pos hmin_ne0 ENNReal.ofNat_ne_top
  have hL_enn_netop : L_enn ≠ ⊤ :=
    ((ENNReal.div_le_div_right (min_le_left _ _) 2).trans_lt (by norm_num)).ne
  have hL_enn_lt : L_enn < MeasureTheory.kolmogorovSinaiEntropy f μ :=
    (ENNReal.half_lt_self hmin_ne0 hmin_netop).trans_le (min_le_right _ _)
  let L : ℝ := L_enn.toReal
  have hL_pos : 0 < L := ENNReal.toReal_pos hL_enn_pos.ne' hL_enn_netop
  let Xm : ℕ → Set X := fun m ↦
    {x : X | ENNReal.ofReal L < symmLowerLocalEntropy f μ (1 / ((m : ℝ) + 1)) x}
  have hae_union : ∀ᵐ x ∂μ, x ∈ ⋃ m : ℕ, Xm m := by
    filter_upwards [PaperLib.Ergodic.ae_kolmogorovSinaiEntropy_le_iSup_symmLowerLocalEntropy hf]
      with x hx
    have hlt_sup : ENNReal.ofReal L < ⨆ δ ∈ Set.Ioi (0 : ℝ), symmLowerLocalEntropy f μ δ x :=
      ((ENNReal.ofReal_toReal hL_enn_netop).trans_lt hL_enn_lt).trans_le hx
    obtain ⟨δ, hlt1⟩ := lt_iSup_iff.mp hlt_sup
    obtain ⟨hδ_pos, hlt_δ⟩ := lt_iSup_iff.mp hlt1
    obtain ⟨m, hm_lt⟩ := exists_nat_one_div_lt hδ_pos
    exact mem_iUnion.mpr ⟨m, hlt_δ.trans_le (symmLowerLocalEntropy_anti hm_lt.le x)⟩
  have hex_m : ∃ m₀ : ℕ, μ (Xm m₀) ≠ 0 := by_contra fun hall ↦ by
    push Not at hall
    have hcompl0 : μ (⋃ m, Xm m)ᶜ = 0 := ae_iff.mp hae_union
    exact not_le.mpr zero_lt_one <| calc (1 : ℝ≥0∞)
      _ = μ ((⋃ m, Xm m) ∪ (⋃ m, Xm m)ᶜ) := by rw [union_compl_self, measure_univ]
      _ ≤ μ (⋃ m, Xm m) + μ (⋃ m, Xm m)ᶜ := measure_union_le _ _
      _ = 0 := by rw [measure_iUnion_null hall, hcompl0, add_zero]
  obtain ⟨m₀, hm₀_ne⟩ := hex_m
  let δ₀ : ℝ := 1 / ((m₀ : ℝ) + 1)
  have hδ₀_pos : 0 < δ₀ := by positivity
  let S : Set X := {x : X | μ (twoSidedBowenClosedBall f δ₀ x) = 0}
  have hXm_sub : Xm m₀ ⊆ S := fun x hx ↦ by
    have hlt_liminf : ENNReal.ofReal L < Filter.liminf
        (fun n : ℕ ↦ negLogMeasure μ (symmBowenClosedBall f x n δ₀) / ((2 * n - 1 : ℕ) : ℝ≥0∞))
        atTop := hx
    rw [Filter.liminf_eq, lt_sSup_iff] at hlt_liminf; obtain ⟨b, hb_ev, hLb⟩ := hlt_liminf
    have hbound : ∀ᶠ n : ℕ in atTop,
        μ (twoSidedBowenClosedBall f δ₀ x) ≤
          ENNReal.ofReal (Real.exp (-L * (2 * (n : ℝ) - 1))) := by
      filter_upwards [hb_ev, eventually_ge_atTop 1] with n hbn hn1
      have hn_gt := hLb.trans_le hbn
      have hsub : twoSidedBowenClosedBall f δ₀ x ⊆ symmBowenClosedBall f x n δ₀ := by
        rw [← iInter_symmBowenClosedBall_eq_twoSidedBowenClosedBall]; exact iInter_subset _ n
      refine (measure_mono hsub).trans ?_
      by_cases h0 : μ (symmBowenClosedBall f x n δ₀) = 0
      · rw [h0]; exact zero_le
      · rw [negLogMeasure_of_measure_ne_zero h0] at hn_gt
        have h2n_pos : 0 < 2 * (n : ℝ) - 1 := by
          have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
          linarith
        have h2n_cast : ((2 * n - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
        rw [show ((2 * n - 1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal (2 * (n : ℝ) - 1) by
          rw [← h2n_cast, ENNReal.ofReal_natCast], ← ENNReal.ofReal_div_of_pos h2n_pos] at hn_gt
        have hdiv_pos : 0 < -Real.log (μ.real (symmBowenClosedBall f x n δ₀)) /
            (2 * (n : ℝ) - 1) := by_contra fun hle ↦ by
          rw [ENNReal.ofReal_eq_zero.mpr (not_lt.mp hle)] at hn_gt; exact not_lt_zero hn_gt
        have hmul := mul_lt_mul_of_pos_right ((ENNReal.ofReal_lt_ofReal_iff hdiv_pos).mp hn_gt)
          h2n_pos
        have hlog_lt : Real.log (μ.real (symmBowenClosedBall f x n δ₀)) <
            -L * (2 * (n : ℝ) - 1) := by
          linarith [div_mul_cancel₀ (-Real.log (μ.real (symmBowenClosedBall f x n δ₀)))
            h2n_pos.ne']
        rw [← ofReal_measureReal]
        exact ENNReal.ofReal_le_ofReal <| ((Real.log_lt_iff_lt_exp
          (ENNReal.toReal_pos h0 (measure_ne_top μ _))).mp hlog_lt).le
    have hpos_lin : Tendsto (fun n : ℕ ↦ L * (2 * (n : ℝ) - 1)) atTop atTop :=
      Tendsto.const_mul_atTop hL_pos <| tendsto_atTop_add_const_right atTop (-1 : ℝ)
        (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop)
    have hlin : Tendsto (fun n : ℕ ↦ -L * (2 * (n : ℝ) - 1)) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp hpos_lin).congr fun n ↦ by
        change -(L * (2 * (n : ℝ) - 1)) = -L * (2 * (n : ℝ) - 1); ring
    have htend0 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (Real.exp (-L * (2 * (n : ℝ) - 1))))
        atTop (𝓝 0) := by
      have hc := (ENNReal.continuous_ofReal.tendsto 0).comp (Real.tendsto_exp_atBot.comp hlin)
      rw [ENNReal.ofReal_zero] at hc; exact hc.congr fun _ ↦ rfl
    exact le_antisymm (ge_of_tendsto htend0 hbound) zero_le
  have hS_ne0 : μ S ≠ 0 := fun h0 ↦ hm₀_ne (measure_mono_null hXm_sub h0)
  have hS_inv : (⇑f ⁻¹' S : Set X) = S := by
    ext x; simp only [S, mem_preimage, Set.mem_ofPred_eq]
    rw [← hf.toMeasurePreserving.measure_preimage
      measurableSet_twoSidedBowenClosedBall.nullMeasurableSet, preimage_twoSidedBowenClosedBall]
  have hS_ae : (⇑f ⁻¹' S : Set X) =ᵐ[μ] S := by rw [hS_inv]
  have hS_meas : NullMeasurableSet S μ :=
    measurableSet_setOf_measure_twoSidedBowenClosedBall_eq_zero.nullMeasurableSet
  exact ⟨δ₀ / 2, isMeasureExpansiveWith_half_of_measure_setOf_eq_one hδ₀_pos <|
    (hf.prob_eq_zero_or_one hS_meas hS_ae).resolve_left hS_ne0⟩
/-- **Arbieto–Morales infinite-entropy measure-expansivity theorem**: on a compact metric Borel
space `X`, every ergodic `f`-invariant Borel probability measure `μ` with
`kolmogorovSinaiEntropy f μ = ⊤` is an expansive measure for `f`. -/
theorem isMeasureExpansive_of_ergodic_kolmogorovSinaiEntropy_eq_top {X : Type*} [MetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {f : X ≃ₜ X} {μ : Measure X}
    [IsProbabilityMeasure μ] (hf : Ergodic f μ)
    (hent : MeasureTheory.kolmogorovSinaiEntropy f μ = ⊤) : IsMeasureExpansive f μ :=
  isMeasureExpansive_of_ergodic_kolmogorovSinaiEntropy_pos hf (hent ▸ ENNReal.zero_lt_top)
end PaperLib.Dynamics

namespace PaperLib.Ergodic
/-- **Atomlessness of positive-entropy ergodic measures**: on a compact metric Borel space `X`,
every ergodic `f`-invariant Borel probability measure `μ` with
`0 < kolmogorovSinaiEntropy f μ` vanishes on singletons (`NullSingletonClass μ`). -/
theorem noAtoms_of_kolmogorovSinaiEntropy_pos {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {f : X ≃ₜ X} {μ : Measure X} [IsProbabilityMeasure μ]
    (hf : Ergodic f μ) (hpos : 0 < MeasureTheory.kolmogorovSinaiEntropy f μ) :
    NullSingletonClass μ :=
  (PaperLib.Dynamics.isMeasureExpansive_of_ergodic_kolmogorovSinaiEntropy_pos hf hpos).noAtoms
end PaperLib.Ergodic

/-! ## Section 4: Sharpness and Positive Benchmark Witnesses -/

namespace PaperLib.Dynamics
/-- **Sharpness of the positive-entropy hypothesis `0 < kolmogorovSinaiEntropy f μ`**: for every
point `x₀ : unitInterval`, the Dirac probability measure `Measure.dirac x₀` is ergodic for
`Homeomorph.refl unitInterval` and has `kolmogorovSinaiEntropy = 0`, yet fails to be
measure-expansive. -/
theorem not_isMeasureExpansive_refl_dirac_ergodic_zero_entropy (x₀ : unitInterval) :
    Ergodic (Homeomorph.refl unitInterval) (Measure.dirac x₀) ∧
      MeasureTheory.kolmogorovSinaiEntropy (Homeomorph.refl unitInterval) (Measure.dirac x₀) = 0 ∧
      ¬ IsMeasureExpansive (Homeomorph.refl unitInterval) (Measure.dirac x₀) := by
  refine ⟨_root_.Ergodic.of_preimage_eq (MeasurePreserving.id (Measure.dirac x₀)) fun s hs _ ↦ ?_,
    ?_, ?_⟩
  · rw [eventuallyEmptyOrUniv_iff]
    by_cases hx : x₀ ∈ s
    · refine Or.inl ?_
      rw [ae_iff, show {x : unitInterval | x ∉ s} = sᶜ from rfl,
        Measure.dirac_apply' x₀ hs.compl]; simp [hx]
    · refine Or.inr ?_
      rw [ae_iff, show {x : unitInterval | ¬ x ∉ s} = s by ext; simp,
        Measure.dirac_apply' x₀ hs]; simp [hx]
  · change MeasureTheory.kolmogorovSinaiEntropy (id : unitInterval → unitInterval)
      (Measure.dirac x₀) = 0
    exact MeasureTheory.kolmogorovSinaiEntropy_id
  · intro hexp
    have hno := hexp.noAtoms
    have h0 : (Measure.dirac x₀) {x₀} = 0 := measure_singleton x₀
    rw [Measure.dirac_apply' x₀ (measurableSet_singleton x₀), indicator_of_mem rfl, Pi.one_apply]
      at h0
    exact one_ne_zero h0
/-- **Positive non-vacuity witness**: the bilateral uniform Bernoulli shift on `ℤ → Bool` equipped
with `Dynamics.twoSidedShiftMetricSpace Bool` and the product coin-flip measure is an ergodic
homeomorphism on a compact metric Borel probability space with strictly positive Kolmogorov–Sinai
entropy and is measure-expansive. -/
theorem exists_ergodic_kolmogorovSinaiEntropy_pos_isMeasureExpansive :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (_ : MeasurableSpace X)
      (_ : BorelSpace X) (f : X ≃ₜ X) (μ : Measure X) (_ : IsProbabilityMeasure μ),
      Ergodic f μ ∧ 0 < MeasureTheory.kolmogorovSinaiEntropy f μ ∧ IsMeasureExpansive f μ := by
  let _ : MetricSpace (ℤ → Bool) := twoSidedShiftMetricSpace Bool
  let p : Measure Bool := ProbabilityTheory.uniformOn (Set.univ : Set Bool)
  have _ : IsProbabilityMeasure p :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  let μ : Measure (ℤ → Bool) := Measure.infinitePi fun _ : ℤ ↦ p
  let f : (ℤ → Bool) ≃ₜ (ℤ → Bool) := twoSidedShift Bool
  have hf_eq : (⇑f : (ℤ → Bool) → (ℤ → Bool)) = MeasureTheory.coordShift (· + (1 : ℤ)) :=
    funext fun ω ↦ funext fun k ↦ by rw [twoSidedShift_apply, MeasureTheory.coordShift_apply]
  have herg : Ergodic f μ := by
    rw [hf_eq]
    exact MeasureTheory.ergodic_coordShift_add_infinitePi p fun n hn ↦ by simpa using hn
  let ν : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ ↦ p
  let π : (ℤ → Bool) → (ℕ → Bool) := fun ω n ↦ ω (n : ℤ)
  have hπ : MeasurePreserving π μ ν :=
    ⟨Measurable.of_eval fun n ↦ measurable_pi_apply (n : ℤ),
      Measure.map_infinitePi_infinitePi_of_inj Int.ofNat_injective⟩
  have hS := MeasureTheory.measurePreserving_shift_infinitePi p
  have hconj : Function.Semiconj π f (TauCeti.Probability.shift Bool) := fun ω ↦
    funext fun n ↦ by
      change f ω (n : ℤ) = TauCeti.Probability.shift Bool (π ω) n
      rw [twoSidedShift_apply, TauCeti.Probability.shift_apply]; dsimp only [π]; push_cast; rfl
  have hpos : 0 < MeasureTheory.kolmogorovSinaiEntropy f μ :=
    MeasureTheory.kolmogorovSinaiEntropy_shift_bool_uniform_pos.trans_le
      (hS.kolmogorovSinaiEntropy_le_of_semiconj hπ hconj)
  exact ⟨ℤ → Bool, twoSidedShiftMetricSpace Bool, inferInstance, inferInstance, inferInstance,
    f, μ, inferInstance, herg, hpos,
    isMeasureExpansive_of_ergodic_kolmogorovSinaiEntropy_pos herg hpos⟩
end PaperLib.Dynamics
