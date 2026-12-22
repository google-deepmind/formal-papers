module

public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.Basic
public import PaperLib.Dynamics.TopologicalEntropy.Metric
public import Mathlib.Dynamics.Ergodic.Ergodic

import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import PaperLib.Dynamics.Ergodic.KolmogorovSinai.ShannonMcMillan
import PaperLib.Dynamics.Ergodic.KolmogorovSinai.UltrametricGroup
import PaperLib.Dynamics.HyperbolicMarkovCoding.DiscreteUpperBound
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import TauCeti.MeasureTheory.MeasurableSpace.Finpartition

/-!
# Brin–Katok Local Entropy Theorem

Pointwise local entropy of an invariant probability measure via the exponential decay rate of
Bowen dynamical balls, together with Brin–Katok's local entropy theorem (1983): on a compact
metric Borel space, for any continuous ergodic map $f : X \to X$ and $f$-ergodic Borel probability
measure $\mu$, the lower and upper local entropies agree $\mu$-a.e. with $h_\mu(f)$ (and likewise
in base $2$).

## Main declarations

- `PaperLib.MeasureTheory.negLogENNReal`: guarded extended-real negative logarithm on `ℝ≥0∞`.
- `PaperLib.MeasureTheory.brinKatokLowerScale`, `PaperLib.MeasureTheory.brinKatokUpperScale`:
  lower and upper $\varepsilon$-scale local entropies along Bowen balls `Dynamics.bowenBall`.
- `PaperLib.MeasureTheory.brinKatokLowerEntropy`, `PaperLib.MeasureTheory.brinKatokUpperEntropy`:
  local lower and upper Brin–Katok entropies (with right-limit characterizations
  `PaperLib.MeasureTheory.tendsto_brinKatokLowerScale`,
  `PaperLib.MeasureTheory.tendsto_brinKatokUpperScale`).
- `PaperLib.MeasureTheory.brinKatokLowerEntropyBaseTwo`,
  `PaperLib.MeasureTheory.brinKatokUpperEntropyBaseTwo`: base-$2$ rescaled local entropies.
- `PaperLib.MeasureTheory.brinKatokUpperEntropy_ae_le_kolmogorovSinaiEntropy`,
  `PaperLib.MeasureTheory.exists_null_frontier_approx_finpartition`,
  `PaperLib.MeasureTheory.kolmogorovSinaiEntropy_ae_le_brinKatokLowerEntropy`: upper and lower
  bounds.
- `PaperLib.MeasureTheory.brinKatok_ae_eq_kolmogorovSinaiEntropy`,
  `PaperLib.MeasureTheory.brinKatokLowerEntropy_ae_eq_upperEntropy`,
  `PaperLib.MeasureTheory.tendsto_brinKatokLowerScale_ae_kolmogorovSinaiEntropy`,
  `PaperLib.MeasureTheory.tendsto_brinKatokUpperScale_ae_kolmogorovSinaiEntropy`,
  `PaperLib.MeasureTheory.brinKatok_ae_eq_kolmogorovSinaiEntropy_baseTwo`: Brin–Katok's Local
  Entropy Theorem and corollaries.

## References

* Michael Blank, *Are prime numbers and quadratic residues random?*, arXiv:2403.04490 (2024)
  (source licensed under CC BY 4.0).
-/

public section

open Dynamics Filter Finset Function Set _root_.MeasureTheory
open scoped ENNReal MeasureTheory Topology

namespace PaperLib.MeasureTheory

/-! ### Section 1: Guarded Extended-Real Negative Logarithm -/

section NegLogENNReal

/-- Guarded extended-real negative logarithm `negLogENNReal a` on `ℝ≥0∞`: `⊤` at `a = 0`,
`ENNReal.ofReal (-Real.log a.toReal)` otherwise. -/
@[expose] noncomputable def negLogENNReal (a : ℝ≥0∞) : ℝ≥0∞ :=
  if a = 0 then ⊤ else ENNReal.ofReal (-Real.log a.toReal)

/-- Definitional unfolding of `PaperLib.MeasureTheory.negLogENNReal`. -/
lemma negLogENNReal_def (a : ℝ≥0∞) :
    negLogENNReal a = if a = 0 then ⊤ else ENNReal.ofReal (-Real.log a.toReal) := rfl

@[simp, grind =] lemma negLogENNReal_zero : negLogENNReal 0 = ⊤ := by simp [negLogENNReal_def]

@[simp, grind =] lemma negLogENNReal_one : negLogENNReal 1 = 0 := by simp [negLogENNReal_def]

@[simp, grind =] lemma negLogENNReal_top : negLogENNReal ⊤ = 0 := by simp [negLogENNReal_def]

/-- Explicit formula for `PaperLib.MeasureTheory.negLogENNReal a` when `a ≠ 0`. -/
lemma negLogENNReal_of_ne_zero {a : ℝ≥0∞} (ha : a ≠ 0) :
    negLogENNReal a = ENNReal.ofReal (-Real.log a.toReal) := by simp [negLogENNReal_def, ha]

/-- Evaluation of `PaperLib.MeasureTheory.negLogENNReal` on `ENNReal.ofReal r` for `0 < r`. -/
lemma negLogENNReal_ofReal {r : ℝ} (hr : 0 < r) :
    negLogENNReal (ENNReal.ofReal r) = ENNReal.ofReal (-Real.log r) := by
  rw [negLogENNReal_of_ne_zero (ENNReal.ofReal_pos.mpr hr).ne', ENNReal.toReal_ofReal hr.le]

@[simp, grind =]
lemma negLogENNReal_eq_top_iff {a : ℝ≥0∞} : negLogENNReal a = ⊤ ↔ a = 0 := by
  by_cases ha : a = 0 <;> simp [negLogENNReal_def, ha]

/-- `PaperLib.MeasureTheory.negLogENNReal` is antitone on `ℝ≥0∞`. -/
theorem negLogENNReal_anti : Antitone negLogENNReal := by
  intro a b hab
  by_cases ha : a = 0; · subst ha; simp
  by_cases hb : b = ⊤; · subst hb; simp
  have hb0 : b ≠ 0 := fun h ↦ ha (le_antisymm (hab.trans_eq h) bot_le)
  have ha_top : a ≠ ⊤ := fun h ↦ hb (top_unique (h ▸ hab))
  rw [negLogENNReal_of_ne_zero ha, negLogENNReal_of_ne_zero hb0]
  exact ENNReal.ofReal_le_ofReal (neg_le_neg (Real.log_le_log (ENNReal.toReal_pos ha ha_top)
    ((ENNReal.toReal_le_toReal ha_top hb).mpr hab)))

@[gcongr]
lemma negLogENNReal_le_negLogENNReal {a b : ℝ≥0∞} (hab : a ≤ b) :
    negLogENNReal b ≤ negLogENNReal a := negLogENNReal_anti hab

private lemma lt_of_negLogENNReal_div_lt_ofReal {a : ℝ≥0∞} (ha1 : a ≤ 1) {n : ℕ} (hn : 1 ≤ n)
    {t : ℝ} (ht : 0 < t) (hlt : negLogENNReal a / (n : ℝ≥0∞) < ENNReal.ofReal t) :
    ENNReal.ofReal (Real.exp (-(n : ℝ) * t)) < a := by
  have hn0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_top : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top n
  have hmul : negLogENNReal a < ENNReal.ofReal t * (n : ℝ≥0∞) :=
    (ENNReal.div_lt_iff (Or.inl hn0) (Or.inl hn_top)).mp hlt
  have ha0 : a ≠ 0 := by
    rintro rfl; rw [negLogENNReal_zero] at hmul; exact not_top_lt hmul
  have ha_top : a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top ha1
  have ha_pos : 0 < a.toReal := ENNReal.toReal_pos ha0 ha_top
  rw [negLogENNReal_of_ne_zero ha0, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul ht.le] at hmul
  have hreal : -Real.log a.toReal < t * (n : ℝ) :=
    (ENNReal.ofReal_lt_ofReal_iff (mul_pos ht (Nat.cast_pos.mpr hn))).mp hmul
  rw [← ENNReal.ofReal_toReal ha_top]
  exact (ENNReal.ofReal_lt_ofReal_iff ha_pos).mpr
    (by rw [← Real.exp_log ha_pos]; exact Real.exp_lt_exp.mpr (by linarith))

end NegLogENNReal

/-! ### Section 2: Brin–Katok Local Scales, Local Entropies, and Basic Properties -/

section BrinKatokTopo

variable {X : Type*} [PseudoMetricSpace X]

private lemma bowenBall_mono_radius {f : X → X} {n : ℕ} {x : X} {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    bowenBall f n x ε₁ ⊆ bowenBall f n x ε₂ := fun _ hy k hk ↦
  (mem_bowenBall_iff.mp hy k hk).trans_le hε

/-- Under a continuous map `f : X → X`, every open Bowen ball `Dynamics.bowenBall f n x ε` is open.
-/
theorem isOpen_bowenBall {f : X → X} (hf : Continuous f) (n : ℕ) (x : X) (ε : ℝ) :
    IsOpen (bowenBall f n x ε) := by
  have heq : bowenBall f n x ε = ⋂ k : Fin n, (f^[k.val]) ⁻¹' Metric.ball (f^[k.val] x) ε := by
    ext y; simp only [mem_bowenBall_iff, Set.mem_iInter, Set.mem_preimage, Metric.mem_ball]
    exact ⟨fun hy k ↦ hy k.val k.isLt, fun hy k hk ↦ hy ⟨k, hk⟩⟩
  rw [heq]
  exact isOpen_iInter_of_finite fun k ↦ (hf.iterate k.val).isOpen_preimage _ Metric.isOpen_ball

end BrinKatokTopo

section BrinKatokDefs

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Brin–Katok lower local scale entropy at scale `ε` and point `x`:
`liminf_{n → ∞} negLogENNReal (μ (bowenBall f n x ε)) / n` in `ℝ≥0∞`. -/
@[expose] noncomputable def brinKatokLowerScale (μ : Measure X) (f : X → X) (ε : ℝ) (x : X) :
    ℝ≥0∞ :=
  liminf (fun n : ℕ ↦ negLogENNReal (μ (bowenBall f n x ε)) / (n : ℝ≥0∞)) atTop

/-- Definitional unfolding of `PaperLib.MeasureTheory.brinKatokLowerScale`. -/
lemma brinKatokLowerScale_def (μ : Measure X) (f : X → X) (ε : ℝ) (x : X) :
    brinKatokLowerScale μ f ε x =
      liminf (fun n : ℕ ↦ negLogENNReal (μ (bowenBall f n x ε)) / (n : ℝ≥0∞)) atTop := rfl

/-- Brin–Katok upper local scale entropy at scale `ε` and point `x`:
`limsup_{n → ∞} negLogENNReal (μ (bowenBall f n x ε)) / n` in `ℝ≥0∞`. -/
@[expose] noncomputable def brinKatokUpperScale (μ : Measure X) (f : X → X) (ε : ℝ) (x : X) :
    ℝ≥0∞ :=
  limsup (fun n : ℕ ↦ negLogENNReal (μ (bowenBall f n x ε)) / (n : ℝ≥0∞)) atTop

/-- Definitional unfolding of `PaperLib.MeasureTheory.brinKatokUpperScale`. -/
lemma brinKatokUpperScale_def (μ : Measure X) (f : X → X) (ε : ℝ) (x : X) :
    brinKatokUpperScale μ f ε x =
      limsup (fun n : ℕ ↦ negLogENNReal (μ (bowenBall f n x ε)) / (n : ℝ≥0∞)) atTop := rfl

/-- Brin–Katok lower local entropy at `x`: `⨆ ε > 0, brinKatokLowerScale μ f ε x` in `ℝ≥0∞`. -/
@[expose] noncomputable def brinKatokLowerEntropy (μ : Measure X) (f : X → X) (x : X) : ℝ≥0∞ :=
  ⨆ ε ∈ Set.Ioi (0 : ℝ), brinKatokLowerScale μ f ε x

/-- Definitional unfolding of `PaperLib.MeasureTheory.brinKatokLowerEntropy`. -/
lemma brinKatokLowerEntropy_def (μ : Measure X) (f : X → X) (x : X) :
    brinKatokLowerEntropy μ f x = ⨆ ε ∈ Set.Ioi (0 : ℝ), brinKatokLowerScale μ f ε x := rfl

/-- Brin–Katok upper local entropy at `x`: `⨆ ε > 0, brinKatokUpperScale μ f ε x` in `ℝ≥0∞`. -/
@[expose] noncomputable def brinKatokUpperEntropy (μ : Measure X) (f : X → X) (x : X) : ℝ≥0∞ :=
  ⨆ ε ∈ Set.Ioi (0 : ℝ), brinKatokUpperScale μ f ε x

/-- Definitional unfolding of `PaperLib.MeasureTheory.brinKatokUpperEntropy`. -/
lemma brinKatokUpperEntropy_def (μ : Measure X) (f : X → X) (x : X) :
    brinKatokUpperEntropy μ f x = ⨆ ε ∈ Set.Ioi (0 : ℝ), brinKatokUpperScale μ f ε x := rfl

/-- Base-2 rescaled Brin–Katok lower local entropy `(Real.log 2)⁻¹ * brinKatokLowerEntropy μ f x`
in `ℝ≥0∞`. -/
@[expose] noncomputable def brinKatokLowerEntropyBaseTwo (μ : Measure X) (f : X → X) (x : X) :
    ℝ≥0∞ :=
  (ENNReal.ofReal (Real.log 2))⁻¹ * brinKatokLowerEntropy μ f x

/-- Definitional unfolding of `PaperLib.MeasureTheory.brinKatokLowerEntropyBaseTwo`. -/
lemma brinKatokLowerEntropyBaseTwo_def (μ : Measure X) (f : X → X) (x : X) :
    brinKatokLowerEntropyBaseTwo μ f x =
      (ENNReal.ofReal (Real.log 2))⁻¹ * brinKatokLowerEntropy μ f x := rfl

/-- Base-2 rescaled Brin–Katok upper local entropy `(Real.log 2)⁻¹ * brinKatokUpperEntropy μ f x`
in `ℝ≥0∞`. -/
@[expose] noncomputable def brinKatokUpperEntropyBaseTwo (μ : Measure X) (f : X → X) (x : X) :
    ℝ≥0∞ :=
  (ENNReal.ofReal (Real.log 2))⁻¹ * brinKatokUpperEntropy μ f x

/-- Definitional unfolding of `PaperLib.MeasureTheory.brinKatokUpperEntropyBaseTwo`. -/
lemma brinKatokUpperEntropyBaseTwo_def (μ : Measure X) (f : X → X) (x : X) :
    brinKatokUpperEntropyBaseTwo μ f x =
      (ENNReal.ofReal (Real.log 2))⁻¹ * brinKatokUpperEntropy μ f x := rfl

/-- At every scale `ε` and point `x`, `brinKatokLowerScale μ f ε x ≤ brinKatokUpperScale μ f ε x`.
-/
theorem brinKatokLowerScale_le_upperScale (μ : Measure X) (f : X → X) (ε : ℝ) (x : X) :
    brinKatokLowerScale μ f ε x ≤ brinKatokUpperScale μ f ε x := liminf_le_limsup

/-- `PaperLib.MeasureTheory.brinKatokLowerScale` is antitone in the scale `ε`. -/
theorem brinKatokLowerScale_anti (μ : Measure X) (f : X → X) (x : X) :
    Antitone (fun ε : ℝ ↦ brinKatokLowerScale μ f ε x) := fun _ _ hε ↦
  liminf_le_liminf <| Eventually.of_forall fun _ ↦ ENNReal.div_le_div_right
    (negLogENNReal_anti (measure_mono (bowenBall_mono_radius hε))) _

/-- `PaperLib.MeasureTheory.brinKatokUpperScale` is antitone in the scale `ε`. -/
theorem brinKatokUpperScale_anti (μ : Measure X) (f : X → X) (x : X) :
    Antitone (fun ε : ℝ ↦ brinKatokUpperScale μ f ε x) := fun _ _ hε ↦
  limsup_le_limsup <| Eventually.of_forall fun _ ↦ ENNReal.div_le_div_right
    (negLogENNReal_anti (measure_mono (bowenBall_mono_radius hε))) _

/-- Pointwise inequality `brinKatokLowerEntropy μ f x ≤ brinKatokUpperEntropy μ f x`. -/
theorem brinKatokLowerEntropy_le_upperEntropy (μ : Measure X) (f : X → X) (x : X) :
    brinKatokLowerEntropy μ f x ≤ brinKatokUpperEntropy μ f x :=
  iSup₂_mono fun ε _ ↦ brinKatokLowerScale_le_upperScale μ f ε x

/-- Pointwise base-2 inequality `brinKatokLowerEntropyBaseTwo μ f x ≤
brinKatokUpperEntropyBaseTwo μ f x`. -/
theorem brinKatokLowerEntropyBaseTwo_le_upperEntropyBaseTwo (μ : Measure X) (f : X → X) (x : X) :
    brinKatokLowerEntropyBaseTwo μ f x ≤ brinKatokUpperEntropyBaseTwo μ f x :=
  mul_le_mul_right (brinKatokLowerEntropy_le_upperEntropy μ f x) _

/-- Right-limit characterization of `PaperLib.MeasureTheory.brinKatokLowerEntropy`. -/
theorem tendsto_brinKatokLowerScale (μ : Measure X) (f : X → X) (x : X) :
    Tendsto (fun ε : ℝ ↦ brinKatokLowerScale μ f ε x) (𝓝[>] 0)
      (𝓝 (brinKatokLowerEntropy μ f x)) := by
  simpa only [sSup_image, ← brinKatokLowerEntropy_def] using
    (brinKatokLowerScale_anti μ f x).tendsto_nhdsGT (0 : ℝ)

/-- Right-limit characterization of `PaperLib.MeasureTheory.brinKatokUpperEntropy`. -/
theorem tendsto_brinKatokUpperScale (μ : Measure X) (f : X → X) (x : X) :
    Tendsto (fun ε : ℝ ↦ brinKatokUpperScale μ f ε x) (𝓝[>] 0)
      (𝓝 (brinKatokUpperEntropy μ f x)) := by
  simpa only [sSup_image, ← brinKatokUpperEntropy_def] using
    (brinKatokUpperScale_anti μ f x).tendsto_nhdsGT (0 : ℝ)

private lemma iSup_Ioi_eq_iSup_inv_succ {g : ℝ → ℝ≥0∞} (hg : Antitone g) :
    (⨆ ε ∈ Set.Ioi (0 : ℝ), g ε) = ⨆ k : ℕ, g (1 / ((k : ℝ) + 1)) := by
  refine le_antisymm (iSup₂_le fun ε hε ↦ ?_) (iSup_le fun k ↦
    le_iSup₂ (f := fun ε (_ : ε ∈ Set.Ioi (0 : ℝ)) ↦ g ε) (1 / ((k : ℝ) + 1))
      (Set.mem_Ioi.mpr (by positivity)))
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  exact (hg hk.le).trans (le_iSup (fun m : ℕ ↦ g (1 / ((m : ℝ) + 1))) k)

/-- Countable-scale representation of `PaperLib.MeasureTheory.brinKatokLowerEntropy`. -/
lemma brinKatokLowerEntropy_eq_iSup_inv_succ (μ : Measure X) (f : X → X) (x : X) :
    brinKatokLowerEntropy μ f x = ⨆ k : ℕ, brinKatokLowerScale μ f (1 / ((k : ℝ) + 1)) x :=
  iSup_Ioi_eq_iSup_inv_succ (brinKatokLowerScale_anti μ f x)

/-- Countable-scale representation of `PaperLib.MeasureTheory.brinKatokUpperEntropy`. -/
lemma brinKatokUpperEntropy_eq_iSup_inv_succ (μ : Measure X) (f : X → X) (x : X) :
    brinKatokUpperEntropy μ f x = ⨆ k : ℕ, brinKatokUpperScale μ f (1 / ((k : ℝ) + 1)) x :=
  iSup_Ioi_eq_iSup_inv_succ (brinKatokUpperScale_anti μ f x)

/-- Under a continuous map `f : X → X`, the strict lower level set
`{x | c < μ (bowenBall f n x ε)}` of Bowen-ball measures is open. -/
theorem isOpen_setOf_lt_measure_bowenBall (μ : Measure X)
    {f : X → X} (hf : Continuous f) (n : ℕ) (ε : ℝ) (c : ℝ≥0∞) :
    IsOpen {x : X | c < μ (bowenBall f n x ε)} := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [bowenBall_zero]; by_cases hc : c < μ Set.univ <;> simp [hc]
  rcases le_or_gt ε 0 with hε0 | hε_pos
  · have hemp : ∀ x : X, bowenBall f n x ε = ∅ := fun x ↦ Set.eq_empty_of_forall_notMem fun y hy ↦
      by linarith [mem_bowenBall_iff.mp hy 0 hn, dist_nonneg (x := f^[0] y) (y := f^[0] x)]
    simp [hemp]
  rw [Metric.isOpen_iff]; intro x₀ hx₀
  let B : ℕ → Set X := fun m ↦ bowenBall f n x₀ (ε - 1 / ((m : ℝ) + 1))
  have hB_mono : Monotone B := fun m₁ m₂ hm ↦ bowenBall_mono_radius (by
    have h1 : (1 : ℝ) / ((m₂ : ℝ) + 1) ≤ 1 / ((m₁ : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by gcongr)
    linarith)
  have hB_union : (⋃ m : ℕ, B m) = bowenBall f n x₀ ε := by
    refine Set.Subset.antisymm (Set.iUnion_subset fun m ↦ bowenBall_mono_radius (by
      have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      linarith)) fun y hy ↦ ?_
    let M : ℝ := (Finset.univ : Finset (Fin n)).sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      fun k ↦ dist (f^[k.val] y) (f^[k.val] x₀)
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr
      ((Finset.sup'_lt_iff _).mpr fun k _ ↦ mem_bowenBall_iff.mp hy k.val k.isLt : M < ε))
    refine Set.mem_iUnion.mpr ⟨m, fun k hk ↦ ?_⟩
    have hle : dist (f^[k] y) (f^[k] x₀) ≤ M :=
      Finset.le_sup' (fun j : Fin n ↦ dist (f^[j.val] y) (f^[j.val] x₀)) (Finset.mem_univ ⟨k, hk⟩)
    linarith
  obtain ⟨m, hm⟩ :=
    ((hB_union ▸ tendsto_measure_iUnion_atTop hB_mono).eventually (lt_mem_nhds hx₀)).exists
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.eventually_nhds_iff.mp (eventually_all.mpr fun k : Fin n ↦
    (hf.iterate k.val).continuousAt.eventually
      (Metric.ball_mem_nhds _ (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1))))
  refine ⟨δ, hδ_pos, fun x hx ↦ lt_of_lt_of_le hm (measure_mono fun y hy k hk ↦ ?_)⟩
  have h2 : dist (f^[k] x₀) (f^[k] x) < 1 / ((m : ℝ) + 1) := by
    rw [dist_comm]; exact hδ_sub hx ⟨k, hk⟩
  linarith [mem_bowenBall_iff.mp hy k hk, dist_triangle (f^[k] y) (f^[k] x₀) (f^[k] x)]

/-- For the identity map `id : X → X`, if `μ` assigns positive measure to every open
ball around `x`, then `brinKatokUpperEntropy μ id x = 0`. -/
theorem brinKatokUpperEntropy_id_eq_zero_of_ball_pos {μ : Measure X}
    {x : X} (hpos : ∀ ε > 0, 0 < μ (Metric.ball x ε)) :
    brinKatokUpperEntropy μ id x = 0 := by
  rw [brinKatokUpperEntropy_def]; refine le_antisymm (iSup₂_le fun ε hε ↦ ?_) bot_le
  have hne_top : negLogENNReal (μ (Metric.ball x ε)) ≠ ⊤ :=
    mt negLogENNReal_eq_top_iff.mp (hpos ε hε).ne'
  have ht0 : Tendsto (fun n : ℕ ↦
      ENNReal.ofReal ((negLogENNReal (μ (Metric.ball x ε))).toReal / (n : ℝ))) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  have hlim : Tendsto (fun n : ℕ ↦ negLogENNReal (μ (Metric.ball x ε)) / (n : ℝ≥0∞))
      atTop (𝓝 0) := by
    refine ht0.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    dsimp only; rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hn),
      ENNReal.ofReal_toReal hne_top, ENNReal.ofReal_natCast]
  have hev : (fun n : ℕ ↦ negLogENNReal (μ (bowenBall id n x ε)) / (n : ℝ≥0∞)) =ᶠ[atTop]
      fun n : ℕ ↦ negLogENNReal (μ (Metric.ball x ε)) / (n : ℝ≥0∞) :=
    (eventually_ge_atTop 1).mono fun n hn ↦ by
      have hb : bowenBall id n x ε = Metric.ball x ε := by
        ext y; simp only [mem_bowenBall_iff, Function.iterate_id, id_eq, Metric.mem_ball]
        exact ⟨fun h ↦ h 0 hn, fun h _ _ ↦ h⟩
      dsimp only; rw [hb]
  rw [brinKatokUpperScale_def, limsup_congr hev, hlim.limsup_eq]

/-- Base identity zero-entropy corollary for `brinKatokLowerEntropy`. -/
theorem brinKatokLowerEntropy_id_eq_zero_of_ball_pos {μ : Measure X}
    {x : X} (hpos : ∀ ε > 0, 0 < μ (Metric.ball x ε)) :
    brinKatokLowerEntropy μ id x = 0 :=
  le_antisymm ((brinKatokLowerEntropy_le_upperEntropy μ id x).trans_eq
    (brinKatokUpperEntropy_id_eq_zero_of_ball_pos hpos)) bot_le

end BrinKatokDefs

/-! ### Section 3: Brin–Katok Upper Bound via Small-Diameter Partitions and SMB -/

section UpperBound

private lemma exists_atom_mem_parts {X : Type*} (P : Finpartition (Set.univ : Set X)) (x : X) :
    ∃ A ∈ P.parts, x ∈ A := by
  have hsup : (⋃ A ∈ P.parts, A) = Set.univ := by
    simpa [Finset.sup_id_set_eq_sUnion] using P.sup_parts
  obtain ⟨A, hA, hxA⟩ := Set.mem_iUnion₂.mp (hsup.symm ▸ Set.mem_univ x)
  exact ⟨A, hA, hxA⟩

section DiamPartition

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- **Brin–Katok upper scale bound by small-diameter partitions**: if every atom of a finite
measurable partition `P` has pairwise point distances `< ε`, then for any ergodic probability
system `(f, μ)`, `brinKatokUpperScale μ f ε x ≤ ENNReal.ofReal (dynamicalPartitionEntropy f μ P)`
for `μ`-almost every `x`. -/
theorem brinKatokUpperScale_ae_le_dynamicalPartitionEntropy_of_diam_lt
    {μ : Measure X} [IsProbabilityMeasure μ] {f : X → X} (hErg : Ergodic f μ)
    {P : Finpartition (Set.univ : Set X)} (hP : ∀ A ∈ P.parts, MeasurableSet A)
    {ε : ℝ} (hdiam : ∀ C ∈ P.parts, ∀ x ∈ C, ∀ y ∈ C, dist x y < ε) :
    ∀ᵐ x ∂μ, brinKatokUpperScale μ f ε x ≤ ENNReal.ofReal (dynamicalPartitionEntropy f μ P) := by
  let Z : Set X := ⋃ (n : ℕ), ⋃ A ∈ (P.dynamicalRefinement f n).parts.filter (fun A ↦ μ A = 0), A
  have hZ0 : μ Z = 0 := measure_iUnion_null fun n ↦
    (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun A hA ↦ (Finset.mem_filter.mp hA).2
  have hnotZ : ∀ᵐ x ∂μ, x ∉ Z := by rw [ae_iff]; simpa using hZ0
  filter_upwards [hErg.ae_tendsto_infoFun_dynamicalRefinement_div hP, hnotZ] with x hx_smb hxZ
  have hle_ev : (fun n : ℕ ↦ negLogENNReal (μ (bowenBall f n x ε)) / (n : ℝ≥0∞)) ≤ᶠ[atTop]
      fun n : ℕ ↦ ENNReal.ofReal ((1 / (n : ℝ)) * infoFun μ (P.dynamicalRefinement f n) x) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨A, hA, hxA⟩ := exists_atom_mem_parts (P.dynamicalRefinement f n) x
    have hA_sub : A ⊆ bowenBall f n x ε := fun y hy k hk ↦ by
      obtain ⟨C, hC, hAC⟩ := exists_subset_preimage_of_mem_dynamicalRefinement hk hA
      exact hdiam C hC _ (hAC hy) _ (hAC hxA)
    have hμA_ne : μ A ≠ 0 := fun h0 ↦
      hxZ (Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion₂.mpr ⟨A, Finset.mem_filter.mpr ⟨hA, h0⟩, hxA⟩⟩)
    calc negLogENNReal (μ (bowenBall f n x ε)) / (n : ℝ≥0∞)
        ≤ negLogENNReal (μ A) / (n : ℝ≥0∞) :=
          ENNReal.div_le_div_right (negLogENNReal_anti (measure_mono hA_sub)) _
      _ = ENNReal.ofReal (infoFun μ (P.dynamicalRefinement f n) x) / (n : ℝ≥0∞) := by
          rw [negLogENNReal_of_ne_zero hμA_ne, infoFun_apply_of_mem μ hA hxA]; rfl
      _ = ENNReal.ofReal ((1 / (n : ℝ)) * infoFun μ (P.dynamicalRefinement f n) x) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hn),
            one_div, inv_mul_eq_div]
  exact (limsup_le_limsup hle_ev).trans_eq (ENNReal.tendsto_ofReal hx_smb).limsup_eq

end DiamPartition

section CompactUpper

variable {X : Type*} [PseudoMetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

private lemma exists_finpartition_diam_lt (ε : ℝ) (hε : 0 < ε) :
    ∃ P : Finpartition (Set.univ : Set X),
      (∀ A ∈ P.parts, MeasurableSet A) ∧ (∀ A ∈ P.parts, ∀ x ∈ A, ∀ y ∈ A, dist x y < ε) := by
  classical
  obtain ⟨t, ht_fin, ht_cov⟩ :=
    Metric.totallyBounded_iff.mp (isCompact_univ (X := X)).totallyBounded (ε / 3) (by positivity)
  let s : Finset X := ht_fin.toFinset
  let e : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let B : Fin s.card → Set X := fun r ↦ Metric.ball (e r).val (ε / 3)
  let D : Fin s.card → Set X := fun r ↦ B r \ ⋃ (j : Fin s.card) (_ : j < r), B j
  have hD_disj : Pairwise (Disjoint on D) := fun r₁ r₂ hne ↦ by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₂.2 (Set.mem_iUnion₂.mpr ⟨r₁, hlt, hx₁.1⟩)
    · exact Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₁.2 (Set.mem_iUnion₂.mpr ⟨r₂, hgt, hx₂.1⟩)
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
  refine ⟨Finpartition.ofErase (Finset.univ.image D)
    (Finset.supIndep_iff_pairwiseDisjoint.mpr fun _ hu _ hv huv ↦ by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
      exact hD_disj fun h ↦ huv (congrArg D h))
    (by rw [Finset.sup_id_set_eq_sUnion, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.sUnion_range, hD_univ]), fun A hA ↦ ?_, fun A hA x hx y hy ↦ ?_⟩
  · obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hA).2
    exact Metric.isOpen_ball.measurableSet.diff
      (MeasurableSet.biUnion (Set.to_countable _) fun _ _ ↦ Metric.isOpen_ball.measurableSet)
  · obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hA).2
    have hyB : dist (e r).val y < ε / 3 := dist_comm y _ ▸ Metric.mem_ball.mp hy.1
    linarith [Metric.mem_ball.mp hx.1, dist_triangle x (e r).val y]

/-- **Brin–Katok fixed-scale upper bound**: for any `ε > 0` and ergodic Borel probability system
`(f, μ)` on a compact pseudometric space,
`brinKatokUpperScale μ f ε x ≤ kolmogorovSinaiEntropy f μ` for `μ`-almost every `x`. -/
theorem brinKatokUpperScale_ae_le_kolmogorovSinaiEntropy
    {μ : Measure X} [IsProbabilityMeasure μ] {f : X → X} (hErg : Ergodic f μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ x ∂μ, brinKatokUpperScale μ f ε x ≤ kolmogorovSinaiEntropy f μ := by
  obtain ⟨P, hP_meas, hP_diam⟩ := exists_finpartition_diam_lt (X := X) ε hε
  filter_upwards [brinKatokUpperScale_ae_le_dynamicalPartitionEntropy_of_diam_lt
    hErg hP_meas hP_diam] with x hx
  exact hx.trans (le_iSup₂ (f := fun (Q : Finpartition (Set.univ : Set X))
    (_ : ∀ A ∈ Q.parts, MeasurableSet A) ↦ ENNReal.ofReal (dynamicalPartitionEntropy f μ Q))
    P hP_meas)

/-- **Brin–Katok upper local entropy bound**: on a compact pseudometric Borel space, for any ergodic
probability system `(f, μ)`, `brinKatokUpperEntropy μ f x ≤ kolmogorovSinaiEntropy f μ` for
`μ`-almost every `x`. -/
theorem brinKatokUpperEntropy_ae_le_kolmogorovSinaiEntropy
    {μ : Measure X} [IsProbabilityMeasure μ] {f : X → X} (hErg : Ergodic f μ) :
    ∀ᵐ x ∂μ, brinKatokUpperEntropy μ f x ≤ kolmogorovSinaiEntropy f μ := by
  have hall : ∀ᵐ x ∂μ, ∀ k : ℕ,
      brinKatokUpperScale μ f (1 / ((k : ℝ) + 1)) x ≤ kolmogorovSinaiEntropy f μ :=
    ae_all_iff.mpr fun k ↦ brinKatokUpperScale_ae_le_kolmogorovSinaiEntropy hErg (by positivity)
  filter_upwards [hall] with x hx
  rw [brinKatokUpperEntropy_eq_iSup_inv_succ]
  exact iSup_le hx

end CompactUpper

end UpperBound

/-! ### Section 4: Null-Frontier Partition Approximation and Boundary Neighborhoods -/

section NullFrontierAndBoundary

private lemma eq_of_forall_subset_preimage_dynRef {X : Type*} {P : Finpartition (Set.univ : Set X)}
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
        exact (by_contra fun h ↦ Set.disjoint_left.mp (P.disjoint hC₁ hC h) hx₁C
          (h1C ⟨hx₁C, hx₁D⟩)).trans (by_contra fun h ↦ Set.disjoint_left.mp (P.disjoint hC₂ hC h)
            hx₂C (h2C ⟨hx₂C, hx₂D⟩)).symm
      have hB_eq : B₁ = B₂ := eq_of_forall_subset_preimage_dynRef n hB₁ hB₂ fun k hk ↦ by
        obtain ⟨C, hC, h1C, h2C⟩ := hall (k + 1) (Nat.succ_lt_succ hk)
        obtain ⟨E₁, hE₁, hBE₁⟩ := exists_subset_preimage_of_mem_dynamicalRefinement hk hB₁
        obtain ⟨E₂, hE₂, hBE₂⟩ := exists_subset_preimage_of_mem_dynamicalRefinement hk hB₂
        have he1 : E₁ = C := by_contra fun h ↦ Set.disjoint_left.mp (P.disjoint hE₁ hC h)
          (hBE₁ hx₁D) (by simpa [Function.iterate_succ_apply] using h1C ⟨hx₁C, hx₁D⟩)
        have he2 : E₂ = C := by_contra fun h ↦ Set.disjoint_left.mp (P.disjoint hE₂ hC h)
          (hBE₂ hx₂D) (by simpa [Function.iterate_succ_apply] using h2C ⟨hx₂C, hx₂D⟩)
        exact ⟨C, hC, he1 ▸ hBE₁, he2 ▸ hBE₂⟩
      rw [hC_eq, hB_eq]

private lemma condPartitionEntropy_le_bound_of_approx {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    {P Q : Finpartition (Set.univ : Set X)} (hP : ∀ A ∈ P.parts, MeasurableSet A)
    (hQ : ∀ B ∈ Q.parts, MeasurableSet B) {Bad : Set X} (hBad_meas : MeasurableSet Bad)
    (hcov : ∀ B ∈ (Q ⊓ Finpartition.splitPartition Set.univ Bad).parts,
      (∃ A ∈ P.parts, B ⊆ A) ∨ B ⊆ Bad) :
    condPartitionEntropy μ P Q ≤
      μ.real Bad * (Real.log P.parts.card + 1) + 2 * Real.sqrt (μ.real Bad) := by
  let PBad : Finpartition (Set.univ : Set X) := Finpartition.splitPartition Set.univ Bad
  have hPBad_parts : PBad.parts = ({Bad, Badᶜ} : Finset (Set X)).erase ∅ := by
    rw [Finpartition.parts_splitPartition, Set.univ_inter, ← Set.compl_eq_univ_sdiff,
      Set.bot_eq_empty]
  have hPBad_meas : ∀ E ∈ PBad.parts, MeasurableSet E := fun _ ↦
    Finpartition.measurableSet_of_mem_splitPartition MeasurableSet.univ hBad_meas
  have hQPBad_meas : ∀ B ∈ (Q ⊓ PBad).parts, MeasurableSet B := fun _ ↦
    Finpartition.measurableSet_of_mem_inf hQ hPBad_meas
  have hcond_chain : condPartitionEntropy μ P Q ≤
      condPartitionEntropy μ P (Q ⊓ PBad) + condPartitionEntropy μ PBad Q := by
    have h1 : partitionEntropy μ (P ⊓ Q) ≤ partitionEntropy μ (P ⊓ (Q ⊓ PBad)) :=
      partitionEntropy_anti (fun _ ↦ Finpartition.measurableSet_of_mem_inf hP hQPBad_meas)
        (inf_le_inf_left P inf_le_left)
    rw [condPartitionEntropy_def, condPartitionEntropy_def, condPartitionEntropy_def,
      inf_comm PBad Q]; linarith
  have h1_le := condPartitionEntropy_le_measureReal_mul_log_card (μ := μ) hP hQPBad_meas hcov
  have h2_le := condPartitionEntropy_le_partitionEntropy (μ := μ) hPBad_meas hQ
  have hH_PBad : partitionEntropy μ PBad ≤
      Real.negMulLog (μ.real Bad) + Real.negMulLog (1 - μ.real Bad) := by
    rw [partitionEntropy_def]
    have hsub : PBad.parts ⊆ ({Bad, Badᶜ} : Finset (Set X)) :=
      hPBad_parts ▸ Finset.erase_subset ∅ ({Bad, Badᶜ} : Finset (Set X))
    have hne : Bad ≠ Badᶜ := fun heq ↦ by
      by_cases hE : Nonempty X
      · obtain ⟨x₀⟩ := hE
        have h1 : (x₀ ∈ Bad) = (x₀ ∈ Badᶜ) := congrArg (x₀ ∈ ·) heq
        simp [Set.mem_compl_iff] at h1
      · rw [not_nonempty_iff] at hE
        have h1 := measure_univ (μ := μ)
        rw [Set.eq_empty_of_isEmpty (Set.univ : Set X), measure_empty] at h1; exact zero_ne_one h1
    calc ∑ A ∈ PBad.parts, Real.negMulLog (μ.real A)
        ≤ ∑ A ∈ ({Bad, Badᶜ} : Finset (Set X)), Real.negMulLog (μ.real A) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun A _ _ ↦ Real.negMulLog_nonneg
            measureReal_nonneg ((measureReal_mono (Set.subset_univ A) (μ := μ)).trans_eq
              probReal_univ)
      _ = Real.negMulLog (μ.real Bad) + Real.negMulLog (1 - μ.real Bad) := by
          rw [Finset.sum_pair hne, probReal_compl_eq_one_sub hBad_meas]
  have hBad_1 : Real.negMulLog (1 - μ.real Bad) ≤ μ.real Bad := by
    linarith [Real.negMulLog_le_one_sub_self (x := 1 - μ.real Bad)
      (by linarith [(measureReal_mono (Set.subset_univ Bad) (μ := μ)).trans_eq probReal_univ])]
  have hBad_0 : Real.negMulLog (μ.real Bad) ≤ 2 * Real.sqrt (μ.real Bad) := by
    rcases (measureReal_nonneg : 0 ≤ μ.real Bad).eq_or_lt with h0 | hx_pos
    · rw [← h0, Real.negMulLog_zero, Real.sqrt_zero, mul_zero]
    · set x := μ.real Bad
      have hlog : Real.log (x⁻¹) = 2 * Real.log (Real.sqrt x)⁻¹ := by
        rw [Real.log_inv, Real.log_inv, Real.log_sqrt measureReal_nonneg]; ring
      have hle := (Real.log_le_sub_one_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hx_pos))).trans
        (by linarith : (Real.sqrt x)⁻¹ - 1 ≤ (Real.sqrt x)⁻¹)
      rw [Real.negMulLog, neg_mul_comm, ← Real.log_inv, hlog]
      calc x * (2 * Real.log (Real.sqrt x)⁻¹) ≤ x * (2 * (Real.sqrt x)⁻¹) :=
            mul_le_mul_of_nonneg_left (by linarith) measureReal_nonneg
        _ = 2 * Real.sqrt x := by rw [← mul_assoc, mul_comm x 2, mul_assoc, ← div_eq_mul_inv,
            Real.div_sqrt]
  linarith

variable {X : Type*} [MetricSpace X]

private lemma exists_pairwise_dist_ge_of_compact {ι : Type*} [Finite ι] (K : ι → Set X)
    (hK_comp : ∀ i, IsCompact (K i)) (hK_disj : Pairwise (Disjoint on K)) :
    ∃ δ₀ > (0 : ℝ), ∀ i j, i ≠ j → ∀ x ∈ K i, ∀ y ∈ K j, δ₀ ≤ dist x y := by
  classical
  have _ := Fintype.ofFinite ι
  have hsep : ∀ p : {p : ι × ι // p.1 ≠ p.2},
      ∃ d > (0 : ℝ), ∀ x ∈ K p.val.1, ∀ y ∈ K p.val.2, d ≤ dist x y := by
    rintro ⟨⟨i, j⟩, hij⟩
    obtain ⟨r, hr, hr_sub⟩ := (hK_comp i).exists_thickening_subset_open
      (hK_comp j).isClosed.isOpen_compl (hK_disj hij).subset_compl_right
    exact ⟨r, hr, fun x hx y hy ↦ by_contra fun hlt ↦
      hr_sub (Metric.mem_thickening_iff.mpr ⟨x, hx, by rwa [dist_comm, ← not_le]⟩) hy⟩
  let pairs := (Finset.univ : Finset (ι × ι)).filter fun p ↦ p.1 ≠ p.2
  by_cases hne : pairs.Nonempty
  · choose d hd_pos hd_le using hsep
    let d' : pairs → ℝ := fun p ↦ d ⟨p.val, (Finset.mem_filter.mp p.property).2⟩
    refine ⟨pairs.attach.inf' (Finset.attach_nonempty_iff.mpr hne) d',
      (Finset.lt_inf'_iff _).mpr fun p _ ↦ hd_pos _, fun i j hij x hx y hy ↦ ?_⟩
    exact (Finset.inf'_le d' (Finset.mem_attach _ ⟨(i, j),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩)).trans (hd_le ⟨(i, j), hij⟩ x hx y hy)
  · refine ⟨1, zero_lt_one, fun i j hij _ _ _ _ ↦ absurd ⟨(i, j),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩ hne⟩

/-- **Null-frontier partition approximation**: on a compact metric Borel probability space `(X, μ)`
with measure-preserving `f : X → X`, any finite measurable partition `P` can be approximated within
`η > 0` by a finite measurable partition `Q` whose parts all have `μ`-null frontier, satisfying
`dynamicalPartitionEntropy f μ P - η ≤ dynamicalPartitionEntropy f μ Q`. -/
theorem exists_null_frontier_approx_finpartition [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {f : X → X} (hf : MeasurePreserving f μ μ)
    {P : Finpartition (Set.univ : Set X)} (hP : ∀ A ∈ P.parts, MeasurableSet A)
    {η : ℝ} (hη : 0 < η) :
    ∃ Q : Finpartition (Set.univ : Set X),
      (∀ C ∈ Q.parts, MeasurableSet C) ∧ (∀ C ∈ Q.parts, μ (frontier C) = 0) ∧
      dynamicalPartitionEntropy f μ P - η ≤ dynamicalPartitionEntropy f μ Q := by
  classical
  have huniv_ne : (Set.univ : Set X) ≠ ⊥ := fun h0 ↦ by
    have h1 := measure_univ (μ := μ); rw [h0, Set.bot_eq_empty, measure_empty] at h1
    exact zero_ne_one h1
  let p : ℕ := P.parts.card
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (P.parts_nonempty huniv_ne).card_pos
  let δ : ℝ := min (η / (2 * (Real.log (p : ℝ) + 1))) ((η / 4) ^ 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  choose K hKA hK_comp hK_diff using fun A : P.parts ↦
    (hP A.val A.property).exists_isCompact_sdiff_lt (measure_ne_top μ A.val)
      (ENNReal.ofReal_pos.mpr (div_pos hδ_pos hp_pos)).ne'
  obtain ⟨δ₀, hδ₀_pos, hδ₀_le⟩ := exists_pairwise_dist_ge_of_compact K hK_comp
    fun A₁ A₂ hne ↦ (P.disjoint A₁.property A₂.property (Subtype.coe_ne_coe.mpr hne)).mono
        (hKA A₁) (hKA A₂)
  have hr_ex : ∀ A : P.parts,
      ∃ r ∈ Set.Ioo (δ₀ / 4) (δ₀ / 3), μ (frontier (Metric.thickening r (K A))) = 0 :=
    fun A ↦ exists_null_frontier_thickening μ (K A) (by linarith)
  let U : P.parts → Set X := fun A ↦ Metric.thickening (hr_ex A).choose (K A)
  have hU_fr : ∀ A : P.parts, μ (frontier (U A)) = 0 := fun A ↦ (hr_ex A).choose_spec.2
  have hKU_sub : ∀ A : P.parts, K A ⊆ U A := fun A ↦
    Metric.self_subset_thickening (by linarith [(hr_ex A).choose_spec.1.1]) _
  have hU_disj : Pairwise (Disjoint on U) := fun A₁ A₂ hne ↦
    Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ by
      obtain ⟨x, hx, hzx⟩ := Metric.mem_thickening_iff.mp hz₁
      obtain ⟨y, hy, hzy⟩ := Metric.mem_thickening_iff.mp hz₂
      have htri := dist_triangle x z y; rw [dist_comm x z] at htri
      linarith [hzx.trans (hr_ex A₁).choose_spec.1.2, hzy.trans (hr_ex A₂).choose_spec.1.2,
        hδ₀_le A₁ A₂ hne x hx y hy]
  let U₀ : Set X := (⋃ A : P.parts, U A)ᶜ
  have hU₀_fr : μ (frontier U₀) = 0 := by
    have hsub : frontier U₀ ⊆ ⋃ A ∈ (Finset.univ : Finset P.parts), frontier (U A) := by
      dsimp only [U₀]; rw [frontier_compl, show (⋃ A : P.parts, U A) =
        ⋃ A ∈ (Finset.univ : Finset P.parts), U A by simp]
      exact Finset.frontier_biUnion_subset _ U
    exact le_antisymm (((measure_mono hsub).trans (measure_biUnion_finset_le _ _)).trans_eq
      (by simp [hU_fr])) zero_le
  let Φ : Option P.parts → Set X := Option.elim' U₀ U
  have hΦ_disj : Pairwise (Disjoint on Φ) := by
    rintro (none | A₁) (none | A₂) hne
    · exact absurd rfl hne
    · exact Set.disjoint_left.mpr fun _ hx₀ hxU ↦ hx₀ (Set.mem_iUnion.mpr ⟨A₂, hxU⟩)
    · exact Set.disjoint_right.mpr fun _ hx₀ hxU ↦ hx₀ (Set.mem_iUnion.mpr ⟨A₁, hxU⟩)
    · exact hU_disj fun h ↦ hne (congrArg some h)
  let Q : Finpartition (Set.univ : Set X) := Finpartition.ofErase
    ((Finset.univ : Finset (Option P.parts)).image Φ)
    (Finset.supIndep_iff_pairwiseDisjoint.mpr fun _ h₁ _ h₂ hne ↦ by
      obtain ⟨i₁, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp h₁)
      obtain ⟨i₂, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp h₂)
      exact hΦ_disj fun h ↦ hne (congrArg Φ h))
    (by
      ext x; simp only [Finset.sup_id_set_eq_sUnion, Set.mem_sUnion, Finset.mem_coe,
        Finset.mem_image, Finset.mem_univ, true_and, Set.mem_univ, iff_true]
      by_cases hx : x ∈ ⋃ A : P.parts, U A
      · obtain ⟨A, hxU⟩ := Set.mem_iUnion.mp hx; exact ⟨U A, ⟨some A, rfl⟩, hxU⟩
      · exact ⟨U₀, ⟨none, rfl⟩, hx⟩)
  have hQ_meas : ∀ C ∈ Q.parts, MeasurableSet C := fun C hC ↦ by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hC)
    rcases i with none | A
    · exact (isOpen_iUnion fun _ ↦ Metric.isOpen_thickening).isClosed_compl.measurableSet
    · exact Metric.isOpen_thickening.measurableSet
  have hQ_fr : ∀ C ∈ Q.parts, μ (frontier C) = 0 := fun C hC ↦ by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hC)
    rcases i with none | A; exacts [hU₀_fr, hU_fr A]
  let Bad : Set X := ⋃ A : P.parts, A.val \ K A
  have hBad_meas : MeasurableSet Bad :=
    MeasurableSet.iUnion fun A ↦ (hP A.val A.property).diff (hK_comp A).isClosed.measurableSet
  have hBad_le : μ.real Bad ≤ δ := by
    have hsub_u : Bad = ⋃ A ∈ (Finset.univ : Finset P.parts), A.val \ K A := by simp [Bad]
    calc μ.real Bad ≤ ∑ A : P.parts, μ.real (A.val \ K A) := by
          rw [hsub_u]; exact measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _A : P.parts, (δ / p) := Finset.sum_le_sum fun A _ ↦ by
          rw [measureReal_def]; simpa [ENNReal.toReal_ofReal (div_pos hδ_pos hp_pos).le] using
            ENNReal.toReal_mono ENNReal.ofReal_ne_top (hK_diff A).le
      _ = δ := by simp [p, mul_div_cancel₀ _ hp_pos.ne']
  have hcov : ∀ E ∈ (Q ⊓ Finpartition.splitPartition Set.univ Bad).parts,
      (∃ A ∈ P.parts, E ⊆ A) ∨ E ⊆ Bad := by
    intro E hE
    obtain ⟨D, hD, hED⟩ := (inf_le_left : Q ⊓ Finpartition.splitPartition Set.univ Bad ≤ Q) hE
    obtain ⟨B, hB, hEB⟩ := (inf_le_right : Q ⊓ Finpartition.splitPartition Set.univ Bad ≤
      Finpartition.splitPartition Set.univ Bad) hE
    rw [Finpartition.parts_splitPartition, Set.univ_inter, ← Set.compl_eq_univ_sdiff,
      Set.bot_eq_empty] at hB
    rcases Finset.mem_insert.mp (Finset.mem_of_mem_erase hB) with rfl | hB'
    · exact Or.inr hEB
    · have hsub_K : E ⊆ ⋃ A : P.parts, K A := fun x hx ↦ by
        obtain ⟨A, hA, hxA⟩ := exists_atom_mem_parts P x
        exact Set.mem_iUnion.mpr ⟨⟨A, hA⟩, by_contra fun hn ↦
          ((Finset.mem_singleton.mp hB') ▸ hEB hx) (Set.mem_iUnion.mpr ⟨⟨A, hA⟩, hxA, hn⟩)⟩
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hD)
      rcases i with none | A
      · exfalso
        obtain ⟨x, hxE⟩ := Set.ne_empty_iff_nonempty.mp
          ((Q ⊓ Finpartition.splitPartition Set.univ Bad).ne_bot hE)
        obtain ⟨A, hxK⟩ := Set.mem_iUnion.mp (hsub_K hxE)
        exact (hED hxE) (Set.mem_iUnion.mpr ⟨A, hKU_sub A hxK⟩)
      · left; refine ⟨A.val, A.property, fun x hxE ↦ ?_⟩
        obtain ⟨A', hxK'⟩ := Set.mem_iUnion.mp (hsub_K hxE)
        have hAA' : A = A' := by_contra fun hne ↦
          Set.disjoint_left.mp (hU_disj hne) (hED hxE) (hKU_sub A' hxK')
        exact hKA A (hAA' ▸ hxK')
  have h1 := condPartitionEntropy_le_bound_of_approx (μ := μ) hP hQ_meas hBad_meas hcov
  have h2 : μ.real Bad * (Real.log (p : ℝ) + 1) ≤ η / 2 := by
    calc μ.real Bad * (Real.log (p : ℝ) + 1)
        ≤ δ * (Real.log (p : ℝ) + 1) := mul_le_mul_of_nonneg_right hBad_le (by positivity)
      _ ≤ η / (2 * (Real.log (p : ℝ) + 1)) * (Real.log (p : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      _ = η / 2 := by field_simp [(by positivity : (0 : ℝ) < Real.log (p : ℝ) + 1).ne']
  have h3 : 2 * Real.sqrt (μ.real Bad) ≤ η / 2 := by
    have hsq := (Real.sqrt_le_sqrt (hBad_le.trans (min_le_right _ _))).trans_eq
      (Real.sqrt_sq (by positivity))
    linarith
  have hdyn := hf.dynamicalPartitionEntropy_le_add (μ := μ) hQ_meas hP
  exact ⟨Q, hQ_meas, hQ_fr, by linarith⟩

private def boundaryNbhd (Q : Finpartition (Set.univ : Set X)) (ε : ℝ) : Set X :=
  ⋃ C ∈ Q.parts, C ∩ Metric.cthickening ε Cᶜ

private lemma measurableSet_boundaryNbhd [MeasurableSpace X] [OpensMeasurableSpace X]
    {Q : Finpartition (Set.univ : Set X)} (hQ : ∀ C ∈ Q.parts, MeasurableSet C) (ε : ℝ) :
    MeasurableSet (boundaryNbhd Q ε) :=
  Finset.measurableSet_biUnion _ fun C hC ↦
    (hQ C hC).inter Metric.isClosed_cthickening.measurableSet

private lemma boundaryNbhd_mono (Q : Finpartition (Set.univ : Set X)) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    boundaryNbhd Q ε₁ ⊆ boundaryNbhd Q ε₂ :=
  Set.iUnion₂_mono fun C _ ↦ Set.inter_subset_inter_right _ (Metric.cthickening_mono hε Cᶜ)

private lemma mem_part_of_notMem_boundaryNbhd_of_dist_lt {Q : Finpartition (Set.univ : Set X)}
    {ε : ℝ} {x y : X} (hx : x ∉ boundaryNbhd Q ε) {C : Set X} (hC : C ∈ Q.parts) (hxC : x ∈ C)
    (hdist : dist y x < ε) : y ∈ C := by
  have hx_not : x ∉ Metric.cthickening ε Cᶜ := fun hct ↦
    hx (Set.mem_iUnion₂.mpr ⟨C, hC, hxC, hct⟩)
  rw [Metric.mem_cthickening_iff, not_le] at hx_not
  by_contra hyC
  have hed : edist x y < ENNReal.ofReal ε := by
    rw [edist_dist, dist_comm]
    exact (ENNReal.ofReal_lt_ofReal_iff (dist_nonneg.trans_lt hdist)).mpr hdist
  exact ((Metric.infEDist_le_edist_of_mem hyC).trans_lt hed).not_gt hx_not

private lemma tendsto_measureReal_boundaryNbhd_zero [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {Q : Finpartition (Set.univ : Set X)}
    (hQ : ∀ C ∈ Q.parts, MeasurableSet C) (hfr : ∀ C ∈ Q.parts, μ (frontier C) = 0) :
    Tendsto (fun ε : ℝ ↦ μ.real (boundaryNbhd Q ε)) (𝓝[>] 0) (𝓝 0) := by
  have hpart_lim : ∀ C ∈ Q.parts,
      Tendsto (fun k : ℕ ↦ μ (C ∩ Metric.cthickening (1 / ((k : ℝ) + 1)) Cᶜ)) atTop (𝓝 0) := by
    intro C hC
    have hanti : Antitone (fun k : ℕ ↦ C ∩ Metric.cthickening (1 / ((k : ℝ) + 1)) Cᶜ) :=
      fun _ _ _ ↦ Set.inter_subset_inter_right _ (Metric.cthickening_mono
        (one_div_le_one_div_of_le (by positivity) (by gcongr)) Cᶜ)
    have hinter : (⋂ k : ℕ, C ∩ Metric.cthickening (1 / ((k : ℝ) + 1)) Cᶜ) = C ∩ closure Cᶜ := by
      rw [← Set.inter_iInter]; congr 1
      refine Eq.symm <| (Metric.closure_eq_iInter_cthickening' Cᶜ
        (Set.range fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) fun δ hδ ↦ ?_).trans ?_
      · obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
        exact ⟨1 / ((k : ℝ) + 1), Set.mem_range_self k, by positivity, hk.le⟩
      · rw [Set.biInter_range]
    have hsub : C ∩ closure Cᶜ ⊆ frontier C := by
      rw [frontier_eq_closure_inter_closure]; exact Set.inter_subset_inter_left _ subset_closure
    have hzero : μ (⋂ k : ℕ, C ∩ Metric.cthickening (1 / ((k : ℝ) + 1)) Cᶜ) = 0 := by
      rw [hinter]; exact le_antisymm ((measure_mono hsub).trans_eq (hfr C hC)) zero_le
    simpa only [Function.comp_def, hzero] using tendsto_measure_iInter_atTop
      (fun _ ↦ ((hQ C hC).inter Metric.isClosed_cthickening.measurableSet).nullMeasurableSet)
      hanti ⟨0, measure_ne_top μ _⟩
  rw [Metric.tendsto_nhdsWithin_nhds]; intro δ hδ
  have hsum_lim : Tendsto (fun k : ℕ ↦
      ∑ C ∈ Q.parts, μ (C ∩ Metric.cthickening (1 / ((k : ℝ) + 1)) Cᶜ)) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Q.parts fun C hC ↦ hpart_lim C hC
  obtain ⟨k, hk⟩ := (hsum_lim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hδ))).exists
  refine ⟨1 / ((k : ℝ) + 1), by positivity, fun {ε} hε hdist ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hε_lt : ε < 1 / ((k : ℝ) + 1) := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε] at hdist; exact hdist
  have hμ_lt : μ (boundaryNbhd Q ε) < ENNReal.ofReal δ := calc
    μ (boundaryNbhd Q ε) ≤ μ (boundaryNbhd Q (1 / ((k : ℝ) + 1))) :=
      measure_mono (boundaryNbhd_mono Q hε_lt.le)
    _ ≤ ∑ C ∈ Q.parts, μ (C ∩ Metric.cthickening (1 / ((k : ℝ) + 1)) Cᶜ) :=
        measure_biUnion_finset_le _ _
    _ < ENNReal.ofReal δ := hk
  rw [measureReal_def]
  exact ((ENNReal.toReal_lt_toReal (measure_ne_top μ _) ENNReal.ofReal_ne_top).mpr hμ_lt).trans_eq
    (ENNReal.toReal_ofReal hδ.le)

end NullFrontierAndBoundary

/-! ### Section 5: Greedy Vitali Covering and Brin–Katok Lower Bound -/

section LowerBound

variable {X : Type*} [MetricSpace X]

private lemma exists_maximal_disjoint_bowenBalls [CompactSpace X] {f : X → X} (hf : Continuous f)
    (n : ℕ) {r : ℝ} (hr : 0 < r) (R : Set X) :
    ∃ S : Finset X, (S : Set X) ⊆ R ∧
      (S : Set X).Pairwise
        (fun x y ↦ Disjoint (bowenBall f n x (r / 2)) (bowenBall f n y (r / 2))) ∧
      ∀ y ∈ R, ∃ x ∈ S, (bowenBall f n y (r / 2) ∩ bowenBall f n x (r / 2)).Nonempty := by
  classical
  obtain ⟨T, hT_cov⟩ := isCompact_univ.elim_finite_subcover
    (fun x : X ↦ bowenBall f n x (r / 4)) (fun x ↦ isOpen_bowenBall hf n x (r / 4))
    fun x _ ↦ Set.mem_iUnion.mpr ⟨x, fun _ _ ↦ by
      simpa [dist_self] using (by positivity : 0 < r / 4)⟩
  have hcard_le : ∀ S : Finset X, (S : Set X) ⊆ R →
      (S : Set X).Pairwise
        (fun x y ↦ Disjoint (bowenBall f n x (r / 2)) (bowenBall f n y (r / 2))) →
      S.card ≤ T.card := fun S _ hS_disj ↦ by
    have hmap : ∀ x : {x // x ∈ S}, ∃ t : X, t ∈ T ∧ x.val ∈ bowenBall f n t (r / 4) := fun x ↦ by
      obtain ⟨t, ht, hxt⟩ := Set.mem_iUnion₂.mp (hT_cov (Set.mem_univ x.val)); exact ⟨t, ht, hxt⟩
    choose φ hφT hφball using hmap
    have hinj : Set.InjOn φ ((Finset.univ : Finset {x // x ∈ S}) : Set {x // x ∈ S}) := by
      intro x₁ _ x₂ _ heq; by_contra hne
      have hx₁_in : x₁.val ∈ bowenBall f n x₂.val (r / 2) := fun k hk ↦ by
        have h2 : dist (f^[k] (φ x₁)) (f^[k] x₂.val) < r / 4 := by
          rw [dist_comm]; exact mem_bowenBall_iff.mp (heq ▸ hφball x₂) k hk
        linarith [mem_bowenBall_iff.mp (hφball x₁) k hk,
          dist_triangle (f^[k] x₁.val) (f^[k] (φ x₁)) (f^[k] x₂.val)]
      exact Set.disjoint_left.mp (hS_disj x₁.property x₂.property (fun h ↦ hne (Subtype.ext h)))
        (fun _ _ ↦ by rw [dist_self]; positivity) hx₁_in
    exact Finset.card_attach.symm.le.trans (Finset.card_le_card_of_injOn φ (fun x _ ↦ hφT x) hinj)
  let C : Set ℕ := Finset.card '' {S : Finset X | (S : Set X) ⊆ R ∧
    (S : Set X).Pairwise
      (fun x y ↦ Disjoint (bowenBall f n x (r / 2)) (bowenBall f n y (r / 2)))}
  have hC_ne : C.Nonempty := ⟨0, ∅, ⟨by simp, by simp⟩, Finset.card_empty⟩
  have hC_bdd : BddAbove C := ⟨T.card, by rintro _ ⟨S, hS, rfl⟩; exact hcard_le S hS.1 hS.2⟩
  obtain ⟨S, ⟨hSR, hS_disj⟩, hS_max⟩ := Nat.sSup_mem hC_ne hC_bdd
  refine ⟨S, hSR, hS_disj, fun y hyR ↦ ?_⟩
  by_cases hyS : y ∈ S
  · exact ⟨y, hyS, ⟨y, fun _ _ ↦ by rw [dist_self]; positivity,
      fun _ _ ↦ by rw [dist_self]; positivity⟩⟩
  · by_contra! hdisj_all
    have hins : (insert y S : Finset X).card ≤ sSup C :=
      le_csSup hC_bdd ⟨insert y S, ⟨by rw [Finset.coe_insert]; exact Set.insert_subset hyR hSR, by
        rw [Finset.coe_insert]; intro a ha b hb hab
        rcases Set.mem_insert_iff.mp ha with rfl | haS <;>
          rcases Set.mem_insert_iff.mp hb with rfl | hbS
        · exact absurd rfl hab
        · exact Set.disjoint_iff_inter_eq_empty.mpr (hdisj_all b hbS)
        · exact (Set.disjoint_iff_inter_eq_empty.mpr (hdisj_all a haS)).symm
        · exact hS_disj haS hbS hab⟩, rfl⟩
    rw [Finset.card_insert_of_notMem hyS, ← hS_max] at hins; omega

private lemma mem_bowenBall_of_inter_bowenBall_half {f : X → X} {n' n : ℕ} (hle : n' ≤ n)
    {y x' : X} {r : ℝ} (hne : (bowenBall f n y (r / 2) ∩ bowenBall f n' x' (r / 2)).Nonempty) :
    y ∈ bowenBall f n' x' r := by
  obtain ⟨z, hzy, hzx'⟩ := hne
  intro k hk
  have h1 : dist (f^[k] y) (f^[k] z) < r / 2 := by
    rw [dist_comm]; exact mem_bowenBall_iff.mp hzy k (lt_of_lt_of_le hk hle)
  linarith [dist_triangle (f^[k] y) (f^[k] z) (f^[k] x'), mem_bowenBall_iff.mp hzx' k hk]

private lemma exists_vitali_bowenBalls [CompactSpace X] {f : X → X} (hf : Continuous f) (N : ℕ)
    {r : ℝ} (hr : 0 < r) (K : ℕ → Set X) :
    ∃ S : ℕ → Finset X,
      (∀ j : ℕ, (S j : Set X) ⊆ K (N + j)) ∧
      (∀ j₁ x₁ j₂ x₂, x₁ ∈ S j₁ → x₂ ∈ S j₂ → (⟨j₁, x₁⟩ : Σ _ : ℕ, X) ≠ ⟨j₂, x₂⟩ →
        Disjoint (bowenBall f (N + j₁) x₁ (r / 2)) (bowenBall f (N + j₂) x₂ (r / 2))) ∧
      (∀ L : ℕ, (⋃ j ∈ Finset.range L, K (N + j)) ⊆
        ⋃ p ∈ (Finset.range L).sigma S, bowenBall f (N + p.1) p.2 r) := by
  classical
  let pick := fun (n : ℕ) (R : Set X) ↦ (exists_maximal_disjoint_bowenBalls hf n hr R).choose
  have hpick_sub : ∀ n R, (pick n R : Set X) ⊆ R := fun n R ↦
    (exists_maximal_disjoint_bowenBalls hf n hr R).choose_spec.1
  have hpick_disj : ∀ n R, (pick n R : Set X).Pairwise
      (fun x y ↦ Disjoint (bowenBall f n x (r / 2)) (bowenBall f n y (r / 2))) := fun n R ↦
    (exists_maximal_disjoint_bowenBalls hf n hr R).choose_spec.2.1
  have hpick_cov : ∀ n R, ∀ y ∈ R, ∃ x ∈ pick n R,
      (bowenBall f n y (r / 2) ∩ bowenBall f n x (r / 2)).Nonempty := fun n R ↦
    (exists_maximal_disjoint_bowenBalls hf n hr R).choose_spec.2.2
  let S : ℕ → Finset X := Nat.lt_wfRel.wf.fix fun k ih ↦
    pick (N + k) (K (N +
        k) \ ⋃ j : {j : ℕ // j < k}, ⋃ x ∈ ih j.val j.property, bowenBall f (N + j.val) x r)
  have hS_eq : ∀ k : ℕ, S k = pick (N + k) (K (N + k) \
      ⋃ j : {j : ℕ // j < k}, ⋃ x ∈ S j.val, bowenBall f (N + j.val) x r) := fun k ↦
    WellFounded.fix_eq Nat.lt_wfRel.wf _ k
  have hS_sub : ∀ j : ℕ, (S j : Set X) ⊆ K (N + j) := fun j ↦ by
    rw [hS_eq j]; exact (hpick_sub _ _).trans Set.sdiff_subset
  have hS_not_cov : ∀ {j₁ j₂ : ℕ} {x₁ x₂ : X}, j₁ < j₂ → x₁ ∈ S j₁ → x₂ ∈ S j₂ →
      x₂ ∉ bowenBall f (N + j₁) x₁ r := fun {j₁ _ x₁ _} hj hx₁ hx₂ hball ↦ by
    rw [hS_eq] at hx₂
    exact ((hpick_sub _ _) hx₂).2 (Set.mem_iUnion.mpr ⟨⟨j₁, hj⟩,
      Set.mem_iUnion₂.mpr ⟨x₁, hx₁, hball⟩⟩)
  refine ⟨S, hS_sub, fun j₁ x₁ j₂ x₂ hx₁ hx₂ hne ↦ ?_, fun L y hy ↦ ?_⟩
  · rcases lt_trichotomy j₁ j₂ with hj | rfl | hj
    · exact Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ hS_not_cov hj hx₁ hx₂
        (mem_bowenBall_of_inter_bowenBall_half (by omega) ⟨z, hz₂, hz₁⟩)
    · rw [hS_eq j₁] at hx₁ hx₂
      exact hpick_disj (N + j₁) _ hx₁ hx₂ (fun h ↦ hne (by subst h; rfl))
    · exact Set.disjoint_right.mpr fun z hz₂ hz₁ ↦ hS_not_cov hj hx₂ hx₁
        (mem_bowenBall_of_inter_bowenBall_half (by omega) ⟨z, hz₁, hz₂⟩)
  · obtain ⟨j, hjL, hyK⟩ := Set.mem_iUnion₂.mp hy
    by_cases hprev : y ∈ ⋃ i : {i : ℕ // i < j}, ⋃ x ∈ S i.val, bowenBall f (N + i.val) x r
    · obtain ⟨i, hyi⟩ := Set.mem_iUnion.mp hprev
      obtain ⟨x', hx', hyb⟩ := Set.mem_iUnion₂.mp hyi
      exact Set.mem_iUnion₂.mpr ⟨⟨i.val, x'⟩,
        Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (i.property.trans
            (Finset.mem_range.mp hjL)), hx'⟩, hyb⟩
    · let Rj : Set X := K (N + j) \
        ⋃ i : {i : ℕ // i < j}, ⋃ x ∈ S i.val, bowenBall f (N + i.val) x r
      obtain ⟨x, hxS, hne⟩ := hpick_cov (N + j) Rj y ⟨hyK, hprev⟩
      rw [← hS_eq j] at hxS
      exact Set.mem_iUnion₂.mpr ⟨⟨j, x⟩, Finset.mem_sigma.mpr ⟨hjL, hxS⟩,
        mem_bowenBall_of_inter_bowenBall_half le_rfl hne⟩

private lemma card_atoms_inter_bowenBall_le {f : X → X}
    {Q : Finpartition (Set.univ : Set X)} {n : ℕ} (hn : 1 ≤ n) {ε γ : ℝ} {x : X}
    (hx_birk : birkhoffAverage ℝ f ((boundaryNbhd Q ε).indicator 1) n x ≤ γ)
    {𝒜 : Finset (Set X)}
    (h𝒜 : ∀ A ∈ 𝒜, A ∈ (Q.dynamicalRefinement f n).parts ∧ (A ∩ bowenBall f n x ε).Nonempty) :
    (𝒜.card : ℝ) ≤ Real.exp ((n : ℝ) * (γ * Real.log (Q.parts.card : ℝ))) := by
  classical
  have huniv_ne : (Set.univ : Set X) ≠ ⊥ := fun h0 ↦
    Set.eq_empty_iff_forall_notMem.mp h0 x (Set.mem_univ x)
  have hQ_pos : 0 < (Q.parts.card : ℝ) := Nat.cast_pos.mpr (Q.parts_nonempty huniv_ne).card_pos
  have hQ_ge1 : (1 : ℝ) ≤ Q.parts.card := Nat.one_le_cast.mpr (Q.parts_nonempty huniv_ne).card_pos
  let J : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ f^[k.val] x ∈ boundaryNbhd Q ε
  have hJ_card : (J.card : ℝ) ≤ γ * (n : ℝ) := by
    have hsum_eq : birkhoffSum f ((boundaryNbhd Q ε).indicator (1 : X → ℝ)) n x = (J.card : ℝ) := by
      rw [birkhoffSum, Finset.sum_range, Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by by_cases h : f^[k.val] x ∈ boundaryNbhd Q ε <;> simp
          [h]
    have havg : (n : ℝ)⁻¹ * (J.card : ℝ) ≤ γ := by
      simpa [birkhoffAverage, smul_eq_mul, hsum_eq] using hx_birk
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    calc (J.card : ℝ) = (n : ℝ) * ((n : ℝ)⁻¹ * (J.card : ℝ)) := by field_simp
      _ ≤ (n : ℝ) * γ := mul_le_mul_of_nonneg_left havg hn_pos.le
      _ = γ * (n : ℝ) := mul_comm _ _
  have hitin : ∀ A : {A // A ∈ 𝒜}, ∀ k : Fin n, ∃ C : Q.parts, A.val ⊆ f^[k.val] ⁻¹' C.val :=
      fun A k ↦ by
    obtain ⟨C, hC, hAC⟩ :=
        exists_subset_preimage_of_mem_dynamicalRefinement k.isLt (h𝒜 A.val A.property).1
    exact ⟨⟨C, hC⟩, hAC⟩
  choose itin hitin_sub using hitin
  have houtside : ∀ k : Fin n, k ∉ J →
      ∃ C₀ : Q.parts, ∀ A' : {A' // A' ∈ 𝒜}, (itin A' k).val = C₀.val := fun k hkJ ↦ by
    have hx_not : f^[k.val] x ∉ boundaryNbhd Q ε := fun hm ↦
      hkJ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
    obtain ⟨C₀, hC₀, hxC₀⟩ := exists_atom_mem_parts Q (f^[k.val] x)
    refine ⟨⟨C₀, hC₀⟩, fun A' ↦ by_contra fun hne ↦ ?_⟩
    obtain ⟨y, hyA', hyball⟩ := (h𝒜 A'.val A'.property).2
    exact Set.disjoint_left.mp (Q.disjoint (itin A' k).property hC₀ hne) (hitin_sub A' k hyA')
      (mem_part_of_notMem_boundaryNbhd_of_dist_lt hx_not hC₀ hxC₀
        (mem_bowenBall_iff.mp hyball k.val k.isLt))
  let φ : {A // A ∈ 𝒜} → (J → Q.parts) := fun A k ↦ itin A k.val
  have hinj : Function.Injective φ := fun A₁ A₂ heq ↦ Subtype.ext <|
    eq_of_forall_subset_preimage_dynRef n (h𝒜 A₁.val A₁.property).1
        (h𝒜 A₂.val A₂.property).1 fun k hk ↦ by
      by_cases hkJ : (⟨k, hk⟩ : Fin n) ∈ J
      · have h12 : itin A₁ ⟨k, hk⟩ = itin A₂ ⟨k, hk⟩ := congrFun heq ⟨⟨k, hk⟩, hkJ⟩
        exact ⟨(itin A₁ ⟨k, hk⟩).val, (itin A₁ ⟨k, hk⟩).property, hitin_sub A₁ ⟨k, hk⟩,
          h12 ▸ hitin_sub A₂ ⟨k, hk⟩⟩
      · obtain ⟨C₀, hC₀⟩ := houtside ⟨k, hk⟩ hkJ
        exact ⟨C₀.val, C₀.property, hC₀ A₁ ▸ hitin_sub A₁ ⟨k, hk⟩, hC₀ A₂ ▸ hitin_sub A₂ ⟨k, hk⟩⟩
  have h𝒜_card : 𝒜.card ≤ Q.parts.card ^ J.card := by
    calc 𝒜.card = (Finset.univ : Finset {A // A ∈ 𝒜}).card := Finset.card_attach.symm
      _ ≤ Fintype.card (J → Q.parts) := Finset.card_le_card_of_injOn φ
          (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _)) (fun _ _ _ _ h ↦ hinj h)
      _ = Q.parts.card ^ J.card := by simp [Fintype.card_coe]
  calc (𝒜.card : ℝ) ≤ (Q.parts.card : ℝ) ^ J.card := by exact_mod_cast h𝒜_card
    _ = (Q.parts.card : ℝ) ^ (J.card : ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ (Q.parts.card : ℝ) ^ (γ * (n : ℝ)) := Real.rpow_le_rpow_of_exponent_le hQ_ge1 hJ_card
    _ = Real.exp ((n : ℝ) * (γ * Real.log (Q.parts.card : ℝ))) := by
        rw [Real.rpow_def_of_pos hQ_pos]; ring_nf

private lemma measure_bowenBall_inter_good_le [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → X} (hf : Continuous f) {Q : Finpartition (Set.univ : Set X)}
    (hQ : ∀ C ∈ Q.parts, MeasurableSet C) {ε γ η α t : ℝ} (hη : 0 < η) (hα : 0 < α)
    (h_exp : t = dynamicalPartitionEntropy f μ Q - η / 2)
    (h_alpha : α = η / 8 - γ * Real.log (Q.parts.card : ℝ))
    {N n : ℕ} (hn1 : 1 ≤ n) (hNn : N ≤ n) {x : X}
    (hx_good : birkhoffAverage ℝ f ((boundaryNbhd Q ε).indicator 1) n x ≤ γ)
    (hx_ball : ENNReal.ofReal (Real.exp (-(n : ℝ) * t)) < μ (bowenBall f n x (ε / 2)))
    {G : Set X} (hG_sub : ∀ y ∈ G, dynamicalPartitionEntropy f μ Q - η / 8 ≤
      (1 / (n : ℝ)) * infoFun μ (Q.dynamicalRefinement f n) y) :
    μ (bowenBall f n x ε ∩ G) ≤
      ENNReal.ofReal (Real.exp (-(N : ℝ) * α)) * μ (bowenBall f n x (ε / 2)) := by
  classical
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  let 𝒜 := (Q.dynamicalRefinement f n).parts.filter fun A ↦ (A ∩ (bowenBall f n x ε ∩ G)).Nonempty
  have h𝒜_cov : bowenBall f n x ε ∩ G ⊆ ⋃ A ∈ 𝒜, A := fun y hy ↦ by
    obtain ⟨A, hA, hyA⟩ := exists_atom_mem_parts (Q.dynamicalRefinement f n) y
    exact Set.mem_iUnion₂.mpr ⟨A, Finset.mem_filter.mpr ⟨hA, ⟨y, hyA, hy⟩⟩, hyA⟩
  have hA_meas : ∀ A ∈ 𝒜,
      μ.real A ≤ Real.exp (-(n : ℝ) * (dynamicalPartitionEntropy f μ Q - η / 8)) := fun A hA ↦ by
    obtain ⟨hAp, y, hyA, _, hyG⟩ := Finset.mem_filter.mp hA
    have hinfo := hG_sub y hyG; rw [infoFun_apply_of_mem μ hAp hyA] at hinfo
    rcases (measureReal_nonneg : 0 ≤ μ.real A).eq_or_lt with h0 | hpos
    · rw [← h0]; exact (Real.exp_pos _).le
    · have hlog : (n : ℝ) * (dynamicalPartitionEntropy f μ Q - η / 8) ≤ -Real.log (μ.real A) := by
        have := mul_le_mul_of_nonneg_left hinfo hn_pos.le
        rwa [← mul_assoc, mul_one_div_cancel hn_pos.ne', one_mul] at this
      calc μ.real A = Real.exp (Real.log (μ.real A)) := (Real.exp_log hpos).symm
        _ ≤ Real.exp (-(n : ℝ) * (dynamicalPartitionEntropy f μ Q - η / 8)) :=
            Real.exp_le_exp.mpr (by linarith)
  have h𝒜_card : (𝒜.card : ℝ) ≤ Real.exp ((n : ℝ) * (γ * Real.log (Q.parts.card : ℝ))) :=
    card_atoms_inter_bowenBall_le hn1 hx_good fun A hA ↦
      let ⟨h1, y, hyA, hyB, _⟩ := Finset.mem_filter.mp hA; ⟨h1, y, hyA, hyB⟩
  have hbi := measureReal_biUnion_finset (μ := μ) (s := 𝒜) (f := id)
    (fun A hA B hB hne ↦ (Q.dynamicalRefinement f n).disjoint
      (Finset.mem_filter.mp hA).1 (Finset.mem_filter.mp hB).1 hne)
    (fun A hA ↦ Q.measurableSet_of_mem_dynamicalRefinement hQ hf.measurable n
      (Finset.mem_filter.mp hA).1)
    (fun A _ ↦ measure_ne_top μ A)
  have hreal_bd : μ.real (bowenBall f n x ε ∩ G) ≤
      Real.exp (-(N : ℝ) * α) * Real.exp (-(n : ℝ) * t) := calc
    μ.real (bowenBall f n x ε ∩ G) ≤ ∑ A ∈ 𝒜, μ.real A := by
          simpa only [id_eq] using
            (measureReal_mono h𝒜_cov (μ := μ) (measure_ne_top μ _)).trans_eq hbi
    _ ≤ (𝒜.card : ℝ) * Real.exp (-(n : ℝ) * (dynamicalPartitionEntropy f μ Q - η / 8)) :=
        (Finset.sum_le_sum hA_meas).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    _ ≤ Real.exp ((n : ℝ) * (γ * Real.log (Q.parts.card : ℝ))) *
          Real.exp (-(n : ℝ) * (dynamicalPartitionEntropy f μ Q - η / 8)) :=
        mul_le_mul_of_nonneg_right h𝒜_card (Real.exp_pos _).le
    _ = Real.exp (-(n : ℝ) * (α + η / 4)) * Real.exp (-(n : ℝ) * t) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; rw [h_exp, h_alpha]; ring
    _ ≤ Real.exp (-(N : ℝ) * α) * Real.exp (-(n : ℝ) * t) :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
          (by have hNn_r : (N : ℝ) ≤ n := Nat.cast_le.mpr hNn; nlinarith [hα, hη]))
          (Real.exp_pos _).le
  calc μ (bowenBall f n x ε ∩ G)
      = ENNReal.ofReal (μ.real (bowenBall f n x ε ∩ G)) :=
        (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm
    _ ≤ ENNReal.ofReal (Real.exp (-(N : ℝ) * α)) * ENNReal.ofReal (Real.exp (-(n : ℝ) * t)) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]; exact ENNReal.ofReal_le_ofReal hreal_bd
    _ ≤ ENNReal.ofReal (Real.exp (-(N : ℝ) * α)) * μ (bowenBall f n x (ε / 2)) :=
        mul_le_mul_of_nonneg_left hx_ball.le zero_le

section CompactLower

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

private lemma exists_pos_ae_le_brinKatokLowerScale_of_null_frontier
    {μ : Measure X} [IsProbabilityMeasure μ] {f : X → X} (hf : Continuous f) (hErg : Ergodic f μ)
    {Q : Finpartition (Set.univ : Set X)} (hQ : ∀ C ∈ Q.parts, MeasurableSet C)
    (hfr : ∀ C ∈ Q.parts, μ (frontier C) = 0) {η : ℝ} (hη : 0 < η) :
    ∃ ε₀ > (0 : ℝ), ∀ᵐ x ∂μ,
      ENNReal.ofReal (dynamicalPartitionEntropy f μ Q - η) ≤ brinKatokLowerScale μ f ε₀ x := by
  classical
  let hQ_ent := dynamicalPartitionEntropy f μ Q
  by_cases hhη : hQ_ent ≤ η
  · exact ⟨1, zero_lt_one, Eventually.of_forall fun _ ↦ by
      rw [ENNReal.ofReal_eq_zero.mpr (by linarith)]; exact zero_le⟩
  push Not at hhη
  let γ : ℝ := min (η / (8 * (Real.log (Q.parts.card : ℝ) + 1))) (1 / 2)
  have hγ_pos : 0 < γ := lt_min (by positivity) (by norm_num)
  have hγ_log : γ * Real.log (Q.parts.card : ℝ) < η / 8 := by
    have h1 : γ * (Real.log (Q.parts.card : ℝ) + 1) ≤ η / 8 := by
      calc γ * (Real.log (Q.parts.card : ℝ) + 1)
          ≤ η / (8 * (Real.log (Q.parts.card : ℝ) + 1)) * (Real.log (Q.parts.card : ℝ) + 1) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
        _ = η / 8 := by field_simp [(by positivity : (0 : ℝ) < Real.log (Q.parts.card : ℝ) + 1).ne']
    exact (mul_lt_mul_of_pos_left (lt_add_one _) hγ_pos).trans_le h1
  obtain ⟨δ_b, hδ_b_pos, hδ_b⟩ := Metric.mem_nhdsWithin_iff.mp
    ((tendsto_measureReal_boundaryNbhd_zero μ hQ hfr).eventually (gt_mem_nhds hγ_pos))
  let ε : ℝ := δ_b / 2
  have hε_pos : 0 < ε := half_pos hδ_b_pos
  have hε_meas : μ.real (boundaryNbhd Q ε) < γ := hδ_b ⟨by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε_pos]; exact half_lt_self hδ_b_pos,
    hε_pos⟩
  let t : ℝ := hQ_ent - η / 2
  have ht_pos : 0 < t := by dsimp [t]; linarith
  let U : ℕ → Set X := fun n ↦
    {x : X | ENNReal.ofReal (Real.exp (-(n : ℝ) * t)) < μ (bowenBall f n x (ε / 2))}
  let E_inf : Set X := ⋂ N : ℕ, ⋃ n ∈ Set.Ici N, U n
  let Good : ℕ → Set X := fun N₀ ↦ {x : X | ∀ n ≥ N₀,
    hQ_ent - η / 8 ≤ (1 / (n : ℝ)) * infoFun μ (Q.dynamicalRefinement f n) x ∧
    birkhoffAverage ℝ f ((boundaryNbhd Q ε).indicator 1) n x ≤ γ}
  have hGood_meas : ∀ N₀ : ℕ, MeasurableSet (Good N₀) := fun N₀ ↦ by
    rw [show Good N₀ = ⋂ (m : ℕ), ⋂ (_ : N₀ ≤ m),
      ({x : X | hQ_ent - η / 8 ≤ (1 / (m : ℝ)) * infoFun μ (Q.dynamicalRefinement f m) x} ∩
       {x : X | birkhoffAverage ℝ f ((boundaryNbhd Q ε).indicator 1) m x ≤ γ}) by ext; simp [Good]]
    refine MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦
      (measurableSet_le measurable_const (measurable_const.mul ?_)).inter
      (measurableSet_le ?_ measurable_const)
    · rw [show infoFun μ (Q.dynamicalRefinement f m) = fun x ↦ ∑ A ∈
        (Q.dynamicalRefinement f m).parts, A.indicator (fun _ ↦ -Real.log (μ.real A)) x
        from funext (infoFun_def μ _)]
      exact Finset.measurable_sum _ fun A hA ↦ measurable_const.indicator
        (Q.measurableSet_of_mem_dynamicalRefinement hQ hf.measurable m hA)
    · have hbirk_eq : birkhoffAverage ℝ f ((boundaryNbhd Q ε).indicator (1 : X → ℝ)) m =
          fun x ↦ (m : ℝ)⁻¹ * ∑ k ∈ Finset.range m,
            (boundaryNbhd Q ε).indicator (1 : X → ℝ) (f^[k] x) := funext fun x ↦ by
        simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
      rw [hbirk_eq]
      exact measurable_const.mul (Finset.measurable_sum _ fun k _ ↦
        (measurable_const.indicator (measurableSet_boundaryNbhd hQ ε)).comp
          (hf.iterate k).measurable)
  have hGood_union : μ (⋃ N₀ : ℕ, Good N₀) = 1 := by
    rw [← measure_univ (μ := μ)]; refine measure_congr ?_
    filter_upwards [hErg.ae_tendsto_infoFun_dynamicalRefinement_div hQ,
      hErg.ae_tendsto_birkhoffAverage_indicator_prob (measurableSet_boundaryNbhd hQ ε)]
      with x hx1 hx2
    refine ⟨fun _ ↦ Set.mem_univ x, fun _ ↦ Set.mem_iUnion.mpr ?_⟩
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((hx1.eventually (lt_mem_nhds
      (sub_lt_self hQ_ent (by positivity : 0 < η / 8)))).and (hx2.eventually (gt_mem_nhds hε_meas)))
    exact ⟨N₀, fun n hn ↦ ⟨(hN₀ n hn).1.le, (hN₀ n hn).2.le⟩⟩
  have htendG : Tendsto (fun N₀ ↦ μ (Good N₀)) atTop (𝓝 1) :=
    hGood_union ▸ tendsto_measure_iUnion_atTop fun _ _ hmn _ hx k hk ↦ hx k (hmn.trans hk)
  have hE_inf_zero : μ E_inf = 0 := by
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun τ_nn hτ_pos _ ↦ ?_) zero_le
    rw [zero_add]
    have hτ_ne0 : (τ_nn : ℝ≥0∞) ≠ 0 := (ENNReal.coe_pos.mpr hτ_pos).ne'
    obtain ⟨N₀, hN₀⟩ := (htendG.eventually (lt_mem_nhds
      (ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hτ_ne0 :
        1 - (τ_nn : ℝ≥0∞) < 1))).exists
    have hcompl_le : μ (Good N₀)ᶜ ≤ (τ_nn : ℝ≥0∞) := by
      rw [prob_compl_eq_one_sub (hGood_meas N₀)]; refine tsub_le_iff_right.mpr ?_
      rcases le_or_gt (τ_nn : ℝ≥0∞) 1 with hτ1 | hτ1
      · have h1 := ENNReal.add_lt_add_right (ENNReal.coe_ne_top (r := τ_nn)) hN₀
        rw [tsub_add_cancel_of_le hτ1, add_comm] at h1; exact h1.le
      · exact hτ1.le.trans le_self_add
    let α : ℝ := η / 8 - γ * Real.log (Q.parts.card : ℝ)
    have hα_pos : 0 < α := by dsimp [α]; linarith
    have hexp_zero : Tendsto (fun N : ℕ ↦ ENNReal.ofReal (Real.exp (-(N : ℝ) * α))) atTop (𝓝 0) :=
      by simpa only [Function.comp_apply, ENNReal.ofReal_zero] using
        ENNReal.tendsto_ofReal (Real.tendsto_exp_atBot.comp
          ((Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop).atBot_mul_const
            hα_pos))
    have hinter_le : ∀ N : ℕ, max N₀ 1 ≤ N →
        μ (E_inf ∩ Good N₀) ≤ ENNReal.ofReal (Real.exp (-(N : ℝ) * α)) := fun N hN ↦ by
      let K : ℕ → Set X := fun n ↦ U n ∩ Good N₀
      obtain ⟨S, hS_sub, hS_disj, hS_cov⟩ := exists_vitali_bowenBalls hf N hε_pos K
      have hmon_union : ∀ L : ℕ,
          μ (⋃ j ∈ Finset.range L, K (N + j)) ≤ ENNReal.ofReal (Real.exp (-(N : ℝ) * α)) := by
        intro L
        have hdisj_balls : ((Finset.range L).sigma S : Set (Σ j : ℕ, X)).PairwiseDisjoint
            (fun p ↦ bowenBall f (N + p.1) p.2 (ε / 2)) := fun p₁ hp₁ p₂ hp₂ hne ↦
          hS_disj p₁.1 p₁.2 p₂.1 p₂.2
            (Finset.mem_sigma.mp (Finset.mem_coe.mp hp₁)).2
            (Finset.mem_sigma.mp (Finset.mem_coe.mp hp₂)).2 hne
        have hsum_balls : ∑ p ∈ (Finset.range L).sigma S, μ (bowenBall f (N + p.1) p.2 (ε / 2)) ≤
            1 := (measure_biUnion_finset hdisj_balls
          (fun _ _ ↦ (isOpen_bowenBall hf _ _ _).measurableSet)).symm.le.trans
          ((measure_mono (Set.subset_univ _)).trans_eq measure_univ)
        have hcov_inter : (⋃ j ∈ Finset.range L, K (N + j)) ⊆
            ⋃ p ∈ (Finset.range L).sigma S, (bowenBall f (N + p.1) p.2 ε ∩ Good N₀) := by
          intro y hy; obtain ⟨_, _, hyK⟩ := Set.mem_iUnion₂.mp hy
          obtain ⟨p, hp, hyB⟩ := Set.mem_iUnion₂.mp (hS_cov L hy)
          exact Set.mem_iUnion₂.mpr ⟨p, hp, hyB, hyK.2⟩
        calc μ (⋃ j ∈ Finset.range L, K (N + j))
            ≤ ∑ p ∈ (Finset.range L).sigma S, μ (bowenBall f (N + p.1) p.2 ε ∩ Good N₀) :=
              (measure_mono hcov_inter).trans (measure_biUnion_finset_le _ _)
          _ ≤ ∑ p ∈ (Finset.range L).sigma S, ENNReal.ofReal (Real.exp (-(N : ℝ) * α)) *
                μ (bowenBall f (N + p.1) p.2 (ε / 2)) := Finset.sum_le_sum fun p hp ↦ by
              obtain ⟨hxU, hxG⟩ := hS_sub p.1 (Finset.mem_sigma.mp hp).2
              exact measure_bowenBall_inter_good_le hf hQ hη hα_pos rfl rfl
                ((le_max_right _ _).trans (hN.trans (Nat.le_add_right N p.1)))
                (Nat.le_add_right N p.1) (hxG (N + p.1) (by omega)).2 hxU
                fun y hy ↦ (hy (N + p.1) (by omega)).1
          _ = ENNReal.ofReal (Real.exp (-(N : ℝ) * α)) *
                ∑ p ∈ (Finset.range L).sigma S, μ (bowenBall f (N + p.1) p.2 (ε / 2)) :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ ENNReal.ofReal (Real.exp (-(N : ℝ) * α)) := by
              calc _ ≤ ENNReal.ofReal (Real.exp (-(N : ℝ) * α)) * 1 := by gcongr
                _ = ENNReal.ofReal (Real.exp (-(N : ℝ) * α)) := mul_one _
      have hsub_union : E_inf ∩ Good N₀ ⊆ ⋃ L : ℕ, ⋃ j ∈ Finset.range L, K (N + j) :=
        fun x ⟨hxE, hxG⟩ ↦ by
          obtain ⟨n, hn, hxU⟩ := Set.mem_iUnion₂.mp (Set.mem_iInter.mp hxE N)
          obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
          exact Set.mem_iUnion.mpr ⟨j + 1, Set.mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr
            (Nat.lt_succ_self j), hxU, hxG⟩⟩
      have hmono_L : Monotone (fun L : ℕ ↦ ⋃ j ∈ Finset.range L, K (N + j)) := fun _ _ hL ↦
        Set.biUnion_mono (Finset.range_mono hL) fun _ _ ↦ Set.Subset.rfl
      calc μ (E_inf ∩ Good N₀)
          ≤ μ (⋃ L : ℕ, ⋃ j ∈ Finset.range L, K (N + j)) := measure_mono hsub_union
        _ = ⨆ L : ℕ, μ (⋃ j ∈ Finset.range L, K (N + j)) := hmono_L.measure_iUnion
        _ ≤ ENNReal.ofReal (Real.exp (-(N : ℝ) * α)) := iSup_le hmon_union
    have hE_good_zero : μ (E_inf ∩ Good N₀) = 0 := le_antisymm
      (le_of_tendsto_of_tendsto tendsto_const_nhds hexp_zero
        ((eventually_ge_atTop (max N₀ 1)).mono hinter_le)) zero_le
    calc μ E_inf ≤ μ (E_inf ∩ Good N₀) + μ (Good N₀)ᶜ :=
          (measure_mono fun x hx ↦ if hG : x ∈ Good N₀ then Or.inl ⟨hx, hG⟩ else Or.inr hG).trans
            (measure_union_le _ _)
      _ ≤ 0 + (τ_nn : ℝ≥0∞) := by rw [hE_good_zero]; exact add_le_add_right hcompl_le _
      _ = (τ_nn : ℝ≥0∞) := zero_add _
  refine ⟨ε / 2, half_pos hε_pos, ?_⟩
  have hae_not : ∀ᵐ x ∂μ, x ∉ E_inf := by rw [ae_iff]; simpa using hE_inf_zero
  filter_upwards [hae_not] with x hx_not
  by_contra! hlt
  have hfreq : ∃ᶠ n : ℕ in atTop,
      negLogENNReal (μ (bowenBall f n x (ε / 2))) / (n : ℝ≥0∞) < ENNReal.ofReal t :=
    frequently_lt_of_liminf_lt (by isBoundedDefault)
      (hlt.trans ((ENNReal.ofReal_lt_ofReal_iff ht_pos).mpr (by dsimp [t]; linarith)))
  refine hx_not (Set.mem_iInter.mpr fun N ↦ ?_)
  obtain ⟨n, hnN, hnt⟩ := hfreq.forall_exists_of_atTop (max N 1)
  exact Set.mem_iUnion₂.mpr ⟨n, (le_max_left N 1).trans hnN,
    lt_of_negLogENNReal_div_lt_ofReal prob_le_one ((le_max_right N 1).trans hnN) ht_pos hnt⟩

/-- **Brin–Katok partition lower bound**: on a compact metric Borel space, for any continuous
ergodic probability system `(f, μ)`, any finite measurable partition `P`, and any `η > 0`, there
exists a scale `ε₀ > 0` such that
`ENNReal.ofReal (dynamicalPartitionEntropy f μ P - η) ≤ brinKatokLowerScale μ f ε₀ x` for
`μ`-almost every `x`. -/
theorem exists_pos_ae_le_brinKatokLowerScale_of_finpartition
    {μ : Measure X} [IsProbabilityMeasure μ] {f : X → X} (hf : Continuous f) (hErg : Ergodic f μ)
    {P : Finpartition (Set.univ : Set X)} (hP : ∀ A ∈ P.parts, MeasurableSet A)
    {η : ℝ} (hη : 0 < η) :
    ∃ ε₀ > (0 : ℝ), ∀ᵐ x ∂μ,
      ENNReal.ofReal (dynamicalPartitionEntropy f μ P - η) ≤ brinKatokLowerScale μ f ε₀ x := by
  obtain ⟨Q, hQ_meas, hQ_fr, hQ_ent⟩ :=
    exists_null_frontier_approx_finpartition hErg.toMeasurePreserving hP (half_pos hη)
  obtain ⟨ε₀, hε₀_pos, hlow⟩ := exists_pos_ae_le_brinKatokLowerScale_of_null_frontier
    hf hErg hQ_meas hQ_fr (half_pos hη)
  refine ⟨ε₀, hε₀_pos, ?_⟩
  filter_upwards [hlow] with x hx
  exact (ENNReal.ofReal_le_ofReal (by linarith)).trans hx

/-- **Brin–Katok lower local entropy bound**: on a compact metric Borel space, for any continuous
ergodic probability system `(f, μ)`,
`kolmogorovSinaiEntropy f μ ≤ brinKatokLowerEntropy μ f x` for `μ`-almost every `x`. -/
theorem kolmogorovSinaiEntropy_ae_le_brinKatokLowerEntropy
    {μ : Measure X} [IsProbabilityMeasure μ] {f : X → X} (hf : Continuous f) (hErg : Ergodic f μ) :
    ∀ᵐ x ∂μ, kolmogorovSinaiEntropy f μ ≤ brinKatokLowerEntropy μ f x := by
  classical
  have hbound : ∀ (r η : ℝ), 0 < η → ENNReal.ofReal r < kolmogorovSinaiEntropy f μ →
      ∀ᵐ x ∂μ, ENNReal.ofReal (r - η) ≤ brinKatokLowerEntropy μ f x := by
    intro r η hη hr_lt
    rw [kolmogorovSinaiEntropy_def, lt_iSup_iff] at hr_lt
    obtain ⟨P, hltP⟩ := hr_lt; rw [lt_iSup_iff] at hltP; obtain ⟨hP_meas, hlt_ofReal⟩ := hltP
    have hr_lt_P : r < dynamicalPartitionEntropy f μ P := by
      rcases lt_or_ge r 0 with hr_neg | _
      · exact hr_neg.trans_le (dynamicalPartitionEntropy_nonneg f P)
      · by_contra! hle; exact ((ENNReal.ofReal_le_ofReal hle).trans_lt hlt_ofReal).false
    obtain ⟨ε₀, hε₀_pos, hlow⟩ :=
      exists_pos_ae_le_brinKatokLowerScale_of_finpartition hf hErg hP_meas hη
    filter_upwards [hlow] with x hx
    exact (ENNReal.ofReal_le_ofReal (by linarith)).trans (hx.trans (le_iSup₂ (f := fun ε
      (_ : ε ∈ Set.Ioi (0 : ℝ)) ↦ brinKatokLowerScale μ f ε x) ε₀ hε₀_pos))
  rcases eq_or_ne (kolmogorovSinaiEntropy f μ) 0 with h0 | hne0
  · exact Eventually.of_forall fun x ↦ by simp [h0]
  rcases eq_or_ne (kolmogorovSinaiEntropy f μ) ⊤ with htop | hntop
  · have hall : ∀ᵐ x ∂μ, ∀ m : ℕ, (m : ℝ≥0∞) ≤ brinKatokLowerEntropy μ f x := by
      rw [ae_all_iff]; intro m
      have hlt : ENNReal.ofReal ((m : ℝ) + 1) < kolmogorovSinaiEntropy f μ := by
        rw [htop]; exact ENNReal.ofReal_lt_top
      filter_upwards [hbound ((m : ℝ) + 1) 1 zero_lt_one hlt] with x hx
      simpa [ENNReal.ofReal_natCast] using hx
    filter_upwards [hall] with x hx; rw [htop]
    exact (ENNReal.eq_top_of_forall_nnreal_le fun r ↦ by
      obtain ⟨m, hm⟩ := exists_nat_ge (r : ℝ)
      exact (ENNReal.coe_le_coe.mpr (by exact_mod_cast hm)).trans (by simpa using hx m)).ge
  · have hpos : 0 < (kolmogorovSinaiEntropy f μ).toReal := ENNReal.toReal_pos hne0 hntop
    have hall : ∀ᵐ x ∂μ, ∀ m : ℕ,
        ENNReal.ofReal ((kolmogorovSinaiEntropy f μ).toReal - 2 / ((m : ℝ) + 1)) ≤
          brinKatokLowerEntropy μ f x := by
      rw [ae_all_iff]; intro m
      have hlt : ENNReal.ofReal ((kolmogorovSinaiEntropy f μ).toReal - 1 / ((m : ℝ) + 1)) <
          kolmogorovSinaiEntropy f μ := by
        conv_rhs => rw [← ENNReal.ofReal_toReal hntop]
        exact (ENNReal.ofReal_lt_ofReal_iff hpos).mpr
          (sub_lt_self (kolmogorovSinaiEntropy f μ).toReal (by positivity))
      filter_upwards [hbound _ (1 / ((m : ℝ) + 1)) (by positivity) hlt] with x hx
      refine (ENNReal.ofReal_le_ofReal ?_).trans hx
      have h2m : (2 : ℝ) / ((m : ℝ) + 1) = 1 / ((m : ℝ) + 1) + 1 / ((m : ℝ) + 1) := by ring
      linarith
    filter_upwards [hall] with x hx
    have htend : Tendsto (fun m : ℕ ↦
        ENNReal.ofReal ((kolmogorovSinaiEntropy f μ).toReal - 2 / ((m : ℝ) + 1)))
        atTop (𝓝 (kolmogorovSinaiEntropy f μ)) := by
      have hr : Tendsto (fun m : ℕ ↦
          (kolmogorovSinaiEntropy f μ).toReal - 2 / ((m : ℝ) + 1))
          atTop (𝓝 (kolmogorovSinaiEntropy f μ).toReal) := by
        simpa only [sub_zero, Function.comp_apply, Nat.cast_add, Nat.cast_one] using
          (tendsto_const_nhds (x := (kolmogorovSinaiEntropy f μ).toReal)).sub
            ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop
              (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
      simpa only [ENNReal.ofReal_toReal hntop] using ENNReal.tendsto_ofReal hr
    exact le_of_tendsto htend (Eventually.of_forall hx)

end CompactLower

end LowerBound

/-! ### Section 6: Brin–Katok Local Entropy Theorem and Corollaries -/

section MainTheorems

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- **Brin–Katok Local Entropy Theorem** (Brin–Katok 1983): on a compact metric space with its
Borel `σ`-algebra, for any continuous transformation `f : X → X` and `f`-ergodic Borel probability
measure `μ`, both the lower and upper local Brin–Katok entropies equal the Kolmogorov–Sinai metric
entropy `μ`-almost everywhere. -/
theorem brinKatok_ae_eq_kolmogorovSinaiEntropy {f : X → X} (hf : Continuous f)
    {μ : Measure X} [IsProbabilityMeasure μ] (hErg : Ergodic f μ) :
    ∀ᵐ x ∂μ, brinKatokLowerEntropy μ f x = kolmogorovSinaiEntropy f μ ∧
      brinKatokUpperEntropy μ f x = kolmogorovSinaiEntropy f μ := by
  filter_upwards [kolmogorovSinaiEntropy_ae_le_brinKatokLowerEntropy hf hErg,
    brinKatokUpperEntropy_ae_le_kolmogorovSinaiEntropy hErg] with x hlow hup
  have h1 : brinKatokLowerEntropy μ f x ≤ kolmogorovSinaiEntropy f μ :=
    (brinKatokLowerEntropy_le_upperEntropy μ f x).trans hup
  have h2 : kolmogorovSinaiEntropy f μ ≤ brinKatokUpperEntropy μ f x :=
    hlow.trans (brinKatokLowerEntropy_le_upperEntropy μ f x)
  exact ⟨le_antisymm h1 hlow, le_antisymm hup h2⟩

/-- Almost-everywhere coincidence of lower and upper Brin–Katok local entropies for continuous
ergodic systems on compact metric Borel spaces. -/
theorem brinKatokLowerEntropy_ae_eq_upperEntropy {f : X → X} (hf : Continuous f)
    {μ : Measure X} [IsProbabilityMeasure μ] (hErg : Ergodic f μ) :
    ∀ᵐ x ∂μ, brinKatokLowerEntropy μ f x = brinKatokUpperEntropy μ f x := by
  filter_upwards [brinKatok_ae_eq_kolmogorovSinaiEntropy hf hErg] with x hx
  exact hx.1.trans hx.2.symm

/-- Almost-everywhere `ε → 0⁺` convergence of `PaperLib.MeasureTheory.brinKatokLowerScale` to
`MeasureTheory.kolmogorovSinaiEntropy`. -/
theorem tendsto_brinKatokLowerScale_ae_kolmogorovSinaiEntropy {f : X → X} (hf : Continuous f)
    {μ : Measure X} [IsProbabilityMeasure μ] (hErg : Ergodic f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun ε : ℝ ↦ brinKatokLowerScale μ f ε x) (𝓝[>] 0)
      (𝓝 (kolmogorovSinaiEntropy f μ)) := by
  filter_upwards [brinKatok_ae_eq_kolmogorovSinaiEntropy hf hErg] with x hx
  exact hx.1 ▸ tendsto_brinKatokLowerScale μ f x

/-- Almost-everywhere `ε → 0⁺` convergence of `PaperLib.MeasureTheory.brinKatokUpperScale` to
`MeasureTheory.kolmogorovSinaiEntropy`. -/
theorem tendsto_brinKatokUpperScale_ae_kolmogorovSinaiEntropy {f : X → X} (hf : Continuous f)
    {μ : Measure X} [IsProbabilityMeasure μ] (hErg : Ergodic f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun ε : ℝ ↦ brinKatokUpperScale μ f ε x) (𝓝[>] 0)
      (𝓝 (kolmogorovSinaiEntropy f μ)) := by
  filter_upwards [brinKatok_ae_eq_kolmogorovSinaiEntropy hf hErg] with x hx
  exact hx.2 ▸ tendsto_brinKatokUpperScale μ f x

/-- **Brin–Katok Local Entropy Theorem (base-2 normalization)**:
both `brinKatokLowerEntropyBaseTwo μ f x` and `brinKatokUpperEntropyBaseTwo μ f x` equal
`(ENNReal.ofReal (Real.log 2))⁻¹ * kolmogorovSinaiEntropy f μ` for `μ`-almost every `x`. -/
theorem brinKatok_ae_eq_kolmogorovSinaiEntropy_baseTwo {f : X → X} (hf : Continuous f)
    {μ : Measure X} [IsProbabilityMeasure μ] (hErg : Ergodic f μ) :
    ∀ᵐ x ∂μ,
      brinKatokLowerEntropyBaseTwo μ f x =
        (ENNReal.ofReal (Real.log 2))⁻¹ * kolmogorovSinaiEntropy f μ ∧
      brinKatokUpperEntropyBaseTwo μ f x =
        (ENNReal.ofReal (Real.log 2))⁻¹ * kolmogorovSinaiEntropy f μ := by
  filter_upwards [brinKatok_ae_eq_kolmogorovSinaiEntropy hf hErg] with x hx
  rw [brinKatokLowerEntropyBaseTwo_def, brinKatokUpperEntropyBaseTwo_def, hx.1, hx.2]
  exact ⟨rfl, rfl⟩

end MainTheorems

/-! ### Section 7: Concrete `[Nontrivial]` Zero- and Positive-Entropy Witnesses -/

section Witnesses

/-- Concrete `[Nontrivial]` zero-entropy witnesses on `Bool`:
equipped with the discrete metric and uniform probability measure `μ`,
(i) for the (non-ergodic) identity map `id`, every `b : Bool` satisfies
`brinKatokLowerEntropy μ id b = 0 = brinKatokUpperEntropy μ id b = kolmogorovSinaiEntropy id μ`, and
(ii) for the ergodic negation involution `Bool.not`,
`∀ᵐ b ∂μ, brinKatokLowerEntropy μ Bool.not b = 0` and
`brinKatokUpperEntropy μ Bool.not b = 0` with `kolmogorovSinaiEntropy Bool.not μ = 0`. -/
private theorem exists_nontrivial_brinKatok_zero_witness :
    ∃ (X : Type) (_ : Nontrivial X) (_ : MetricSpace X) (_ : CompactSpace X)
      (_ : MeasurableSpace X) (_ : BorelSpace X) (μ : Measure X) (_ : IsProbabilityMeasure μ)
      (f_id f_erg : X → X),
      Continuous f_id ∧ Continuous f_erg ∧ Ergodic f_erg μ ∧
      kolmogorovSinaiEntropy f_id μ = 0 ∧ kolmogorovSinaiEntropy f_erg μ = 0 ∧
      (∀ x : X, brinKatokLowerEntropy μ f_id x = 0 ∧ brinKatokUpperEntropy μ f_id x = 0) ∧
      (∀ᵐ x ∂μ, brinKatokLowerEntropy μ f_erg x = 0 ∧ brinKatokUpperEntropy μ f_erg x = 0) := by
  let d : Bool → Bool → ℝ := fun x y ↦ if x = y then 0 else 1
  let _ : TopologicalSpace Bool := ⊥
  have _ : DiscreteTopology Bool := ⟨rfl⟩
  let _ : MetricSpace Bool := MetricSpace.ofDistTopology d (fun x ↦ by simp [d])
    (fun x y ↦ by by_cases h : x = y <;> simp [d, h, eq_comm])
    (fun x y z ↦ by by_cases hxz : x = z <;> by_cases hxy : x = y <;> by_cases hyz : y = z <;>
      simp_all [d])
    (fun s ↦ ⟨fun _ x hx ↦ ⟨1 / 2, by norm_num, fun y hy ↦ by
      by_cases hxy : x = y
      · exact hxy ▸ hx
      · simp [d, hxy] at hy; linarith⟩, fun _ ↦ trivial⟩)
    (fun x y h ↦ by by_contra hne; simp [d, hne] at h)
  have _ : CompactSpace Bool := Finite.compactSpace
  have _ : BorelSpace Bool := ⟨borel_eq_top_of_discrete.symm⟩
  let μ : Measure Bool := ProbabilityTheory.uniformOn Set.univ
  have hProb : IsProbabilityMeasure μ :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have hsing : ∀ b : Bool, μ {b} = (2 : ℝ≥0∞)⁻¹ := fun b ↦ by
    dsimp [μ]; rw [ProbabilityTheory.uniformOn_univ, Measure.count_singleton]; simp
  have hball_pos : ∀ (b : Bool), ∀ ε > (0 : ℝ), 0 < μ (Metric.ball b ε) := fun b ε hε ↦
    lt_of_lt_of_le (by simp [hsing b]) (measure_mono (Set.singleton_subset_iff.mpr
      (Metric.mem_ball_self hε)))
  have hnot_mp : MeasurePreserving Bool.not μ μ := {
    measurable := Measurable.of_discrete
    map_eq := by
      refine Measure.ext_of_singleton fun b ↦ ?_
      rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton b)]
      have hpre : Bool.not ⁻¹' {b} = {Bool.not b} := by ext x; cases x <;> cases b <;> simp
      rw [hpre, hsing b, hsing (Bool.not b)]
  }
  have hnot_erg : Ergodic Bool.not μ := Ergodic.of_preimage_eq hnot_mp fun s _ hpre ↦ by
    by_cases ht : true ∈ s
    · have hf : false ∈ s := by have ht' := ht; rw [← hpre] at ht'; exact ht'
      have huniv : s = Set.univ := Set.eq_univ_of_forall fun b ↦ by cases b <;> assumption
      simp [huniv, Filter.EventuallyEmptyOrUniv]
    · have hf : false ∉ s := fun hmem ↦ ht (by rw [← hpre] at hmem; exact hmem)
      have hemp : s = ∅ := Set.eq_empty_of_forall_notMem fun b ↦ by cases b <;> assumption
      simp [hemp, Filter.EventuallyEmptyOrUniv]
  have hnot_ks : kolmogorovSinaiEntropy Bool.not μ = 0 :=
    hnot_mp.kolmogorovSinaiEntropy_eq_zero_of_iterate_eq_id (p := 2) (by norm_num)
      (funext fun b ↦ by cases b <;> rfl)
  refine ⟨Bool, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, μ,
    hProb, id, Bool.not, continuous_id, continuous_of_discreteTopology, hnot_erg,
    kolmogorovSinaiEntropy_id, hnot_ks,
    fun b ↦ ⟨brinKatokLowerEntropy_id_eq_zero_of_ball_pos (hball_pos b),
      brinKatokUpperEntropy_id_eq_zero_of_ball_pos (hball_pos b)⟩, ?_⟩
  simpa [hnot_ks] using
    brinKatok_ae_eq_kolmogorovSinaiEntropy continuous_of_discreteTopology hnot_erg

/-- Concrete `[Nontrivial]` positive-entropy witness: on the Cantor ultrametric group `ℕ → ZMod 2`
with normalized Haar probability measure `μ` and the left shift `T`, both local Brin–Katok
entropies equal `kolmogorovSinaiEntropy T μ = ENNReal.ofReal (Real.log 2) > 0` everywhere (and
`1` in base `2`). -/
private theorem exists_nontrivial_brinKatok_pos_witness :
    ∃ (X : Type) (_ : Nontrivial X) (_ : MetricSpace X) (_ : CompactSpace X)
      (_ : MeasurableSpace X) (_ : BorelSpace X) (μ : Measure X) (_ : IsProbabilityMeasure μ)
      (T : X → X),
      Continuous T ∧ MeasurePreserving T μ μ ∧
      kolmogorovSinaiEntropy T μ = ENNReal.ofReal (Real.log 2) ∧
      0 < kolmogorovSinaiEntropy T μ ∧
      (∀ x : X, brinKatokLowerEntropy μ T x = ENNReal.ofReal (Real.log 2) ∧
        brinKatokUpperEntropy μ T x = ENNReal.ofReal (Real.log 2) ∧
        brinKatokLowerEntropyBaseTwo μ T x = 1 ∧
        brinKatokUpperEntropyBaseTwo μ T x = 1) := by
  obtain ⟨G, _, _, _, _, _, _, _, _, μ, _, hProb, T, hdist, hT_cont, hT_surj, hks, _, hpos⟩ :=
    exists_nontrivial_ultrametric_group_entropy_pos
  have hT_mp : MeasurePreserving T μ μ := AddMonoidHom.measurePreserving hT_cont hT_surj rfl
  have hscale : ∀ (x : G) {ε : ℝ} (hε : 0 < ε),
      brinKatokLowerScale μ T ε x = ENNReal.ofReal (dynamicalPartitionEntropy T μ
        (cosetFinpartition (ballAddSubgroup G hdist hε))) ∧
      brinKatokUpperScale μ T ε x = ENNReal.ofReal (dynamicalPartitionEntropy T μ
        (cosetFinpartition (ballAddSubgroup G hdist hε))) := by
    intro x ε hε
    have ht_real := tendsto_neg_log_measureReal_bowenBall_div (μ := μ) hdist hT_cont hT_surj hε
    have ht_enn : Tendsto (fun n : ℕ ↦ negLogENNReal (μ (bowenBall T n x ε)) / (n : ℝ≥0∞))
        atTop (𝓝 (ENNReal.ofReal (dynamicalPartitionEntropy T μ
          (cosetFinpartition (ballAddSubgroup G hdist hε))))) := by
      refine (ENNReal.tendsto_ofReal ht_real).congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
      have hpos_m : 0 < μ.real (bowenBall T n 0 ε) := measureReal_bowenBall_pos T hdist hT_cont n hε
      have hne0 : μ (bowenBall T n x ε) ≠ 0 := by
        rw [measure_bowenBall_eq_center T hdist n x hε]
        exact fun h0 ↦ hpos_m.ne' (by simp [Measure.real, h0])
      dsimp only
      rw [negLogENNReal_of_ne_zero hne0, measure_bowenBall_eq_center T hdist n x hε,
        ← Measure.real, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hn)]
    exact ⟨ht_enn.liminf_eq, ht_enn.limsup_eq⟩
  refine ⟨G, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, μ, hProb,
    T, hT_cont, hT_mp, hks, hpos, fun x ↦ ?_⟩
  have hsup : (⨆ (ε : ℝ) (hε : 0 < ε), ENNReal.ofReal (dynamicalPartitionEntropy T μ
      (cosetFinpartition (ballAddSubgroup G hdist hε)))) = kolmogorovSinaiEntropy T μ :=
    (kolmogorovSinaiEntropy_eq_iSup_cosetFinpartition (μ := μ) hdist hT_cont hT_surj).symm
  have hlow : brinKatokLowerEntropy μ T x = ENNReal.ofReal (Real.log 2) := by
    rw [brinKatokLowerEntropy_def]
    simp only [Set.mem_Ioi]
    rw [iSup_congr fun ε ↦ iSup_congr fun (hε : 0 < ε) ↦ (hscale x hε).1, hsup, hks]
  have hup : brinKatokUpperEntropy μ T x = ENNReal.ofReal (Real.log 2) := by
    rw [brinKatokUpperEntropy_def]
    simp only [Set.mem_Ioi]
    rw [iSup_congr fun ε ↦ iSup_congr fun (hε : 0 < ε) ↦ (hscale x hε).2, hsup, hks]
  have hlog2_ne0 : ENNReal.ofReal (Real.log 2) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.log_pos one_lt_two)).ne'
  refine ⟨hlow, hup, ?_, ?_⟩
  · rw [brinKatokLowerEntropyBaseTwo_def, hlow,
      ENNReal.inv_mul_cancel hlog2_ne0 ENNReal.ofReal_ne_top]
  · rw [brinKatokUpperEntropyBaseTwo_def, hup,
      ENNReal.inv_mul_cancel hlog2_ne0 ENNReal.ofReal_ne_top]

end Witnesses

end PaperLib.MeasureTheory
