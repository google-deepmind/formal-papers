module

public import PaperLib.MeasureTheory.Geometric.SubspaceBall
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Measure.Support

import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

/-!
# Locally Uniform Measures and the Kowalski--Preiss Conjecture

This module introduces the paper-independent theory of **locally $k$-uniform measures** and
**locally uniformly distributed measures** on a metric Borel space $(E, d)$, together with the open
**Kowalski--Preiss locally quadratic conjecture** in codimension $1$:

1. **Locally $k$-uniform measures (`MeasureTheory.IsLocallyUniformMeasure`)**: a measure $\mu$ on a
   metric Borel space $E$ such that $\mu(B(x, r)) = V_k r^k$ for every $x \in \mathrm{supp}\,\mu$
   and $0 < r \le 1$, where $V_k = \text{EuclideanSpace.unitBallVolume}\ k$ is the $k$-dimensional
   Euclidean unit-ball volume.
2. **Locally uniformly distributed measures
   (`MeasureTheory.IsLocallyUniformlyDistributedMeasure`)**:
   a measure $\mu$ on $E$ such that $0 < \mu(B(x, r)) = \mu(B(y, r)) < \infty$ for all
   $x, y \in \mathrm{supp}\,\mu$ and $0 < r \le 1$.
3. **Structural properties & witnesses**: every locally $k$-uniform measure is locally uniformly
   distributed and locally finite (hence regular on proper/$\sigma$-compact spaces); closed-ball
   mass formulas follow via radial continuity; the definitions are invariant under surjective
   isometries; Euclidean $k$-Hausdorff measure restricted to any $k$-dimensional affine subspace
   is locally $k$-uniform; and Dirac masses $\delta_0$ and $2\delta_0$ separate dimensions and
   locally uniformly distributed from locally uniform measures.
4. **Open Conjecture (`MeasureTheory.KowalskiPreissLocallyQuadraticConjecture`)**: Kowalski--Preiss
   (1987, Conjecture 5.14) asserting that for any locally $n$-uniform measure $\mu$ on
   $\mathbb{R}^{n+1}$ (locally finite and Borel regular automatically in Euclidean space), each
   connected component of $\mathrm{supp}\,\mu$ is contained in the zero set of a nonzero real
   polynomial of total degree at most $2$.

## Main declarations

- `MeasureTheory.IsLocallyUniformMeasure`, `MeasureTheory.isLocallyUniformMeasure_def`,
  `MeasureTheory.isLocallyUniformMeasure_iff`
- `MeasureTheory.IsLocallyUniformlyDistributedMeasure`,
  `MeasureTheory.isLocallyUniformlyDistributedMeasure_def`,
  `MeasureTheory.isLocallyUniformlyDistributedMeasure_iff`
- `MeasureTheory.IsLocallyUniformMeasure.isLocallyUniformlyDistributedMeasure`,
  `MeasureTheory.IsLocallyUniformlyDistributedMeasure.smul_pos`,
  `MeasureTheory.IsLocallyUniformlyDistributedMeasure.isLocallyFiniteMeasure`,
  `MeasureTheory.IsLocallyUniformMeasure.isLocallyFiniteMeasure`,
  `MeasureTheory.IsLocallyUniformMeasure.eq_zero_of_support_empty`,
  `MeasureTheory.IsLocallyUniformMeasure.closedBall_eq`,
  `MeasureTheory.IsLocallyUniformlyDistributedMeasure.closedBall_eq`,
  `MeasureTheory.IsLocallyUniformMeasure.map_isometryEquiv`,
  `MeasureTheory.IsLocallyUniformlyDistributedMeasure.map_isometryEquiv`,
  `MeasureTheory.isLocallyUniformMeasure_euclideanHausdorffMeasure_affineSubspace`,
  `MeasureTheory.isLocallyUniformMeasure_euclideanSpace_volume`,
  `MeasureTheory.isLocallyUniformMeasure_zero`,
  `MeasureTheory.isLocallyUniformMeasure_dirac_zero`,
  `MeasureTheory.not_isLocallyUniformMeasure_dirac_one`,
  `MeasureTheory.isLocallyUniformlyDistributedMeasure_two_smul_dirac`,
  `MeasureTheory.not_isLocallyUniformMeasure_two_smul_dirac`
- `MeasureTheory.KowalskiPreissLocallyQuadraticConjecture`,
  `MeasureTheory.kowalskiPreissLocallyQuadraticConjecture_def`,
  `MeasureTheory.kowalskiPreissLocallyQuadraticConjecture_iff`,
  `MeasureTheory.isLocallyUniformMeasure_affineSubspace_mem_quadraticZeroSet`

## References

* Max Engelstein, Ignasi Guillén-Mola, *Unique continuation for locally uniformly distributed
  measures*, arXiv:2501.13869 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric MeasureTheory Set
open scoped ENNReal Pointwise RealInnerProductSpace Topology

namespace MeasureTheory

/-! ### 1. Locally k-Uniform and Locally Uniformly Distributed Measures -/

section Definitions

variable {E : Type*} [MetricSpace E] [MeasurableSpace E]

/-- A measure `μ` on a metric space `E` is **locally `k`-uniform** if for every `x ∈ μ.support`
and every `0 < r ≤ 1`,
`μ (Metric.ball x r) = ENNReal.ofReal (EuclideanSpace.unitBallVolume k * r ^ k)`. -/
@[expose]
def IsLocallyUniformMeasure (k : ℕ) (μ : Measure E) : Prop :=
  ∀ x ∈ μ.support, ∀ r : ℝ, 0 < r → r ≤ 1 →
    μ (Metric.ball x r) = ENNReal.ofReal (EuclideanSpace.unitBallVolume k * r ^ k)

/-- Definitional unfolding of `MeasureTheory.IsLocallyUniformMeasure`. -/
theorem isLocallyUniformMeasure_def (k : ℕ) (μ : Measure E) :
    IsLocallyUniformMeasure k μ =
      (∀ x ∈ μ.support, ∀ r : ℝ, 0 < r → r ≤ 1 →
        μ (Metric.ball x r) = ENNReal.ofReal (EuclideanSpace.unitBallVolume k * r ^ k)) := rfl

/-- Characterization of `MeasureTheory.IsLocallyUniformMeasure`. -/
@[simp, grind =]
theorem isLocallyUniformMeasure_iff {k : ℕ} {μ : Measure E} :
    IsLocallyUniformMeasure k μ ↔
      ∀ x ∈ μ.support, ∀ r : ℝ, 0 < r → r ≤ 1 →
        μ (Metric.ball x r) = ENNReal.ofReal (EuclideanSpace.unitBallVolume k * r ^ k) := Iff.rfl

/-- A measure `μ` on a metric space `E` is **locally uniformly distributed** if for all
`x, y ∈ μ.support` and every `0 < r ≤ 1`, `0 < μ (Metric.ball x r)`,
`μ (Metric.ball x r) = μ (Metric.ball y r)`, and `μ (Metric.ball x r) < ⊤`. -/
@[expose]
def IsLocallyUniformlyDistributedMeasure (μ : Measure E) : Prop :=
  ∀ x ∈ μ.support, ∀ y ∈ μ.support, ∀ r : ℝ, 0 < r → r ≤ 1 →
    0 < μ (Metric.ball x r) ∧ μ (Metric.ball x r) = μ (Metric.ball y r) ∧ μ (Metric.ball x r) < ⊤

/-- Definitional unfolding of `MeasureTheory.IsLocallyUniformlyDistributedMeasure`. -/
theorem isLocallyUniformlyDistributedMeasure_def (μ : Measure E) :
    IsLocallyUniformlyDistributedMeasure μ =
      (∀ x ∈ μ.support, ∀ y ∈ μ.support, ∀ r : ℝ, 0 < r → r ≤ 1 →
        0 < μ (Metric.ball x r) ∧
          μ (Metric.ball x r) = μ (Metric.ball y r) ∧ μ (Metric.ball x r) < ⊤) := rfl

/-- Characterization of `MeasureTheory.IsLocallyUniformlyDistributedMeasure`. -/
@[simp, grind =]
theorem isLocallyUniformlyDistributedMeasure_iff {μ : Measure E} :
    IsLocallyUniformlyDistributedMeasure μ ↔
      ∀ x ∈ μ.support, ∀ y ∈ μ.support, ∀ r : ℝ, 0 < r → r ≤ 1 →
        0 < μ (Metric.ball x r) ∧
          μ (Metric.ball x r) = μ (Metric.ball y r) ∧ μ (Metric.ball x r) < ⊤ := Iff.rfl

end Definitions

/-! ### 2. Structural Properties: Implication, Local Finiteness, Closed Balls, and Isometry -/

section BasicProperties

variable {E : Type*} [MetricSpace E] [MeasurableSpace E]

/-- Every locally `k`-uniform measure is locally uniformly distributed. -/
theorem IsLocallyUniformMeasure.isLocallyUniformlyDistributedMeasure {k : ℕ} {μ : Measure E}
    (hμ : IsLocallyUniformMeasure k μ) :
    IsLocallyUniformlyDistributedMeasure μ := by
  intro x hx y hy r hr0 hr1
  have hpos : 0 < EuclideanSpace.unitBallVolume k * r ^ k :=
    mul_pos (EuclideanSpace.unitBallVolume_pos k) (pow_pos hr0 k)
  rw [hμ x hx r hr0 hr1, hμ y hy r hr0 hr1]
  exact ⟨ENNReal.ofReal_pos.mpr hpos, rfl, ENNReal.ofReal_lt_top⟩

/-- A locally uniformly distributed measure scales cleanly under positive finite scalar
multiplication `c • μ` (`0 < c < ⊤`). -/
theorem IsLocallyUniformlyDistributedMeasure.smul_pos {μ : Measure E}
    (hμ : IsLocallyUniformlyDistributedMeasure μ) {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ⊤) :
    IsLocallyUniformlyDistributedMeasure (c • μ) := by
  have hsupp : (c • μ).support = μ.support := by
    ext x
    simp only [Measure.mem_support_iff_forall, smul_apply, smul_eq_mul,
      ENNReal.mul_pos_iff]
    exact ⟨fun h U hU ↦ (h U hU).2, fun h U hU ↦ ⟨pos_iff_ne_zero.mpr hc0, h U hU⟩⟩
  intro x hx y hy r hr0 hr1
  rw [hsupp] at hx hy
  obtain ⟨hpos, heq, hlt⟩ := hμ x hx y hy r hr0 hr1
  simp only [smul_apply, smul_eq_mul]
  exact ⟨ENNReal.mul_pos hc0 hpos.ne', congrArg (c * ·) heq, ENNReal.mul_lt_top hc.lt_top hlt⟩

/-- Every locally uniformly distributed measure on a second-countable metric Borel space is
locally finite (and hence Borel regular on `σ`-compact proper spaces such as `ℝ^{n+1}`). -/
theorem IsLocallyUniformlyDistributedMeasure.isLocallyFiniteMeasure
    [SecondCountableTopology E] {μ : Measure E}
    (hμ : IsLocallyUniformlyDistributedMeasure μ) :
    IsLocallyFiniteMeasure μ := by
  refine ⟨fun x ↦ ?_⟩
  by_cases hx_supp : ∃ y ∈ μ.support, dist x y < (1 / 2 : ℝ)
  · obtain ⟨y, hy, hxy⟩ := hx_supp
    refine ⟨Metric.ball x (1 / 2 : ℝ), Metric.ball_mem_nhds x (by norm_num), ?_⟩
    have hsub : Metric.ball x (1 / 2 : ℝ) ⊆ Metric.ball y 1 := by
      intro z hz
      rw [Metric.mem_ball] at hz ⊢
      linarith [dist_triangle z x y, dist_comm x y]
    exact (measure_mono hsub).trans_lt (hμ y hy y hy 1 one_pos le_rfl).2.2
  · push Not at hx_supp
    refine ⟨Metric.ball x (1 / 2 : ℝ), Metric.ball_mem_nhds x (by norm_num), ?_⟩
    have hdisj : Metric.ball x (1 / 2 : ℝ) ⊆ μ.supportᶜ := fun z hz hzm ↦
      (hx_supp z hzm).not_gt (by simpa [Metric.mem_ball, dist_comm] using hz)
    have hnull : μ (Metric.ball x (1 / 2 : ℝ)) = 0 :=
      measure_mono_null hdisj Measure.measure_compl_support
    rw [hnull]
    exact ENNReal.zero_lt_top

/-- Every locally `k`-uniform measure on a second-countable metric Borel space is locally finite. -/
theorem IsLocallyUniformMeasure.isLocallyFiniteMeasure
    [SecondCountableTopology E] {k : ℕ} {μ : Measure E}
    (hμ : IsLocallyUniformMeasure k μ) :
    IsLocallyFiniteMeasure μ :=
  hμ.isLocallyUniformlyDistributedMeasure.isLocallyFiniteMeasure

/-- If a measure on a second-countable metric space has empty support, it is zero. -/
theorem IsLocallyUniformMeasure.eq_zero_of_support_empty
    [SecondCountableTopology E] {μ : Measure E}
    (hsupp : μ.support = ∅) :
    μ = 0 :=
  Measure.support_eq_empty_iff.mp hsupp

/-- Closed-ball equality for locally `k`-uniform measures: for `x ∈ μ.support` and `0 < r < 1`,
`μ (Metric.closedBall x r) = ENNReal.ofReal (EuclideanSpace.unitBallVolume k * r ^ k)`. -/
theorem IsLocallyUniformMeasure.closedBall_eq {k : ℕ} {μ : Measure E}
    (hμ : IsLocallyUniformMeasure k μ) {x : E} (hx : x ∈ μ.support) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) :
    μ (Metric.closedBall x r) = ENNReal.ofReal (EuclideanSpace.unitBallVolume k * r ^ k) := by
  have h_le :
      ENNReal.ofReal (EuclideanSpace.unitBallVolume k * r ^ k) ≤ μ (Metric.closedBall x r) := by
    rw [← hμ x hx r hr0 hr1.le]
    exact measure_mono Metric.ball_subset_closedBall
  have h_ge :
      μ (Metric.closedBall x r) ≤ ENNReal.ofReal (EuclideanSpace.unitBallVolume k * r ^ k) := by
    have htend :
        Tendsto (fun s : ℝ ↦ ENNReal.ofReal (EuclideanSpace.unitBallVolume k * s ^ k))
          (𝓝[>] r) (𝓝 (ENNReal.ofReal (EuclideanSpace.unitBallVolume k * r ^ k))) :=
      (ENNReal.continuous_ofReal.comp
        (continuous_const.mul (continuous_pow k))).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    refine ge_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsGT hr1] with s ⟨hrs, hs1⟩
    rw [← hμ x hx s (hr0.trans hrs) hs1.le]
    exact measure_mono (Metric.closedBall_subset_ball hrs)
  exact le_antisymm h_ge h_le

/-- Closed-ball equality for locally uniformly distributed measures: if `x, y ∈ μ.support` and
`0 < r < 1`, then `μ (Metric.closedBall x r) = μ (Metric.closedBall y r)`. -/
theorem IsLocallyUniformlyDistributedMeasure.closedBall_eq [BorelSpace E] {μ : Measure E}
    (hμ : IsLocallyUniformlyDistributedMeasure μ) {x y : E}
    (hx : x ∈ μ.support) (hy : y ∈ μ.support) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    μ (Metric.closedBall x r) = μ (Metric.closedBall y r) := by
  have hseq (z : E) (hz : z ∈ μ.support) :
      Tendsto (fun n : ℕ ↦ μ (Metric.ball z (r + (1 - r) / ((n : ℝ) + 2)))) atTop
        (𝓝 (μ (Metric.closedBall z r))) := by
    have hrad_gt (n : ℕ) : r < r + (1 - r) / ((n : ℝ) + 2) := by
      have h1 : 0 < 1 - r := sub_pos.mpr hr1
      have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      linarith [div_pos h1 h2]
    have hrad_le1 (n : ℕ) : r + (1 - r) / ((n : ℝ) + 2) ≤ 1 := by
      have h1 : 0 < 1 - r := sub_pos.mpr hr1
      have h2 : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hdiv : (1 - r) / ((n : ℝ) + 2) ≤ 1 - r := div_le_self h1.le h2
      linarith
    have hinter :
        (⋂ n : ℕ, Metric.ball z (r + (1 - r) / ((n : ℝ) + 2))) = Metric.closedBall z r := by
      ext w
      simp only [mem_iInter, Metric.mem_ball, Metric.mem_closedBall]
      constructor
      · intro hw
        have ht0 : Tendsto (fun n : ℕ ↦ (1 - r) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have hlim : Tendsto (fun n : ℕ ↦ r + (1 - r) / ((n : ℝ) + 2)) atTop (𝓝 r) := by
          simpa using tendsto_const_nhds.add ht0
        exact ge_of_tendsto hlim (Eventually.of_forall fun n ↦ (hw n).le)
      · intro hw n
        exact hw.trans_lt (hrad_gt n)
    rw [← hinter]
    refine MeasureTheory.tendsto_measure_iInter_atTop
      (fun n ↦ Metric.isOpen_ball.measurableSet.nullMeasurableSet)
      (fun m n hmn ↦ Metric.ball_subset_ball (by gcongr))
      ⟨0, (hμ z hz z hz _ (hr0.trans (hrad_gt 0)) (hrad_le1 0)).2.2.ne⟩
  have hfun : (fun n : ℕ ↦ μ (Metric.ball x (r + (1 - r) / ((n : ℝ) + 2)))) =
      fun n : ℕ ↦ μ (Metric.ball y (r + (1 - r) / ((n : ℝ) + 2))) := by
    ext n
    have h1 : 0 < 1 - r := sub_pos.mpr hr1
    have hpos : 0 < r + (1 - r) / ((n : ℝ) + 2) := by positivity
    have hle1 : r + (1 - r) / ((n : ℝ) + 2) ≤ 1 := by
      have hdiv : (1 - r) / ((n : ℝ) + 2) ≤ 1 - r :=
        div_le_self h1.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
      linarith
    exact (hμ x hx y hy _ hpos hle1).2.1
  exact tendsto_nhds_unique (hseq x hx) (hfun ▸ hseq y hy)

private theorem support_map_isometryEquiv {F : Type*} [MetricSpace F] [MeasurableSpace F]
    [BorelSpace E] [BorelSpace F] (μ : Measure E) (e : E ≃ᵢ F) :
    (μ.map e).support = e '' μ.support := by
  ext y
  have heq : (e.symm y ∈ μ.support) ↔ y ∈ (μ.map e).support := by
    rw [Measure.mem_support_iff_forall, Measure.mem_support_iff_forall]
    constructor
    · intro hx U hU
      have hpre : e ⁻¹' U ∈ 𝓝 (e.symm y) := by
        simpa using e.continuous.continuousAt (by simpa using hU)
      obtain ⟨V, hVsub, hVopen, hyV⟩ := _root_.mem_nhds_iff.mp hpre
      have hVpos : 0 < μ V := hx V (hVopen.mem_nhds hyV)
      have heVopen : IsOpen (e '' V) := e.toHomeomorph.isOpenMap V hVopen
      have heVsub : e '' V ⊆ U := by
        rintro _ ⟨x, hxV, rfl⟩
        exact hVsub hxV
      have heV_eq : e ⁻¹' (e '' V) = V := e.injective.preimage_image V
      calc
        0 < μ V := hVpos
        _ = μ (e ⁻¹' (e '' V)) := by rw [heV_eq]
        _ = (μ.map e) (e '' V) :=
          (Measure.map_apply e.continuous.measurable heVopen.measurableSet).symm
        _ ≤ (μ.map e) U := measure_mono heVsub
    · intro hy U hU
      obtain ⟨V, hVsub, hVopen, hyV⟩ := _root_.mem_nhds_iff.mp hU
      have hV'open : IsOpen (e '' V) := e.toHomeomorph.isOpenMap V hVopen
      have hV'nhds : e '' V ∈ 𝓝 y := hV'open.mem_nhds ⟨e.symm y, hyV, e.apply_symm_apply y⟩
      have hpos : 0 < (μ.map e) (e '' V) := hy (e '' V) hV'nhds
      rw [Measure.map_apply e.continuous.measurable hV'open.measurableSet,
        e.injective.preimage_image] at hpos
      exact hpos.trans_le (measure_mono hVsub)
  constructor
  · intro hy
    exact ⟨e.symm y, heq.mpr hy, e.apply_symm_apply y⟩
  · rintro ⟨x, hx, rfl⟩
    exact heq.mp (by simpa using hx)

/-- A surjective isometry preserves `IsLocallyUniformMeasure`. -/
theorem IsLocallyUniformMeasure.map_isometryEquiv {F : Type*} [MetricSpace F] [MeasurableSpace F]
    [BorelSpace E] [BorelSpace F]
    {k : ℕ} {μ : Measure E} (hμ : IsLocallyUniformMeasure k μ) (e : E ≃ᵢ F) :
    IsLocallyUniformMeasure k (μ.map e) := by
  intro y hy r hr0 hr1
  rw [support_map_isometryEquiv] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  rw [Measure.map_apply e.continuous.measurable Metric.isOpen_ball.measurableSet,
    e.isometry.preimage_ball x r, hμ x hx r hr0 hr1]

/-- A surjective isometry preserves `IsLocallyUniformlyDistributedMeasure`. -/
theorem IsLocallyUniformlyDistributedMeasure.map_isometryEquiv {F : Type*} [MetricSpace F]
    [MeasurableSpace F] [BorelSpace E] [BorelSpace F]
    {μ : Measure E} (hμ : IsLocallyUniformlyDistributedMeasure μ) (e : E ≃ᵢ F) :
    IsLocallyUniformlyDistributedMeasure (μ.map e) := by
  intro y₁ hy₁ y₂ hy₂ r hr0 hr1
  rw [support_map_isometryEquiv] at hy₁ hy₂
  obtain ⟨x₁, hx₁, rfl⟩ := hy₁
  obtain ⟨x₂, hx₂, rfl⟩ := hy₂
  rw [Measure.map_apply e.continuous.measurable Metric.isOpen_ball.measurableSet,
    Measure.map_apply e.continuous.measurable Metric.isOpen_ball.measurableSet,
    e.isometry.preimage_ball x₁ r, e.isometry.preimage_ball x₂ r]
  exact hμ x₁ hx₁ x₂ hx₂ r hr0 hr1

end BasicProperties

/-! ### 3. Canonical Examples and Counterexamples -/

section Examples

/-- The zero measure is vacuously locally `k`-uniform for every `k`. -/
theorem isLocallyUniformMeasure_zero {E : Type*} [MetricSpace E] [MeasurableSpace E] (k : ℕ) :
    IsLocallyUniformMeasure k (0 : Measure E) := by
  intro x hx
  simp at hx

/-- Euclidean $k$-Hausdorff measure `μHE[k]` restricted to an affine subspace `P` of direction
dimension `k` in a finite-dimensional real inner product space `E` is locally `k`-uniform. -/
theorem isLocallyUniformMeasure_euclideanHausdorffMeasure_affineSubspace
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (P : AffineSubspace ℝ E) {k : ℕ} (hk : Module.finrank ℝ P.direction = k) :
    IsLocallyUniformMeasure k ((μHE[k] : Measure E).restrict (P : Set E)) := by
  intro x hx r hr0 hr1
  have hxP : x ∈ (P : Set E) := by
    have hsub := Measure.support_restrict_subset (μ := (μHE[k] : Measure E)) (s := (P : Set E))
    have hxcl : x ∈ closure (P : Set E) := (hsub hx).1
    rwa [(P.isClosed_of_finiteDimensional).closure_eq] at hxcl
  rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet]
  let W : Submodule ℝ E := P.direction
  have hPeq : (P : Set E) = x +ᵥ (W : Set E) := by
    ext y
    simp only [Set.mem_vadd_set, SetLike.mem_coe]
    constructor
    · intro hy
      refine ⟨y -ᵥ x, AffineSubspace.vsub_mem_direction hy hxP, ?_⟩
      change x + (y - x) = y
      abel
    · rintro ⟨v, hv, rfl⟩
      change x + v ∈ P
      rw [add_comm]
      exact AffineSubspace.vadd_mem_of_mem_direction hv hxP
  let T : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] W :=
    ((stdOrthonormalBasis ℝ W).reindex (finCongr hk)).repr.symm
  have hiso : Isometry (W.subtype ∘ T) := isometry_subtypeVal.comp T.isometry
  have hball_eq :
      (W : Set E) ∩ Metric.ball (0 : E) r =
        (W.subtype ∘ T) '' Metric.ball (0 : EuclideanSpace ℝ (Fin k)) r :=
    (EuclideanSpace.image_ball_subspaceIsometry W T r).symm
  have hvadd_eq :
      Metric.ball x r ∩ (P : Set E) = x +ᵥ ((W : Set E) ∩ Metric.ball (0 : E) r) := by
    rw [hPeq, Set.inter_comm]
    ext y
    simp only [Set.mem_inter_iff, Set.mem_vadd_set, Metric.mem_ball]
    constructor
    · rintro ⟨⟨v, hv, rfl⟩, hy⟩
      refine ⟨v, ⟨hv, ?_⟩, rfl⟩
      simpa [dist_eq_norm] using hy
    · rintro ⟨v, ⟨hv, hvnorm⟩, rfl⟩
      refine ⟨⟨v, hv, rfl⟩, ?_⟩
      simpa [dist_eq_norm] using hvnorm
  have hvol :
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) r) =
        ENNReal.ofReal (EuclideanSpace.unitBallVolume k * r ^ k) := by
    have hclosed := EuclideanSpace.volume_closedBall_eq_ofReal k hr0.le
    by_cases hk0 : k = 0
    · subst hk0
      have h0 : Metric.ball (0 : EuclideanSpace ℝ (Fin 0)) r =
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 0)) r := by
        ext z
        simp [Subsingleton.elim z 0, hr0, hr0.le]
      rw [h0, hclosed]
    · have : Nontrivial (EuclideanSpace ℝ (Fin k)) :=
        Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using Nat.pos_of_ne_zero hk0)
      rw [← Measure.addHaar_closedBall_eq_addHaar_ball volume 0 r, hclosed]
  rw [hvadd_eq, measure_vadd, hball_eq, hiso.euclideanHausdorffMeasure_image,
    EuclideanSpace.euclideanHausdorffMeasure_eq_volume, hvol]

/-- Lebesgue volume on `EuclideanSpace ℝ (Fin k)` is locally `k`-uniform. -/
theorem isLocallyUniformMeasure_euclideanSpace_volume (k : ℕ) :
    IsLocallyUniformMeasure k (volume : Measure (EuclideanSpace ℝ (Fin k))) := by
  have heq : (volume : Measure (EuclideanSpace ℝ (Fin k))) =
      ((μHE[k] : Measure (EuclideanSpace ℝ (Fin k))).restrict
        ((⊤ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin k))) :
          Set (EuclideanSpace ℝ (Fin k)))) := by
    rw [AffineSubspace.top_coe, Measure.restrict_univ,
      EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
  rw [heq]
  exact isLocallyUniformMeasure_euclideanHausdorffMeasure_affineSubspace
    (⊤ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin k)))
    (by rw [AffineSubspace.direction_top, finrank_top, finrank_euclideanSpace_fin])

/-- The Dirac mass `Measure.dirac x` at a point `x` is locally `0`-uniform. -/
theorem isLocallyUniformMeasure_dirac_zero {E : Type*} [MetricSpace E] [MeasurableSpace E]
    [BorelSpace E] (x : E) :
    IsLocallyUniformMeasure 0 (Measure.dirac x) := by
  intro y hy r hr0 hr1
  have hyx : y = x := by
    by_contra hne
    have hcompl : ({x}ᶜ : Set E) ∈ 𝓝 y := isOpen_compl_singleton.mem_nhds hne
    have hpos := (Measure.mem_support_iff_forall _).mp hy ({x}ᶜ) hcompl
    simp at hpos
  subst hyx
  simp [Metric.mem_ball_self hr0]

/-- The Dirac mass `Measure.dirac 0` on `EuclideanSpace ℝ (Fin 1)` is not locally `1`-uniform,
witnessing strict separation of dimensions `0` and `1`. -/
theorem not_isLocallyUniformMeasure_dirac_one :
    ¬ IsLocallyUniformMeasure 1 (Measure.dirac (0 : EuclideanSpace ℝ (Fin 1))) := by
  intro h
  have hsupp : (0 : EuclideanSpace ℝ (Fin 1)) ∈
      (Measure.dirac (0 : EuclideanSpace ℝ (Fin 1))).support := by
    rw [Measure.mem_support_iff_forall]
    intro U hU
    simp [mem_of_mem_nhds hU]
  have heq := h 0 hsupp (1 / 4 : ℝ) (by norm_num) (by norm_num)
  have hL : (Measure.dirac (0 : EuclideanSpace ℝ (Fin 1))) (Metric.ball 0 (1 / 4 : ℝ)) = 1 := by
    simp
  have hR : ENNReal.ofReal (EuclideanSpace.unitBallVolume 1 * (1 / 4 : ℝ) ^ 1) =
      ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [EuclideanSpace.unitBallVolume_one]
    norm_num
  rw [hL, hR] at heq
  have h1 : (1 : ℝ) = 1 / 2 := by
    have := congrArg ENNReal.toReal heq
    simp at this
  norm_num at h1

/-- `2 • Measure.dirac x` is locally uniformly distributed, separating
`IsLocallyUniformlyDistributedMeasure` from `IsLocallyUniformMeasure 0`. -/
theorem isLocallyUniformlyDistributedMeasure_two_smul_dirac {E : Type*} [MetricSpace E]
    [MeasurableSpace E] [BorelSpace E] (x : E) :
    IsLocallyUniformlyDistributedMeasure ((2 : ℝ≥0∞) • Measure.dirac x) := by
  intro y₁ hy₁ y₂ hy₂ r hr0 hr1
  have hsupp_sub : ((2 : ℝ≥0∞) • Measure.dirac x).support ⊆ {x} := by
    intro z hz
    by_contra hzx
    have h0 := (Measure.mem_support_iff_forall _).mp hz ({x}ᶜ) (isOpen_compl_singleton.mem_nhds hzx)
    simp at h0
  have hy1x : y₁ = x := hsupp_sub hy₁
  have hy2x : y₂ = x := hsupp_sub hy₂
  subst hy1x; subst hy2x
  simp [Metric.mem_ball_self hr0]

/-- `2 • Measure.dirac 0` on `EuclideanSpace ℝ (Fin 1)` is not locally `0`-uniform, witnessing that
locally uniformly distributed measures need not be locally `k`-uniform for any `k`. -/
theorem not_isLocallyUniformMeasure_two_smul_dirac (k : ℕ) :
    ¬ IsLocallyUniformMeasure k ((2 : ℝ≥0∞) • Measure.dirac (0 : EuclideanSpace ℝ (Fin 1))) := by
  intro h
  have hsupp : (0 : EuclideanSpace ℝ (Fin 1)) ∈
      ((2 : ℝ≥0∞) • Measure.dirac (0 : EuclideanSpace ℝ (Fin 1))).support := by
    rw [Measure.mem_support_iff_forall]
    intro U hU
    simp [mem_of_mem_nhds hU]
  have heq := h 0 hsupp (1 / 2 : ℝ) (by norm_num) (by norm_num)
  have hL : ((2 : ℝ≥0∞) • Measure.dirac (0 : EuclideanSpace ℝ (Fin 1)))
      (Metric.ball 0 (1 / 2 : ℝ)) = 2 := by
    simp
  cases k with
  | zero =>
    rw [hL] at heq
    simp only [EuclideanSpace.unitBallVolume_zero, pow_zero, mul_one, ENNReal.ofReal_one] at heq
    norm_num at heq
  | succ m =>
    have heq' := h 0 hsupp (1 / 4 : ℝ) (by norm_num) (by norm_num)
    have hL' : ((2 : ℝ≥0∞) • Measure.dirac (0 : EuclideanSpace ℝ (Fin 1)))
        (Metric.ball 0 (1 / 4 : ℝ)) = 2 := by
      simp
    rw [hL] at heq
    rw [hL'] at heq'
    have heqR : EuclideanSpace.unitBallVolume (m + 1) * (1 / 2 : ℝ) ^ (m + 1) =
        EuclideanSpace.unitBallVolume (m + 1) * (1 / 4 : ℝ) ^ (m + 1) := by
      have h2 := congrArg ENNReal.toReal heq
      have h4 := congrArg ENNReal.toReal heq'
      rw [ENNReal.toReal_ofReal (mul_nonneg (EuclideanSpace.unitBallVolume_pos _).le
        (by positivity))] at h2
      rw [ENNReal.toReal_ofReal (mul_nonneg (EuclideanSpace.unitBallVolume_pos _).le
        (by positivity))] at h4
      exact h2.symm.trans h4
    have hpos := EuclideanSpace.unitBallVolume_pos (m + 1)
    have hpow : (1 / 2 : ℝ) ^ (m + 1) = (1 / 4 : ℝ) ^ (m + 1) :=
      mul_left_cancel₀ hpos.ne' heqR
    have hlt : (1 / 4 : ℝ) ^ (m + 1) < (1 / 2 : ℝ) ^ (m + 1) :=
      pow_lt_pow_left₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero m)
    exact hlt.ne hpow.symm

end Examples

/-! ### 4. Open Conjecture: Kowalski--Preiss Locally Quadratic Conjecture -/

section Conjecture

/-- **Kowalski--Preiss locally quadratic conjecture** (Kowalski and Preiss 1987, Conjecture 5.14):
Let $\mu$ be a locally $n$-uniform measure in $\mathbb{R}^{n+1}$ (`EuclideanSpace ℝ (Fin (n + 1))`,
automatically locally finite and Borel regular). Then each connected component of
$\mathrm{supp}\,\mu$ is contained in $\{x \mid P(x) = 0\}$ for some nonzero real polynomial
$P \in \mathbb{R}[X_0, \dots, X_n]$ of total degree at most $2$. -/
@[expose]
def KowalskiPreissLocallyQuadraticConjecture : Prop :=
  ∀ (n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))),
    IsLocallyUniformMeasure n μ →
    ∀ z₀ ∈ μ.support,
      ∃ P : MvPolynomial (Fin (n + 1)) ℝ,
        P ≠ 0 ∧ P.totalDegree ≤ 2 ∧
          connectedComponentIn μ.support z₀ ⊆ {x | MvPolynomial.eval x.ofLp P = 0}

/-- Definitional unfolding of `MeasureTheory.KowalskiPreissLocallyQuadraticConjecture`. -/
theorem kowalskiPreissLocallyQuadraticConjecture_def :
    KowalskiPreissLocallyQuadraticConjecture =
      (∀ (n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))),
        IsLocallyUniformMeasure n μ →
        ∀ z₀ ∈ μ.support,
          ∃ P : MvPolynomial (Fin (n + 1)) ℝ,
            P ≠ 0 ∧ P.totalDegree ≤ 2 ∧
              connectedComponentIn μ.support z₀ ⊆
                {x | MvPolynomial.eval x.ofLp P = 0}) := rfl

/-- Characterization of `MeasureTheory.KowalskiPreissLocallyQuadraticConjecture`. -/
@[simp, grind =]
theorem kowalskiPreissLocallyQuadraticConjecture_iff :
    KowalskiPreissLocallyQuadraticConjecture ↔
      ∀ (n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))),
        IsLocallyUniformMeasure n μ →
        ∀ z₀ ∈ μ.support,
          ∃ P : MvPolynomial (Fin (n + 1)) ℝ,
            P ≠ 0 ∧ P.totalDegree ≤ 2 ∧
              connectedComponentIn μ.support z₀ ⊆
                {x | MvPolynomial.eval x.ofLp P = 0} := Iff.rfl

/-- An $n$-dimensional affine hyperplane in $\mathbb{R}^{n+1}$ satisfies the conclusion of
`KowalskiPreissLocallyQuadraticConjecture` (for the canonical affine-linear polynomial of degree
at most $1 \le 2$). -/
theorem isLocallyUniformMeasure_affineSubspace_mem_quadraticZeroSet
    {n : ℕ} (P : AffineSubspace ℝ (EuclideanSpace ℝ (Fin (n + 1)))) [Nonempty P]
    (hdim : Module.finrank ℝ P.direction = n) :
    ∃ Q : MvPolynomial (Fin (n + 1)) ℝ,
      Q ≠ 0 ∧ Q.totalDegree ≤ 2 ∧
        ∀ z₀ ∈ ((μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict (P : Set _)).support,
          connectedComponentIn
            ((μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict (P : Set _)).support z₀ ⊆
            {x | MvPolynomial.eval x.ofLp Q = 0} := by
  have hlt : Module.finrank ℝ P.direction < Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by
    rw [hdim, finrank_euclideanSpace_fin]
    exact Nat.lt_succ_self n
  have hne : P.direction ≠ ⊤ := by
    intro htop
    rw [htop] at hlt
    simp only [finrank_top, finrank_euclideanSpace_fin] at hlt
    omega
  have hperp : P.directionᗮ ≠ ⊥ := by
    intro hbot
    apply hne
    have := congrArg Submodule.orthogonal hbot
    simpa [Submodule.orthogonal_orthogonal] using this
  obtain ⟨v, hv_mem, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hperp
  obtain ⟨p₀⟩ := ‹Nonempty P›
  let c : ℝ := ⟪(p₀ : EuclideanSpace ℝ (Fin (n + 1))), v⟫
  let Q : MvPolynomial (Fin (n + 1)) ℝ :=
    (∑ i : Fin (n + 1), MvPolynomial.C (v.ofLp i) * MvPolynomial.X i) - MvPolynomial.C c
  have hv_coord : ∃ i₀ : Fin (n + 1), v.ofLp i₀ ≠ 0 := by
    by_contra hzero
    push Not at hzero
    apply hv0
    ext i
    exact hzero i
  obtain ⟨i₀, hi₀⟩ := hv_coord
  have hQne : Q ≠ 0 := by
    intro h0
    have hs1 : (MvPolynomial.C c : MvPolynomial (Fin (n + 1)) ℝ).coeff
        (Finsupp.single i₀ 1) = 0 := by
      rw [MvPolynomial.coeff_C]
      split_ifs with h
      · have := congrArg (fun f : Fin (n + 1) →₀ ℕ ↦ f i₀) h
        simp at this
      · rfl
    have hsum :
        (∑ i : Fin (n + 1), MvPolynomial.C (v.ofLp i) * MvPolynomial.X i).coeff
            (Finsupp.single i₀ 1) =
          v.ofLp i₀ := by
      rw [MvPolynomial.coeff_sum]
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro j _ hj
        rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
        split_ifs with h
        · have := congrArg (fun f : Fin (n + 1) →₀ ℕ ↦ f j) h
          simp [hj.symm] at this
        · simp
      · intro h
        exact absurd (Finset.mem_univ i₀) h
    have hc0 : Q.coeff (Finsupp.single i₀ 1) = 0 := by
      rw [h0]
      simp
    rw [AddMonoidAlgebra.coeff_sub, sub_apply, hsum, hs1, sub_zero] at hc0
    exact hi₀ hc0
  have hdeg : Q.totalDegree ≤ 2 := by
    refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le ?_ ?_)
    · refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun i _ ↦ ?_)
      refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
      rw [MvPolynomial.totalDegree_C, zero_add, MvPolynomial.totalDegree_X]
      norm_num
    · rw [MvPolynomial.totalDegree_C]
      exact Nat.zero_le 2
  refine ⟨Q, hQne, hdeg, fun z₀ hz₀ x hx ↦ ?_⟩
  have hcomp_sub :
      connectedComponentIn
        ((μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict (P : Set _)).support z₀ ⊆
        (P : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
    intro y hy
    have hy_supp := connectedComponentIn_subset _ _ hy
    have hsub := Measure.support_restrict_subset
      (μ := (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + 1))))) (s := (P : Set _))
    have hy_cl := (hsub hy_supp).1
    rwa [(P.isClosed_of_finiteDimensional).closure_eq] at hy_cl
  have hxP : x ∈ (P : Set (EuclideanSpace ℝ (Fin (n + 1)))) := hcomp_sub hx
  have hinner : ⟪x -ᵥ (p₀ : EuclideanSpace ℝ (Fin (n + 1))), v⟫ = 0 := by
    have h0 := (Submodule.mem_orthogonal' _ _).mp hv_mem _
      (AffineSubspace.vsub_mem_direction hxP p₀.property)
    rwa [real_inner_comm] at h0
  rw [vsub_eq_sub, inner_sub_left, sub_eq_zero] at hinner
  have heval : MvPolynomial.eval x.ofLp Q =
      (∑ i : Fin (n + 1), v.ofLp i * x.ofLp i) - c := by
    simp [Q, map_sub, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
  have hinner_comm : (∑ i : Fin (n + 1), v.ofLp i * x.ofLp i) = ⟪x, v⟫ := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [RCLike.inner_apply]
  rw [Set.mem_ofPred_eq, heval, hinner_comm, hinner, sub_self]

end Conjecture

end MeasureTheory
