module

public import PaperLib.MeasureTheory.Geometric.VarifoldMetric
public import Mathlib.Probability.HasLaw
public import TauCeti.MeasureTheory.OptimalTransport.Coupling

import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.BoundedLipschitz

/-!
# Bounded-Lipschitz Metric and Weak-Topology Metrization on Probability Measures

This module develops the bounded-Lipschitz ($F$-metric) API and weak-topology metrization on
`MeasureTheory.ProbabilityMeasure M`, reusing `MeasureTheory.boundedLipDist`
(`PaperLib.MeasureTheory.Geometric.VarifoldMetric`), `Metric.lipschitzUnitSet`
(`PaperLib.Topology.MetricSpace.BoundedLipschitz`), and
`TauCeti.tendsto_probabilityMeasure_iff_iSup_abs_integral_sub_integral_boundedLipschitz`
(`TauCeti.MeasureTheory.OptimalTransport.Wasserstein.BoundedLipschitz`).

## Main declarations

- `MeasureTheory.boundedLipDist_le_two`,
  `MeasureTheory.abs_boundedLipDist_sub_boundedLipDist_le`,
  `MeasureTheory.boundedLipDist_le_integral_min_two_of_hasLaw`,
  `MeasureTheory.boundedLipDist_le_integral_dist_of_hasLaw`,
  `MeasureTheory.boundedLipDist_le_integral_min_two_of_isCoupling`,
  `MeasureTheory.boundedLipDist_le_integral_dist_of_isCoupling`,
  `MeasureTheory.boundedLipDist_le_add_two_mul_of_hasLaw`,
  `MeasureTheory.boundedLipDist_le_add_two_mul_of_isCoupling`.
- `Metric.mem_lipschitzUnitSet_iff_lipschitzWith_one`,
  `MeasureTheory.ofReal_boundedLipDist_eq_iSup`,
  `MeasureTheory.tendsto_probabilityMeasure_iff_tendsto_boundedLipDist`,
  `MeasureTheory.continuous_boundedLipDist`,
  `MeasureTheory.continuous_boundedLipDist_left`,
  `MeasureTheory.continuous_boundedLipDist_right`.
- `MeasureTheory.boundedLipBall`, `MeasureTheory.boundedLipBall_def`,
  `MeasureTheory.mem_boundedLipBall_iff`,
  `MeasureTheory.boundedLipClosedBall`, `MeasureTheory.boundedLipClosedBall_def`,
  `MeasureTheory.mem_boundedLipClosedBall_iff`,
  `MeasureTheory.mem_boundedLipBall_self`, `MeasureTheory.mem_boundedLipClosedBall_self`,
  `MeasureTheory.boundedLipBall_subset_boundedLipBall`,
  `MeasureTheory.boundedLipClosedBall_subset_boundedLipClosedBall`,
  `MeasureTheory.boundedLipBall_subset_boundedLipClosedBall`,
  `MeasureTheory.boundedLipClosedBall_subset_boundedLipBall`,
  `MeasureTheory.isOpen_boundedLipBall`, `MeasureTheory.isClosed_boundedLipClosedBall`,
  `MeasureTheory.boundedLipBall_mem_nhds`, `MeasureTheory.boundedLipClosedBall_mem_nhds`,
  `MeasureTheory.nhds_eq_comap_boundedLipDist`,
  `MeasureTheory.mem_nhds_iff_exists_boundedLipBall`,
  `MeasureTheory.mem_nhds_iff_exists_boundedLipClosedBall`,
  `MeasureTheory.isOpen_iff_forall_boundedLipBall`,
  `MeasureTheory.isOpen_iff_forall_boundedLipClosedBall`.
- `MeasureTheory.tendsto_sInf_boundedLipClosedBall_of_lowerSemicontinuousAt`,
  `MeasureTheory.tendsto_sInf_boundedLipClosedBall_of_lowerSemicontinuous`,
  `MeasureTheory.tendsto_sInf_boundedLipBall_of_lowerSemicontinuousAt`,
  `MeasureTheory.tendsto_sInf_boundedLipBall_of_lowerSemicontinuous`.
- `MeasureTheory.boundedLipDist_dirac_probabilityMeasure`,
  `MeasureTheory.boundedLipDist_toProbabilityMeasure_dirac_zero_one`,
  `MeasureTheory.boundedLipDist_toProbabilityMeasure_dirac_zero_three`,
  `MeasureTheory.dirac_one_mem_boundedLipBall_dirac_zero_real`,
  `MeasureTheory.dirac_three_notMem_boundedLipBall_dirac_zero_real`,
  `MeasureTheory.dirac_three_mem_boundedLipClosedBall_dirac_zero_real`,
  `MeasureTheory.dirac_one_notMem_boundedLipClosedBall_dirac_zero_half_real`,
  `MeasureTheory.boundedLipDist_hasLaw_coupling_witness_real`,
  `MeasureTheory.tendsto_sInf_boundedLipBall_diracIndicator_real`.

## References

* Rangel Baldasso, Roberto I. Oliveira, Alan Pereira, Guilherme Reis, *A proof of Sanov's
  Theorem via discretizations*, arXiv:2112.04280 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function ProbabilityTheory Set Topology
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### Coupling and Universal Bounds on `ProbabilityMeasure` -/

section CouplingBounds

variable {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M]

/-- Universal upper bound on the bounded-Lipschitz distance between two probability measures:
$d_{\mathrm{BL}}(\mu, \nu) \le 2$. -/
theorem boundedLipDist_le_two (μ ν : ProbabilityMeasure M) :
    boundedLipDist (μ : Measure M) (ν : Measure M) ≤ 2 :=
  (boundedLipDist_le_add_measureReal_univ (μ : Measure M) (ν : Measure M)).trans_eq
    (by norm_num)

/-- Four-point triangle inequality for `boundedLipDist` on finite measures:
$|d_{\mathrm{BL}}(\mu_1, \nu_1) - d_{\mathrm{BL}}(\mu_2, \nu_2)| \le
d_{\mathrm{BL}}(\mu_1, \mu_2) + d_{\mathrm{BL}}(\nu_1, \nu_2)$. -/
theorem abs_boundedLipDist_sub_boundedLipDist_le (μ₁ μ₂ ν₁ ν₂ : Measure M)
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂] :
    |boundedLipDist μ₁ ν₁ - boundedLipDist μ₂ ν₂| ≤
      boundedLipDist μ₁ μ₂ + boundedLipDist ν₁ ν₂ := by
  have h1 : boundedLipDist μ₁ ν₁ - boundedLipDist μ₂ ν₂ ≤
      boundedLipDist μ₁ μ₂ + boundedLipDist ν₁ ν₂ := by
    have htri1 := boundedLipDist_triangle μ₁ μ₂ ν₁
    have htri2 := boundedLipDist_triangle μ₂ ν₂ ν₁
    rw [boundedLipDist_comm ν₂ ν₁] at htri2
    linarith
  have h2 : boundedLipDist μ₂ ν₂ - boundedLipDist μ₁ ν₁ ≤
      boundedLipDist μ₁ μ₂ + boundedLipDist ν₁ ν₂ := by
    have htri1 := boundedLipDist_triangle μ₂ μ₁ ν₂
    have htri2 := boundedLipDist_triangle μ₁ ν₁ ν₂
    rw [boundedLipDist_comm μ₂ μ₁] at htri1
    linarith
  exact abs_sub_le_iff.mpr ⟨h1, h2⟩

/-- Truncated random-variable coupling bound for `boundedLipDist` on a second-countable
pseudometric space with measurable open sets:
$d_{\mathrm{BL}}(\mu, \nu) \le \int \min(d(X, Y), 2)\,dP$ whenever $X \sim \mu$ and $Y \sim \nu$
on $(Ω, P)$. -/
theorem boundedLipDist_le_integral_min_two_of_hasLaw [SecondCountableTopology M]
    [OpensMeasurableSpace M] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → M} {μ ν : ProbabilityMeasure M}
    (hX_meas : Measurable X) (hY_meas : Measurable Y)
    (hX : HasLaw X (μ : Measure M) P) (hY : HasLaw Y (ν : Measure M) P) :
    boundedLipDist (μ : Measure M) (ν : Measure M) ≤ ∫ ω, min (dist (X ω) (Y ω)) 2 ∂P := by
  rw [← hX.map_eq, ← hY.map_eq]
  simpa only [min_comm] using boundedLipDist_map_le hX_meas hY_meas

/-- Untruncated $L^1$ random-variable coupling bound for `boundedLipDist`:
$d_{\mathrm{BL}}(\mu, \nu) \le \int d(X, Y)\,dP$ whenever $d(X, Y) \in L^1(P)$. -/
theorem boundedLipDist_le_integral_dist_of_hasLaw [OpensMeasurableSpace M]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → M} {μ ν : ProbabilityMeasure M}
    (hX_meas : Measurable X) (hY_meas : Measurable Y)
    (hX : HasLaw X (μ : Measure M) P) (hY : HasLaw Y (ν : Measure M) P)
    (hd : Integrable (fun ω ↦ dist (X ω) (Y ω)) P) :
    boundedLipDist (μ : Measure M) (ν : Measure M) ≤ ∫ ω, dist (X ω) (Y ω) ∂P := by
  rw [← hX.map_eq, ← hY.map_eq]
  exact boundedLipDist_map_le_integral_dist hX_meas hY_meas hd

/-- Truncated plan-coupling bound for `boundedLipDist`: for every coupling `π` of `μ` and `ν`,
$d_{\mathrm{BL}}(\mu, \nu) \le \int \min(d(x, y), 2)\,d\pi(x, y)$. -/
theorem boundedLipDist_le_integral_min_two_of_isCoupling [SecondCountableTopology M]
    [OpensMeasurableSpace M] {μ ν : ProbabilityMeasure M} {π : Measure (M × M)}
    (hπ : TauCeti.IsCoupling π (μ : Measure M) (ν : Measure M)) :
    boundedLipDist (μ : Measure M) (ν : Measure M) ≤ ∫ z, min (dist z.1 z.2) 2 ∂π := by
  have hprob : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  exact boundedLipDist_le_integral_min_two_of_hasLaw measurable_fst measurable_snd
    hπ.measurePreserving_fst.hasLaw hπ.measurePreserving_snd.hasLaw

/-- Untruncated $L^1$ plan-coupling bound for `boundedLipDist`: for every coupling `π` of `μ` and
`ν` with integrable ground distance, $d_{\mathrm{BL}}(\mu, \nu) \le \int d(x, y)\,d\pi(x, y)$. -/
theorem boundedLipDist_le_integral_dist_of_isCoupling [OpensMeasurableSpace M]
    {μ ν : ProbabilityMeasure M} {π : Measure (M × M)}
    (hπ : TauCeti.IsCoupling π (μ : Measure M) (ν : Measure M))
    (hd : Integrable (fun z : M × M ↦ dist z.1 z.2) π) :
    boundedLipDist (μ : Measure M) (ν : Measure M) ≤ ∫ z, dist z.1 z.2 ∂π := by
  have hprob : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  exact boundedLipDist_le_integral_dist_of_hasLaw measurable_fst measurable_snd
    hπ.measurePreserving_fst.hasLaw hπ.measurePreserving_snd.hasLaw hd

/-- Tail-probability coupling bound (Ky Fan / Prokhorov comparison) for random variables: for
`0 ≤ δ`, $d_{\mathrm{BL}}(\mu, \nu) \le \delta + 2\,P(d(X, Y) > \delta)$. -/
theorem boundedLipDist_le_add_two_mul_of_hasLaw [SecondCountableTopology M]
    [OpensMeasurableSpace M] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → M} {μ ν : ProbabilityMeasure M}
    (hX_meas : Measurable X) (hY_meas : Measurable Y)
    (hX : HasLaw X (μ : Measure M) P) (hY : HasLaw Y (ν : Measure M) P)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    boundedLipDist (μ : Measure M) (ν : Measure M) ≤
      δ + 2 * P.real {ω | δ < dist (X ω) (Y ω)} := by
  let A : Set Ω := {ω | δ < dist (X ω) (Y ω)}
  have hA : MeasurableSet A := measurableSet_lt measurable_const (hX_meas.dist hY_meas)
  have hmin_int : Integrable (fun ω ↦ min (dist (X ω) (Y ω)) 2) P :=
    .of_bound ((continuous_id.min continuous_const).comp_aestronglyMeasurable
      (hX_meas.dist hY_meas).aestronglyMeasurable) 2 (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min dist_nonneg (by norm_num))]
        exact min_le_right _ 2)
  have hind_int : Integrable (fun ω ↦ δ + A.indicator (fun _ ↦ (2 : ℝ)) ω) P :=
    (integrable_const δ).add ((integrable_const (2 : ℝ)).indicator hA)
  refine (boundedLipDist_le_integral_min_two_of_hasLaw hX_meas hY_meas hX hY).trans ?_
  calc ∫ ω, min (dist (X ω) (Y ω)) 2 ∂P
      ≤ ∫ ω, (δ + A.indicator (fun _ ↦ (2 : ℝ)) ω) ∂P := by
        refine integral_mono hmin_int hind_int fun ω ↦ ?_
        by_cases hω : ω ∈ A
        · rw [Set.indicator_of_mem hω]
          linarith [min_le_right (dist (X ω) (Y ω)) 2]
        · rw [Set.indicator_of_notMem hω, add_zero]
          exact (min_le_left _ _).trans (not_lt.mp hω)
    _ = δ + 2 * P.real A := by
        rw [integral_add (integrable_const δ) ((integrable_const (2 : ℝ)).indicator hA),
          integral_const, probReal_univ, one_smul, integral_indicator hA, integral_const]
        simp only [Measure.real_def, Measure.restrict_apply_univ, smul_eq_mul, mul_comm]

/-- Tail-probability plan-coupling bound: for any coupling `π` of `μ` and `ν` and `0 ≤ δ`,
$d_{\mathrm{BL}}(\mu, \nu) \le \delta + 2\,\pi(\{(x, y) \mid d(x, y) > \delta\})$. -/
theorem boundedLipDist_le_add_two_mul_of_isCoupling [SecondCountableTopology M]
    [OpensMeasurableSpace M] {μ ν : ProbabilityMeasure M} {π : Measure (M × M)}
    (hπ : TauCeti.IsCoupling π (μ : Measure M) (ν : Measure M)) {δ : ℝ} (hδ : 0 ≤ δ) :
    boundedLipDist (μ : Measure M) (ν : Measure M) ≤
      δ + 2 * π.real {z : M × M | δ < dist z.1 z.2} := by
  have hprob : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  exact boundedLipDist_le_add_two_mul_of_hasLaw measurable_fst measurable_snd
    hπ.measurePreserving_fst.hasLaw hπ.measurePreserving_snd.hasLaw hδ

end CouplingBounds

/-! ### `ENNReal.ofReal` Supremum Identity and Bounded-Lipschitz Balls -/

end MeasureTheory

namespace Metric

/-- Equivalence between membership in `Metric.lipschitzUnitSet M` and Mathlib's bundled
`LipschitzWith 1 f ∧ ∀ x, ‖f x‖ ≤ 1`. -/
theorem mem_lipschitzUnitSet_iff_lipschitzWith_one {M : Type*} [PseudoMetricSpace M]
    {f : M → ℝ} :
    f ∈ Metric.lipschitzUnitSet M ↔ LipschitzWith 1 f ∧ ∀ x, ‖f x‖ ≤ 1 := by
  rw [Metric.mem_lipschitzUnitSet_iff, and_comm]
  simp only [lipschitzWith_iff_dist_le_mul, NNReal.coe_one, one_mul, Real.dist_eq,
    Real.norm_eq_abs]

end Metric

namespace MeasureTheory

section SupAndBalls

variable {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M]

/-- Extended-real supremum representation of `MeasureTheory.boundedLipDist` on probability
measures, matching the test class in `TauCeti`'s bounded-Lipschitz Kantorovich–Rubinstein
characterization. -/
theorem ofReal_boundedLipDist_eq_iSup (μ ν : ProbabilityMeasure M) :
    ENNReal.ofReal (boundedLipDist (μ : Measure M) (ν : Measure M)) =
      ⨆ (f : M → ℝ) (_ : LipschitzWith 1 f) (_ : ∀ x, ‖f x‖ ≤ 1),
        ENNReal.ofReal |∫ x, f x ∂(μ : Measure M) - ∫ x, f x ∂(ν : Measure M)| := by
  let S : ℝ≥0∞ :=
    ⨆ (f : M → ℝ) (_ : LipschitzWith 1 f) (_ : ∀ x, ‖f x‖ ≤ 1),
      ENNReal.ofReal |∫ x, f x ∂(μ : Measure M) - ∫ x, f x ∂(ν : Measure M)|
  have hle_rhs : S ≤ ENNReal.ofReal (boundedLipDist (μ : Measure M) (ν : Measure M)) :=
    iSup₂_le fun f hf ↦ iSup_le fun hfb ↦ ENNReal.ofReal_le_ofReal
      (abs_integral_sub_le_boundedLipDist
        (Metric.mem_lipschitzUnitSet_iff_lipschitzWith_one.mpr ⟨hf, hfb⟩))
  have hS_ne_top : S ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (hle_rhs.trans (ENNReal.ofReal_le_ofReal (boundedLipDist_le_two μ ν)))
  refine le_antisymm ?_ hle_rhs
  calc ENNReal.ofReal (boundedLipDist (μ : Measure M) (ν : Measure M))
      ≤ ENNReal.ofReal S.toReal := by
        refine ENNReal.ofReal_le_ofReal (boundedLipDist_le_of_forall fun f hf ↦ ?_)
        obtain ⟨hf_lip, hf_norm⟩ := Metric.mem_lipschitzUnitSet_iff_lipschitzWith_one.mp hf
        exact (ENNReal.ofReal_le_iff_le_toReal hS_ne_top).mp
          (le_iSup₂_of_le f hf_lip (le_iSup_of_le hf_norm le_rfl))
    _ = S := ENNReal.ofReal_toReal hS_ne_top

/-- The open bounded-Lipschitz ball `{ν | boundedLipDist (ν : Measure M) (μ : Measure M) < ε}` in
`ProbabilityMeasure M`. -/
def boundedLipBall (μ : ProbabilityMeasure M) (ε : ℝ) : Set (ProbabilityMeasure M) :=
  {ν : ProbabilityMeasure M | boundedLipDist (ν : Measure M) (μ : Measure M) < ε}

/-- Definitional unfolding of `MeasureTheory.boundedLipBall`. -/
theorem boundedLipBall_def (μ : ProbabilityMeasure M) (ε : ℝ) :
    boundedLipBall μ ε =
      {ν : ProbabilityMeasure M | boundedLipDist (ν : Measure M) (μ : Measure M) < ε} := rfl

/-- Membership characterization for `MeasureTheory.boundedLipBall`. -/
@[simp, grind =]
theorem mem_boundedLipBall_iff {μ ν : ProbabilityMeasure M} {ε : ℝ} :
    ν ∈ boundedLipBall μ ε ↔ boundedLipDist (ν : Measure M) (μ : Measure M) < ε := Iff.rfl

/-- The closed bounded-Lipschitz ball `{ν | boundedLipDist (ν : Measure M) (μ : Measure M) ≤ ε}` in
`ProbabilityMeasure M`. -/
def boundedLipClosedBall (μ : ProbabilityMeasure M) (ε : ℝ) : Set (ProbabilityMeasure M) :=
  {ν : ProbabilityMeasure M | boundedLipDist (ν : Measure M) (μ : Measure M) ≤ ε}

/-- Definitional unfolding of `MeasureTheory.boundedLipClosedBall`. -/
theorem boundedLipClosedBall_def (μ : ProbabilityMeasure M) (ε : ℝ) :
    boundedLipClosedBall μ ε =
      {ν : ProbabilityMeasure M | boundedLipDist (ν : Measure M) (μ : Measure M) ≤ ε} := rfl

/-- Membership characterization for `MeasureTheory.boundedLipClosedBall`. -/
@[simp, grind =]
theorem mem_boundedLipClosedBall_iff {μ ν : ProbabilityMeasure M} {ε : ℝ} :
    ν ∈ boundedLipClosedBall μ ε ↔ boundedLipDist (ν : Measure M) (μ : Measure M) ≤ ε := Iff.rfl

/-- Center membership in `boundedLipBall μ ε` for `0 < ε`. -/
theorem mem_boundedLipBall_self {μ : ProbabilityMeasure M} {ε : ℝ} (hε : 0 < ε) :
    μ ∈ boundedLipBall μ ε := by
  simpa using hε

/-- Center membership in `boundedLipClosedBall μ ε` for `0 ≤ ε`. -/
theorem mem_boundedLipClosedBall_self {μ : ProbabilityMeasure M} {ε : ℝ} (hε : 0 ≤ ε) :
    μ ∈ boundedLipClosedBall μ ε := by
  simpa using hε

/-- Radius monotonicity for open bounded-Lipschitz balls. -/
theorem boundedLipBall_subset_boundedLipBall {μ : ProbabilityMeasure M} {ε₁ ε₂ : ℝ}
    (h : ε₁ ≤ ε₂) : boundedLipBall μ ε₁ ⊆ boundedLipBall μ ε₂ :=
  fun _ hν ↦ lt_of_lt_of_le hν h

/-- Radius monotonicity for closed bounded-Lipschitz balls. -/
theorem boundedLipClosedBall_subset_boundedLipClosedBall {μ : ProbabilityMeasure M} {ε₁ ε₂ : ℝ}
    (h : ε₁ ≤ ε₂) : boundedLipClosedBall μ ε₁ ⊆ boundedLipClosedBall μ ε₂ :=
  fun _ hν ↦ le_trans hν h

/-- Inclusion of an open bounded-Lipschitz ball in the closed ball of the same radius. -/
theorem boundedLipBall_subset_boundedLipClosedBall (μ : ProbabilityMeasure M) (ε : ℝ) :
    boundedLipBall μ ε ⊆ boundedLipClosedBall μ ε :=
  fun _ hν ↦ le_of_lt (mem_boundedLipBall_iff.mp hν)

/-- Inclusion of a closed bounded-Lipschitz ball in an open ball of strictly larger radius. -/
theorem boundedLipClosedBall_subset_boundedLipBall {μ : ProbabilityMeasure M} {ε₁ ε₂ : ℝ}
    (h : ε₁ < ε₂) : boundedLipClosedBall μ ε₁ ⊆ boundedLipBall μ ε₂ :=
  fun _ hν ↦ lt_of_le_of_lt hν h

end SupAndBalls

/-! ### Weak-Topology Metrization and Lower-Semicontinuous Infima on Polish Borel Spaces -/

section PolishMetrization

variable {M : Type*} [PseudoMetricSpace M] [PolishSpace M] [MeasurableSpace M] [BorelSpace M]

/-- **Weak-topology metrization on Polish Borel spaces.** Along any filter `l`, a family of
probability measures `μs` converges weakly to `μ` if and only if
`boundedLipDist (μs i : Measure M) (μ : Measure M) → 0`. -/
theorem tendsto_probabilityMeasure_iff_tendsto_boundedLipDist {ι : Type*} {l : Filter ι}
    {μs : ι → ProbabilityMeasure M} {μ : ProbabilityMeasure M} :
    Tendsto μs l (𝓝 μ) ↔
      Tendsto (fun i ↦ boundedLipDist (μs i : Measure M) (μ : Measure M)) l (𝓝 0) := by
  rw [TauCeti.tendsto_probabilityMeasure_iff_iSup_abs_integral_sub_integral_boundedLipschitz
    zero_lt_one]
  simp_rw [← ofReal_boundedLipDist_eq_iSup]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h_toReal : Tendsto
        (fun i ↦ (ENNReal.ofReal (boundedLipDist (μs i : Measure M) (μ : Measure M))).toReal)
        l (𝓝 (0 : ℝ≥0∞).toReal) :=
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h
    simpa [ENNReal.toReal_ofReal (boundedLipDist_nonneg _ _)] using h_toReal
  · simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp h

/-- **Joint continuity of `boundedLipDist`** on `ProbabilityMeasure M × ProbabilityMeasure M` for
the weak topology over a Polish Borel space `M`. -/
theorem continuous_boundedLipDist :
    Continuous (fun p : ProbabilityMeasure M × ProbabilityMeasure M ↦
      boundedLipDist (p.1 : Measure M) (p.2 : Measure M)) := by
  rw [continuous_iff_continuousAt]
  intro p
  rw [Metric.continuousAt_iff']
  intro ε hε
  have h1 : Tendsto (fun q : ProbabilityMeasure M × ProbabilityMeasure M ↦
      boundedLipDist (q.1 : Measure M) (p.1 : Measure M)) (𝓝 p) (𝓝 0) :=
    tendsto_probabilityMeasure_iff_tendsto_boundedLipDist.mp continuous_fst.continuousAt
  have h2 : Tendsto (fun q : ProbabilityMeasure M × ProbabilityMeasure M ↦
      boundedLipDist (q.2 : Measure M) (p.2 : Measure M)) (𝓝 p) (𝓝 0) :=
    tendsto_probabilityMeasure_iff_tendsto_boundedLipDist.mp continuous_snd.continuousAt
  filter_upwards [(Metric.tendsto_nhds.mp h1) (ε / 2) (half_pos hε),
    (Metric.tendsto_nhds.mp h2) (ε / 2) (half_pos hε)] with q hq1 hq2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (boundedLipDist_nonneg _ _)] at hq1 hq2
  rw [Real.dist_eq]
  exact (abs_boundedLipDist_sub_boundedLipDist_le
    (q.1 : Measure M) (p.1 : Measure M) (q.2 : Measure M) (p.2 : Measure M)).trans_lt
    (by linarith)

/-- Continuity of `ν ↦ boundedLipDist (ν : Measure M) (μ : Measure M)` in the first argument. -/
theorem continuous_boundedLipDist_left (μ : ProbabilityMeasure M) :
    Continuous (fun ν : ProbabilityMeasure M ↦ boundedLipDist (ν : Measure M) (μ : Measure M)) :=
  continuous_boundedLipDist.comp (continuous_id.prodMk continuous_const)

/-- Continuity of `ν ↦ boundedLipDist (μ : Measure M) (ν : Measure M)` in the second argument. -/
theorem continuous_boundedLipDist_right (μ : ProbabilityMeasure M) :
    Continuous (fun ν : ProbabilityMeasure M ↦ boundedLipDist (μ : Measure M) (ν : Measure M)) :=
  continuous_boundedLipDist.comp (continuous_const.prodMk continuous_id)

/-- Every open bounded-Lipschitz ball `boundedLipBall μ ε` is weakly open on a Polish Borel
space. -/
theorem isOpen_boundedLipBall (μ : ProbabilityMeasure M) (ε : ℝ) :
    IsOpen (boundedLipBall μ ε) :=
  isOpen_Iio.preimage (continuous_boundedLipDist_left μ)

/-- Every closed bounded-Lipschitz ball `boundedLipClosedBall μ ε` is weakly closed on a Polish
Borel space. -/
theorem isClosed_boundedLipClosedBall (μ : ProbabilityMeasure M) (ε : ℝ) :
    IsClosed (boundedLipClosedBall μ ε) :=
  isClosed_Iic.preimage (continuous_boundedLipDist_left μ)

/-- Every positive-radius open bounded-Lipschitz ball around `μ` is a weak neighborhood of `μ`. -/
theorem boundedLipBall_mem_nhds (μ : ProbabilityMeasure M) {ε : ℝ} (hε : 0 < ε) :
    boundedLipBall μ ε ∈ 𝓝 μ :=
  (isOpen_boundedLipBall μ ε).mem_nhds (mem_boundedLipBall_self hε)

/-- Every positive-radius closed bounded-Lipschitz ball around `μ` is a weak neighborhood of `μ`. -/
theorem boundedLipClosedBall_mem_nhds (μ : ProbabilityMeasure M) {ε : ℝ} (hε : 0 < ε) :
    boundedLipClosedBall μ ε ∈ 𝓝 μ :=
  mem_of_superset (boundedLipBall_mem_nhds μ hε) (boundedLipBall_subset_boundedLipClosedBall μ ε)

/-- Exact pullback characterization of the weak neighborhood filter at `μ` by
`boundedLipDist (·, μ)` on a Polish Borel space. -/
theorem nhds_eq_comap_boundedLipDist (μ : ProbabilityMeasure M) :
    𝓝 μ = Filter.comap
      (fun ν : ProbabilityMeasure M ↦ boundedLipDist (ν : Measure M) (μ : Measure M)) (𝓝 0) := by
  refine le_antisymm ?_ ?_
  · have hcont : Tendsto
        (fun ν : ProbabilityMeasure M ↦ boundedLipDist (ν : Measure M) (μ : Measure M))
        (𝓝 μ) (𝓝 0) :=
      tendsto_probabilityMeasure_iff_tendsto_boundedLipDist.mp tendsto_id
    exact tendsto_iff_comap.mp hcont
  · have hcomap : Tendsto (id : ProbabilityMeasure M → ProbabilityMeasure M)
        (Filter.comap
          (fun ν : ProbabilityMeasure M ↦ boundedLipDist (ν : Measure M) (μ : Measure M)) (𝓝 0))
        (𝓝 μ) :=
      tendsto_probabilityMeasure_iff_tendsto_boundedLipDist.mpr tendsto_comap
    simpa only [Filter.comap_id] using tendsto_iff_comap.mp hcomap

/-- Weak neighborhood basis characterization via open bounded-Lipschitz balls on a Polish Borel
space. -/
theorem mem_nhds_iff_exists_boundedLipBall {μ : ProbabilityMeasure M}
    {U : Set (ProbabilityMeasure M)} :
    U ∈ 𝓝 μ ↔ ∃ ε > 0, boundedLipBall μ ε ⊆ U := by
  refine ⟨fun hU ↦ ?_, fun ⟨ε, hε, hsub⟩ ↦ mem_of_superset (boundedLipBall_mem_nhds μ hε) hsub⟩
  rw [nhds_eq_comap_boundedLipDist, Filter.mem_comap] at hU
  obtain ⟨V, hV, hpre⟩ := hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV
  refine ⟨ε, hε, fun ν hν ↦ hpre (hball ?_)⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (boundedLipDist_nonneg _ _)]
  exact hν

/-- Weak neighborhood basis characterization via closed bounded-Lipschitz balls on a Polish Borel
space. -/
theorem mem_nhds_iff_exists_boundedLipClosedBall {μ : ProbabilityMeasure M}
    {U : Set (ProbabilityMeasure M)} :
    U ∈ 𝓝 μ ↔ ∃ ε > 0, boundedLipClosedBall μ ε ⊆ U := by
  refine ⟨fun hU ↦ ?_,
    fun ⟨ε, hε, hsub⟩ ↦ mem_of_superset (boundedLipClosedBall_mem_nhds μ hε) hsub⟩
  obtain ⟨ε, hε, hsub⟩ := mem_nhds_iff_exists_boundedLipBall.mp hU
  exact ⟨ε / 2, half_pos hε,
    (boundedLipClosedBall_subset_boundedLipBall (half_lt_self hε)).trans hsub⟩

/-- Openness characterization on `ProbabilityMeasure M` in terms of open bounded-Lipschitz
balls. -/
theorem isOpen_iff_forall_boundedLipBall {U : Set (ProbabilityMeasure M)} :
    IsOpen U ↔ ∀ μ ∈ U, ∃ ε > 0, boundedLipBall μ ε ⊆ U := by
  simp only [isOpen_iff_mem_nhds, mem_nhds_iff_exists_boundedLipBall]

/-- Openness characterization on `ProbabilityMeasure M` in terms of closed bounded-Lipschitz
balls. -/
theorem isOpen_iff_forall_boundedLipClosedBall {U : Set (ProbabilityMeasure M)} :
    IsOpen U ↔ ∀ μ ∈ U, ∃ ε > 0, boundedLipClosedBall μ ε ⊆ U := by
  simp only [isOpen_iff_mem_nhds, mem_nhds_iff_exists_boundedLipClosedBall]

omit [PolishSpace M] in
private lemma tendsto_sInf_ball_of_lowerSemicontinuousAt {α : Type*}
    [ConditionallyCompleteLinearOrder α] [TopologicalSpace α] [OrderTopology α]
    {I : ProbabilityMeasure M → α} {υ : ProbabilityMeasure M}
    (hI : LowerSemicontinuousAt I υ) {B : ℝ → Set (ProbabilityMeasure M)}
    (hself : ∀ ε : ℝ, 0 < ε → υ ∈ B ε)
    (hbasis : ∀ U ∈ 𝓝 υ, ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, B ε ⊆ U) :
    Tendsto (fun ε : ℝ ↦ sInf (I '' B ε)) (𝓝[>] 0) (𝓝 (I υ)) := by
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · by_cases hd : ∃ a', a < a' ∧ a' < I υ
    · obtain ⟨a', haa', ha'I⟩ := hd
      obtain ⟨ε₀, hε₀, hsub⟩ := hbasis {ν | a' < I ν} (hI a' ha'I)
      filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
      have hne : (I '' B ε).Nonempty := ⟨I υ, υ, hself ε hε.1, rfl⟩
      have hle : a' ≤ sInf (I '' B ε) := by
        refine le_csInf hne ?_
        rintro _ ⟨ν, hν, rfl⟩
        exact le_of_lt (hsub ε hε hν)
      exact lt_of_lt_of_le haa' hle
    · have hmin : ∀ y : α, a < y → I υ ≤ y := fun y hay ↦
        le_of_not_gt fun hyI ↦ hd ⟨y, hay, hyI⟩
      obtain ⟨ε₀, hε₀, hsub⟩ := hbasis {ν | a < I ν} (hI a ha)
      filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
      have hne : (I '' B ε).Nonempty := ⟨I υ, υ, hself ε hε.1, rfl⟩
      have hle : I υ ≤ sInf (I '' B ε) := by
        refine le_csInf hne ?_
        rintro _ ⟨ν, hν, rfl⟩
        exact hmin (I ν) (hsub ε hε hν)
      exact lt_of_lt_of_le ha hle
  · by_cases hmin : IsMin (I υ)
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hne : (I '' B ε).Nonempty := ⟨I υ, υ, hself ε hε, rfl⟩
      have hbdd : BddBelow (I '' B ε) :=
        ⟨I υ, by rintro _ ⟨ν, -, rfl⟩; exact not_lt.mp hmin.not_lt⟩
      exact lt_of_le_of_lt (csInf_le hbdd ⟨υ, hself ε hε, rfl⟩) hb
    · rw [not_isMin_iff] at hmin
      obtain ⟨a, ha⟩ := hmin
      obtain ⟨ε₀, hε₀, hsub⟩ := hbasis {ν | a < I ν} (hI a ha)
      filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
      have hbdd : BddBelow (I '' B ε) :=
        ⟨a, by rintro _ ⟨ν, hν, rfl⟩; exact le_of_lt (hsub ε hε hν)⟩
      exact lt_of_le_of_lt (csInf_le hbdd ⟨υ, hself ε hε.1, rfl⟩) hb

/-- **Pointwise lower-semicontinuous closed-ball infimum convergence.** If `I` is lower
semicontinuous at `υ` for the weak topology on `ProbabilityMeasure M`, then
$\inf_{\nu \in \overline{B}_{\mathrm{BL}}(\upsilon, \varepsilon)} I(\nu) \to I(\upsilon)$ as
$\varepsilon \to 0^+$. -/
theorem tendsto_sInf_boundedLipClosedBall_of_lowerSemicontinuousAt {α : Type*}
    [ConditionallyCompleteLinearOrder α] [TopologicalSpace α] [OrderTopology α]
    {I : ProbabilityMeasure M → α} {υ : ProbabilityMeasure M} (hI : LowerSemicontinuousAt I υ) :
    Tendsto (fun ε : ℝ ↦ sInf (I '' boundedLipClosedBall υ ε)) (𝓝[>] 0) (𝓝 (I υ)) := by
  refine tendsto_sInf_ball_of_lowerSemicontinuousAt hI
    (fun _ hε ↦ mem_boundedLipClosedBall_self hε.le) fun U hU ↦ ?_
  obtain ⟨ε₀, hε₀, hsub⟩ := mem_nhds_iff_exists_boundedLipBall.mp hU
  exact ⟨ε₀, hε₀, fun ε hε ↦ (boundedLipClosedBall_subset_boundedLipBall hε.2).trans hsub⟩

/-- **Lower-semicontinuous closed-ball infimum convergence.** For any weakly lower semicontinuous
functional `I : ProbabilityMeasure M → α` and any `υ : ProbabilityMeasure M`,
$\inf_{\nu \in \overline{B}_{\mathrm{BL}}(\upsilon, \varepsilon)} I(\nu) \to I(\upsilon)$ as
$\varepsilon \to 0^+$. -/
theorem tendsto_sInf_boundedLipClosedBall_of_lowerSemicontinuous {α : Type*}
    [ConditionallyCompleteLinearOrder α] [TopologicalSpace α] [OrderTopology α]
    {I : ProbabilityMeasure M → α} (hI : LowerSemicontinuous I) (υ : ProbabilityMeasure M) :
    Tendsto (fun ε : ℝ ↦ sInf (I '' boundedLipClosedBall υ ε)) (𝓝[>] 0) (𝓝 (I υ)) :=
  tendsto_sInf_boundedLipClosedBall_of_lowerSemicontinuousAt (hI υ)

/-- **Pointwise lower-semicontinuous open-ball infimum convergence.** If `I` is lower
semicontinuous at `υ` for the weak topology on `ProbabilityMeasure M`, then
$\inf_{\nu \in B_{\mathrm{BL}}(\upsilon, \varepsilon)} I(\nu) \to I(\upsilon)$ as
$\varepsilon \to 0^+$. -/
theorem tendsto_sInf_boundedLipBall_of_lowerSemicontinuousAt {α : Type*}
    [ConditionallyCompleteLinearOrder α] [TopologicalSpace α] [OrderTopology α]
    {I : ProbabilityMeasure M → α} {υ : ProbabilityMeasure M} (hI : LowerSemicontinuousAt I υ) :
    Tendsto (fun ε : ℝ ↦ sInf (I '' boundedLipBall υ ε)) (𝓝[>] 0) (𝓝 (I υ)) := by
  refine tendsto_sInf_ball_of_lowerSemicontinuousAt hI
    (fun _ hε ↦ mem_boundedLipBall_self hε) fun U hU ↦ ?_
  obtain ⟨ε₀, hε₀, hsub⟩ := mem_nhds_iff_exists_boundedLipBall.mp hU
  exact ⟨ε₀, hε₀, fun ε hε ↦ (boundedLipBall_subset_boundedLipBall hε.2.le).trans hsub⟩

/-- **Lower-semicontinuous open-ball infimum convergence.** For any weakly lower semicontinuous
functional `I : ProbabilityMeasure M → α` and any `υ : ProbabilityMeasure M`,
$\inf_{\nu \in B_{\mathrm{BL}}(\upsilon, \varepsilon)} I(\nu) \to I(\upsilon)$ as
$\varepsilon \to 0^+$. -/
theorem tendsto_sInf_boundedLipBall_of_lowerSemicontinuous {α : Type*}
    [ConditionallyCompleteLinearOrder α] [TopologicalSpace α] [OrderTopology α]
    {I : ProbabilityMeasure M → α} (hI : LowerSemicontinuous I) (υ : ProbabilityMeasure M) :
    Tendsto (fun ε : ℝ ↦ sInf (I '' boundedLipBall υ ε)) (𝓝[>] 0) (𝓝 (I υ)) :=
  tendsto_sInf_boundedLipBall_of_lowerSemicontinuousAt (hI υ)

end PolishMetrization

/-! ### Non-Vacuity and Separation Witnesses on `ℝ` -/

section Witnesses

/-- Exact bounded-Lipschitz distance between Dirac probability measures:
$d_{\mathrm{BL}}(\delta_x, \delta_y) = \min(2, d(x, y))$. -/
theorem boundedLipDist_dirac_probabilityMeasure {M : Type*} [PseudoMetricSpace M]
    [MeasurableSpace M] [OpensMeasurableSpace M] (x y : M) :
    boundedLipDist ((Measure.dirac x).toProbabilityMeasure : Measure M)
      ((Measure.dirac y).toProbabilityMeasure : Measure M) = min 2 (dist x y) := by
  simp [boundedLipDist_dirac_dirac]

/-- Interior non-saturated witness on `ProbabilityMeasure ℝ`:
$d_{\mathrm{BL}}(\delta_0, \delta_1) = 1$. -/
theorem boundedLipDist_toProbabilityMeasure_dirac_zero_one :
    boundedLipDist ((Measure.dirac (0 : ℝ)).toProbabilityMeasure : Measure ℝ)
      ((Measure.dirac (1 : ℝ)).toProbabilityMeasure : Measure ℝ) = 1 := by
  simp [Real.dist_eq]

/-- Saturated boundary witness on `ProbabilityMeasure ℝ`:
$d_{\mathrm{BL}}(\delta_0, \delta_3) = 2 < |0 - 3|$. -/
theorem boundedLipDist_toProbabilityMeasure_dirac_zero_three :
    boundedLipDist ((Measure.dirac (0 : ℝ)).toProbabilityMeasure : Measure ℝ)
      ((Measure.dirac (3 : ℝ)).toProbabilityMeasure : Measure ℝ) = 2 := by
  norm_num [boundedLipDist_dirac_probabilityMeasure, Real.dist_eq]

/-- Positive membership witness for `boundedLipBall`: $\delta_1 \in B_{\mathrm{BL}}(\delta_0, 3/2)$.
-/
theorem dirac_one_mem_boundedLipBall_dirac_zero_real :
    (Measure.dirac (1 : ℝ)).toProbabilityMeasure ∈
      boundedLipBall (Measure.dirac (0 : ℝ)).toProbabilityMeasure (3 / 2) := by
  rw [mem_boundedLipBall_iff, boundedLipDist_comm,
    boundedLipDist_toProbabilityMeasure_dirac_zero_one]
  norm_num

/-- Non-membership witness for `boundedLipBall`: $\delta_3 \notin B_{\mathrm{BL}}(\delta_0, 2)$. -/
theorem dirac_three_notMem_boundedLipBall_dirac_zero_real :
    (Measure.dirac (3 : ℝ)).toProbabilityMeasure ∉
      boundedLipBall (Measure.dirac (0 : ℝ)).toProbabilityMeasure 2 := by
  rw [mem_boundedLipBall_iff, boundedLipDist_comm,
    boundedLipDist_toProbabilityMeasure_dirac_zero_three]
  norm_num

/-- Boundary membership witness for `boundedLipClosedBall`:
$\delta_3 \in \overline{B}_{\mathrm{BL}}(\delta_0, 2)$. -/
theorem dirac_three_mem_boundedLipClosedBall_dirac_zero_real :
    (Measure.dirac (3 : ℝ)).toProbabilityMeasure ∈
      boundedLipClosedBall (Measure.dirac (0 : ℝ)).toProbabilityMeasure 2 := by
  rw [mem_boundedLipClosedBall_iff, boundedLipDist_comm,
    boundedLipDist_toProbabilityMeasure_dirac_zero_three]

/-- Non-membership witness for `boundedLipClosedBall`:
$\delta_1 \notin \overline{B}_{\mathrm{BL}}(\delta_0, 1/2)$. -/
theorem dirac_one_notMem_boundedLipClosedBall_dirac_zero_half_real :
    (Measure.dirac (1 : ℝ)).toProbabilityMeasure ∉
      boundedLipClosedBall (Measure.dirac (0 : ℝ)).toProbabilityMeasure (1 / 2) := by
  rw [mem_boundedLipClosedBall_iff, boundedLipDist_comm,
    boundedLipDist_toProbabilityMeasure_dirac_zero_one]
  norm_num

/-- Joint `HasLaw` and `TauCeti.IsCoupling` non-vacuity witness on `ℝ`: the deterministic
coupling `Measure.dirac (0, 1)` attains `boundedLipDist (δ_0, δ_1) = 1 = ∫ min (dist z.1 z.2) 2`,
while `Measure.dirac (0, 3)` realizes the truncated cap `boundedLipDist (δ_0, δ_3) = 2` strictly
below the untruncated ground cost `3`. -/
theorem boundedLipDist_hasLaw_coupling_witness_real :
    ∃ (π₁ π₃ : Measure (ℝ × ℝ)),
      TauCeti.IsCoupling π₁ ((Measure.dirac (0 : ℝ)).toProbabilityMeasure : Measure ℝ)
        ((Measure.dirac (1 : ℝ)).toProbabilityMeasure : Measure ℝ) ∧
      HasLaw (Prod.fst : ℝ × ℝ → ℝ)
        ((Measure.dirac (0 : ℝ)).toProbabilityMeasure : Measure ℝ) π₁ ∧
      HasLaw (Prod.snd : ℝ × ℝ → ℝ)
        ((Measure.dirac (1 : ℝ)).toProbabilityMeasure : Measure ℝ) π₁ ∧
      TauCeti.IsCoupling π₃ ((Measure.dirac (0 : ℝ)).toProbabilityMeasure : Measure ℝ)
        ((Measure.dirac (3 : ℝ)).toProbabilityMeasure : Measure ℝ) ∧
      boundedLipDist ((Measure.dirac (0 : ℝ)).toProbabilityMeasure : Measure ℝ)
        ((Measure.dirac (1 : ℝ)).toProbabilityMeasure : Measure ℝ) =
          ∫ z, min (dist z.1 z.2) 2 ∂π₁ ∧
      boundedLipDist ((Measure.dirac (0 : ℝ)).toProbabilityMeasure : Measure ℝ)
        ((Measure.dirac (3 : ℝ)).toProbabilityMeasure : Measure ℝ) <
          ∫ z, dist z.1 z.2 ∂π₃ := by
  let π₁ : Measure (ℝ × ℝ) := Measure.dirac ((0 : ℝ), 1)
  let π₃ : Measure (ℝ × ℝ) := Measure.dirac ((0 : ℝ), 3)
  have hπ₁ : TauCeti.IsCoupling π₁ ((Measure.dirac (0 : ℝ)).toProbabilityMeasure : Measure ℝ)
      ((Measure.dirac (1 : ℝ)).toProbabilityMeasure : Measure ℝ) :=
    TauCeti.isCoupling_dirac_dirac 0 1
  have hπ₃ : TauCeti.IsCoupling π₃ ((Measure.dirac (0 : ℝ)).toProbabilityMeasure : Measure ℝ)
      ((Measure.dirac (3 : ℝ)).toProbabilityMeasure : Measure ℝ) :=
    TauCeti.isCoupling_dirac_dirac 0 3
  refine ⟨π₁, π₃, hπ₁, hπ₁.measurePreserving_fst.hasLaw, hπ₁.measurePreserving_snd.hasLaw,
    hπ₃, ?_, ?_⟩
  · rw [boundedLipDist_toProbabilityMeasure_dirac_zero_one,
      integral_dirac' _ ((0 : ℝ), 1)
        (continuous_dist.min continuous_const).measurable.stronglyMeasurable]
    norm_num [Real.dist_eq]
  · rw [boundedLipDist_toProbabilityMeasure_dirac_zero_three,
      integral_dirac' _ ((0 : ℝ), 3) continuous_dist.measurable.stronglyMeasurable]
    norm_num [Real.dist_eq]

/-- Lower-semicontinuous ball-infimum convergence witness on `ProbabilityMeasure ℝ`: for the
weakly lower semicontinuous Dirac indicator functional `I ν = if ν = δ₀ then 0 else ∞`,
$\inf_{\nu \in B_{\mathrm{BL}}(\delta_1, \varepsilon)} I(\nu) \to I(\delta_1) = \infty$ as
$\varepsilon \to 0^+$, whereas at $\varepsilon = 2$ one has
$\delta_0 \in B_{\mathrm{BL}}(\delta_1, 2)$ so the ball infimum collapses to $0$. -/
theorem tendsto_sInf_boundedLipBall_diracIndicator_real :
    let δ₀ : ProbabilityMeasure ℝ := (Measure.dirac (0 : ℝ)).toProbabilityMeasure
    let δ₁ : ProbabilityMeasure ℝ := (Measure.dirac (1 : ℝ)).toProbabilityMeasure
    let I : ProbabilityMeasure ℝ → ℝ≥0∞ := Set.indicator ({δ₀}ᶜ) (fun _ ↦ (∞ : ℝ≥0∞))
    Tendsto (fun ε : ℝ ↦ sInf (I '' boundedLipBall δ₁ ε)) (𝓝[>] 0) (𝓝 (I δ₁)) ∧
      sInf (I '' boundedLipBall δ₁ 2) = 0 ∧ I δ₁ = ∞ := by
  classical
  let δ₀ : ProbabilityMeasure ℝ := (Measure.dirac (0 : ℝ)).toProbabilityMeasure
  let δ₁ : ProbabilityMeasure ℝ := (Measure.dirac (1 : ℝ)).toProbabilityMeasure
  let I : ProbabilityMeasure ℝ → ℝ≥0∞ := Set.indicator ({δ₀}ᶜ) (fun _ ↦ (∞ : ℝ≥0∞))
  have hI_lsc : LowerSemicontinuous I :=
    isClosed_singleton.isOpen_compl.lowerSemicontinuous_indicator bot_le
  have hne : δ₁ ≠ δ₀ := by
    intro h
    have h0 : boundedLipDist (δ₀ : Measure ℝ) (δ₁ : Measure ℝ) = 0 := by
      rw [h, boundedLipDist_self]
    rw [boundedLipDist_toProbabilityMeasure_dirac_zero_one] at h0
    norm_num at h0
  refine ⟨tendsto_sInf_boundedLipBall_of_lowerSemicontinuous hI_lsc δ₁, ?_, ?_⟩
  · have hmem : δ₀ ∈ boundedLipBall δ₁ 2 := by
      rw [mem_boundedLipBall_iff, boundedLipDist_toProbabilityMeasure_dirac_zero_one]
      norm_num
    have h0_mem : (0 : ℝ≥0∞) ∈ I '' boundedLipBall δ₁ 2 :=
      ⟨δ₀, hmem, by simp [I]⟩
    exact le_antisymm (sInf_le h0_mem) bot_le
  · exact Set.indicator_of_mem hne _

end Witnesses

end MeasureTheory
