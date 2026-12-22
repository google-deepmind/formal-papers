module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Metrizable.CompletelyMetrizable

import PaperLib.Topology.MetricSpace.GromovBoundary.VisualMetric

/-!
# Regular Semimetrics, Uniform Equivalence, and Chittenden–Frink Metrization

This module develops Fréchet–Chittenden–Frink semimetrics (`Metric.IsSemimetric`), regular
semimetrics (`Metric.IsRegularSemimetric`), the extended-real semimetric triangle modulus
(`Metric.semimetricTriangleModulus`), the open-ball semimetric topology
(`Metric.semimetricTopology`), semimetric Cauchy sequences and completeness
(`Metric.IsSemimetricCauchy`, `Metric.IsSemimetricComplete`), uniform equivalence of binary
functions (`Metric.AreUniformlyEquiv`), the Chittenden–Frink metrization theorem via dyadic
$2$-quasi-ultrametrics and `Metric.chainInfDist` (`Metric.quarter_mul_le_chainInfDist`), and
positive and sharpness witnesses on `ℝ` (`Metric.sqSemimetric`, `Metric.hubSemimetric`,
`Metric.jumpSemimetric`).

## Main declarations

- `Metric.IsSemimetric`, `Metric.IsRegularSemimetric`, `Metric.semimetricTriangleModulus`,
  `Metric.isRegularSemimetric_iff_tendsto_triangleModulus`,
  `Metric.isRegularSemimetric_iff_continuousAt_triangleModulus`,
  `Metric.isRegularSemimetric_iff_tendsto_triangleModulus_nhdsWithin`,
  `Metric.isRegularSemimetric_iff_tendsto_triangleModulus_diag`: semimetrics, regular semimetrics,
  triangle modulus $\Phi_c(r_1, r_2) \in [0, \infty]$, and exact regularity characterizations.
- `Metric.semimetricTopology`, `Metric.IsSemimetricCauchy`, `Metric.IsSemimetricComplete`,
  `Metric.AreUniformlyEquiv`, `Metric.equivalence_areUniformlyEquiv`: semimetric topology
  $\sigma_c$, $c$-Cauchy sequences, $c$-completeness, and uniform equivalence preserving topology,
  convergence to $0$, Cauchy sequences, completeness, and regularity.
- `Metric.IsRegularSemimetric.toMetricSpace`,
  `Metric.exists_metricSpace_uniformlyEquiv_of_isRegularSemimetric`,
  `Metric.metrizableSpace_semimetricTopology`, `Metric.t2Space_semimetricTopology`,
  `Metric.mem_nhds_semimetricTopology_iff`, `Metric.tendsto_semimetricTopology_iff`,
  `Metric.isSemimetricCauchy_of_tendsto_semimetricTopology`,
  `Metric.continuousAt_diag_semimetricTopology`, `Metric.completeSpace_of_isSemimetricComplete`,
  `Metric.exists_complete_metricSpace_uniformlyEquiv`,
  `Metric.isCompletelyMetrizableSpace_semimetricTopology`: Chittenden–Frink metrization, Hausdorff
  and convergence properties, completeness transfer, and complete metrizability.
- `Metric.sqSemimetric`, `Metric.hubSemimetric`, `Metric.jumpSemimetric`,
  `Metric.isRegularSemimetric_sqSemimetric`, `Metric.isSemimetricComplete_sqSemimetric`,
  `Metric.not_triangle_sqSemimetric`, `Metric.isSemimetric_hubSemimetric`,
  `Metric.not_isRegularSemimetric_hubSemimetric`, `Metric.isRegularSemimetric_jumpSemimetric`,
  `Metric.isSemimetricComplete_jumpSemimetric`, `Metric.semimetricTopology_jumpSemimetric_eq`,
  `Metric.not_lowerSemicontinuousAt_jumpSemimetric`,
  `Metric.not_lowerSemicontinuous_jumpSemimetric`,
  `Metric.not_lowerSemicontinuous_uncurry_jumpSemimetric`,
  `Metric.not_continuous_uncurry_jumpSemimetric`: positive, non-regular, and discontinuous
  sharpness witnesses on `ℝ`.

## References

* Ricardo Quinteiro, Francisco S. Melo, Pedro A. Santos, *Limited depth bandit-based strategy
  for Monte Carlo planning in continuous action spaces*, arXiv:2106.15594 (2021) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Set Topology TopologicalSpace
open scoped ENNReal NNReal

namespace Metric

/-! ### Semimetrics, regular semimetrics, and the triangle modulus -/

section SemimetricsAndModulus

variable {X : Type*}

/-- A real-valued function $c : X \to X \to \mathbb{R}$ is a *semimetric* on $X$ if it is
nonnegative, vanishes exclusively on the diagonal ($c(x, y) = 0 \iff x = y$), and is symmetric. -/
def IsSemimetric (c : X → X → ℝ) : Prop :=
  (∀ x y, 0 ≤ c x y) ∧ (∀ x y, c x y = 0 ↔ x = y) ∧ ∀ x y, c x y = c y x

/-- Equational unfolding of `Metric.IsSemimetric`. -/
theorem isSemimetric_def (c : X → X → ℝ) :
    IsSemimetric c =
      ((∀ x y, 0 ≤ c x y) ∧ (∀ x y, c x y = 0 ↔ x = y) ∧ ∀ x y, c x y = c y x) := by rfl

/-- Logical characterization of `Metric.IsSemimetric`. -/
@[simp, grind =]
theorem isSemimetric_iff {c : X → X → ℝ} :
    IsSemimetric c ↔
      (∀ x y, 0 ≤ c x y) ∧ (∀ x y, c x y = 0 ↔ x = y) ∧ ∀ x y, c x y = c y x := by rfl

lemma IsSemimetric.nonneg {c : X → X → ℝ} (hc : IsSemimetric c) (x y : X) : 0 ≤ c x y := hc.1 x y

lemma IsSemimetric.eq_zero_iff {c : X → X → ℝ} (hc : IsSemimetric c) {x y : X} :
    c x y = 0 ↔ x = y := hc.2.1 x y

lemma IsSemimetric.self {c : X → X → ℝ} (hc : IsSemimetric c) (x : X) : c x x = 0 :=
  hc.eq_zero_iff.mpr rfl

lemma IsSemimetric.eq_of_eq_zero {c : X → X → ℝ} (hc : IsSemimetric c) {x y : X}
    (h : c x y = 0) : x = y := hc.eq_zero_iff.mp h

lemma IsSemimetric.comm {c : X → X → ℝ} (hc : IsSemimetric c) (x y : X) : c x y = c y x :=
  hc.2.2 x y

lemma IsSemimetric.pos_of_ne {c : X → X → ℝ} (hc : IsSemimetric c) {x y : X} (hne : x ≠ y) :
    0 < c x y := lt_of_le_of_ne (hc.nonneg x y) fun h ↦ hne (hc.eq_of_eq_zero h.symm)

lemma IsSemimetric.pos_iff {c : X → X → ℝ} (hc : IsSemimetric c) {x y : X} :
    0 < c x y ↔ x ≠ y := ⟨fun h hxy ↦ by subst hxy; exact h.ne' (hc.self x), hc.pos_of_ne⟩

variable (X) in
/-- Every metric `dist` on a metric space $X$ is a semimetric. -/
theorem isSemimetric_dist [MetricSpace X] : IsSemimetric (dist : X → X → ℝ) :=
  ⟨fun _ _ ↦ dist_nonneg, fun _ _ ↦ dist_eq_zero, dist_comm⟩

/-- Positive scalar multiples of a semimetric remain semimetrics. -/
theorem IsSemimetric.scale {c : X → X → ℝ} (hc : IsSemimetric c) {a : ℝ} (ha : 0 < a) :
    IsSemimetric (fun x y ↦ a * c x y) :=
  ⟨fun x y ↦ mul_nonneg ha.le (hc.nonneg x y),
    fun _ _ ↦ (mul_eq_zero_iff_left ha.ne').trans hc.eq_zero_iff,
    fun x y ↦ congrArg (a * ·) (hc.comm x y)⟩

/-- Raising a semimetric to a positive real power $p > 0$ yields a semimetric. -/
theorem IsSemimetric.rpow {c : X → X → ℝ} (hc : IsSemimetric c) {p : ℝ} (hp : 0 < p) :
    IsSemimetric (fun x y ↦ c x y ^ p) :=
  ⟨fun x y ↦ Real.rpow_nonneg (hc.nonneg x y) p,
    fun x y ↦ (Real.rpow_eq_zero (hc.nonneg x y) hp.ne').trans hc.eq_zero_iff,
    fun x y ↦ by dsimp only; rw [hc.comm x y]⟩

/-- A semimetric $c$ on $X$ is *regular* if for every $\varepsilon > 0$ there exists $\delta > 0$
such that $c(x, y) < \delta$ and $c(y, z) < \delta$ imply $c(x, z) < \varepsilon$. -/
def IsRegularSemimetric (c : X → X → ℝ) : Prop :=
  IsSemimetric c ∧ ∀ ε > 0, ∃ δ > 0, ∀ x y z : X, c x y < δ → c y z < δ → c x z < ε

/-- Equational unfolding of `Metric.IsRegularSemimetric`. -/
theorem isRegularSemimetric_def (c : X → X → ℝ) :
    IsRegularSemimetric c =
      (IsSemimetric c ∧ ∀ ε > 0, ∃ δ > 0, ∀ x y z : X, c x y < δ → c y z < δ → c x z < ε) := by rfl

/-- Logical characterization of `Metric.IsRegularSemimetric`. -/
@[simp, grind =]
theorem isRegularSemimetric_iff {c : X → X → ℝ} :
    IsRegularSemimetric c ↔
      IsSemimetric c ∧ ∀ ε > 0, ∃ δ > 0, ∀ x y z : X, c x y < δ → c y z < δ → c x z < ε := by rfl

lemma IsRegularSemimetric.isSemimetric {c : X → X → ℝ} (hc : IsRegularSemimetric c) :
    IsSemimetric c := hc.1

lemma IsRegularSemimetric.exists_lt {c : X → X → ℝ} (hc : IsRegularSemimetric c) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ > 0, ∀ x y z : X, c x y < δ → c y z < δ → c x z < ε := hc.2 ε hε

lemma IsRegularSemimetric.exists_le {c : X → X → ℝ} (hc : IsRegularSemimetric c) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ > 0, ∀ x y z : X, c x y ≤ δ → c y z ≤ δ → c x z < ε := by
  obtain ⟨δ, hδ, htri⟩ := hc.exists_lt hε
  exact ⟨δ / 2, half_pos hδ, fun x y z hxy hyz ↦
    htri x y z (hxy.trans_lt (half_lt_self hδ)) (hyz.trans_lt (half_lt_self hδ))⟩

variable (X) in
/-- Every metric `dist` on a metric space $X$ is a regular semimetric. -/
theorem isRegularSemimetric_dist [MetricSpace X] : IsRegularSemimetric (dist : X → X → ℝ) :=
  ⟨isSemimetric_dist X, fun ε hε ↦ ⟨ε / 2, half_pos hε, fun x y z hxy hyz ↦
    (dist_triangle x y z).trans_lt (by linarith)⟩⟩

/-- Extended-real two-step triangle modulus of $c : X \to X \to \mathbb{R}$,
$\Phi_c(r_1, r_2) = \sup\{ \mathrm{ofReal}(c(x, z)) \mid c(x, y) \le r_1,\; c(y, z) \le r_2 \}$. -/
noncomputable def semimetricTriangleModulus (c : X → X → ℝ) (r₁ r₂ : ℝ) : ℝ≥0∞ :=
  ⨆ (x : X) (y : X) (z : X) (_ : c x y ≤ r₁) (_ : c y z ≤ r₂), ENNReal.ofReal (c x z)

/-- Equational unfolding of `Metric.semimetricTriangleModulus`. -/
theorem semimetricTriangleModulus_def (c : X → X → ℝ) (r₁ r₂ : ℝ) :
    semimetricTriangleModulus c r₁ r₂ =
      ⨆ (x : X) (y : X) (z : X) (_ : c x y ≤ r₁) (_ : c y z ≤ r₂), ENNReal.ofReal (c x z) := by rfl

lemma ofReal_le_semimetricTriangleModulus {c : X → X → ℝ} {r₁ r₂ : ℝ} {x y z : X}
    (h₁ : c x y ≤ r₁) (h₂ : c y z ≤ r₂) :
    ENNReal.ofReal (c x z) ≤ semimetricTriangleModulus c r₁ r₂ :=
  le_iSup_of_le x <| le_iSup_of_le y <| le_iSup_of_le z <| le_iSup_of_le h₁ <|
    le_iSup_of_le h₂ le_rfl

/-- Coordinatewise monotonicity of `Metric.semimetricTriangleModulus`. -/
theorem semimetricTriangleModulus_mono {c : X → X → ℝ} {r₁ r₁' r₂ r₂' : ℝ}
    (h₁ : r₁ ≤ r₁') (h₂ : r₂ ≤ r₂') :
    semimetricTriangleModulus c r₁ r₂ ≤ semimetricTriangleModulus c r₁' r₂' :=
  iSup_le fun _ ↦ iSup_le fun _ ↦ iSup_le fun _ ↦ iSup_le fun hxy ↦ iSup_le fun hyz ↦
    ofReal_le_semimetricTriangleModulus (hxy.trans h₁) (hyz.trans h₂)

/-- Symmetry of `Metric.semimetricTriangleModulus` when $c$ is symmetric. -/
theorem semimetricTriangleModulus_symm {c : X → X → ℝ} (hcomm : ∀ x y, c x y = c y x)
    (r₁ r₂ : ℝ) : semimetricTriangleModulus c r₁ r₂ = semimetricTriangleModulus c r₂ r₁ := by
  have hle : ∀ a b : ℝ, semimetricTriangleModulus c a b ≤ semimetricTriangleModulus c b a :=
    fun a b ↦ iSup_le fun x ↦ iSup_le fun y ↦ iSup_le fun z ↦ iSup_le fun hxy ↦
      iSup_le fun hyz ↦ by
        rw [hcomm x z]
        exact ofReal_le_semimetricTriangleModulus (by rwa [hcomm z y]) (by rwa [hcomm y x])
  exact le_antisymm (hle r₁ r₂) (hle r₂ r₁)

/-- `Metric.semimetricTriangleModulus` vanishes when $r_1 < 0$ and $c \ge 0$. -/
theorem semimetricTriangleModulus_eq_zero_of_neg_left {c : X → X → ℝ}
    (hnonneg : ∀ x y, 0 ≤ c x y) {r₁ : ℝ} (hr₁ : r₁ < 0) (r₂ : ℝ) :
    semimetricTriangleModulus c r₁ r₂ = 0 :=
  nonpos_iff_eq_zero.mp (iSup_le fun x ↦ iSup_le fun y ↦ iSup_le fun _ ↦ iSup_le fun hxy ↦
    False.elim ((hnonneg x y).not_gt (hxy.trans_lt hr₁)))

/-- `Metric.semimetricTriangleModulus` vanishes when $r_2 < 0$ and $c \ge 0$. -/
theorem semimetricTriangleModulus_eq_zero_of_neg_right {c : X → X → ℝ}
    (hnonneg : ∀ x y, 0 ≤ c x y) (r₁ : ℝ) {r₂ : ℝ} (hr₂ : r₂ < 0) :
    semimetricTriangleModulus c r₁ r₂ = 0 :=
  nonpos_iff_eq_zero.mp (iSup_le fun _ ↦ iSup_le fun y ↦ iSup_le fun z ↦ iSup_le fun _ ↦
    iSup_le fun hyz ↦ False.elim ((hnonneg y z).not_gt (hyz.trans_lt hr₂)))

/-- For every semimetric $c$, `semimetricTriangleModulus c 0 0 = 0`. -/
@[grind =]
theorem semimetricTriangleModulus_zero_zero {c : X → X → ℝ} (hc : IsSemimetric c) :
    semimetricTriangleModulus c 0 0 = 0 := by
  refine nonpos_iff_eq_zero.mp (iSup_le fun x ↦ iSup_le fun y ↦ iSup_le fun z ↦
    iSup_le fun hxy ↦ iSup_le fun hyz ↦ ?_)
  have hxy_eq : x = y := hc.eq_of_eq_zero (le_antisymm hxy (hc.nonneg x y))
  have hyz_eq : y = z := hc.eq_of_eq_zero (le_antisymm hyz (hc.nonneg y z))
  subst hxy_eq hyz_eq; simp [hc.self x]

private lemma tendsto_triangleModulus_of_isRegularSemimetric {c : X → X → ℝ}
    (hc : IsRegularSemimetric c) :
    Tendsto (fun p : ℝ × ℝ ↦ semimetricTriangleModulus c p.1 p.2) (𝓝 (0, 0)) (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨ε₀, hε₀_pos, hε₀_le⟩ : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ENNReal.ofReal ε₀ ≤ ε := by
    by_cases htop : ε = ⊤
    · exact ⟨1, zero_lt_one, by simp [htop]⟩
    · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' htop, by simp [ENNReal.ofReal_toReal htop]⟩
  obtain ⟨δ, hδ, htri⟩ := hc.exists_lt hε₀_pos
  have hmem : Iio δ ×ˢ Iio δ ∈ 𝓝 ((0 : ℝ), (0 : ℝ)) := by
    rw [nhds_prod_eq]; exact Filter.prod_mem_prod (Iio_mem_nhds hδ) (Iio_mem_nhds hδ)
  filter_upwards [hmem] with p hp
  exact (iSup_le fun x ↦ iSup_le fun y ↦ iSup_le fun z ↦ iSup_le fun hxy ↦ iSup_le fun hyz ↦
    ENNReal.ofReal_le_ofReal (htri x y z (hxy.trans_lt hp.1) (hyz.trans_lt hp.2)).le).trans hε₀_le

private lemma isRegularSemimetric_of_tendsto_triangleModulus_diag {c : X → X → ℝ}
    (hc : IsSemimetric c)
    (htend : Tendsto (fun r : ℝ ↦ semimetricTriangleModulus c r r) (𝓝[>] 0) (𝓝 0)) :
    IsRegularSemimetric c := by
  refine ⟨hc, fun ε hε ↦ ?_⟩
  have hmem := htend.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hε))
  obtain ⟨δ, hδ_pos, hδ_lt⟩ := ((eventually_nhdsWithin_iff.mp hmem).and
    (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)).exists_gt
  refine ⟨δ, hδ_pos, fun x y z hxy hyz ↦ (ENNReal.ofReal_lt_ofReal_iff hε).mp ?_⟩
  exact (ofReal_le_semimetricTriangleModulus hxy.le hyz.le).trans_lt (hδ_lt.1 hδ_pos)

/-- Exact characterization of `Metric.IsRegularSemimetric` via convergence of
`Metric.semimetricTriangleModulus` to $0$ as $(r_1, r_2) \to (0, 0)$ in $\mathbb{R} \times
\mathbb{R}$. -/
theorem isRegularSemimetric_iff_tendsto_triangleModulus {c : X → X → ℝ} :
    IsRegularSemimetric c ↔
      IsSemimetric c ∧
        Tendsto (fun p : ℝ × ℝ ↦ semimetricTriangleModulus c p.1 p.2) (𝓝 (0, 0)) (𝓝 0) := by
  have hdiag : Tendsto (fun r : ℝ ↦ (r, r)) (𝓝 0) (𝓝 (0, 0)) :=
    (continuous_id.prodMk continuous_id).continuousAt
  exact ⟨fun hc ↦ ⟨hc.isSemimetric, tendsto_triangleModulus_of_isRegularSemimetric hc⟩,
    fun ⟨hc, htend⟩ ↦ isRegularSemimetric_of_tendsto_triangleModulus_diag hc
      ((htend.comp hdiag).mono_left nhdsWithin_le_nhds)⟩

/-- Characterization of `Metric.IsRegularSemimetric` via continuity of
`Metric.semimetricTriangleModulus` at $(0, 0)$. -/
theorem isRegularSemimetric_iff_continuousAt_triangleModulus {c : X → X → ℝ} :
    IsRegularSemimetric c ↔
      IsSemimetric c ∧
        ContinuousAt (fun p : ℝ × ℝ ↦ semimetricTriangleModulus c p.1 p.2) (0, 0) := by
  rw [isRegularSemimetric_iff_tendsto_triangleModulus]
  exact and_congr_right fun hc ↦ by rw [ContinuousAt, semimetricTriangleModulus_zero_zero hc]

/-- Characterization of `Metric.IsRegularSemimetric` via convergence of
`Metric.semimetricTriangleModulus` along the positive quadrant
$\{(r_1, r_2) \in \mathbb{R}^2 \mid 0 < r_1 \wedge 0 < r_2\}$. -/
theorem isRegularSemimetric_iff_tendsto_triangleModulus_nhdsWithin {c : X → X → ℝ} :
    IsRegularSemimetric c ↔
      IsSemimetric c ∧
        Tendsto (fun p : ℝ × ℝ ↦ semimetricTriangleModulus c p.1 p.2)
          (𝓝[{p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2}] (0, 0)) (𝓝 0) := by
  have hle : 𝓝[{p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2}] ((0 : ℝ), (0 : ℝ)) ≤ 𝓝 ((0 : ℝ), (0 : ℝ)) :=
    nhdsWithin_le_nhds
  refine ⟨fun hc ↦ ⟨hc.isSemimetric,
    (tendsto_triangleModulus_of_isRegularSemimetric hc).mono_left hle⟩,
    fun ⟨hc, htend⟩ ↦ ⟨hc, fun ε hε ↦ ?_⟩⟩
  have hdiag : Tendsto (fun r : ℝ ↦ (r, r)) (𝓝 0) (𝓝 (0, 0)) :=
    (continuous_id.prodMk continuous_id).continuousAt
  have hev := eventually_nhdsWithin_iff.mp <|
    (ENNReal.tendsto_nhds_zero.mp htend) (ENNReal.ofReal (ε / 2))
      (ENNReal.ofReal_pos.mpr (half_pos hε))
  obtain ⟨δ, hδ, hle_mod⟩ := (hdiag.eventually hev).exists_gt
  have hbound : semimetricTriangleModulus c δ δ ≤ ENNReal.ofReal (ε / 2) := hle_mod ⟨hδ, hδ⟩
  refine ⟨δ, hδ, fun x y z hxy hyz ↦ ?_⟩
  have h1 := (ofReal_le_semimetricTriangleModulus hxy.le hyz.le).trans hbound
  linarith [(ENNReal.ofReal_le_ofReal_iff (half_pos hε).le).mp h1]

/-- Diagonal characterization of `Metric.IsRegularSemimetric`: $\lim_{r \to 0^+} \Phi_c(r, r) = 0$.
-/
theorem isRegularSemimetric_iff_tendsto_triangleModulus_diag {c : X → X → ℝ} :
    IsRegularSemimetric c ↔
      IsSemimetric c ∧
        Tendsto (fun r : ℝ ↦ semimetricTriangleModulus c r r) (𝓝[>] 0) (𝓝 0) := by
  have hdiag : Tendsto (fun r : ℝ ↦ (r, r)) (𝓝 0) (𝓝 (0, 0)) :=
    (continuous_id.prodMk continuous_id).continuousAt
  refine ⟨fun hc ↦ ?_, fun ⟨hc, htend⟩ ↦
    isRegularSemimetric_of_tendsto_triangleModulus_diag hc htend⟩
  rw [isRegularSemimetric_iff_tendsto_triangleModulus] at hc
  exact ⟨hc.1, (hc.2.comp hdiag).mono_left nhdsWithin_le_nhds⟩

end SemimetricsAndModulus

/-! ### Semimetric topology, Cauchy sequences, completeness, and uniform equivalence -/

section TopologyAndUniformEquiv

variable {X : Type*}

/-- The *semimetric topology* $\sigma_c$ generated by $c : X \to X \to \mathbb{R}$, in which a set
$U \subseteq X$ is open iff every $x \in U$ admits $r > 0$ with $\{y \mid c(x, y) < r\} \subseteq
U$. -/
@[instance_reducible]
def semimetricTopology (c : X → X → ℝ) : TopologicalSpace X where
  IsOpen U := ∀ x ∈ U, ∃ r > 0, {y | c x y < r} ⊆ U
  isOpen_univ _ _ := ⟨1, zero_lt_one, subset_univ _⟩
  isOpen_inter U V hU hV x hx := by
    obtain ⟨r₁, hr₁, h₁⟩ := hU x hx.1; obtain ⟨r₂, hr₂, h₂⟩ := hV x hx.2
    exact ⟨min r₁ r₂, lt_min hr₁ hr₂, fun y (hy : c x y < min r₁ r₂) ↦
      ⟨h₁ (hy.trans_le (min_le_left _ _)), h₂ (hy.trans_le (min_le_right _ _))⟩⟩
  isOpen_sUnion S hS x hx := by
    obtain ⟨U, hUS, hxU⟩ := hx; obtain ⟨r, hr, hsub⟩ := hS U hUS x hxU
    exact ⟨r, hr, hsub.trans (subset_sUnion_of_mem hUS)⟩

/-- Open-set characterization for `Metric.semimetricTopology`. -/
theorem isOpen_semimetricTopology_iff {c : X → X → ℝ} {U : Set X} :
    @IsOpen X (semimetricTopology c) U ↔ ∀ x ∈ U, ∃ r > 0, {y | c x y < r} ⊆ U := by rfl

/-- On any pseudometric space $X$, `semimetricTopology dist` agrees with the metric topology. -/
theorem semimetricTopology_dist [PseudoMetricSpace X] :
    semimetricTopology (dist : X → X → ℝ) =
      ‹PseudoMetricSpace X›.toUniformSpace.toTopologicalSpace := by
  ext U
  rw [isOpen_semimetricTopology_iff, Metric.isOpen_iff]
  simp only [subset_def, Set.mem_ofPred_eq, Metric.mem_ball]
  exact forall₂_congr fun x _ ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦
    forall_congr' fun y ↦ by rw [dist_comm]

/-- A sequence $u : \mathbb{N} \to X$ is *$c$-Cauchy* if for every $\varepsilon > 0$ there exists
$N \in \mathbb{N}$ such that $c(u_m, u_n) < \varepsilon$ for all $m, n \ge N$. -/
def IsSemimetricCauchy (c : X → X → ℝ) (u : ℕ → X) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ ⦃m n : ℕ⦄, N ≤ m → N ≤ n → c (u m) (u n) < ε

/-- Equational unfolding of `Metric.IsSemimetricCauchy`. -/
theorem isSemimetricCauchy_def (c : X → X → ℝ) (u : ℕ → X) :
    IsSemimetricCauchy c u =
      (∀ ε > 0, ∃ N : ℕ, ∀ ⦃m n : ℕ⦄, N ≤ m → N ≤ n → c (u m) (u n) < ε) := by rfl

/-- Logical characterization of `Metric.IsSemimetricCauchy`. -/
@[simp, grind =]
theorem isSemimetricCauchy_iff {c : X → X → ℝ} {u : ℕ → X} :
    IsSemimetricCauchy c u ↔
      ∀ ε > 0, ∃ N : ℕ, ∀ ⦃m n : ℕ⦄, N ≤ m → N ≤ n → c (u m) (u n) < ε := by rfl

/-- Strictly monotone subsequences of $c$-Cauchy sequences remain $c$-Cauchy. -/
theorem IsSemimetricCauchy.subseq {c : X → X → ℝ} {u : ℕ → X} (hu : IsSemimetricCauchy c u)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) : IsSemimetricCauchy c (u ∘ φ) := fun ε hε ↦
  let ⟨N, hN⟩ := hu ε hε
  ⟨N, fun m n hm hn ↦ hN (hm.trans (hφ.id_le m)) (hn.trans (hφ.id_le n))⟩

/-- For symmetric $c$, `Metric.IsSemimetricCauchy c u` is equivalent to the ordered bound
$N \le m \le n \implies c(u_m, u_n) < \varepsilon$. -/
theorem isSemimetricCauchy_iff_le {c : X → X → ℝ} (hcomm : ∀ x y, c x y = c y x) {u : ℕ → X} :
    IsSemimetricCauchy c u ↔
      ∀ ε > 0, ∃ N : ℕ, ∀ ⦃m n : ℕ⦄, N ≤ m → m ≤ n → c (u m) (u n) < ε := by
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨N, hN⟩ := h ε hε; exact ⟨N, fun _ _ hm hmn ↦ hN hm (hm.trans hmn)⟩
  · obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, fun m n hm hn ↦ ?_⟩
    rcases le_total m n with hmn | hnm
    · exact hN hm hmn
    · rw [hcomm]; exact hN hn hnm

/-- On a pseudometric space, `Metric.IsSemimetricCauchy dist u` is equivalent to `CauchySeq u`. -/
theorem isSemimetricCauchy_dist_iff_cauchySeq [PseudoMetricSpace X] {u : ℕ → X} :
    IsSemimetricCauchy (dist : X → X → ℝ) u ↔ CauchySeq u := by
  rw [isSemimetricCauchy_iff, Metric.cauchySeq_iff]
  exact forall₂_congr fun _ _ ↦ exists_congr fun _ ↦
    ⟨fun h m hm n hn ↦ h hm hn, fun h _ _ hm hn ↦ h _ hm _ hn⟩

/-- A pair $(X, c)$ is *$c$-complete* if every $c$-Cauchy sequence $u : \mathbb{N} \to X$ admits
$x \in X$ satisfying $c(x, u_n) \to 0$ as $n \to \infty$. -/
def IsSemimetricComplete (c : X → X → ℝ) : Prop :=
  ∀ u : ℕ → X, IsSemimetricCauchy c u → ∃ x : X, Tendsto (fun n ↦ c x (u n)) atTop (𝓝 0)

/-- Equational unfolding of `Metric.IsSemimetricComplete`. -/
theorem isSemimetricComplete_def (c : X → X → ℝ) :
    IsSemimetricComplete c =
      (∀ u : ℕ → X, IsSemimetricCauchy c u →
        ∃ x : X, Tendsto (fun n ↦ c x (u n)) atTop (𝓝 0)) := by rfl

/-- Logical characterization of `Metric.IsSemimetricComplete`. -/
@[simp, grind =]
theorem isSemimetricComplete_iff {c : X → X → ℝ} :
    IsSemimetricComplete c ↔
      ∀ u : ℕ → X, IsSemimetricCauchy c u →
        ∃ x : X, Tendsto (fun n ↦ c x (u n)) atTop (𝓝 0) := by rfl

/-- On a pseudometric space $X$, `Metric.IsSemimetricComplete dist` is equivalent to
`CompleteSpace X`. -/
theorem isSemimetricComplete_dist_iff_completeSpace [PseudoMetricSpace X] :
    IsSemimetricComplete (dist : X → X → ℝ) ↔ CompleteSpace X := by
  refine ⟨fun h ↦ Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_, fun h u hu ↦ ?_⟩
  · obtain ⟨x, hx⟩ := h u (isSemimetricCauchy_dist_iff_cauchySeq.mpr hu)
    exact ⟨x, tendsto_iff_dist_tendsto_zero.mpr (by simpa only [dist_comm] using hx)⟩
  · obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete (isSemimetricCauchy_dist_iff_cauchySeq.mp hu)
    exact ⟨x, by simpa only [dist_comm] using tendsto_iff_dist_tendsto_zero.mp hx⟩

/-- Two functions $c_1, c_2 : X \to X \to \mathbb{R}$ are *uniformly equivalent* if each controls
the other uniformly at arbitrarily small positive scales near the diagonal. -/
def AreUniformlyEquiv (c₁ c₂ : X → X → ℝ) : Prop :=
  (∀ ε > 0, ∃ δ > 0, ∀ x y, c₁ x y < δ → c₂ x y < ε) ∧
    ∀ ε > 0, ∃ δ > 0, ∀ x y, c₂ x y < δ → c₁ x y < ε

/-- Equational unfolding of `Metric.AreUniformlyEquiv`. -/
theorem areUniformlyEquiv_def (c₁ c₂ : X → X → ℝ) :
    AreUniformlyEquiv c₁ c₂ =
      ((∀ ε > 0, ∃ δ > 0, ∀ x y, c₁ x y < δ → c₂ x y < ε) ∧
        ∀ ε > 0, ∃ δ > 0, ∀ x y, c₂ x y < δ → c₁ x y < ε) := by rfl

/-- Logical characterization of `Metric.AreUniformlyEquiv`. -/
@[simp, grind =]
theorem areUniformlyEquiv_iff {c₁ c₂ : X → X → ℝ} :
    AreUniformlyEquiv c₁ c₂ ↔
      (∀ ε > 0, ∃ δ > 0, ∀ x y, c₁ x y < δ → c₂ x y < ε) ∧
        ∀ ε > 0, ∃ δ > 0, ∀ x y, c₂ x y < δ → c₁ x y < ε := by rfl

/-- Reflexivity of `Metric.AreUniformlyEquiv`. -/
theorem AreUniformlyEquiv.refl (c : X → X → ℝ) : AreUniformlyEquiv c c :=
  ⟨fun ε hε ↦ ⟨ε, hε, fun _ _ h ↦ h⟩, fun ε hε ↦ ⟨ε, hε, fun _ _ h ↦ h⟩⟩

/-- Symmetry of `Metric.AreUniformlyEquiv`. -/
theorem AreUniformlyEquiv.symm {c₁ c₂ : X → X → ℝ} (h : AreUniformlyEquiv c₁ c₂) :
    AreUniformlyEquiv c₂ c₁ := ⟨h.2, h.1⟩

/-- Transitivity of `Metric.AreUniformlyEquiv`. -/
theorem AreUniformlyEquiv.trans {c₁ c₂ c₃ : X → X → ℝ} (h₁₂ : AreUniformlyEquiv c₁ c₂)
    (h₂₃ : AreUniformlyEquiv c₂ c₃) : AreUniformlyEquiv c₁ c₃ :=
  ⟨fun ε hε ↦ let ⟨δ₂, hδ₂, h₂⟩ := h₂₃.1 ε hε; let ⟨δ₁, hδ₁, h₁⟩ := h₁₂.1 δ₂ hδ₂
    ⟨δ₁, hδ₁, fun x y hxy ↦ h₂ x y (h₁ x y hxy)⟩,
   fun ε hε ↦ let ⟨δ₂, hδ₂, h₂⟩ := h₁₂.2 ε hε; let ⟨δ₃, hδ₃, h₃⟩ := h₂₃.2 δ₂ hδ₂
    ⟨δ₃, hδ₃, fun x y hxy ↦ h₂ x y (h₃ x y hxy)⟩⟩

/-- `Metric.AreUniformlyEquiv` is an equivalence relation on $X \to X \to \mathbb{R}$. -/
theorem equivalence_areUniformlyEquiv (X : Type*) : Equivalence (@AreUniformlyEquiv X) :=
  ⟨AreUniformlyEquiv.refl, AreUniformlyEquiv.symm, AreUniformlyEquiv.trans⟩

/-- Rescaling any $c : X \to X \to \mathbb{R}$ by $a > 0$ yields a uniformly equivalent function. -/
theorem areUniformlyEquiv_scale (c : X → X → ℝ) {a : ℝ} (ha : 0 < a) :
    AreUniformlyEquiv c (fun x y ↦ a * c x y) :=
  ⟨fun ε hε ↦ ⟨ε / a, div_pos hε ha, fun _ _ h ↦ (lt_div_iff₀' ha).mp h⟩,
    fun ε hε ↦ ⟨a * ε, mul_pos ha hε, fun _ _ h ↦ lt_of_mul_lt_mul_left h ha.le⟩⟩

/-- Raising a nonnegative $c : X \to X \to \mathbb{R}$ to a power $p > 0$ yields a uniformly
equivalent function. -/
theorem areUniformlyEquiv_rpow {c : X → X → ℝ} (hc : ∀ x y, 0 ≤ c x y) {p : ℝ} (hp : 0 < p) :
    AreUniformlyEquiv c (fun x y ↦ c x y ^ p) := by
  refine ⟨fun ε hε ↦ ⟨ε ^ p⁻¹, Real.rpow_pos_of_pos hε p⁻¹, fun x y hxy ↦ ?_⟩,
    fun ε hε ↦ ⟨ε ^ p, Real.rpow_pos_of_pos hε p, fun x y hxy ↦ ?_⟩⟩
  · calc c x y ^ p < (ε ^ p⁻¹) ^ p := Real.rpow_lt_rpow (hc x y) hxy hp
      _ = ε := by rw [← Real.rpow_mul hε.le, inv_mul_cancel₀ hp.ne', Real.rpow_one]
  · have hlt := Real.rpow_lt_rpow (Real.rpow_nonneg (hc x y) p) hxy (inv_pos.mpr hp)
    rwa [← Real.rpow_mul (hc x y), ← Real.rpow_mul hε.le, mul_inv_cancel₀ hp.ne',
      Real.rpow_one, Real.rpow_one] at hlt

/-- Uniformly equivalent functions induce identical `Metric.semimetricTopology` structures. -/
theorem AreUniformlyEquiv.semimetricTopology_eq {c₁ c₂ : X → X → ℝ}
    (h : AreUniformlyEquiv c₁ c₂) : semimetricTopology c₁ = semimetricTopology c₂ := by
  ext U; simp only [isOpen_semimetricTopology_iff]
  exact ⟨fun hU x hx ↦ let ⟨r, hr, hrU⟩ := hU x hx; let ⟨δ, hδ, hδr⟩ := h.2 r hr
      ⟨δ, hδ, fun y hy ↦ hrU (hδr x y hy)⟩,
    fun hU x hx ↦ let ⟨r, hr, hrU⟩ := hU x hx; let ⟨δ, hδ, hδr⟩ := h.1 r hr
      ⟨δ, hδ, fun y hy ↦ hrU (hδr x y hy)⟩⟩

/-- Uniform equivalence preserves convergence to $0$ along any filter for nonnegative functions. -/
theorem AreUniformlyEquiv.tendsto_zero_iff {ι : Type*} {l : Filter ι} {c₁ c₂ : X → X → ℝ}
    (h : AreUniformlyEquiv c₁ c₂) (h₁ : ∀ x y, 0 ≤ c₁ x y) (h₂ : ∀ x y, 0 ≤ c₂ x y)
    {u : ι → X} {x : X} :
    Tendsto (fun i ↦ c₁ x (u i)) l (𝓝 0) ↔ Tendsto (fun i ↦ c₂ x (u i)) l (𝓝 0) := by
  have hstep : ∀ {a b : X → X → ℝ}, (∀ ε > 0, ∃ δ > 0, ∀ x y, a x y < δ → b x y < ε) →
      (∀ x y, 0 ≤ b x y) → Tendsto (fun i ↦ a x (u i)) l (𝓝 0) →
      Tendsto (fun i ↦ b x (u i)) l (𝓝 0) := fun hab hb ha ↦ by
    rw [Metric.tendsto_nhds] at ha ⊢; intro ε hε
    obtain ⟨δ, hδ, hδ_imp⟩ := hab ε hε
    filter_upwards [ha δ hδ] with i hi
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hb x (u i))]
    rw [Real.dist_eq, sub_zero] at hi
    exact hδ_imp x (u i) ((le_abs_self _).trans_lt hi)
  exact ⟨hstep h.1 h₂, hstep h.2 h₁⟩

/-- Uniform equivalence preserves `Metric.IsSemimetricCauchy`. -/
theorem AreUniformlyEquiv.isSemimetricCauchy_iff {c₁ c₂ : X → X → ℝ}
    (h : AreUniformlyEquiv c₁ c₂) {u : ℕ → X} :
    IsSemimetricCauchy c₁ u ↔ IsSemimetricCauchy c₂ u :=
  ⟨fun hu ε hε ↦ let ⟨δ, hδ, hδ_imp⟩ := h.1 ε hε; let ⟨N, hN⟩ := hu δ hδ
    ⟨N, fun m n hm hn ↦ hδ_imp (u m) (u n) (hN hm hn)⟩,
   fun hu ε hε ↦ let ⟨δ, hδ, hδ_imp⟩ := h.2 ε hε; let ⟨N, hN⟩ := hu δ hδ
    ⟨N, fun m n hm hn ↦ hδ_imp (u m) (u n) (hN hm hn)⟩⟩

/-- Uniform equivalence preserves `Metric.IsSemimetricComplete` for nonnegative functions. -/
theorem AreUniformlyEquiv.isSemimetricComplete_iff {c₁ c₂ : X → X → ℝ}
    (h : AreUniformlyEquiv c₁ c₂) (h₁ : ∀ x y, 0 ≤ c₁ x y) (h₂ : ∀ x y, 0 ≤ c₂ x y) :
    IsSemimetricComplete c₁ ↔ IsSemimetricComplete c₂ :=
  ⟨fun hc₁ u hu ↦ let ⟨x, hx⟩ := hc₁ u (h.isSemimetricCauchy_iff.mpr hu)
    ⟨x, (h.tendsto_zero_iff h₁ h₂).mp hx⟩,
   fun hc₂ u hu ↦ let ⟨x, hx⟩ := hc₂ u (h.isSemimetricCauchy_iff.mp hu)
    ⟨x, (h.tendsto_zero_iff h₁ h₂).mpr hx⟩⟩

/-- Uniform equivalence transports regularity from a regular semimetric $c_1$ to any semimetric
$c_2$. -/
theorem AreUniformlyEquiv.isRegularSemimetric {c₁ c₂ : X → X → ℝ}
    (h : AreUniformlyEquiv c₁ c₂) (hc₁ : IsRegularSemimetric c₁) (hc₂ : IsSemimetric c₂) :
    IsRegularSemimetric c₂ := by
  refine ⟨hc₂, fun ε hε ↦ ?_⟩
  obtain ⟨ε₁, hε₁, h₁₂⟩ := h.1 ε hε
  obtain ⟨δ₁, hδ₁, htri⟩ := hc₁.exists_lt hε₁
  obtain ⟨δ, hδ, h₂₁⟩ := h.2 δ₁ hδ₁
  exact ⟨δ, hδ, fun x y z hxy hyz ↦ h₁₂ x z (htri x y z (h₂₁ x y hxy) (h₂₁ y z hyz))⟩

/-- Between semimetrics, uniform equivalence preserves `Metric.IsRegularSemimetric` in both
directions. -/
theorem AreUniformlyEquiv.isRegularSemimetric_iff {c₁ c₂ : X → X → ℝ}
    (h : AreUniformlyEquiv c₁ c₂) (hc₁ : IsSemimetric c₁) (hc₂ : IsSemimetric c₂) :
    IsRegularSemimetric c₁ ↔ IsRegularSemimetric c₂ :=
  ⟨fun hr ↦ h.isRegularSemimetric hr hc₂, fun hr ↦ h.symm.isRegularSemimetric hr hc₁⟩

end TopologyAndUniformEquiv

/-! ### Chittenden–Frink metrization theorem and topological consequences -/

section ChittendenFrinkMetrization

variable {X : Type*}

private noncomputable def regularScaleAux {c : X → X → ℝ} (hc : IsRegularSemimetric c) :
    ℕ → {r : ℝ // 0 < r}
  | 0 => ⟨1, zero_lt_one⟩
  | n + 1 =>
      let prev := regularScaleAux hc n
      ⟨min (hc.exists_lt prev.property).choose (prev.val / 2),
        lt_min (hc.exists_lt prev.property).choose_spec.1 (half_pos prev.property)⟩

private noncomputable def regularScale {c : X → X → ℝ} (hc : IsRegularSemimetric c) (n : ℕ) : ℝ :=
  (regularScaleAux hc n).val

private lemma regularScale_pos {c : X → X → ℝ} (hc : IsRegularSemimetric c) (n : ℕ) :
    0 < regularScale hc n := (regularScaleAux hc n).property

private lemma regularScale_succ_le_half {c : X → X → ℝ} (hc : IsRegularSemimetric c) (n : ℕ) :
    regularScale hc (n + 1) ≤ regularScale hc n / 2 := min_le_right _ _

private lemma regularScale_anti {c : X → X → ℝ} (hc : IsRegularSemimetric c) :
    Antitone (regularScale hc) :=
  antitone_nat_of_succ_le fun n ↦
    (regularScale_succ_le_half hc n).trans (half_lt_self (regularScale_pos hc n)).le

private lemma regularScale_le_pow_half {c : X → X → ℝ} (hc : IsRegularSemimetric c) (n : ℕ) :
    regularScale hc n ≤ (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero => simp [regularScale, regularScaleAux]
  | succ n ih =>
    calc regularScale hc (n + 1) ≤ regularScale hc n / 2 := regularScale_succ_le_half hc n
      _ ≤ (1 / 2 : ℝ) ^ n / 2 := by linarith
      _ = (1 / 2 : ℝ) ^ (n + 1) := by rw [pow_succ]; ring

private lemma regularScale_tri {c : X → X → ℝ} (hc : IsRegularSemimetric c) (n : ℕ)
    {x y z : X} (hxy : c x y < regularScale hc (n + 1))
    (hyz : c y z < regularScale hc (n + 1)) : c x z < regularScale hc n := by
  have hle : regularScale hc (n + 1) ≤ (hc.exists_lt (regularScaleAux hc n).property).choose :=
    min_le_left _ _
  exact (hc.exists_lt (regularScaleAux hc n).property).choose_spec.2 x y z
    (hxy.trans_le hle) (hyz.trans_le hle)

private lemma exists_regularScale_le {c : X → X → ℝ} (hc : IsRegularSemimetric c) {r : ℝ}
    (hr : 0 < r) : ∃ n : ℕ, regularScale hc n ≤ r := by
  have htend : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨n, hn⟩ := (htend.eventually (Iio_mem_nhds hr)).exists
  exact ⟨n, (regularScale_le_pow_half hc n).trans hn.le⟩

private noncomputable def dyadicPremetric {c : X → X → ℝ} (hc : IsRegularSemimetric c)
    (x y : X) : ℝ := by
  classical
  exact if h : x = y then 0
    else (1 / 2 : ℝ) ^ Nat.find (exists_regularScale_le hc (hc.isSemimetric.pos_of_ne h))

private lemma dyadicPremetric_self {c : X → X → ℝ} (hc : IsRegularSemimetric c) (x : X) :
    dyadicPremetric hc x x = 0 := by simp [dyadicPremetric]

private lemma dyadicPremetric_nonneg {c : X → X → ℝ} (hc : IsRegularSemimetric c) (x y : X) :
    0 ≤ dyadicPremetric hc x y := by
  classical dsimp only [dyadicPremetric]; split_ifs <;> positivity

private lemma dyadicPremetric_le_one {c : X → X → ℝ} (hc : IsRegularSemimetric c) (x y : X) :
    dyadicPremetric hc x y ≤ 1 := by
  classical dsimp only [dyadicPremetric]; split_ifs
  · exact zero_le_one
  · exact pow_le_one₀ (by norm_num) (by norm_num)

private lemma dyadicPremetric_eq_zero_iff {c : X → X → ℝ} (hc : IsRegularSemimetric c)
    {x y : X} : dyadicPremetric hc x y = 0 ↔ x = y := by
  classical dsimp only [dyadicPremetric]; split_ifs with h
  · simp [h]
  · exact ⟨fun hpow ↦ False.elim ((pow_pos (by norm_num : (0 : ℝ) < 1 / 2) _).ne' hpow),
      fun hxy ↦ False.elim (h hxy)⟩

private lemma dyadicPremetric_comm {c : X → X → ℝ} (hc : IsRegularSemimetric c) (x y : X) :
    dyadicPremetric hc x y = dyadicPremetric hc y x := by
  classical
  by_cases hxy : x = y
  · subst hxy; rfl
  · have hyx : y ≠ x := Ne.symm hxy
    simp only [dyadicPremetric, hxy, hyx, ↓reduceDIte]
    exact congrArg _ (Nat.find_congr' (by rw [hc.isSemimetric.comm x y]))

private lemma dyadicPremetric_le_pow_succ_iff {c : X → X → ℝ} (hc : IsRegularSemimetric c)
    (k : ℕ) (x y : X) :
    dyadicPremetric hc x y ≤ (1 / 2 : ℝ) ^ (k + 1) ↔ c x y < regularScale hc k := by
  classical
  by_cases hxy : x = y
  · subst hxy; simp [dyadicPremetric_self, hc.isSemimetric.self, regularScale_pos]
  · simp only [dyadicPremetric, hxy, ↓reduceDIte]
    set m := Nat.find (exists_regularScale_le hc (hc.isSemimetric.pos_of_ne hxy))
    have hm_spec := Nat.find_spec (exists_regularScale_le hc (hc.isSemimetric.pos_of_ne hxy))
    refine ⟨fun hle ↦ ?_, fun hlt ↦ ?_⟩
    · have hkm := (pow_le_pow_iff_right_of_lt_one₀ (by norm_num) (by norm_num)).mp hle
      exact lt_of_not_ge <|
        Nat.find_min (exists_regularScale_le hc (hc.isSemimetric.pos_of_ne hxy)) (by omega)
    · have hkm : k + 1 ≤ m := by
        by_contra hle; exact hlt.not_ge ((regularScale_anti hc (by omega : m ≤ k)).trans hm_spec)
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hkm

private lemma dyadicPremetric_lt_pow_iff {c : X → X → ℝ} (hc : IsRegularSemimetric c)
    (k : ℕ) (x y : X) :
    dyadicPremetric hc x y < (1 / 2 : ℝ) ^ k ↔ c x y < regularScale hc k := by
  rw [← dyadicPremetric_le_pow_succ_iff hc k x y]; classical
  by_cases hxy : x = y
  · subst hxy; simp [dyadicPremetric_self]
  · simp only [dyadicPremetric, hxy, ↓reduceDIte,
      pow_lt_pow_iff_right_of_lt_one₀ (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num),
      pow_le_pow_iff_right_of_lt_one₀ (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)]; omega

private lemma dyadicPremetric_exists_pow_of_pos {c : X → X → ℝ} (hc : IsRegularSemimetric c)
    {x y : X} (hpos : 0 < dyadicPremetric hc x y) :
    ∃ m : ℕ, dyadicPremetric hc x y = (1 / 2 : ℝ) ^ m := by
  classical dsimp only [dyadicPremetric] at hpos ⊢; split_ifs with h
  · simp [h] at hpos
  · exact ⟨_, rfl⟩

private lemma dyadicPremetric_quasi_ultrametric {c : X → X → ℝ} (hc : IsRegularSemimetric c)
    (x y z : X) :
    dyadicPremetric hc x z ≤ 2 * max (dyadicPremetric hc x y) (dyadicPremetric hc y z) := by
  set M := max (dyadicPremetric hc x y) (dyadicPremetric hc y z) with hM_def
  by_cases hM_half : (1 / 2 : ℝ) ≤ M
  · linarith [dyadicPremetric_le_one hc x z]
  · push Not at hM_half
    have hM_nonneg : 0 ≤ M := le_max_of_le_left (dyadicPremetric_nonneg hc x y)
    rcases eq_or_lt_of_le hM_nonneg with hM0 | hM_pos
    · have hxy : x = y := (dyadicPremetric_eq_zero_iff hc).mp <|
        le_antisymm ((le_max_left _ _).trans hM0.symm.le) (dyadicPremetric_nonneg hc x y)
      have hyz : y = z := (dyadicPremetric_eq_zero_iff hc).mp <|
        le_antisymm ((le_max_right _ _).trans hM0.symm.le) (dyadicPremetric_nonneg hc y z)
      subst hxy hyz; simp [hM_def, dyadicPremetric_self]
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, M = (1 / 2 : ℝ) ^ m := by
        rcases max_choice (dyadicPremetric hc x y) (dyadicPremetric hc y z) with h1 | h2
        · rw [hM_def, h1] at hM_pos ⊢; exact dyadicPremetric_exists_pow_of_pos hc hM_pos
        · rw [hM_def, h2] at hM_pos ⊢; exact dyadicPremetric_exists_pow_of_pos hc hM_pos
      have hm_ge_two : 2 ≤ m := by
        by_contra hlt; interval_cases m <;> norm_num at hm <;> linarith
      obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 2 := ⟨m - 2, by omega⟩
      have hxy_c := (dyadicPremetric_le_pow_succ_iff hc (k + 1) x y).mp (hm ▸ le_max_left _ _)
      have hyz_c := (dyadicPremetric_le_pow_succ_iff hc (k + 1) y z).mp (hm ▸ le_max_right _ _)
      have hxz_le :=
        (dyadicPremetric_le_pow_succ_iff hc k x z).mpr (regularScale_tri hc k hxy_c hyz_c)
      calc dyadicPremetric hc x z ≤ (1 / 2 : ℝ) ^ (k + 1) := hxz_le
        _ = 2 * (1 / 2 : ℝ) ^ (k + 2) := by rw [pow_succ]; ring
        _ = 2 * M := by rw [hm]

private noncomputable def frinkSemimetricDist {c : X → X → ℝ} (hc : IsRegularSemimetric c)
    (x y : X) : ℝ := chainInfDist (dyadicPremetric hc) x y

private lemma areUniformlyEquiv_frinkSemimetricDist {c : X → X → ℝ} (hc : IsRegularSemimetric c) :
    AreUniformlyEquiv c (frinkSemimetricDist hc) := by
  have hquarter : ∀ x y, (1 / 4 : ℝ) * dyadicPremetric hc x y ≤ frinkSemimetricDist hc x y :=
    quarter_mul_le_chainInfDist (dyadicPremetric_nonneg hc) (dyadicPremetric_self hc)
      (dyadicPremetric_quasi_ultrametric hc)
  have hle := chainInfDist_le (dyadicPremetric_nonneg hc)
  have htend : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine ⟨fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩
  · obtain ⟨k, hk⟩ := ((htend.comp (tendsto_add_atTop_nat 1)).eventually (Iio_mem_nhds hε)).exists
    exact ⟨regularScale hc k, regularScale_pos hc k, fun x y hxy ↦
      (hle x y).trans_lt (((dyadicPremetric_le_pow_succ_iff hc k x y).mpr hxy).trans_lt hk)⟩
  · obtain ⟨k, hk⟩ := exists_regularScale_le hc hε
    exact ⟨(1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k, by positivity, fun x y hxy ↦
      ((dyadicPremetric_lt_pow_iff hc k x y).mp (by linarith [hquarter x y])).trans_le hk⟩

/-- Canonical `MetricSpace X` constructed from a regular semimetric $c$ via Chittenden–Frink
chain-infimum metrization, with underlying `TopologicalSpace X` equal to
`Metric.semimetricTopology c`. -/
@[instance_reducible]
noncomputable def IsRegularSemimetric.toMetricSpace {c : X → X → ℝ}
    (hc : IsRegularSemimetric c) : MetricSpace X := by
  let _ : TopologicalSpace X := semimetricTopology c
  have hequiv := areUniformlyEquiv_frinkSemimetricDist hc
  have hopen : ∀ s : Set X, IsOpen s ↔
      ∀ x ∈ s, ∃ ε > 0, ∀ y, frinkSemimetricDist hc x y < ε → y ∈ s := fun s ↦ by
    change @IsOpen X (semimetricTopology c) s ↔ _
    rw [hequiv.semimetricTopology_eq, isOpen_semimetricTopology_iff]; rfl
  have hquarter : ∀ x y, (1 / 4 : ℝ) * dyadicPremetric hc x y ≤ frinkSemimetricDist hc x y :=
    quarter_mul_le_chainInfDist (dyadicPremetric_nonneg hc) (dyadicPremetric_self hc)
      (dyadicPremetric_quasi_ultrametric hc)
  exact MetricSpace.ofDistTopology (frinkSemimetricDist hc)
    (chainInfDist_self (dyadicPremetric_nonneg hc)) (chainInfDist_comm (dyadicPremetric_comm hc))
    (chainInfDist_triangle (dyadicPremetric_nonneg hc)) hopen fun x y h0 ↦
      (dyadicPremetric_eq_zero_iff hc).mp <|
        le_antisymm (by linarith [hquarter x y]) (dyadicPremetric_nonneg hc x y)

/-- The distance of `IsRegularSemimetric.toMetricSpace` is uniformly equivalent to $c$. -/
theorem IsRegularSemimetric.areUniformlyEquiv_toMetricSpace {c : X → X → ℝ}
    (hc : IsRegularSemimetric c) : AreUniformlyEquiv c (@dist X hc.toMetricSpace.toDist) :=
  areUniformlyEquiv_frinkSemimetricDist hc

/-- The topology induced by `IsRegularSemimetric.toMetricSpace` equals `semimetricTopology c`. -/
theorem IsRegularSemimetric.toTopologicalSpace_toMetricSpace {c : X → X → ℝ}
    (hc : IsRegularSemimetric c) :
    hc.toMetricSpace.toUniformSpace.toTopologicalSpace = semimetricTopology c := by rfl

/-- **Chittenden–Frink metrization theorem**: every regular semimetric $c$ on $X$ admits a
`MetricSpace X` whose distance is uniformly equivalent to $c$ and whose induced topology equals
`Metric.semimetricTopology c`. -/
theorem exists_metricSpace_uniformlyEquiv_of_isRegularSemimetric {c : X → X → ℝ}
    (hc : IsRegularSemimetric c) :
    ∃ m : MetricSpace X,
      AreUniformlyEquiv c (@dist X m.toDist) ∧
        m.toUniformSpace.toTopologicalSpace = semimetricTopology c :=
  ⟨hc.toMetricSpace, hc.areUniformlyEquiv_toMetricSpace, rfl⟩

/-- The semimetric topology of every regular semimetric is metrizable. -/
theorem metrizableSpace_semimetricTopology {c : X → X → ℝ} (hc : IsRegularSemimetric c) :
    @MetrizableSpace X (semimetricTopology c) := by
  let _ : MetricSpace X := hc.toMetricSpace; infer_instance

/-- The semimetric topology of every regular semimetric is Hausdorff (`T2Space`). -/
theorem t2Space_semimetricTopology {c : X → X → ℝ} (hc : IsRegularSemimetric c) :
    @T2Space X (semimetricTopology c) := by
  let _ : MetricSpace X := hc.toMetricSpace; infer_instance

/-- Neighborhood characterization in `Metric.semimetricTopology c` for a regular semimetric $c$:
open $c$-balls $\{y \mid c(x, y) < r\}$ ($r > 0$) form a neighborhood basis at $x$. -/
theorem mem_nhds_semimetricTopology_iff {c : X → X → ℝ} (hc : IsRegularSemimetric c)
    {x : X} {s : Set X} :
    s ∈ @nhds X (semimetricTopology c) x ↔ ∃ r > 0, {y | c x y < r} ⊆ s := by
  let _ : MetricSpace X := hc.toMetricSpace
  change s ∈ 𝓝 x ↔ _; rw [Metric.mem_nhds_iff]
  have hequiv := hc.areUniformlyEquiv_toMetricSpace
  refine ⟨fun ⟨ε, hε, hsub⟩ ↦ ?_, fun ⟨r, hr, hsub⟩ ↦ ?_⟩
  · obtain ⟨δ, hδ, hδ_imp⟩ := hequiv.1 ε hε
    exact ⟨δ, hδ, fun y hy ↦ hsub (by rw [Metric.mem_ball, dist_comm]; exact hδ_imp x y hy)⟩
  · obtain ⟨δ, hδ, hδ_imp⟩ := hequiv.2 r hr
    exact ⟨δ, hδ, fun y hy ↦ hsub (hδ_imp x y (by rwa [Metric.mem_ball, dist_comm] at hy))⟩

/-- Filter convergence in `Metric.semimetricTopology c` for a regular semimetric $c$:
$u_i \to x$ along $l$ if and only if $c(x, u_i) \to 0$ along $l$. -/
theorem tendsto_semimetricTopology_iff {ι : Type*} {l : Filter ι} {c : X → X → ℝ}
    (hc : IsRegularSemimetric c) {u : ι → X} {x : X} :
    Tendsto u l (@nhds X (semimetricTopology c) x) ↔
      Tendsto (fun i ↦ c x (u i)) l (𝓝 0) := by
  let _ : MetricSpace X := hc.toMetricSpace
  change Tendsto u l (𝓝 x) ↔ _; rw [tendsto_iff_dist_tendsto_zero]
  have hcomm : (fun i ↦ dist (u i) x) = fun i ↦ dist x (u i) := funext fun i ↦ dist_comm (u i) x
  rw [hcomm]
  exact (hc.areUniformlyEquiv_toMetricSpace.tendsto_zero_iff hc.isSemimetric.nonneg
    (fun _ _ ↦ dist_nonneg)).symm

/-- Every sequence converging in `Metric.semimetricTopology c` for a regular semimetric $c$ is
$c$-Cauchy. -/
theorem isSemimetricCauchy_of_tendsto_semimetricTopology {c : X → X → ℝ}
    (hc : IsRegularSemimetric c) {u : ℕ → X} {x : X}
    (hu : Tendsto u atTop (@nhds X (semimetricTopology c) x)) : IsSemimetricCauchy c u := by
  let _ : MetricSpace X := hc.toMetricSpace
  exact hc.areUniformlyEquiv_toMetricSpace.isSemimetricCauchy_iff.mpr
    (isSemimetricCauchy_dist_iff_cauchySeq.mpr hu.cauchySeq)

/-- Every regular semimetric $c$ is jointly continuous at every diagonal point $(x, x)$ with
respect to `semimetricTopology c`. -/
theorem continuousAt_diag_semimetricTopology {c : X → X → ℝ} (hc : IsRegularSemimetric c)
    (x : X) :
    @ContinuousAt (X × X) ℝ
      (@instTopologicalSpaceProd X X (semimetricTopology c) (semimetricTopology c)) _
      (fun p ↦ c p.1 p.2) (x, x) := by
  let _ : TopologicalSpace X := semimetricTopology c
  rw [ContinuousAt, hc.isSemimetric.self x, Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ, hδ, htri⟩ := hc.exists_lt hε
  have hnhds : {y | c x y < δ} ∈ 𝓝 x :=
    (mem_nhds_semimetricTopology_iff hc).mpr ⟨δ, hδ, Subset.rfl⟩
  have hprod : {y | c x y < δ} ×ˢ {z | c x z < δ} ∈ 𝓝 (x, x) := by
    rw [nhds_prod_eq]; exact Filter.prod_mem_prod hnhds hnhds
  filter_upwards [hprod] with p hp
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hc.isSemimetric.nonneg p.1 p.2)]
  exact htri p.1 x p.2 (by rw [hc.isSemimetric.comm p.1 x]; exact hp.1) hp.2

/-- If $c$ is $c$-complete and uniformly equivalent to `dist` on a pseudometric space $X$, then
$X$ is a `CompleteSpace`. -/
theorem completeSpace_of_isSemimetricComplete [PseudoMetricSpace X] {c : X → X → ℝ}
    (hc : IsSemimetricComplete c) (hequiv : AreUniformlyEquiv c (dist : X → X → ℝ)) :
    CompleteSpace X := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨x, hx⟩ := hc u (hequiv.isSemimetricCauchy_iff.mpr
    (isSemimetricCauchy_dist_iff_cauchySeq.mpr hu))
  refine ⟨x, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hδ_imp⟩ := hequiv.1 ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hx δ hδ
  refine ⟨N, fun n hn ↦ ?_⟩
  have habs := hN n hn; rw [Real.dist_eq, sub_zero] at habs; rw [dist_comm]
  exact hδ_imp x (u n) ((le_abs_self _).trans_lt habs)

/-- Every complete regular semimetric $c$ on $X$ admits a *complete* `MetricSpace X` uniformly
equivalent to $c$ whose induced topology equals `Metric.semimetricTopology c`. -/
theorem exists_complete_metricSpace_uniformlyEquiv {c : X → X → ℝ}
    (hc : IsRegularSemimetric c) (hcomp : IsSemimetricComplete c) :
    ∃ m : MetricSpace X,
      AreUniformlyEquiv c (@dist X m.toDist) ∧
        m.toUniformSpace.toTopologicalSpace = semimetricTopology c ∧
        @CompleteSpace X m.toUniformSpace :=
  ⟨hc.toMetricSpace, hc.areUniformlyEquiv_toMetricSpace, rfl,
    @completeSpace_of_isSemimetricComplete X hc.toMetricSpace.toPseudoMetricSpace c hcomp
      hc.areUniformlyEquiv_toMetricSpace⟩

/-- The semimetric topology of every complete regular semimetric is completely metrizable. -/
theorem isCompletelyMetrizableSpace_semimetricTopology {c : X → X → ℝ}
    (hc : IsRegularSemimetric c) (hcomp : IsSemimetricComplete c) :
    @IsCompletelyMetrizableSpace X (semimetricTopology c) := by
  let _ : MetricSpace X := hc.toMetricSpace
  have _ : CompleteSpace X :=
    completeSpace_of_isSemimetricComplete hcomp hc.areUniformlyEquiv_toMetricSpace
  infer_instance

end ChittendenFrinkMetrization

/-! ### Non-vacuity and sharpness witnesses on `ℝ` -/

section Witnesses

/-- Quadratic semimetric $c_{\mathrm{sq}}(x, y) = (x - y)^2$ on $\mathbb{R}$. -/
def sqSemimetric (x y : ℝ) : ℝ := (x - y) ^ 2

/-- Equational unfolding of `Metric.sqSemimetric`. -/
theorem sqSemimetric_def (x y : ℝ) : sqSemimetric x y = (x - y) ^ 2 := by rfl

@[simp, grind =] theorem sqSemimetric_apply (x y : ℝ) : sqSemimetric x y = (x - y) ^ 2 := by rfl

/-- `Metric.sqSemimetric` is a semimetric on $\mathbb{R}$. -/
theorem isSemimetric_sqSemimetric : IsSemimetric sqSemimetric :=
  ⟨fun x y ↦ sq_nonneg (x - y), fun _ _ ↦ sq_eq_zero_iff.trans sub_eq_zero,
    fun x y ↦ by simp only [sqSemimetric_apply]; ring⟩

/-- `Metric.sqSemimetric` is uniformly equivalent to the Euclidean metric `dist` on $\mathbb{R}$. -/
theorem areUniformlyEquiv_sqSemimetric_dist :
    AreUniformlyEquiv sqSemimetric (dist : ℝ → ℝ → ℝ) := by
  have hsq : sqSemimetric = fun x y : ℝ ↦ dist x y ^ (2 : ℝ) := by
    ext x y; rw [sqSemimetric_apply, Real.dist_eq, Real.rpow_two, sq_abs]
  rw [hsq]; exact (areUniformlyEquiv_rpow (fun _ _ ↦ dist_nonneg) zero_lt_two).symm

/-- `Metric.sqSemimetric` is a regular semimetric on $\mathbb{R}$. -/
theorem isRegularSemimetric_sqSemimetric : IsRegularSemimetric sqSemimetric :=
  areUniformlyEquiv_sqSemimetric_dist.symm.isRegularSemimetric
    (isRegularSemimetric_dist ℝ) isSemimetric_sqSemimetric

/-- `Metric.sqSemimetric` is complete on $\mathbb{R}$. -/
theorem isSemimetricComplete_sqSemimetric : IsSemimetricComplete sqSemimetric :=
  (areUniformlyEquiv_sqSemimetric_dist.isSemimetricComplete_iff
    isSemimetric_sqSemimetric.nonneg (fun _ _ ↦ dist_nonneg)).mpr
    (isSemimetricComplete_dist_iff_completeSpace.mpr inferInstance)

/-- `Metric.sqSemimetric` induces the standard Euclidean topology on $\mathbb{R}$. -/
theorem semimetricTopology_sqSemimetric_eq :
    semimetricTopology sqSemimetric = (inferInstance : TopologicalSpace ℝ) :=
  areUniformlyEquiv_sqSemimetric_dist.semimetricTopology_eq.trans semimetricTopology_dist

/-- `Metric.sqSemimetric` fails the triangle inequality on $\mathbb{R}$ ($4 > 1 + 1$). -/
theorem not_triangle_sqSemimetric :
    ¬ ∀ x y z : ℝ, sqSemimetric x z ≤ sqSemimetric x y + sqSemimetric y z := by
  intro h; have h012 := h 0 1 2; norm_num [sqSemimetric] at h012

/-- Non-regular hub semimetric on $\mathbb{R}$ connecting $0$ to far points $|y| > 1$ at reciprocal
cost $|x - y|^{-1}$ and agreeing with $|x - y|$ elsewhere. -/
noncomputable def hubSemimetric (x y : ℝ) : ℝ :=
  if x = y then 0
  else if (x = 0 ∧ 1 < |y|) ∨ (y = 0 ∧ 1 < |x|) then |x - y|⁻¹
  else |x - y|

/-- Equational unfolding of `Metric.hubSemimetric`. -/
theorem hubSemimetric_def (x y : ℝ) :
    hubSemimetric x y =
      if x = y then 0
      else if (x = 0 ∧ 1 < |y|) ∨ (y = 0 ∧ 1 < |x|) then |x - y|⁻¹
      else |x - y| := by rfl

@[simp, grind =] theorem hubSemimetric_apply (x y : ℝ) :
    hubSemimetric x y =
      if x = y then 0
      else if (x = 0 ∧ 1 < |y|) ∨ (y = 0 ∧ 1 < |x|) then |x - y|⁻¹
      else |x - y| := by rfl

/-- `Metric.hubSemimetric` is a genuine semimetric on $\mathbb{R}$. -/
theorem isSemimetric_hubSemimetric : IsSemimetric hubSemimetric := by
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩
  · rw [hubSemimetric_apply]; split_ifs <;> positivity
  · rw [hubSemimetric_apply]
    by_cases hxy : x = y
    · simp [hxy]
    · have hpos : 0 < |x - y| := abs_sub_pos.mpr hxy
      split_ifs
      · exact ⟨fun h0 ↦ False.elim ((inv_pos.mpr hpos).ne' h0), fun h ↦ False.elim (hxy h)⟩
      · exact ⟨fun h0 ↦ False.elim (hpos.ne' h0), fun h ↦ False.elim (hxy h)⟩
  · by_cases hxy : x = y
    · subst hxy; rfl
    · have hyx : y ≠ x := Ne.symm hxy
      simp only [hubSemimetric_apply, hxy, hyx, ↓reduceIte, abs_sub_comm x y]
      by_cases hcond : (x = 0 ∧ 1 < |y|) ∨ (y = 0 ∧ 1 < |x|)
      · have hcond' : (y = 0 ∧ 1 < |x|) ∨ (x = 0 ∧ 1 < |y|) := hcond.symm; simp [hcond, hcond']
      · have hcond' : ¬ ((y = 0 ∧ 1 < |x|) ∨ (x = 0 ∧ 1 < |y|)) := fun h ↦ hcond h.symm
        simp [hcond, hcond']

/-- `Metric.hubSemimetric` is not regular on $\mathbb{R}$, separating `Metric.IsSemimetric` from
`Metric.IsRegularSemimetric`. -/
theorem not_isRegularSemimetric_hubSemimetric : ¬ IsRegularSemimetric hubSemimetric := by
  intro hreg
  obtain ⟨δ, hδ, htri⟩ := hreg.exists_lt zero_lt_one
  let R : ℝ := max 2 (δ⁻¹ + 1)
  have hR_ge2 : 2 ≤ R := le_max_left _ _
  have hR_gt_inv : δ⁻¹ < R := lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
  have hR_pos : 0 < R := by linarith
  have hR_inv_lt : R⁻¹ < δ := (inv_lt_comm₀ hδ hR_pos).mp hR_gt_inv
  have h1 : hubSemimetric R 0 < δ := by
    rw [hubSemimetric_apply]; split_ifs with h0 hcond
    · linarith
    · rwa [sub_zero, abs_of_pos hR_pos]
    · exfalso; refine hcond (Or.inr ⟨rfl, ?_⟩); rw [abs_of_pos hR_pos]; linarith
  have h2 : hubSemimetric 0 (-R) < δ := by
    rw [hubSemimetric_apply]; split_ifs with h0 hcond
    · linarith
    · rw [show 0 - -R = R by ring, abs_of_pos hR_pos]; exact hR_inv_lt
    · exfalso; refine hcond (Or.inl ⟨rfl, ?_⟩); rw [abs_neg, abs_of_pos hR_pos]; linarith
  have h3 : 1 < hubSemimetric R (-R) := by
    rw [hubSemimetric_apply]; split_ifs with h0 hcond
    · linarith
    · exfalso; rcases hcond with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
    · rw [show R - -R = 2 * R by ring, abs_of_pos (by linarith)]; linarith
  exact h3.not_gt (htri R 0 (-R) h1 h2)

/-- Discontinuous jump semimetric on $\mathbb{R}$: equal to $|x - y|$ for $|x - y| < 1$ and
$2 + |x - y|$ for $|x - y| \ge 1$. -/
noncomputable def jumpSemimetric (x y : ℝ) : ℝ :=
  if |x - y| < 1 then |x - y| else 2 + |x - y|

/-- Equational unfolding of `Metric.jumpSemimetric`. -/
theorem jumpSemimetric_def (x y : ℝ) :
    jumpSemimetric x y = if |x - y| < 1 then |x - y| else 2 + |x - y| := by rfl

@[simp, grind =] theorem jumpSemimetric_apply (x y : ℝ) :
    jumpSemimetric x y = if |x - y| < 1 then |x - y| else 2 + |x - y| := by rfl

private lemma dist_le_jumpSemimetric (x y : ℝ) : dist x y ≤ jumpSemimetric x y := by
  rw [Real.dist_eq, jumpSemimetric_apply]; split_ifs <;> linarith

/-- `Metric.jumpSemimetric` is a semimetric on $\mathbb{R}$. -/
theorem isSemimetric_jumpSemimetric : IsSemimetric jumpSemimetric := by
  refine ⟨fun x y ↦ dist_nonneg.trans (dist_le_jumpSemimetric x y), fun x y ↦ ?_, fun x y ↦ ?_⟩
  · rw [jumpSemimetric_apply]; split_ifs with hlt
    · exact abs_eq_zero.trans sub_eq_zero
    · refine ⟨fun h0 ↦ by linarith [abs_nonneg (x - y)], fun hxy ↦ ?_⟩; subst hxy; simp at hlt
  · simp only [jumpSemimetric_apply, abs_sub_comm x y]

/-- `Metric.jumpSemimetric` is uniformly equivalent to `dist` on $\mathbb{R}$. -/
theorem areUniformlyEquiv_jumpSemimetric_dist :
    AreUniformlyEquiv jumpSemimetric (dist : ℝ → ℝ → ℝ) := by
  refine ⟨fun ε hε ↦ ⟨ε, hε, fun x y hxy ↦ (dist_le_jumpSemimetric x y).trans_lt hxy⟩,
    fun ε hε ↦ ⟨min ε 1, lt_min hε zero_lt_one, fun x y hxy ↦ ?_⟩⟩
  rw [Real.dist_eq] at hxy; rw [jumpSemimetric_apply]; split_ifs with hlt1
  · exact hxy.trans_le (min_le_left ε 1)
  · exfalso; exact hlt1 (hxy.trans_le (min_le_right ε 1))

/-- `Metric.jumpSemimetric` is a regular semimetric on $\mathbb{R}$. -/
theorem isRegularSemimetric_jumpSemimetric : IsRegularSemimetric jumpSemimetric :=
  areUniformlyEquiv_jumpSemimetric_dist.symm.isRegularSemimetric
    (isRegularSemimetric_dist ℝ) isSemimetric_jumpSemimetric

/-- `Metric.jumpSemimetric` is complete on $\mathbb{R}$. -/
theorem isSemimetricComplete_jumpSemimetric : IsSemimetricComplete jumpSemimetric :=
  (areUniformlyEquiv_jumpSemimetric_dist.isSemimetricComplete_iff
    isSemimetric_jumpSemimetric.nonneg (fun _ _ ↦ dist_nonneg)).mpr
    (isSemimetricComplete_dist_iff_completeSpace.mpr inferInstance)

/-- `Metric.jumpSemimetric` induces the standard Euclidean topology on $\mathbb{R}$. -/
theorem semimetricTopology_jumpSemimetric_eq :
    semimetricTopology jumpSemimetric = (inferInstance : TopologicalSpace ℝ) :=
  areUniformlyEquiv_jumpSemimetric_dist.semimetricTopology_eq.trans semimetricTopology_dist

/-- `Metric.jumpSemimetric 0` fails to be lower semicontinuous at $1 \in \mathbb{R}$, witnessing
that a complete regular semimetric need not be separately lower semicontinuous away from the
diagonal. -/
theorem not_lowerSemicontinuousAt_jumpSemimetric :
    ¬ LowerSemicontinuousAt (jumpSemimetric 0) 1 := by
  intro hlsc
  have hval : jumpSemimetric 0 1 = 3 := by norm_num [jumpSemimetric]
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (hlsc 2 (by linarith))
  let δ : ℝ := min (ε / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
  have hδ_lt_ε : δ < ε := (min_le_left (ε / 2) (1 / 2)).trans_lt (half_lt_self hε)
  let y : ℝ := 1 - δ
  have hdist : dist y 1 < ε := by
    rw [Real.dist_eq, show y - 1 = -δ by ring, abs_neg, abs_of_pos hδ_pos]; exact hδ_lt_ε
  have hgt : 2 < jumpSemimetric 0 y := hball hdist
  have habs_y : |0 - y| = y := by rw [zero_sub, abs_neg, abs_of_pos (by linarith)]
  rw [jumpSemimetric_apply] at hgt; split_ifs at hgt with hy_lt1
  · linarith [habs_y]
  · exact hy_lt1 (by rw [habs_y]; linarith)

/-- `Metric.jumpSemimetric 0` is not lower semicontinuous on $\mathbb{R}$. -/
theorem not_lowerSemicontinuous_jumpSemimetric :
    ¬ LowerSemicontinuous (jumpSemimetric 0) :=
  fun h ↦ not_lowerSemicontinuousAt_jumpSemimetric (h 1)

/-- `Metric.jumpSemimetric` is not jointly lower semicontinuous on $\mathbb{R} \times \mathbb{R}$.
-/
theorem not_lowerSemicontinuous_uncurry_jumpSemimetric :
    ¬ LowerSemicontinuous (Function.uncurry jumpSemimetric) :=
  fun h ↦ not_lowerSemicontinuous_jumpSemimetric (h.comp (continuous_const.prodMk continuous_id))

/-- `Metric.jumpSemimetric` is not jointly continuous on $\mathbb{R} \times \mathbb{R}$. -/
theorem not_continuous_uncurry_jumpSemimetric :
    ¬ Continuous (Function.uncurry jumpSemimetric) :=
  fun h ↦ not_lowerSemicontinuous_uncurry_jumpSemimetric h.lowerSemicontinuous

end Witnesses

end Metric
