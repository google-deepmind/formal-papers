module

public import PaperLib.Topology.MetricSpace.PhiDimension.Properties

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Hausdorff and Upper Minkowski Measure Dimensions vs. $\Phi$-Dimensions

This module defines the lower and upper Hausdorff dimensions of a measure
(`Metric.hausdorffDimMeasure`, `Metric.upperHausdorffDimMeasure`) and the upper Minkowski
dimension of a finite Borel measure (`Metric.HasUpperMinkowskiDimMeasure`,
`Metric.upperMinkowskiDimMeasure`), and establishes their exact comparison and limit
relationships with $\Phi$-dimensions:

- **Hausdorff measure dimension hierarchy**: `Metric.lowerPhiDimMeasure_le_hausdorffDimMeasure`,
  `Metric.lowerPhiDimMeasure_le_upperHausdorffDimMeasure`,
  `Metric.hausdorffDimMeasure_le_upperHausdorffDimMeasure`,
  `Metric.upperHausdorffDimMeasure_le_dimH_support`, and
  `Metric.hausdorffDimMeasure_le_dimH_support`.
- **Upper Minkowski measure dimension**: `Metric.upperMinkowskiDimMeasure_le_upperPhiDimMeasure`
  for any dimension function $\Phi$, and the limit identity
  `Metric.upperPhiDimMeasure_eq_upperMinkowskiDimMeasure_of_tendsto_atTop` (with bounded
  specialization
  `Metric.upperPhiDimMeasure_eq_upperMinkowskiDimMeasure_of_isBounded_of_tendsto_atTop`) when
  $\Phi(t) \to \infty$ as $t \to 0^+$.
- **Examples**: `Metric.hausdorffDimMeasure_dirac`,
  `Metric.upperMinkowskiDimMeasure_dirac`, `Metric.hausdorffDimMeasure_volume_restrict_Icc`, and
  `Metric.upperMinkowskiDimMeasure_volume_restrict_Icc`.

## References

* Kathryn E. Hare, Franklin Mendivil, *The attainable almost sure large dimensions*,
  arXiv:2604.09899 (2026) (source licensed under CC BY 4.0).
-/

public section

open Bornology Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Metric

/-! ### Hausdorff Dimensions of Measures -/

section MeasureHausdorffDim

variable {X : Type*} [EMetricSpace X] [MeasurableSpace X]

/-- The lower Hausdorff dimension $\dim_{\mathrm{H}}(\mu) = \inf \{ \dim_{\mathrm{H}}(E) :
\mu(E) > 0 \}$ of a measure $\mu$. -/
@[expose] noncomputable def hausdorffDimMeasure (μ : Measure X) : ℝ≥0∞ :=
  ⨅ (E : Set X) (_ : μ E ≠ 0), dimH E

/-- Definitional unfolding of `Metric.hausdorffDimMeasure`. -/
theorem hausdorffDimMeasure_def (μ : Measure X) :
    hausdorffDimMeasure μ = ⨅ (E : Set X) (_ : μ E ≠ 0), dimH E :=
  rfl

/-- The upper Hausdorff dimension $\dim_{\mathrm{H}}^*(\mu) = \inf \{ \dim_{\mathrm{H}}(E) :
\mu(E^c) = 0 \}$ of a measure $\mu$. -/
@[expose] noncomputable def upperHausdorffDimMeasure (μ : Measure X) : ℝ≥0∞ :=
  ⨅ (E : Set X) (_ : μ Eᶜ = 0), dimH E

/-- Definitional unfolding of `Metric.upperHausdorffDimMeasure`. -/
theorem upperHausdorffDimMeasure_def (μ : Measure X) :
    upperHausdorffDimMeasure μ = ⨅ (E : Set X) (_ : μ Eᶜ = 0), dimH E :=
  rfl

/-- For any nonzero measure $\mu$, $\dim_{\mathrm{H}}(\mu) \le \dim_{\mathrm{H}}^*(\mu)$. -/
theorem hausdorffDimMeasure_le_upperHausdorffDimMeasure {μ : Measure X} (hμ : μ ≠ 0) :
    hausdorffDimMeasure μ ≤ upperHausdorffDimMeasure μ := by
  refine le_iInf₂ fun E hEc ↦ iInf₂_le E fun hE0 ↦ hμ ?_
  ext s _
  have hsub : s ⊆ E ∪ Eᶜ := fun _ _ ↦ em _
  have h0 : μ s = 0 := le_antisymm
    ((measure_mono hsub).trans ((measure_union_le E Eᶜ).trans (by rw [hE0, hEc, add_zero])))
    zero_le
  simp [h0]

/-- If $\mu((\mathrm{supp}\,\mu)^c) = 0$, then
$\dim_{\mathrm{H}}^*(\mu) \le \dim_{\mathrm{H}}(\mathrm{supp}\,\mu)$. -/
theorem upperHausdorffDimMeasure_le_dimH_support {μ : Measure X} (hcompl : μ μ.supportᶜ = 0) :
    upperHausdorffDimMeasure μ ≤ dimH μ.support :=
  iInf₂_le μ.support hcompl

/-- If $\mu \ne 0$ and $\mu((\mathrm{supp}\,\mu)^c) = 0$, then
$\dim_{\mathrm{H}}(\mu) \le \dim_{\mathrm{H}}(\mathrm{supp}\,\mu)$. -/
theorem hausdorffDimMeasure_le_dimH_support {μ : Measure X} (hμ : μ ≠ 0)
    (hcompl : μ μ.supportᶜ = 0) :
    hausdorffDimMeasure μ ≤ dimH μ.support :=
  (hausdorffDimMeasure_le_upperHausdorffDimMeasure hμ).trans
    (upperHausdorffDimMeasure_le_dimH_support hcompl)

private lemma hasLowerPhiDimMeasure_eventually_ball_le {Y : Type*} [MetricSpace Y]
    [MeasurableSpace Y] {Φ : ℝ → ℝ} {d : ℝ≥0} {μ : Measure Y} [IsFiniteMeasure μ]
    (hlow : HasLowerPhiDimMeasure Φ d μ) :
    ∀ x ∈ μ.support, ∃ K > 0,
      ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), μ (ball x r) ≤ ENNReal.ofReal (K * r ^ (d : ℝ)) := by
  rcases hlow with ⟨_, C₁, hC₁, C₂, hC₂, hbd⟩
  let xR : ℝ := min C₁ 1 / 2
  have hxR_pos : 0 < xR := half_pos (lt_min hC₁ zero_lt_one)
  let R₀ : ℝ≥0 := Real.toNNReal xR
  have hR₀_pos : 0 < R₀ := Real.toNNReal_pos.mpr hxR_pos
  have hR₀_min : (R₀ : ℝ) < min C₁ 1 := by
    rw [Real.coe_toNNReal xR hxR_pos.le]
    exact half_lt_self (lt_min hC₁ zero_lt_one)
  have hR₀_pow_pos : 0 < (R₀ : ℝ) ^ (1 + Φ R₀) :=
    Real.rpow_pos_of_pos (NNReal.coe_pos.mpr hR₀_pos) _
  intro x hx
  let M : ℝ := (μ univ).toReal + 1
  let K : ℝ := M / (C₂ * (R₀ : ℝ) ^ (d : ℝ))
  refine ⟨K, by positivity, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hR₀_pow_pos] with r ⟨hr0, hr_lt⟩
  let r_nn : ℝ≥0 := Real.toNNReal r
  have hr_nn_pos : 0 < r_nn := Real.toNNReal_pos.mpr hr0
  have hr_nn_coe : (r_nn : ℝ) = r := Real.coe_toNNReal r hr0.le
  have hlow_x := hbd hx hr_nn_pos hR₀_pos (by rw [hr_nn_coe]; exact hr_lt.le) hR₀_min
  rw [hr_nn_coe] at hlow_x
  have hμ_le_M : μ (ball x (R₀ : ℝ)) ≤ ENNReal.ofReal M := by
    calc
      μ (ball x (R₀ : ℝ)) ≤ μ univ := measure_mono (subset_univ _)
      _ = ENNReal.ofReal (μ univ).toReal := (ENNReal.ofReal_toReal (measure_ne_top μ univ)).symm
      _ ≤ ENNReal.ofReal M := ENNReal.ofReal_le_ofReal (by dsimp [M]; linarith)
  have hcoeff : ENNReal.ofReal C₂ * ((R₀ : ℝ≥0∞) / r_nn) ^ (d : ℝ) =
      ENNReal.ofReal (C₂ * (R₀ : ℝ) ^ (d : ℝ) * r ^ (-(d : ℝ))) := by
    rw [← ENNReal.ofReal_coe_nnreal (p := R₀), ← ENNReal.ofReal_coe_nnreal (p := r_nn),
      hr_nn_coe, ← ENNReal.ofReal_div_of_pos hr0,
      ENNReal.ofReal_rpow_of_nonneg (div_nonneg R₀.coe_nonneg hr0.le) d.coe_nonneg,
      ← ENNReal.ofReal_mul hC₂.le]
    congr 1
    rw [div_eq_mul_inv, Real.mul_rpow R₀.coe_nonneg (inv_nonneg.mpr hr0.le),
      Real.inv_rpow hr0.le, ← Real.rpow_neg hr0.le, mul_assoc]
  rw [hcoeff] at hlow_x
  have hpos_c : 0 < C₂ * (R₀ : ℝ) ^ (d : ℝ) * r ^ (-(d : ℝ)) := by positivity
  have hmul_le : ENNReal.ofReal (C₂ * (R₀ : ℝ) ^ (d : ℝ) * r ^ (-(d : ℝ))) * μ (ball x r) ≤
      ENNReal.ofReal (C₂ * (R₀ : ℝ) ^ (d : ℝ) * r ^ (-(d : ℝ))) *
        ENNReal.ofReal (K * r ^ (d : ℝ)) := by
    refine hlow_x.trans (hμ_le_M.trans_eq ?_)
    rw [← ENNReal.ofReal_mul hpos_c.le]
    congr 1
    dsimp [K]
    have hr_cancel : r ^ (-(d : ℝ)) * r ^ (d : ℝ) = 1 := by
      rw [← Real.rpow_add hr0, neg_add_cancel, Real.rpow_zero]
    have hden_ne : C₂ * (R₀ : ℝ) ^ (d : ℝ) ≠ 0 := by positivity
    calc
      M = (C₂ * (R₀ : ℝ) ^ (d : ℝ)) * (M / (C₂ * (R₀ : ℝ) ^ (d : ℝ))) * 1 := by
            field_simp [hden_ne]
      _ = (C₂ * (R₀ : ℝ) ^ (d : ℝ)) * (M / (C₂ * (R₀ : ℝ) ^ (d : ℝ))) *
            (r ^ (-(d : ℝ)) * r ^ (d : ℝ)) := by rw [hr_cancel]
      _ = C₂ * (R₀ : ℝ) ^ (d : ℝ) * r ^ (-(d : ℝ)) *
            (M / (C₂ * (R₀ : ℝ) ^ (d : ℝ)) * r ^ (d : ℝ)) := by ring
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hpos_c).ne'
    ENNReal.ofReal_ne_top).mp hmul_le

/-- For a finite Borel measure $\mu$ on a metric space with $\mu((\mathrm{supp}\,\mu)^c) = 0$
and any dimension function $\Phi$,
$\underline{\dim}_{\Phi}(\mu) \le \dim_{\mathrm{H}}(\mu)$. -/
theorem lowerPhiDimMeasure_le_hausdorffDimMeasure {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {Φ : ℝ → ℝ} (_hΦ : IsDimFunction Φ) {μ : Measure Y} [IsFiniteMeasure μ]
    (hcompl : μ μ.supportᶜ = 0) :
    lowerPhiDimMeasure Φ μ ≤ hausdorffDimMeasure μ := by
  refine iSup₂_le fun d hlow ↦ le_iInf₂ fun E hE ↦ ?_
  have hball := hasLowerPhiDimMeasure_eventually_ball_le hlow
  have hEsupp_ne : μ (E ∩ μ.support) ≠ 0 := by
    intro h0
    have hsub : E ⊆ (E ∩ μ.support) ∪ μ.supportᶜ := fun y hy ↦
      (em (y ∈ μ.support)).elim (fun hys ↦ Or.inl ⟨hy, hys⟩) Or.inr
    exact hE (le_antisymm
      ((measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [h0, hcompl, add_zero])))
      zero_le)
  have hdim := MeasureTheory.ofReal_le_dimH_of_eventually_measure_ball_le_mul hEsupp_ne
    (fun x hx ↦ hball x hx.2)
  simpa only [ENNReal.ofReal_coe_nnreal] using hdim.trans (dimH_mono inter_subset_left)

/-- For a finite Borel measure $\mu$ on a metric space with $\mu((\mathrm{supp}\,\mu)^c) = 0$
and any dimension function $\Phi$,
$\underline{\dim}_{\Phi}(\mu) \le \dim_{\mathrm{H}}^*(\mu)$. -/
theorem lowerPhiDimMeasure_le_upperHausdorffDimMeasure {Y : Type*} [MetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {Φ : ℝ → ℝ} (hΦ : IsDimFunction Φ) {μ : Measure Y}
    (hμ : μ ≠ 0) [IsFiniteMeasure μ] (hcompl : μ μ.supportᶜ = 0) :
    lowerPhiDimMeasure Φ μ ≤ upperHausdorffDimMeasure μ :=
  (lowerPhiDimMeasure_le_hausdorffDimMeasure hΦ hcompl).trans
    (hausdorffDimMeasure_le_upperHausdorffDimMeasure hμ)

end MeasureHausdorffDim

/-! ### Upper Minkowski Dimension of Measures -/

private lemma exists_finset_ball_centers_totallyBounded {X : Type*} [PseudoMetricSpace X]
    {E : Set X} (hE : TotallyBounded E) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ F : Finset X, (∀ x ∈ F, x ∈ E) ∧ E ⊆ ⋃ x ∈ F, ball x ρ := by
  classical
  obtain ⟨t, ht_fin, ht_cov⟩ := Metric.totallyBounded_iff.mp hE (ρ / 2) (half_pos hρ)
  let t' : Finset X := ht_fin.toFinset.filter fun y ↦ (E ∩ ball y (ρ / 2)).Nonempty
  have hchoose : ∀ y : t', ∃ z : X, z ∈ E ∩ ball y.val (ρ / 2) := fun y ↦
    (Finset.mem_filter.mp y.property).2
  choose g hg using hchoose
  refine ⟨t'.attach.image g, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩
    exact (hg y).1
  · intro z hzE
    rcases mem_iUnion₂.mp (ht_cov hzE) with ⟨y, hyt, hzy⟩
    have hy_mem : y ∈ t' :=
      Finset.mem_filter.mpr ⟨ht_fin.mem_toFinset.mpr hyt, ⟨z, hzE, hzy⟩⟩
    let y' : t' := ⟨y, hy_mem⟩
    refine mem_iUnion₂.mpr ⟨g y', Finset.mem_image_of_mem g (Finset.mem_attach t' y'), ?_⟩
    rw [mem_ball] at hzy ⊢
    have hgy : dist (g y') y < ρ / 2 := (hg y').2
    calc
      dist z (g y') ≤ dist z y + dist y (g y') := dist_triangle z y (g y')
      _ = dist z y + dist (g y') y := by rw [dist_comm y (g y')]
      _ < ρ / 2 + ρ / 2 := add_lt_add hzy hgy
      _ = ρ := add_halves ρ

section MeasureUpperMinkowski

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Exponent predicate for the upper Minkowski dimension of a measure $\mu$: there exist
$C, r_0 > 0$ such that for all $x \in \mathrm{supp}\,\mu$ and all $r \in (0, r_0)$,
$C r^s \le \mu(B(x, r))$. -/
@[expose] def HasUpperMinkowskiDimMeasure (s : ℝ≥0) (μ : Measure X) : Prop :=
  ∃ C > 0, ∃ r₀ > 0, ∀ ⦃x : X⦄, x ∈ μ.support → ∀ ⦃r : ℝ⦄, 0 < r → r < r₀ →
    ENNReal.ofReal (C * r ^ (s : ℝ)) ≤ μ (ball x r)

/-- Definitional unfolding of `Metric.HasUpperMinkowskiDimMeasure`. -/
theorem hasUpperMinkowskiDimMeasure_def {s : ℝ≥0} {μ : Measure X} :
    HasUpperMinkowskiDimMeasure s μ =
      (∃ C > 0, ∃ r₀ > 0, ∀ ⦃x : X⦄, x ∈ μ.support → ∀ ⦃r : ℝ⦄, 0 < r → r < r₀ →
        ENNReal.ofReal (C * r ^ (s : ℝ)) ≤ μ (ball x r)) :=
  rfl

/-- Logical characterization of `Metric.HasUpperMinkowskiDimMeasure`. -/
theorem hasUpperMinkowskiDimMeasure_iff {s : ℝ≥0} {μ : Measure X} :
    HasUpperMinkowskiDimMeasure s μ ↔
      ∃ C > 0, ∃ r₀ > 0, ∀ ⦃x : X⦄, x ∈ μ.support → ∀ ⦃r : ℝ⦄, 0 < r → r < r₀ →
        ENNReal.ofReal (C * r ^ (s : ℝ)) ≤ μ (ball x r) :=
  Iff.rfl

/-- The upper Minkowski dimension $\overline{\dim}_{\mathrm{M}}(\mu) \in [0, \infty]$ of a
measure $\mu$. -/
@[expose] noncomputable def upperMinkowskiDimMeasure (μ : Measure X) : ℝ≥0∞ :=
  ⨅ (s : ℝ≥0) (_ : HasUpperMinkowskiDimMeasure s μ), (s : ℝ≥0∞)

/-- Definitional unfolding of `Metric.upperMinkowskiDimMeasure`. -/
theorem upperMinkowskiDimMeasure_def (μ : Measure X) :
    upperMinkowskiDimMeasure μ =
      ⨅ (s : ℝ≥0) (_ : HasUpperMinkowskiDimMeasure s μ), (s : ℝ≥0∞) :=
  rfl

/-- If `HasUpperMinkowskiDimMeasure s μ`, then `upperMinkowskiDimMeasure μ ≤ s`. -/
theorem upperMinkowskiDimMeasure_le_of_hasUpperMinkowskiDimMeasure {s : ℝ≥0} {μ : Measure X}
    (h : HasUpperMinkowskiDimMeasure s μ) :
    upperMinkowskiDimMeasure μ ≤ s :=
  iInf₂_le s h

/-- For every finite measure $\mu$ with totally bounded support and every $\Phi : \mathbb{R}
\to \mathbb{R}$, $\overline{\dim}_{\mathrm{M}}(\mu) \le \overline{\dim}_{\Phi}(\mu)$. -/
theorem upperMinkowskiDimMeasure_le_upperPhiDimMeasure (Φ : ℝ → ℝ)
    {μ : Measure X} [IsFiniteMeasure μ] (hsupp : TotallyBounded μ.support) :
    upperMinkowskiDimMeasure μ ≤ upperPhiDimMeasure Φ μ := by
  by_cases hne : μ.support.Nonempty
  · refine le_iInf₂ fun d ⟨C₁, hC₁, C₂, hC₂, hup⟩ ↦ ?_
    let xR : ℝ := min C₁ 1 / 2
    have hxR_pos : 0 < xR := half_pos (lt_min hC₁ zero_lt_one)
    let R₀ : ℝ≥0 := Real.toNNReal xR
    have hR₀_pos : 0 < R₀ := Real.toNNReal_pos.mpr hxR_pos
    have hR₀_min : (R₀ : ℝ) < min C₁ 1 := by
      rw [Real.coe_toNNReal xR hxR_pos.le]
      exact half_lt_self (lt_min hC₁ zero_lt_one)
    obtain ⟨F, hF_supp, hF_cov⟩ :=
      exists_finset_ball_centers_totallyBounded hsupp (half_pos (NNReal.coe_pos.mpr hR₀_pos))
    have hF_ne : F.Nonempty := by
      rcases hne with ⟨x₀, hx₀⟩
      rcases mem_iUnion₂.mp (hF_cov hx₀) with ⟨y, hyF, _⟩
      exact ⟨y, hyF⟩
    have hy_pos : ∀ y ∈ F, 0 < (μ (ball y ((R₀ : ℝ) / 2))).toReal := fun y hy ↦
      ENNReal.toReal_pos
        ((Measure.mem_support_iff_forall y).mp (hF_supp y hy) _
          (Metric.ball_mem_nhds y (half_pos (NNReal.coe_pos.mpr hR₀_pos)))).ne'
        (measure_ne_top μ _)
    let m : ℝ := F.inf' hF_ne fun y ↦ (μ (ball y ((R₀ : ℝ) / 2))).toReal
    have hm_pos : 0 < m := (Finset.lt_inf'_iff hF_ne).mpr hy_pos
    let r₀ : ℝ := min ((R₀ : ℝ) ^ (1 + Φ R₀)) (R₀ : ℝ)
    have hr₀_pos : 0 < r₀ :=
      lt_min (Real.rpow_pos_of_pos (NNReal.coe_pos.mpr hR₀_pos) _) (NNReal.coe_pos.mpr hR₀_pos)
    let C : ℝ := m / (C₂ * (R₀ : ℝ) ^ (d : ℝ))
    have hC_pos : 0 < C := by positivity
    refine upperMinkowskiDimMeasure_le_of_hasUpperMinkowskiDimMeasure
      ⟨C, hC_pos, r₀, hr₀_pos, fun x hx r hr0 hrr₀ ↦ ?_⟩
    let r_nn : ℝ≥0 := Real.toNNReal r
    have hr_nn_pos : 0 < r_nn := Real.toNNReal_pos.mpr hr0
    have hr_nn_coe : (r_nn : ℝ) = r := Real.coe_toNNReal r hr0.le
    have hr_pow : (r_nn : ℝ) ≤ (R₀ : ℝ) ^ (1 + Φ R₀) := by
      rw [hr_nn_coe]; exact hrr₀.le.trans (min_le_left _ _)
    have hup_x := hup hx hr_nn_pos hR₀_pos hr_pow hR₀_min
    rw [hr_nn_coe] at hup_x
    have hm_le_ball : ENNReal.ofReal m ≤ μ (ball x (R₀ : ℝ)) := by
      rcases mem_iUnion₂.mp (hF_cov hx) with ⟨y, hyF, hxy⟩
      rw [mem_ball] at hxy
      have hsub : ball y ((R₀ : ℝ) / 2) ⊆ ball x (R₀ : ℝ) := fun z hz ↦ by
        rw [mem_ball] at hz ⊢
        linarith [dist_triangle z y x, dist_comm y x]
      have hle_m : m ≤ (μ (ball y ((R₀ : ℝ) / 2))).toReal := Finset.inf'_le _ hyF
      calc
        ENNReal.ofReal m ≤ ENNReal.ofReal (μ (ball y ((R₀ : ℝ) / 2))).toReal :=
          ENNReal.ofReal_le_ofReal hle_m
        _ = μ (ball y ((R₀ : ℝ) / 2)) := ENNReal.ofReal_toReal (measure_ne_top μ _)
        _ ≤ μ (ball x (R₀ : ℝ)) := measure_mono hsub
    have hbd_mul : ENNReal.ofReal m ≤
        ENNReal.ofReal (C₂ * (R₀ : ℝ) ^ (d : ℝ) * r ^ (-(d : ℝ))) * μ (ball x r) := by
      refine hm_le_ball.trans (hup_x.trans_eq ?_)
      congr 1
      rw [← ENNReal.ofReal_coe_nnreal (p := R₀), ← ENNReal.ofReal_coe_nnreal (p := r_nn),
        hr_nn_coe, ← ENNReal.ofReal_div_of_pos hr0,
        ENNReal.ofReal_rpow_of_nonneg (div_nonneg R₀.coe_nonneg hr0.le) d.coe_nonneg,
        ← ENNReal.ofReal_mul hC₂.le]
      congr 1
      rw [div_eq_mul_inv, Real.mul_rpow R₀.coe_nonneg (inv_nonneg.mpr hr0.le),
        Real.inv_rpow hr0.le, ← Real.rpow_neg hr0.le, mul_assoc]
    let A : ℝ := C₂ * (R₀ : ℝ) ^ (d : ℝ) * r ^ (-(d : ℝ))
    have hA_pos : 0 < A := by positivity
    refine (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hA_pos).ne'
      ENNReal.ofReal_ne_top).mp (le_trans ?_ hbd_mul)
    rw [← ENNReal.ofReal_mul hA_pos.le]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    dsimp [A, C]
    have hr_cancel : r ^ (-(d : ℝ)) * r ^ (d : ℝ) = 1 := by
      rw [← Real.rpow_add hr0, neg_add_cancel, Real.rpow_zero]
    have hden_ne : C₂ * (R₀ : ℝ) ^ (d : ℝ) ≠ 0 := by positivity
    calc
      C₂ * (R₀ : ℝ) ^ (d : ℝ) * r ^ (-(d : ℝ)) * (m / (C₂ * (R₀ : ℝ) ^ (d : ℝ)) * r ^ (d : ℝ))
          = (C₂ * (R₀ : ℝ) ^ (d : ℝ)) * (m / (C₂ * (R₀ : ℝ) ^ (d : ℝ))) *
              (r ^ (-(d : ℝ)) * r ^ (d : ℝ)) := by ring
      _ = m * 1 := by rw [mul_div_cancel₀ _ hden_ne, hr_cancel]
      _ = m := mul_one m
  · have hemp : μ.support = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    have h0 : HasUpperMinkowskiDimMeasure 0 μ :=
      ⟨1, zero_lt_one, 1, zero_lt_one, fun x hx ↦ absurd (hemp ▸ hx) (notMem_empty x)⟩
    simpa only [ENNReal.coe_zero] using
      (upperMinkowskiDimMeasure_le_of_hasUpperMinkowskiDimMeasure h0).trans zero_le

/-- If $\Phi : \mathbb{R} \to \mathbb{R}$ satisfies $\Phi(t) \to \infty$ as $t \to 0^+$ and $\mu$
is a finite measure with totally bounded support, then
$\overline{\dim}_{\Phi}(\mu) = \overline{\dim}_{\mathrm{M}}(\mu)$. -/
theorem upperPhiDimMeasure_eq_upperMinkowskiDimMeasure_of_tendsto_atTop
    {Φ : ℝ → ℝ} (hlim : Tendsto Φ (𝓝[>] 0) atTop) {μ : Measure X} [IsFiniteMeasure μ]
    (hsupp : TotallyBounded μ.support) :
    upperPhiDimMeasure Φ μ = upperMinkowskiDimMeasure μ := by
  refine le_antisymm ?_ (upperMinkowskiDimMeasure_le_upperPhiDimMeasure Φ hsupp)
  refine le_iInf₂ fun s ⟨C, hC, r₀, hr₀, hmin⟩ ↦ ENNReal.le_of_forall_pos_le_add fun ε hε0 _ ↦ ?_
  let M : ℝ := (s : ℝ) / (ε : ℝ) + 1
  have hM_pos : 0 < M := by dsimp [M]; positivity
  obtain ⟨δ, hδ0, hδ⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (hlim.eventually (eventually_ge_atTop M))
  let C₁ : ℝ := min δ r₀
  let C₂ : ℝ := ((μ univ).toReal + 1) / C
  have hupper : HasUpperPhiDimMeasure Φ (s + ε) μ := by
    refine ⟨C₁, lt_min hδ0 hr₀, C₂, by positivity, fun x hx r R hr hR hrR hRC ↦ ?_⟩
    have hR1 : (R : ℝ) < 1 := hRC.trans_le (min_le_right C₁ 1)
    have hR_lt_C₁ : (R : ℝ) < C₁ := hRC.trans_le (min_le_left C₁ 1)
    have hR_le_δ : (R : ℝ) ≤ δ := (hR_lt_C₁.trans_le (min_le_left δ r₀)).le
    have hR_lt_r₀ : (R : ℝ) < r₀ := hR_lt_C₁.trans_le (min_le_right δ r₀)
    have hΦ_ge : M ≤ Φ R := hδ ⟨NNReal.coe_pos.mpr hR, hR_le_δ⟩
    have hr_le_powM : (r : ℝ) ≤ (R : ℝ) ^ (1 + M) :=
      hrR.trans (Real.rpow_le_rpow_of_exponent_ge (NNReal.coe_pos.mpr hR) hR1.le
        (add_le_add_right hΦ_ge 1))
    have hr_le_R : (r : ℝ) ≤ R :=
      hr_le_powM.trans ((Real.rpow_le_rpow_of_exponent_ge (NNReal.coe_pos.mpr hR) hR1.le
        (by linarith)).trans_eq (Real.rpow_one _))
    have hr_lt_r₀ : (r : ℝ) < r₀ := hr_le_R.trans_lt hR_lt_r₀
    have hr_pos_r : (0 : ℝ) < r := NNReal.coe_pos.mpr hr
    have hμ_ball_r : ENNReal.ofReal (C * (r : ℝ) ^ (s : ℝ)) ≤ μ (ball x r) :=
      hmin hx hr_pos_r hr_lt_r₀
    have hRinv_M : ((R : ℝ)⁻¹) ^ M ≤ (R : ℝ) / r := by
      rw [Real.inv_rpow R.coe_nonneg, ← Real.rpow_neg R.coe_nonneg, le_div_iff₀ hr_pos_r]
      calc
        (R : ℝ) ^ (-M) * r ≤ (R : ℝ) ^ (-M) * (R : ℝ) ^ (1 + M) :=
          mul_le_mul_of_nonneg_left hr_le_powM (Real.rpow_nonneg R.coe_nonneg _)
        _ = R := by
          rw [← Real.rpow_add (NNReal.coe_pos.mpr hR),
            show (-M + (1 + M) : ℝ) = 1 by ring, Real.rpow_one]
    have hdiv_ge1 : (1 : ℝ) ≤ (R : ℝ) / r := (one_le_div hr_pos_r).mpr hr_le_R
    have hRinv_s : ((R : ℝ)⁻¹) ^ (s : ℝ) ≤ ((R : ℝ) / r) ^ (ε : ℝ) := by
      have hsM : (s : ℝ) / M ≤ (ε : ℝ) := by
        rw [div_le_iff₀ hM_pos]
        dsimp [M]
        have hε_pos_r : (0 : ℝ) < ε := hε0
        have h1' : (ε : ℝ) * ((s : ℝ) / (ε : ℝ) + 1) = (s : ℝ) + (ε : ℝ) := by
          field_simp [hε_pos_r.ne']
        linarith
      calc
        ((R : ℝ)⁻¹) ^ (s : ℝ)
            = (((R : ℝ)⁻¹) ^ M) ^ ((s : ℝ) / M) := by
              rw [← Real.rpow_mul (inv_nonneg.mpr R.coe_nonneg), mul_div_cancel₀ _ hM_pos.ne']
        _ ≤ ((R : ℝ) / r) ^ ((s : ℝ) / M) :=
              Real.rpow_le_rpow (Real.rpow_nonneg (inv_nonneg.mpr R.coe_nonneg) _) hRinv_M
                (div_nonneg s.coe_nonneg hM_pos.le)
        _ ≤ ((R : ℝ) / r) ^ (ε : ℝ) := Real.rpow_le_rpow_of_exponent_le hdiv_ge1 hsM
    have hrinv_le : ((r : ℝ)⁻¹) ^ (s : ℝ) ≤ ((R : ℝ) / r) ^ ((s : ℝ) + (ε : ℝ)) := by
      calc
        ((r : ℝ)⁻¹) ^ (s : ℝ)
            = ((R : ℝ) / r * (R : ℝ)⁻¹) ^ (s : ℝ) := by
              congr 1; field_simp [(NNReal.coe_pos.mpr hR).ne']
        _ = ((R : ℝ) / r) ^ (s : ℝ) * ((R : ℝ)⁻¹) ^ (s : ℝ) :=
              Real.mul_rpow (div_nonneg R.coe_nonneg r.coe_nonneg) (inv_nonneg.mpr R.coe_nonneg)
        _ ≤ ((R : ℝ) / r) ^ (s : ℝ) * ((R : ℝ) / r) ^ (ε : ℝ) :=
              mul_le_mul_of_nonneg_left hRinv_s (Real.rpow_nonneg (by positivity) _)
        _ = ((R : ℝ) / r) ^ ((s : ℝ) + (ε : ℝ)) :=
              (Real.rpow_add (div_pos (NNReal.coe_pos.mpr hR) hr_pos_r) _ _).symm
    have hμ_le_univ : μ (ball x R) ≤ ENNReal.ofReal ((μ univ).toReal + 1) := by
      calc
        μ (ball x R) ≤ μ univ := measure_mono (subset_univ _)
        _ = ENNReal.ofReal (μ univ).toReal := (ENNReal.ofReal_toReal (measure_ne_top μ univ)).symm
        _ ≤ ENNReal.ofReal ((μ univ).toReal + 1) := ENNReal.ofReal_le_ofReal (by linarith)
    have hpow_le : ENNReal.ofReal ((μ univ).toReal + 1) ≤
        ENNReal.ofReal (C₂ * ((R : ℝ) / r) ^ ((s : ℝ) + (ε : ℝ))) *
          ENNReal.ofReal (C * (r : ℝ) ^ (s : ℝ)) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hmul_eq : C₂ * (C * ((r : ℝ)⁻¹) ^ (s : ℝ)) * (r : ℝ) ^ (s : ℝ) =
          (μ univ).toReal + 1 := by
        rw [Real.inv_rpow hr_pos_r.le]
        dsimp [C₂]
        have hr_pow_ne : (r : ℝ) ^ (s : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hr_pos_r _).ne'
        field_simp [hC.ne', hr_pow_ne]
      calc
        (μ univ).toReal + 1
            = C₂ * ((r : ℝ)⁻¹) ^ (s : ℝ) * (C * (r : ℝ) ^ (s : ℝ)) := by
              rw [← hmul_eq]; ring
        _ ≤ C₂ * ((R : ℝ) / r) ^ ((s : ℝ) + (ε : ℝ)) * (C * (r : ℝ) ^ (s : ℝ)) := by
              gcongr
    have hscale : ENNReal.ofReal (C₂ * ((R : ℝ) / r) ^ ((s : ℝ) + (ε : ℝ))) =
        ENNReal.ofReal C₂ * ((R : ℝ≥0∞) / r) ^ ((s + ε : ℝ≥0) : ℝ) := by
      push_cast
      rw [ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_rpow_of_nonneg (div_nonneg R.coe_nonneg r.coe_nonneg) (by positivity),
        ENNReal.ofReal_div_of_pos hr_pos_r, ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_coe_nnreal]
    calc
      μ (ball x R) ≤ ENNReal.ofReal ((μ univ).toReal + 1) := hμ_le_univ
      _ ≤ ENNReal.ofReal (C₂ * ((R : ℝ) / r) ^ ((s : ℝ) + (ε : ℝ))) *
            ENNReal.ofReal (C * (r : ℝ) ^ (s : ℝ)) := hpow_le
      _ = ENNReal.ofReal C₂ * ((R : ℝ≥0∞) / r) ^ ((s + ε : ℝ≥0) : ℝ) *
            ENNReal.ofReal (C * (r : ℝ) ^ (s : ℝ)) := by rw [hscale]
      _ ≤ ENNReal.ofReal C₂ * ((R : ℝ≥0∞) / r) ^ ((s + ε : ℝ≥0) : ℝ) * μ (ball x r) :=
            mul_le_mul_of_nonneg_left hμ_ball_r zero_le
  simpa only [ENNReal.coe_add] using upperPhiDimMeasure_le_of_hasUpperPhiDimMeasure hupper

/-- Bounded specialization of
`Metric.upperPhiDimMeasure_eq_upperMinkowskiDimMeasure_of_tendsto_atTop` on a doubling space. -/
theorem upperPhiDimMeasure_eq_upperMinkowskiDimMeasure_of_isBounded_of_tendsto_atTop
    [IsDoubling X] {Φ : ℝ → ℝ}
    (hlim : Tendsto Φ (𝓝[>] 0) atTop) {μ : Measure X} [IsFiniteMeasure μ]
    (hsupp : Bornology.IsBounded μ.support) :
    upperPhiDimMeasure Φ μ = upperMinkowskiDimMeasure μ :=
  upperPhiDimMeasure_eq_upperMinkowskiDimMeasure_of_tendsto_atTop hlim
    (Metric.IsBounded.totallyBounded_of_isDoubling hsupp)

end MeasureUpperMinkowski

/-! ### Examples -/

section Examples

/-- A Dirac point mass has Hausdorff dimension $0$. -/
theorem hausdorffDimMeasure_dirac {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (x : Y) : hausdorffDimMeasure (Measure.dirac x) = 0 := by
  refine le_antisymm ?_ zero_le
  have hmem : (Measure.dirac x : Measure Y) {x} ≠ 0 := by simp
  exact (iInf₂_le ({x} : Set Y) hmem).trans_eq (dimH_singleton x)

/-- A Dirac point mass has upper Minkowski dimension $0$. -/
theorem upperMinkowskiDimMeasure_dirac {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] (x : Y) : upperMinkowskiDimMeasure (Measure.dirac x) = 0 := by
  refine le_antisymm ?_ zero_le
  suffices h0 : HasUpperMinkowskiDimMeasure 0 (Measure.dirac x) by
    simpa only [ENNReal.coe_zero] using
      upperMinkowskiDimMeasure_le_of_hasUpperMinkowskiDimMeasure h0
  refine ⟨1, zero_lt_one, 1, zero_lt_one, fun y hy r hr0 _ ↦ ?_⟩
  have hsub : (Measure.dirac x).support ⊆ ({x} : Set Y) :=
    Measure.support_subset_of_isClosed isClosed_singleton (by simp)
  have hyx : y = x := by simpa using hsub hy
  subst hyx
  rw [NNReal.coe_zero, Real.rpow_zero, mul_one, ENNReal.ofReal_one,
    Measure.dirac_apply_of_mem (Metric.mem_ball_self hr0)]

private lemma support_volume_Icc :
    ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)).support = Icc (0 : ℝ) 1 := by
  refine subset_antisymm
    (Measure.support_subset_of_isClosed isClosed_Icc (ae_restrict_mem measurableSet_Icc)) ?_
  intro x hx
  rw [Measure.mem_support_iff_forall]
  intro U hU
  obtain ⟨r, hr0, hball⟩ := Metric.mem_nhds_iff.mp hU
  refine lt_of_lt_of_le ?_ (measure_mono hball)
  rw [Measure.restrict_apply measurableSet_ball, Real.ball_eq_Ioo]
  let a : ℝ := max (x - r) 0
  let b : ℝ := min (x + r) 1
  have hab : a < b := lt_min
    (max_lt (by linarith) (by linarith [hx.1]))
    (max_lt (by linarith [hx.2]) zero_lt_one)
  have hsub : Ioo a b ⊆ Ioo (x - r) (x + r) ∩ Icc (0 : ℝ) 1 := fun y hy ↦
    ⟨⟨lt_of_le_of_lt (le_max_left _ _) hy.1, lt_of_lt_of_le hy.2 (min_le_left _ _)⟩,
     ⟨(le_max_right _ _).trans hy.1.le, hy.2.le.trans (min_le_right _ _)⟩⟩
  exact lt_of_lt_of_le (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab))
    (measure_mono hsub)

/-- Lebesgue measure restricted to $[0, 1] \subseteq \mathbb{R}$ has Hausdorff dimension $1$. -/
theorem hausdorffDimMeasure_volume_restrict_Icc :
    hausdorffDimMeasure ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)) = 1 := by
  let μ : Measure ℝ := (volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)
  have hfin : IsFiniteMeasure μ :=
    ⟨by dsimp [μ]; rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  have hμ_ne : μ ≠ 0 := by
    intro h0
    have : μ (Icc (0 : ℝ) 1) = 0 := by simp [h0]
    dsimp [μ] at this
    rw [Measure.restrict_apply_self, Real.volume_Icc] at this
    simp at this
  have hΦ : IsLargeDimFunction (fun _ : ℝ ↦ (1 : ℝ)) := isLargeDimFunction_const zero_lt_one
  have hlo : (1 : ℝ≥0∞) ≤ hausdorffDimMeasure μ := by
    calc
      (1 : ℝ≥0∞) = lowerPhiDimMeasure (fun _ : ℝ ↦ (1 : ℝ)) μ :=
        (lowerPhiDimMeasure_volume_restrict_Icc hΦ.1).symm
      _ ≤ hausdorffDimMeasure μ :=
        lowerPhiDimMeasure_le_hausdorffDimMeasure hΦ.1 Measure.measure_compl_support
  have hhi : hausdorffDimMeasure μ ≤ 1 := by
    calc
      hausdorffDimMeasure μ ≤ dimH μ.support :=
        hausdorffDimMeasure_le_dimH_support hμ_ne Measure.measure_compl_support
      _ = dimH (Icc (0 : ℝ) 1) := by rw [support_volume_Icc]
      _ ≤ upperPhiDimSet (fun _ : ℝ ↦ (1 : ℝ)) (Icc (0 : ℝ) 1) :=
        dimH_le_upperPhiDimSet_of_isBounded hΦ.1 (Metric.isBounded_Icc (0 : ℝ) 1)
      _ = 1 := upperPhiDimSet_Icc_zero_one hΦ.1
  exact le_antisymm hhi hlo

/-- Lebesgue measure restricted to $[0, 1] \subseteq \mathbb{R}$ has upper Minkowski dimension
$1$. -/
theorem upperMinkowskiDimMeasure_volume_restrict_Icc :
    upperMinkowskiDimMeasure ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)) = 1 := by
  let μ : Measure ℝ := (volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)
  refine le_antisymm ?_ ?_
  · suffices h1 : HasUpperMinkowskiDimMeasure 1 μ by
      simpa only [ENNReal.coe_one] using
        upperMinkowskiDimMeasure_le_of_hasUpperMinkowskiDimMeasure h1
    refine ⟨1 / 2, by norm_num, 1, zero_lt_one, fun x hx r hr0 hr1 ↦ ?_⟩
    rw [support_volume_Icc] at hx
    dsimp [μ]
    rw [Measure.restrict_apply measurableSet_ball, Real.ball_eq_Ioo, Real.rpow_one]
    by_cases hmid : x ≤ 1 / 2
    · have hsub : Ioo x (x + r / 2) ⊆ Ioo (x - r) (x + r) ∩ Icc (0 : ℝ) 1 := fun y hy ↦
        ⟨⟨by linarith [hy.1], by linarith [hy.2]⟩, ⟨by linarith [hx.1, hy.1], by linarith [hy.2]⟩⟩
      calc
        ENNReal.ofReal (1 / 2 * r) = ENNReal.ofReal ((x + r / 2) - x) := by ring_nf
        _ = volume (Ioo x (x + r / 2)) := Real.volume_Ioo.symm
        _ ≤ volume (Ioo (x - r) (x + r) ∩ Icc (0 : ℝ) 1) := measure_mono hsub
    · push Not at hmid
      have hsub : Ioo (x - r / 2) x ⊆ Ioo (x - r) (x + r) ∩ Icc (0 : ℝ) 1 := fun y hy ↦
        ⟨⟨by linarith [hy.1], by linarith [hy.2]⟩, ⟨by linarith [hy.1], by linarith [hx.2, hy.2]⟩⟩
      calc
        ENNReal.ofReal (1 / 2 * r) = ENNReal.ofReal (x - (x - r / 2)) := by ring_nf
        _ = volume (Ioo (x - r / 2) x) := Real.volume_Ioo.symm
        _ ≤ volume (Ioo (x - r) (x + r) ∩ Icc (0 : ℝ) 1) := measure_mono hsub
  · refine le_iInf₂ fun s ⟨C, hC, r₀, hr₀, hmin⟩ ↦ ?_
    by_contra! hs
    have hs1 : (s : ℝ) < 1 := by exact_mod_cast hs
    have h1s : 0 < 1 - (s : ℝ) := sub_pos.mpr hs1
    have htend : Tendsto (fun r : ℝ ↦ r ^ (1 - (s : ℝ))) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun r : ℝ ↦ r ^ (1 - (s : ℝ))) 0 :=
        (Real.continuous_rpow_const h1s.le).continuousAt
      simpa only [Real.zero_rpow h1s.ne'] using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hmem : (1 / 2 : ℝ) ∈ μ.support := by
      rw [support_volume_Icc]; norm_num
    have hIoo_ev : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioo 0 (min r₀ 1) := Ioo_mem_nhdsGT (lt_min hr₀ one_pos)
    obtain ⟨r, ⟨hr0, hrr₀_min⟩, hr_lt⟩ :=
      (hIoo_ev.and (htend.eventually (gt_mem_nhds (div_pos hC zero_lt_two)))).exists
    have hrr₀ : r < r₀ := hrr₀_min.trans_le (min_le_left _ _)
    have hbd := hmin hmem hr0 hrr₀
    have hvol : μ (ball (1 / 2 : ℝ) r) ≤ ENNReal.ofReal (2 * r) := by
      dsimp [μ]
      rw [Measure.restrict_apply measurableSet_ball, Real.ball_eq_Ioo]
      calc
        volume (Ioo (1 / 2 - r) (1 / 2 + r) ∩ Icc (0 : ℝ) 1)
            ≤ volume (Ioo (1 / 2 - r) (1 / 2 + r)) := measure_mono inter_subset_left
        _ = ENNReal.ofReal ((1 / 2 + r) - (1 / 2 - r)) := Real.volume_Ioo
        _ = ENNReal.ofReal (2 * r) := by ring_nf
    have hCr_le : C * r ^ (s : ℝ) ≤ 2 * r :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hbd.trans hvol)
    have hr_mul : r ^ (1 - (s : ℝ)) * r ^ (s : ℝ) = r := by
      rw [← Real.rpow_add hr0, sub_add_cancel, Real.rpow_one]
    have hcontra : r < (C / 2) * r ^ (s : ℝ) := by
      calc r = r ^ (1 - (s : ℝ)) * r ^ (s : ℝ) := hr_mul.symm
        _ < (C / 2) * r ^ (s : ℝ) :=
          mul_lt_mul_of_pos_right hr_lt (Real.rpow_pos_of_pos hr0 (s : ℝ))
    linarith

end Examples

end Metric
