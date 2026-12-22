module

public import PaperLib.MeasureTheory.Geometric.PointwiseDimension
public import PaperLib.MeasureTheory.Geometric.VitaliPacking
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Topology.MetricSpace.PiNat

import TauCeti.MeasureTheory.Covering.HausdorffDensity

/-!
# Metric Ball Densities, Density Control Sets, and Asymptotically Doubling Measures

Lower and upper $\alpha$-dimensional metric ball densities of a measure $\mu$ on a pseudometric
space $(X, d)$, $\Theta_*^\alpha(\mu, x) := \liminf_{r \to 0^+} \mu(B(x, r)) / r^\alpha$ and
$\Theta^{\alpha,*}(\mu, x) := \limsup_{r \to 0^+} \mu(B(x, r)) / r^\alpha$, with open/closed-ball
coincidence, Borel measurability, closed density control sets $E_\alpha(\mu; c, r_0)$ exhausting
the positive-finite density locus, asymptotically doubling measures, and nontrivial witnesses.

## Main declarations

- `MeasureTheory.lowerBallDensity`, `MeasureTheory.upperBallDensity` (with `_def`, `_zero`, `_smul`,
  `lowerBallDensity_le_upperBallDensity`, `_mono_measure`, `_eq_closedBall`, and Borel measurability
  `measurable_lowerBallDensity`, `measurable_upperBallDensity`).
- `MeasureTheory.densityControlSet` (`_def`, `mem_densityControlSet_iff`, `densityControlSet_mono`,
  `isClosed_densityControlSet`, `measurableSet_densityControlSet`, `iUnion_densityControlSet_eq`,
  `measure_diff_iUnion_densityControlSet_eq_zero`).
- `MeasureTheory.IsAsymptoticallyDoubling` (`_def`, `_iff`, `_iff_exists_eventually_mul_le`,
  `_iff_closedBall`, `isAsymptoticallyDoubling_of_ae_density`,
  `IsOpenBallAhlforsRegularWith.isAsymptoticallyDoubling`,
  `measure_le_mul_hausdorffMeasure_of_upperBallDensity_lt`).
- Witnesses: `lowerBallDensity_real_volume`, `upperBallDensity_real_volume`,
  `isAsymptoticallyDoubling_real_volume`, `upperBallDensity_dirac_of_ne`,
  `lowerBallDensity_dirac_self_of_pos`, `exists_isProbabilityMeasure_not_isAsymptoticallyDoubling`.
-/

@[expose] public section

open Filter Function Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### Lower and Upper Ball Densities -/

section BallDensity

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- The *lower $\alpha$-dimensional ball density* of $\mu$ at $x$:
$\Theta_*^\alpha(\mu, x) := \liminf_{r \to 0^+} \mu(B(x, r)) / r^\alpha \in [0, \infty]$. -/
noncomputable def lowerBallDensity (μ : Measure X) (α : ℝ) (x : X) : ℝ≥0∞ :=
  liminf (fun r : ℝ ↦ μ (Metric.ball x r) / ENNReal.ofReal r ^ α) (𝓝[>] 0)

/-- The *upper $\alpha$-dimensional ball density* of $\mu$ at $x$:
$\Theta^{\alpha,*}(\mu, x) := \limsup_{r \to 0^+} \mu(B(x, r)) / r^\alpha \in [0, \infty]$. -/
noncomputable def upperBallDensity (μ : Measure X) (α : ℝ) (x : X) : ℝ≥0∞ :=
  limsup (fun r : ℝ ↦ μ (Metric.ball x r) / ENNReal.ofReal r ^ α) (𝓝[>] 0)

/-- Definitional unfolding of `MeasureTheory.lowerBallDensity`. -/
theorem lowerBallDensity_def (μ : Measure X) (α : ℝ) (x : X) :
    lowerBallDensity μ α x =
      liminf (fun r : ℝ ↦ μ (Metric.ball x r) / ENNReal.ofReal r ^ α) (𝓝[>] 0) := rfl

/-- Definitional unfolding of `MeasureTheory.upperBallDensity`. -/
theorem upperBallDensity_def (μ : Measure X) (α : ℝ) (x : X) :
    upperBallDensity μ α x =
      limsup (fun r : ℝ ↦ μ (Metric.ball x r) / ENNReal.ofReal r ^ α) (𝓝[>] 0) := rfl

/-- The lower ball density never exceeds the upper ball density. -/
theorem lowerBallDensity_le_upperBallDensity (μ : Measure X) (α : ℝ) (x : X) :
    lowerBallDensity μ α x ≤ upperBallDensity μ α x := liminf_le_limsup

/-- Monotonicity of `lowerBallDensity` in the measure. -/
theorem lowerBallDensity_mono_measure {μ ν : Measure X} (hμν : μ ≤ ν) (α : ℝ) (x : X) :
    lowerBallDensity μ α x ≤ lowerBallDensity ν α x :=
  liminf_le_liminf (Eventually.of_forall fun r ↦ ENNReal.div_le_div_right (hμν (Metric.ball x r)) _)

/-- Monotonicity of `upperBallDensity` in the measure. -/
theorem upperBallDensity_mono_measure {μ ν : Measure X} (hμν : μ ≤ ν) (α : ℝ) (x : X) :
    upperBallDensity μ α x ≤ upperBallDensity ν α x :=
  limsup_le_limsup (Eventually.of_forall fun r ↦ ENNReal.div_le_div_right (hμν (Metric.ball x r)) _)

/-- The zero measure has lower ball density `0` everywhere. -/
@[simp] theorem lowerBallDensity_zero (α : ℝ) (x : X) :
    lowerBallDensity (0 : Measure X) α x = 0 := by simp [lowerBallDensity]

/-- The zero measure has upper ball density `0` everywhere. -/
@[simp] theorem upperBallDensity_zero (α : ℝ) (x : X) :
    upperBallDensity (0 : Measure X) α x = 0 := by simp [upperBallDensity]

/-- Scaling a measure by a finite constant scales `lowerBallDensity` by the same constant. -/
theorem lowerBallDensity_smul (μ : Measure X) {c : ℝ≥0∞} (hc : c ≠ ⊤) (α : ℝ) (x : X) :
    lowerBallDensity (c • μ) α x = c * lowerBallDensity μ α x := by
  simp only [lowerBallDensity, smul_apply, smul_eq_mul, mul_div_assoc]
  exact ENNReal.liminf_const_mul_of_ne_top hc

/-- Scaling a measure by a finite constant scales `upperBallDensity` by the same constant. -/
theorem upperBallDensity_smul (μ : Measure X) {c : ℝ≥0∞} (hc : c ≠ ⊤) (α : ℝ) (x : X) :
    upperBallDensity (c • μ) α x = c * upperBallDensity μ α x := by
  simp only [upperBallDensity, smul_apply, smul_eq_mul, mul_div_assoc]
  exact ENNReal.limsup_const_mul_of_ne_top hc

private lemma ofReal_rpow_ne_zero {r : ℝ} (hr : 0 < r) (α : ℝ) : ENNReal.ofReal r ^ α ≠ 0 :=
  (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hr) ENNReal.ofReal_ne_top).ne'

private lemma ofReal_rpow_ne_top {r : ℝ} (hr : 0 < r) (α : ℝ) : ENNReal.ofReal r ^ α ≠ ⊤ :=
  ENNReal.rpow_ne_top_of_ne_zero (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top

private lemma tendsto_mul_nhdsGT_zero' {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun r : ℝ ↦ θ * r) (𝓝[>] 0) (𝓝[>] 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (by simpa using ((continuous_const_mul θ).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
    (eventually_mem_nhdsWithin.mono fun _ (hr : 0 < _) ↦ mul_pos hθ hr)

private lemma ofReal_mul_rpow_of_pos {θ r : ℝ} (hθ : 0 < θ) (hr : 0 < r) (α : ℝ) :
    ENNReal.ofReal (θ * r) ^ α = ENNReal.ofReal θ ^ α * ENNReal.ofReal r ^ α := by
  rw [ENNReal.ofReal_mul hθ.le,
    ENNReal.mul_rpow_of_ne_zero (ENNReal.ofReal_pos.mpr hθ).ne' (ENNReal.ofReal_pos.mpr hr).ne']

private lemma continuousAt_ofReal_rpow_of_pos {r : ℝ} (hr : 0 < r) (α : ℝ) :
    ContinuousAt (fun s : ℝ ↦ ENNReal.ofReal s ^ α) r :=
  (ENNReal.continuous_ofReal.continuousAt.comp
    (Real.continuousAt_rpow_const r α (Or.inl hr.ne'))).congr
    (eventually_of_mem (Ioi_mem_nhds hr) fun _ (hs : 0 < _) ↦ (ENNReal.ofReal_rpow_of_pos hs).symm)

private lemma le_of_forall_Ioo_mul_le {a b : ℝ≥0∞} (α : ℝ)
    (h : ∀ θ ∈ Set.Ioo (0 : ℝ) 1, ENNReal.ofReal θ ^ α * a ≤ b) : a ≤ b := by
  have h1 : Tendsto (fun θ : ℝ ↦ ENNReal.ofReal θ ^ α) (𝓝[<] 1) (𝓝 1) := by
    simpa using (continuousAt_ofReal_rpow_of_pos zero_lt_one α).tendsto.mono_left nhdsWithin_le_nhds
  simpa using le_of_tendsto (ENNReal.Tendsto.mul_const h1 (Or.inl one_ne_zero))
    (eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) h)

private lemma closedBall_mul_div_le_ball_div (μ : Measure X) (α : ℝ) (x : X) {θ r : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (hr : 0 < r) :
    ENNReal.ofReal θ ^ α * (μ (Metric.closedBall x (θ * r)) / ENNReal.ofReal (θ * r) ^ α) ≤
      μ (Metric.ball x r) / ENNReal.ofReal r ^ α := by
  rw [ofReal_mul_rpow_of_pos hθ.1 hr α, ← mul_div_assoc,
    ENNReal.mul_div_mul_left _ _ (ofReal_rpow_ne_zero hθ.1 α) (ofReal_rpow_ne_top hθ.1 α)]
  exact ENNReal.div_le_div_right
    (measure_mono (Metric.closedBall_subset_ball (by nlinarith [hθ.2]))) _

private lemma liminf_comp_le {f : ℝ → ℝ≥0∞} {g : ℝ → ℝ} (hg : Tendsto g (𝓝[>] 0) (𝓝[>] 0)) :
    liminf f (𝓝[>] 0) ≤ liminf (fun r ↦ f (g r)) (𝓝[>] 0) :=
  sSup_le fun _ hb ↦ le_liminf_of_le (by isBoundedDefault) (hg.eventually hb)

private lemma limsup_comp_ge {f : ℝ → ℝ≥0∞} {g : ℝ → ℝ} (hg : Tendsto g (𝓝[>] 0) (𝓝[>] 0)) :
    limsup (fun r ↦ f (g r)) (𝓝[>] 0) ≤ limsup f (𝓝[>] 0) :=
  sInf_le_sInf fun _ hb ↦ hg.eventually hb

/-- Open-ball and closed-ball lower $\alpha$-dimensional densities coincide for every measure $\mu$,
every exponent $\alpha \in \mathbb{R}$, and every point $x \in X$. -/
theorem lowerBallDensity_eq_closedBall (μ : Measure X) (α : ℝ) (x : X) :
    lowerBallDensity μ α x =
      liminf (fun r : ℝ ↦ μ (Metric.closedBall x r) / ENNReal.ofReal r ^ α) (𝓝[>] 0) := by
  refine le_antisymm (liminf_le_liminf (Eventually.of_forall fun r ↦
    ENNReal.div_le_div_right (measure_mono Metric.ball_subset_closedBall) _)) ?_
  refine le_of_forall_Ioo_mul_le α fun θ hθ ↦ ?_
  rw [← ENNReal.liminf_const_mul_of_ne_top (ofReal_rpow_ne_top hθ.1 α)]
  refine (liminf_comp_le (tendsto_mul_nhdsGT_zero' hθ.1)).trans ?_
  rw [lowerBallDensity_def]
  exact liminf_le_liminf
    (eventually_of_mem self_mem_nhdsWithin fun _ hr ↦ closedBall_mul_div_le_ball_div μ α x hθ hr)

/-- Open-ball and closed-ball upper $\alpha$-dimensional densities coincide for every measure $\mu$,
every exponent $\alpha \in \mathbb{R}$, and every point $x \in X$. -/
theorem upperBallDensity_eq_closedBall (μ : Measure X) (α : ℝ) (x : X) :
    upperBallDensity μ α x =
      limsup (fun r : ℝ ↦ μ (Metric.closedBall x r) / ENNReal.ofReal r ^ α) (𝓝[>] 0) := by
  refine le_antisymm (limsup_le_limsup (Eventually.of_forall fun r ↦
    ENNReal.div_le_div_right (measure_mono Metric.ball_subset_closedBall) _)) ?_
  refine le_of_forall_Ioo_mul_le α fun θ hθ ↦ ?_
  rw [← ENNReal.limsup_const_mul_of_ne_top (ofReal_rpow_ne_top hθ.1 α)]
  have hcomp : (fun r : ℝ ↦ ENNReal.ofReal θ ^ α *
      (μ (Metric.closedBall x r) / ENNReal.ofReal r ^ α)) =
      fun r : ℝ ↦ ENNReal.ofReal θ ^ α *
        (μ (Metric.closedBall x (θ * (θ⁻¹ * r))) / ENNReal.ofReal (θ * (θ⁻¹ * r)) ^ α) := by
    ext r; simp [mul_inv_cancel_left₀ hθ.1.ne']
  rw [hcomp]
  refine (limsup_comp_ge (f := fun s : ℝ ↦ ENNReal.ofReal θ ^ α *
    (μ (Metric.closedBall x (θ * s)) / ENNReal.ofReal (θ * s) ^ α))
    (tendsto_mul_nhdsGT_zero' (inv_pos.mpr hθ.1))).trans ?_
  rw [upperBallDensity_def]
  exact limsup_le_limsup
    (eventually_of_mem self_mem_nhdsWithin fun _ hr ↦ closedBall_mul_div_le_ball_div μ α x hθ hr)

end BallDensity

/-! ### Rational Discretization and Borel Measurability of Ball Densities -/

section Measurability

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

private lemma exists_mono_rat_seq_tendsto {r : ℝ} (hr : 0 < r) :
    ∃ q : ℕ → ℚ, (∀ n, 0 < (q n : ℝ) ∧ (q n : ℝ) < r) ∧ Monotone q ∧
      Tendsto (fun n ↦ (q n : ℝ)) atTop (𝓝 r) := by
  choose q₀ hq₀ using fun n : ℕ ↦ exists_rat_btwn
    (max_lt (half_lt_self hr) (sub_lt_self r (div_pos hr (by positivity : (0 : ℝ) < (n : ℝ) + 2))))
  let q : ℕ → ℚ := fun n ↦ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one q₀
  have hq_ge : ∀ k : ℕ, max (r / 2) (r - r / ((k : ℝ) + 2)) < Rat.cast (q k) := fun k ↦
    (hq₀ k).1.trans_le (Rat.cast_le.mpr (Finset.le_sup' q₀ (Finset.self_mem_range_succ k)))
  have hq_lt : ∀ k : ℕ, Rat.cast (q k) < r := fun k ↦ by
    obtain ⟨i, -, hqi⟩ := Finset.exists_mem_eq_sup' Finset.nonempty_range_add_one q₀
    dsimp only [q]; rw [hqi]; exact (hq₀ i).2
  refine ⟨q, fun k ↦ ⟨(half_pos hr).trans ((le_max_left _ _).trans_lt (hq_ge k)), hq_lt k⟩,
    fun m n hmn ↦ Finset.sup'_mono q₀ (Finset.range_mono (Nat.add_le_add_right hmn 1))
      Finset.nonempty_range_add_one,
    tendsto_of_tendsto_of_tendsto_of_le_of_le' ?_ tendsto_const_nhds
      (Eventually.of_forall fun k ↦ ((le_max_right _ _).trans_lt (hq_ge k)).le)
      (Eventually.of_forall fun k ↦ (hq_lt k).le)⟩
  simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds :
      Tendsto (fun k : ℕ ↦ (k : ℝ) + 2) atTop atTop))

private lemma exists_rat_seq_tendsto_ball_div (μ : Measure X) (α : ℝ) (x : X) {r δ : ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) δ) :
    ∃ q : ℕ → {q : ℚ // 0 < (q : ℝ) ∧ (q : ℝ) < δ},
      Tendsto (fun n ↦ μ (Metric.ball x (q n : ℝ)) / ENNReal.ofReal (q n : ℝ) ^ α)
        atTop (𝓝 (μ (Metric.ball x r) / ENNReal.ofReal r ^ α)) := by
  obtain ⟨q, hq_bounds, hq_mono, hq_tend⟩ := exists_mono_rat_seq_tendsto hr.1
  have hunion : Metric.ball x r = ⋃ n : ℕ, Metric.ball x (q n : ℝ) := by
    ext y; simp only [mem_iUnion, Metric.mem_ball]
    exact ⟨fun hy ↦ (hq_tend.eventually (Ioi_mem_nhds hy)).exists,
      fun ⟨n, hn⟩ ↦ hn.trans (hq_bounds n).2⟩
  have hμ : Tendsto (fun n ↦ μ (Metric.ball x (q n : ℝ))) atTop (𝓝 (μ (Metric.ball x r))) := by
    rw [hunion]
    exact tendsto_measure_iUnion_atTop fun m n hmn ↦
      Metric.ball_subset_ball (Rat.cast_le.mpr (hq_mono hmn))
  exact ⟨fun n ↦ ⟨q n, (hq_bounds n).1, (hq_bounds n).2.trans hr.2⟩,
    ENNReal.Tendsto.div hμ (Or.inr (ofReal_rpow_ne_zero hr.1 α))
      ((continuousAt_ofReal_rpow_of_pos hr.1 α).tendsto.comp hq_tend)
      (Or.inl (ofReal_rpow_ne_top hr.1 α))⟩

private lemma iSup_ball_div_eq_rat (μ : Measure X) (α : ℝ) (x : X) (δ : ℝ) :
    (⨆ r ∈ Set.Ioo (0 : ℝ) δ, μ (Metric.ball x r) / ENNReal.ofReal r ^ α) =
      ⨆ q : {q : ℚ // 0 < (q : ℝ) ∧ (q : ℝ) < δ},
        μ (Metric.ball x (q : ℝ)) / ENNReal.ofReal (q : ℝ) ^ α := by
  refine le_antisymm (iSup₂_le fun r hr ↦ ?_)
    (iSup_le fun q ↦ le_iSup₂_of_le (q : ℝ) q.property le_rfl)
  obtain ⟨q, hdiv⟩ := exists_rat_seq_tendsto_ball_div μ α x hr
  exact le_of_tendsto' hdiv fun n ↦
    le_iSup (f := fun s : {q : ℚ // 0 < (q : ℝ) ∧ (q : ℝ) < δ} ↦
      μ (Metric.ball x (s : ℝ)) / ENNReal.ofReal (s : ℝ) ^ α) (q n)

private lemma iInf_ball_div_eq_rat (μ : Measure X) (α : ℝ) (x : X) (δ : ℝ) :
    (⨅ r ∈ Set.Ioo (0 : ℝ) δ, μ (Metric.ball x r) / ENNReal.ofReal r ^ α) =
      ⨅ q : {q : ℚ // 0 < (q : ℝ) ∧ (q : ℝ) < δ},
        μ (Metric.ball x (q : ℝ)) / ENNReal.ofReal (q : ℝ) ^ α := by
  refine le_antisymm (le_iInf fun q ↦ iInf₂_le (q : ℝ) q.property) (le_iInf₂ fun r hr ↦ ?_)
  obtain ⟨q, hdiv⟩ := exists_rat_seq_tendsto_ball_div μ α x hr
  exact ge_of_tendsto' hdiv fun n ↦
    iInf_le (f := fun s : {q : ℚ // 0 < (q : ℝ) ∧ (q : ℝ) < δ} ↦
      μ (Metric.ball x (s : ℝ)) / ENNReal.ofReal (s : ℝ) ^ α) (q n)

private lemma nhdsGT_zero_hasBasis_inv_nat :
    (𝓝[>] (0 : ℝ)).HasBasis (fun _ : ℕ ↦ True) (fun n ↦ Set.Ioo (0 : ℝ) (1 / ((n : ℝ) + 1))) :=
  (nhdsGT_basis_of_exists_gt ⟨1, zero_lt_one⟩).to_hasBasis
    (fun _ hε ↦ let ⟨n, hn⟩ := exists_nat_one_div_lt hε
      ⟨n, trivial, Set.Ioo_subset_Ioo_right hn.le⟩)
    (fun n _ ↦ ⟨1 / ((n : ℝ) + 1), by positivity, Subset.rfl⟩)

/-- Borel measurability of the lower ball density $x \mapsto \Theta_*^\alpha(\mu, x)$ under
`[OpensMeasurableSpace X]`. -/
theorem measurable_lowerBallDensity [OpensMeasurableSpace X] (μ : Measure X) (α : ℝ) :
    Measurable (fun x : X ↦ lowerBallDensity μ α x) := by
  have heq : (fun x : X ↦ lowerBallDensity μ α x) = fun x ↦
      ⨆ n : ℕ, ⨅ q : {q : ℚ // 0 < (q : ℝ) ∧ (q : ℝ) < 1 / ((n : ℝ) + 1)},
        μ (Metric.ball x (q : ℝ)) / ENNReal.ofReal (q : ℝ) ^ α := by
    ext x; rw [lowerBallDensity_def, nhdsGT_zero_hasBasis_inv_nat.liminf_eq_iSup_iInf]
    exact iSup_congr fun n ↦ by rw [iSup_pos trivial, iInf_ball_div_eq_rat μ α x]
  rw [heq]
  exact Measurable.iSup fun _ ↦ Measurable.iInf fun q ↦
    (measurable_measure_ball μ (q : ℝ)).div_const _

/-- Borel measurability of the upper ball density $x \mapsto \Theta^{\alpha,*}(\mu, x)$ under
`[OpensMeasurableSpace X]`. -/
theorem measurable_upperBallDensity [OpensMeasurableSpace X] (μ : Measure X) (α : ℝ) :
    Measurable (fun x : X ↦ upperBallDensity μ α x) := by
  have heq : (fun x : X ↦ upperBallDensity μ α x) = fun x ↦
      ⨅ n : ℕ, ⨆ q : {q : ℚ // 0 < (q : ℝ) ∧ (q : ℝ) < 1 / ((n : ℝ) + 1)},
        μ (Metric.ball x (q : ℝ)) / ENNReal.ofReal (q : ℝ) ^ α := by
    ext x; rw [upperBallDensity_def, nhdsGT_zero_hasBasis_inv_nat.limsup_eq_iInf_iSup]
    exact iInf_congr fun n ↦ by rw [iInf_pos trivial, iSup_ball_div_eq_rat μ α x]
  rw [heq]
  exact Measurable.iInf fun _ ↦ Measurable.iSup fun q ↦
    (measurable_measure_ball μ (q : ℝ)).div_const _

end Measurability

/-! ### Density Control Sets $E_\alpha(\mu; c, r_0)$ and Countable Exhaustion -/

section DensityControlSet

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- The *density control set* $E_\alpha(\mu; c, r_0)$ of points $x \in X$ satisfying the two-sided
closed-ball density bound $c^{-1} r^\alpha \le \mu(\overline{B}(x, r)) \le c r^\alpha$ for all
$r \in (0, r_0)$. -/
def densityControlSet (μ : Measure X) (α : ℝ) (c : ℝ≥0∞) (r₀ : ℝ) : Set X :=
  {x : X | ∀ r ∈ Set.Ioo (0 : ℝ) r₀,
    c⁻¹ * ENNReal.ofReal r ^ α ≤ μ (Metric.closedBall x r) ∧
      μ (Metric.closedBall x r) ≤ c * ENNReal.ofReal r ^ α}

/-- Definitional unfolding of `MeasureTheory.densityControlSet`. -/
theorem densityControlSet_def (μ : Measure X) (α : ℝ) (c : ℝ≥0∞) (r₀ : ℝ) :
    densityControlSet μ α c r₀ =
      {x : X | ∀ r ∈ Set.Ioo (0 : ℝ) r₀,
        c⁻¹ * ENNReal.ofReal r ^ α ≤ μ (Metric.closedBall x r) ∧
          μ (Metric.closedBall x r) ≤ c * ENNReal.ofReal r ^ α} := rfl

/-- Membership characterization for `MeasureTheory.densityControlSet`. -/
@[simp, grind =]
theorem mem_densityControlSet_iff {μ : Measure X} {α : ℝ} {c : ℝ≥0∞} {r₀ : ℝ} {x : X} :
    x ∈ densityControlSet μ α c r₀ ↔
      ∀ r ∈ Set.Ioo (0 : ℝ) r₀,
        c⁻¹ * ENNReal.ofReal r ^ α ≤ μ (Metric.closedBall x r) ∧
          μ (Metric.closedBall x r) ≤ c * ENNReal.ofReal r ^ α := Iff.rfl

/-- Monotonicity of `densityControlSet` in `c` and antitonicity in `r₀`. -/
theorem densityControlSet_mono {μ : Measure X} {α : ℝ} {c₁ c₂ : ℝ≥0∞} {r₁ r₂ : ℝ}
    (hc : c₁ ≤ c₂) (hr : r₂ ≤ r₁) :
    densityControlSet μ α c₁ r₁ ⊆ densityControlSet μ α c₂ r₂ := fun _ hx r hr₂ ↦
  let h := hx r ⟨hr₂.1, hr₂.2.trans_le hr⟩
  ⟨(mul_le_mul_of_nonneg_right (ENNReal.inv_le_inv.mpr hc) zero_le).trans h.1,
    h.2.trans (mul_le_mul_of_nonneg_right hc zero_le)⟩

/-- Under `[OpensMeasurableSpace X]`, every density control set `densityControlSet μ α c r₀` is
closed in $X$. -/
theorem isClosed_densityControlSet [OpensMeasurableSpace X] (μ : Measure X) (α : ℝ) (c : ℝ≥0∞)
    (r₀ : ℝ) : IsClosed (densityControlSet μ α c r₀) := by
  by_cases hc_top : c = ⊤
  · subst hc_top
    have huniv : densityControlSet μ α ⊤ r₀ = Set.univ := by
      ext x
      simp only [mem_densityControlSet_iff, ENNReal.inv_top, zero_mul, zero_le, true_and, mem_univ,
        iff_true]
      intro r hr; rw [ENNReal.top_mul (ofReal_rpow_ne_zero hr.1 α)]; exact le_top
    rw [huniv]; exact isClosed_univ
  refine IsSeqClosed.isClosed fun u x hu hx ↦ ?_
  have hup_ball : ∀ r ∈ Set.Ioo (0 : ℝ) r₀,
      μ (Metric.ball x r) ≤ c * ENNReal.ofReal r ^ α := fun r hr ↦
    ((lowerSemicontinuous_measure_ball μ r).isClosed_preimage _).mem_of_tendsto hx
      (Eventually.of_forall fun n ↦
        (measure_mono Metric.ball_subset_closedBall).trans (hu n r hr).2)
  have hup_cb : ∀ r ∈ Set.Ioo (0 : ℝ) r₀,
      μ (Metric.closedBall x r) ≤ c * ENNReal.ofReal r ^ α := fun r hr ↦ by
    have hcont : Tendsto (fun s : ℝ ↦ c * ENNReal.ofReal s ^ α) (𝓝[>] r)
        (𝓝 (c * ENNReal.ofReal r ^ α)) :=
      ENNReal.Tendsto.const_mul
        ((continuousAt_ofReal_rpow_of_pos hr.1 α).tendsto.mono_left nhdsWithin_le_nhds)
        (Or.inr hc_top)
    refine ge_of_tendsto hcont (eventually_of_mem (Ioo_mem_nhdsGT hr.2) fun s hs ↦ ?_)
    exact (measure_mono (Metric.closedBall_subset_ball hs.1)).trans
      (hup_ball s ⟨hr.1.trans hs.1, hs.2⟩)
  intro r hr
  refine ⟨?_, hup_cb r hr⟩
  set r' : ℝ := (r + r₀) / 2
  have hr_lt_r' : r < r' := by dsimp [r']; linarith [hr.2]
  have hr'_lt : r' < r₀ := by dsimp [r']; linarith [hr.2]
  let rad : ℕ → ℝ := fun k ↦ r + (r' - r) / ((k : ℝ) + 1)
  have hrad_anti : Antitone fun k : ℕ ↦ Metric.closedBall x (rad k) := fun m n hmn ↦
    Metric.closedBall_subset_closedBall <| by
      dsimp only [rad]
      gcongr
  have hinter : (⋂ k : ℕ, Metric.closedBall x (rad k)) = Metric.closedBall x r := by
    ext y; simp only [mem_iInter, Metric.mem_closedBall]
    have htend : Tendsto rad atTop (𝓝 r) := by
      have hdiv : Tendsto (fun k : ℕ ↦ (r' - r) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.add hdiv
    exact ⟨fun hy ↦ ge_of_tendsto' htend hy, fun hy k ↦
      hy.trans (le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr hr_lt_r'.le)
        (Nat.cast_add_one_pos k).le))⟩
  have hfin0 : μ (Metric.closedBall x (rad 0)) ≠ ⊤ := by
    have hrad0 : rad 0 = r' := by simp [rad]
    rw [hrad0]
    exact ((hup_cb r' ⟨hr.1.trans hr_lt_r', hr'_lt⟩).trans_lt
      (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hc_top)
        (ofReal_rpow_ne_top (hr.1.trans hr_lt_r') α).lt_top)).ne
  have htend_μ : Tendsto (fun k ↦ μ (Metric.closedBall x (rad k))) atTop
      (𝓝 (μ (Metric.closedBall x r))) := by
    rw [← hinter]
    exact tendsto_measure_iInter_atTop (fun _ ↦ Metric.isClosed_closedBall.nullMeasurableSet)
      hrad_anti ⟨0, hfin0⟩
  refine ge_of_tendsto' htend_μ fun k ↦ ?_
  obtain ⟨n, hn_all⟩ := Metric.tendsto_atTop.mp hx _
    (div_pos (sub_pos.mpr hr_lt_r') (Nat.cast_add_one_pos k))
  have hsub : Metric.closedBall (u n) r ⊆ Metric.closedBall x (rad k) := fun z hz ↦ by
    rw [Metric.mem_closedBall] at hz ⊢
    exact (dist_triangle z (u n) x).trans (add_le_add hz (hn_all n le_rfl).le)
  exact (hu n r hr).1.trans (measure_mono hsub)

/-- Under `[OpensMeasurableSpace X]`, every density control set is Borel measurable. -/
theorem measurableSet_densityControlSet [OpensMeasurableSpace X] (μ : Measure X) (α : ℝ)
    (c : ℝ≥0∞) (r₀ : ℝ) : MeasurableSet (densityControlSet μ α c r₀) :=
  (isClosed_densityControlSet μ α c r₀).measurableSet

/-- Exact countable exhaustion of the positive-finite $\alpha$-density locus by density control
sets `densityControlSet μ α (k + 1) (1 / (k + 1))`. -/
theorem iUnion_densityControlSet_eq (μ : Measure X) (α : ℝ) :
    (⋃ k : ℕ, densityControlSet μ α ((k : ℝ≥0∞) + 1) (1 / ((k : ℝ) + 1))) =
      {x : X | 0 < lowerBallDensity μ α x ∧ upperBallDensity μ α x < ⊤} := by
  ext x
  simp only [mem_iUnion, mem_densityControlSet_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨k, hk⟩
    have hpos_k : 0 < ((k : ℝ≥0∞) + 1)⁻¹ := ENNReal.inv_pos.mpr (by simp)
    have hfin_k : ((k : ℝ≥0∞) + 1) < ⊤ := by simp
    refine ⟨hpos_k.trans_le ?_, lt_of_le_of_lt ?_ hfin_k⟩
    · rw [lowerBallDensity_eq_closedBall]
      refine le_liminf_of_le (by isBoundedDefault) (eventually_of_mem
        (Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))) fun r hr ↦ ?_)
      exact (ENNReal.le_div_iff_mul_le (Or.inl (ofReal_rpow_ne_zero hr.1 α))
        (Or.inl (ofReal_rpow_ne_top hr.1 α))).mpr (hk r hr).1
    · rw [upperBallDensity_eq_closedBall]
      exact limsup_le_of_le (by isBoundedDefault) (eventually_of_mem
        (Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))) fun r hr ↦
          ENNReal.div_le_of_le_mul (hk r hr).2)
  · rintro ⟨hlow, hup⟩
    rw [lowerBallDensity_eq_closedBall] at hlow
    rw [upperBallDensity_eq_closedBall] at hup
    obtain ⟨n₁, hn₁⟩ := ENNReal.exists_inv_nat_lt hlow.ne'
    obtain ⟨n₂, hn₂⟩ := ENNReal.exists_nat_gt hup.ne
    have hlow_lt : ((n₁ : ℝ≥0∞) + 1)⁻¹ <
        liminf (fun r : ℝ ↦ μ (Metric.closedBall x r) / ENNReal.ofReal r ^ α) (𝓝[>] 0) :=
      (ENNReal.inv_le_inv.mpr le_self_add).trans_lt hn₁
    have hev := (eventually_lt_of_lt_liminf hlow_lt).and
      (eventually_lt_of_limsup_lt (hn₂.trans (ENNReal.lt_add_right (by simp) one_ne_zero)))
    obtain ⟨δ, hδ, hδ_sub⟩ := (nhdsGT_basis_of_exists_gt ⟨1, zero_lt_one⟩).eventually_iff.mp hev
    obtain ⟨n₃, hn₃⟩ := exists_nat_one_div_lt hδ
    let k : ℕ := max (max n₁ n₂) n₃
    refine ⟨k, fun r hr ↦ ?_⟩
    have hk₁ : ((n₁ : ℝ≥0∞) + 1) ≤ ((k : ℝ≥0∞) + 1) := by
      gcongr; exact_mod_cast (le_max_left n₁ n₂).trans (le_max_left _ n₃)
    have hk₂ : ((n₂ : ℝ≥0∞) + 1) ≤ ((k : ℝ≥0∞) + 1) := by
      gcongr; exact_mod_cast (le_max_right n₁ n₂).trans (le_max_left _ n₃)
    have hk₃ : 1 / ((k : ℝ) + 1) ≤ 1 / ((n₃ : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right (le_max_right (max n₁ n₂) n₃) 1)
    obtain ⟨h1, h2⟩ := hδ_sub ⟨hr.1, hr.2.trans_le (hk₃.trans hn₃.le)⟩
    have hr0 := ofReal_rpow_ne_zero hr.1 α
    have hr_top := ofReal_rpow_ne_top hr.1 α
    exact ⟨(ENNReal.le_div_iff_mul_le (Or.inl hr0) (Or.inl hr_top)).mp
        ((ENNReal.inv_le_inv.mpr hk₁).trans h1.le),
      (ENNReal.div_le_iff_le_mul (Or.inl hr0) (Or.inl hr_top)).mp (h2.le.trans hk₂)⟩

/-- If `0 < lowerBallDensity μ α x` and `upperBallDensity μ α x < ⊤` hold $\mu$-a.e. on `U`,
then the density control sets exhaust `U` up to a $\mu$-null set. -/
theorem measure_diff_iUnion_densityControlSet_eq_zero {μ : Measure X} {α : ℝ} {U : Set X}
    (h : ∀ᵐ x ∂μ, x ∈ U → 0 < lowerBallDensity μ α x ∧ upperBallDensity μ α x < ⊤) :
    μ (U \ ⋃ k : ℕ, densityControlSet μ α ((k : ℝ≥0∞) + 1) (1 / ((k : ℝ) + 1))) = 0 := by
  rw [iUnion_densityControlSet_eq, measure_eq_zero_iff_ae_notMem]
  filter_upwards [h] with x hx ⟨hxU, hnot⟩
  exact hnot (hx hxU)

end DensityControlSet

/-! ### Asymptotically Doubling Measures -/

section AsymptoticallyDoubling

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- A measure $\mu$ on a pseudometric space $X$ is *asymptotically doubling* if for $\mu$-almost
every $x \in X$, all sufficiently small open balls $B(x, r)$ have positive finite measure and
$\limsup_{r \to 0^+} \mu(B(x, 2r)) / \mu(B(x, r)) < \infty$. -/
def IsAsymptoticallyDoubling (μ : Measure X) : Prop :=
  ∀ᵐ x ∂μ, (∀ᶠ r : ℝ in 𝓝[>] 0, 0 < μ (Metric.ball x r) ∧ μ (Metric.ball x r) < ⊤) ∧
    limsup (fun r : ℝ ↦ μ (Metric.ball x (2 * r)) / μ (Metric.ball x r)) (𝓝[>] 0) < ⊤

/-- Definitional unfolding of `MeasureTheory.IsAsymptoticallyDoubling`. -/
theorem isAsymptoticallyDoubling_def (μ : Measure X) :
    IsAsymptoticallyDoubling μ =
      (∀ᵐ x ∂μ, (∀ᶠ r : ℝ in 𝓝[>] 0, 0 < μ (Metric.ball x r) ∧ μ (Metric.ball x r) < ⊤) ∧
        limsup (fun r : ℝ ↦ μ (Metric.ball x (2 * r)) / μ (Metric.ball x r)) (𝓝[>] 0) < ⊤) := rfl

/-- Characterization of `MeasureTheory.IsAsymptoticallyDoubling` by its defining condition. -/
@[simp, grind =] theorem isAsymptoticallyDoubling_iff {μ : Measure X} :
    IsAsymptoticallyDoubling μ ↔
      ∀ᵐ x ∂μ, (∀ᶠ r : ℝ in 𝓝[>] 0, 0 < μ (Metric.ball x r) ∧ μ (Metric.ball x r) < ⊤) ∧
        limsup (fun r : ℝ ↦ μ (Metric.ball x (2 * r)) / μ (Metric.ball x r)) (𝓝[>] 0) < ⊤ :=
  Iff.rfl

private lemma limsup_div_lt_top_iff_exists_eventually_mul_le {f g : ℝ → ℝ≥0∞}
    (hf : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < f r ∧ f r < ⊤) :
    limsup (fun r : ℝ ↦ g r / f r) (𝓝[>] 0) < ⊤ ↔
      ∃ C : ℝ≥0, ∀ᶠ r : ℝ in 𝓝[>] 0, g r ≤ (C : ℝ≥0∞) * f r := by
  refine ⟨fun hlt ↦ ?_, fun ⟨C, hC⟩ ↦
    (limsup_le_of_le (by isBoundedDefault)
      (hC.mono fun _ hr ↦ ENNReal.div_le_of_le_mul hr)).trans_lt ENNReal.coe_lt_top⟩
  obtain ⟨C, hC⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
  exact ⟨C, (hf.and (eventually_lt_of_limsup_lt hC.1)).mono fun _ ⟨hr, hdiv⟩ ↦
    (ENNReal.div_le_iff_le_mul (Or.inl hr.1.ne') (Or.inl hr.2.ne)).mp hdiv.le⟩

/-- Equivalence between `IsAsymptoticallyDoubling` and the eventual pointwise doubling inequality
$\mu(B(x, 2r)) \le C \mu(B(x, r))$ with positive finite small balls. -/
theorem isAsymptoticallyDoubling_iff_exists_eventually_mul_le {μ : Measure X} :
    IsAsymptoticallyDoubling μ ↔
      ∀ᵐ x ∂μ, (∀ᶠ r : ℝ in 𝓝[>] 0, 0 < μ (Metric.ball x r) ∧ μ (Metric.ball x r) < ⊤) ∧
        ∃ C : ℝ≥0, ∀ᶠ r : ℝ in 𝓝[>] 0,
          μ (Metric.ball x (2 * r)) ≤ (C : ℝ≥0∞) * μ (Metric.ball x r) :=
  eventually_congr <| Eventually.of_forall fun _ ↦
    ⟨fun ⟨h, hlt⟩ ↦ ⟨h, (limsup_div_lt_top_iff_exists_eventually_mul_le h).mp hlt⟩,
      fun ⟨h, hC⟩ ↦ ⟨h, (limsup_div_lt_top_iff_exists_eventually_mul_le h).mpr hC⟩⟩

/-- Equivalence between open-ball and closed-ball formulations of `IsAsymptoticallyDoubling`. -/
theorem isAsymptoticallyDoubling_iff_closedBall {μ : Measure X} :
    IsAsymptoticallyDoubling μ ↔
      ∀ᵐ x ∂μ,
        (∀ᶠ r : ℝ in 𝓝[>] 0, 0 < μ (Metric.closedBall x r) ∧ μ (Metric.closedBall x r) < ⊤) ∧
        limsup (fun r : ℝ ↦ μ (Metric.closedBall x (2 * r)) / μ (Metric.closedBall x r))
          (𝓝[>] 0) < ⊤ := by
  rw [isAsymptoticallyDoubling_iff_exists_eventually_mul_le]
  refine eventually_congr (Eventually.of_forall fun x ↦ ⟨?_, ?_⟩)
  · rintro ⟨hpos, C, hC⟩
    have hpos_cb : ∀ᶠ r : ℝ in 𝓝[>] 0,
        0 < μ (Metric.closedBall x r) ∧ μ (Metric.closedBall x r) < ⊤ := by
      filter_upwards [self_mem_nhdsWithin, hpos,
        (tendsto_mul_nhdsGT_zero' zero_lt_two).eventually hpos] with r (hr : 0 < r) h1 h2
      exact ⟨h1.1.trans_le (measure_mono Metric.ball_subset_closedBall),
        (measure_mono (Metric.closedBall_subset_ball (by linarith))).trans_lt h2.2⟩
    refine ⟨hpos_cb, (limsup_div_lt_top_iff_exists_eventually_mul_le hpos_cb).mpr ⟨C ^ 2, ?_⟩⟩
    filter_upwards [self_mem_nhdsWithin, hC,
      (tendsto_mul_nhdsGT_zero' zero_lt_two).eventually hC] with r (hr : 0 < r) h1 h2
    calc μ (Metric.closedBall x (2 * r))
        ≤ (C : ℝ≥0∞) * ((C : ℝ≥0∞) * μ (Metric.ball x r)) :=
          (measure_mono (Metric.closedBall_subset_ball (by linarith))).trans (h2.trans (by gcongr))
      _ = ((C ^ 2 : ℝ≥0) : ℝ≥0∞) * μ (Metric.ball x r) := by rw [ENNReal.coe_pow, sq, mul_assoc]
      _ ≤ ((C ^ 2 : ℝ≥0) : ℝ≥0∞) * μ (Metric.closedBall x r) :=
          mul_le_mul_of_nonneg_left (measure_mono Metric.ball_subset_closedBall) zero_le
  · rintro ⟨hpos_cb, hlt⟩
    obtain ⟨C, hC⟩ := (limsup_div_lt_top_iff_exists_eventually_mul_le hpos_cb).mp hlt
    have hhalf_pos : (0 : ℝ) < 1 / 2 := by norm_num
    have hpos_b : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < μ (Metric.ball x r) ∧ μ (Metric.ball x r) < ⊤ := by
      filter_upwards [self_mem_nhdsWithin, hpos_cb,
        (tendsto_mul_nhdsGT_zero' hhalf_pos).eventually hpos_cb] with r (hr : 0 < r) h1 h2
      have hlt' : (1 / 2 : ℝ) * r < r := by linarith
      exact ⟨h2.1.trans_le (measure_mono (Metric.closedBall_subset_ball hlt')),
        (measure_mono Metric.ball_subset_closedBall).trans_lt h1.2⟩
    refine ⟨hpos_b, C ^ 2, ?_⟩
    filter_upwards [self_mem_nhdsWithin, hC,
      (tendsto_mul_nhdsGT_zero' hhalf_pos).eventually hC] with r (hr : 0 < r) h1 h2
    have h2' : μ (Metric.closedBall x r) ≤
        (C : ℝ≥0∞) * μ (Metric.closedBall x ((1 / 2 : ℝ) * r)) := by
      simpa only [show 2 * ((1 / 2 : ℝ) * r) = r by ring] using h2
    have hlt' : (1 / 2 : ℝ) * r < r := by linarith
    calc μ (Metric.ball x (2 * r))
        ≤ (C : ℝ≥0∞) * ((C : ℝ≥0∞) * μ (Metric.closedBall x ((1 / 2 : ℝ) * r))) :=
          ((measure_mono Metric.ball_subset_closedBall).trans h1).trans (by gcongr)
      _ = ((C ^ 2 : ℝ≥0) : ℝ≥0∞) * μ (Metric.closedBall x ((1 / 2 : ℝ) * r)) := by
          rw [ENNReal.coe_pow, sq, mul_assoc]
      _ ≤ ((C ^ 2 : ℝ≥0) : ℝ≥0∞) * μ (Metric.ball x r) :=
          mul_le_mul_of_nonneg_left (measure_mono (Metric.closedBall_subset_ball hlt')) zero_le

/-- Positive lower and finite upper $\alpha$-dimensional ball densities $\mu$-a.e. imply that
$\mu$ is asymptotically doubling. -/
theorem isAsymptoticallyDoubling_of_ae_density {μ : Measure X} {α : ℝ}
    (h : ∀ᵐ x ∂μ, 0 < lowerBallDensity μ α x ∧ upperBallDensity μ α x < ⊤) :
    IsAsymptoticallyDoubling μ := by
  rw [isAsymptoticallyDoubling_iff_closedBall]
  filter_upwards [h] with x hx
  have hx' : x ∈ ⋃ k : ℕ, densityControlSet μ α ((k : ℝ≥0∞) + 1) (1 / ((k : ℝ) + 1)) := by
    rw [iUnion_densityControlSet_eq]; exact hx
  obtain ⟨k, hk⟩ := mem_iUnion.mp hx'
  set δ : ℝ := 1 / ((k : ℝ) + 1)
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hk_top : ((k : ℝ≥0∞) + 1) ≠ ⊤ := by simp
  have hpos_cb : ∀ᶠ r : ℝ in 𝓝[>] 0,
      0 < μ (Metric.closedBall x r) ∧ μ (Metric.closedBall x r) < ⊤ :=
    eventually_of_mem (Ioo_mem_nhdsGT hδ_pos) fun r hr ↦
      ⟨(ENNReal.mul_pos (ENNReal.inv_pos.mpr hk_top).ne'
          (ofReal_rpow_ne_zero hr.1 α)).trans_le (hk r hr).1,
        (hk r hr).2.trans_lt (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hk_top)
          (ofReal_rpow_ne_top hr.1 α).lt_top)⟩
  refine ⟨hpos_cb, (limsup_div_lt_top_iff_exists_eventually_mul_le hpos_cb).mpr
    ⟨((k + 1 : ℝ≥0) ^ 2) * Real.toNNReal ((2 : ℝ) ^ α), ?_⟩⟩
  filter_upwards [Ioo_mem_nhdsGT (half_pos hδ_pos)] with r hr
  have h2a : ((Real.toNNReal ((2 : ℝ) ^ α) : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal 2 ^ α := by
    rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (Real.rpow_nonneg zero_le_two α),
      ENNReal.ofReal_rpow_of_pos zero_lt_two]
  have hC_eq : ((((k + 1 : ℝ≥0) ^ 2) * Real.toNNReal ((2 : ℝ) ^ α) : ℝ≥0) : ℝ≥0∞) =
      ((k : ℝ≥0∞) + 1) * ENNReal.ofReal 2 ^ α * ((k : ℝ≥0∞) + 1) := by
    simp only [ENNReal.coe_mul, ENNReal.coe_add, ENNReal.coe_natCast, ENNReal.coe_one, h2a, sq]
    ring
  calc μ (Metric.closedBall x (2 * r))
      ≤ ((k : ℝ≥0∞) + 1) * ENNReal.ofReal 2 ^ α * ENNReal.ofReal r ^ α :=
        ((hk (2 * r) ⟨by linarith [hr.1], by linarith [hr.2]⟩).2).trans_eq
          (by rw [ofReal_mul_rpow_of_pos zero_lt_two hr.1 α, mul_assoc])
    _ = (((k : ℝ≥0∞) + 1) * ENNReal.ofReal 2 ^ α * ((k : ℝ≥0∞) + 1)) *
          (((k : ℝ≥0∞) + 1)⁻¹ * ENNReal.ofReal r ^ α) := by
        rw [mul_assoc _ ((k : ℝ≥0∞) + 1), ← mul_assoc ((k : ℝ≥0∞) + 1) ((k : ℝ≥0∞) + 1)⁻¹,
          ENNReal.mul_inv_cancel (by simp) hk_top, one_mul]
    _ ≤ ((((k + 1 : ℝ≥0) ^ 2) * Real.toNNReal ((2 : ℝ) ^ α) : ℝ≥0) : ℝ≥0∞) *
          μ (Metric.closedBall x r) := by
        rw [hC_eq]
        exact mul_le_mul_of_nonneg_left (hk r ⟨hr.1, hr.2.trans (half_lt_self hδ_pos)⟩).1 zero_le

/-- Every open-ball Ahlfors regular measure is asymptotically doubling. -/
theorem IsOpenBallAhlforsRegularWith.isAsymptoticallyDoubling {μ : Measure X} {q C r₀ : ℝ}
    (h : IsOpenBallAhlforsRegularWith μ q C r₀) : IsAsymptoticallyDoubling μ := by
  rw [isAsymptoticallyDoubling_iff_exists_eventually_mul_le]
  refine Eventually.of_forall fun x ↦ ⟨?_, Real.toNNReal (C ^ 2 * 2 ^ q), ?_⟩
  · exact eventually_of_mem (Ioo_mem_nhdsGT h.r₀_pos) fun r hr ↦
      ⟨h.measure_ball_pos x hr.1 hr.2, h.measure_ball_lt_top x hr.1 hr.2⟩
  · filter_upwards [Ioo_mem_nhdsGT (half_pos h.r₀_pos)] with r hr
    rw [← ENNReal.ofReal_coe_nnreal,
      Real.coe_toNNReal _ (mul_nonneg (sq_nonneg C) (Real.rpow_nonneg zero_le_two q))]
    exact h.measure_ball_mul_le_of_one_le x one_le_two hr.1 (by linarith [hr.2])

/-- Hausdorff upper bound from a uniform upper bound on `upperBallDensity`: if
$\Theta^{d,*}(\mu, x) < c$ for all $x \in A$ ($0 < c < \infty$), then
$\mu(A) \le c \, \mu_{\mathrm{H}}^d(A)$. -/
theorem measure_le_mul_hausdorffMeasure_of_upperBallDensity_lt {Y : Type*} [MetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (μ : Measure Y) {d : ℝ} {c : ℝ≥0∞}
    (hc0 : c ≠ 0) (hc : c ≠ ⊤) {A : Set Y} (h : ∀ x ∈ A, upperBallDensity μ d x < c) :
    μ A ≤ c * μH[d] A := by
  have h2d0 : (2 : ℝ≥0∞) ^ d ≠ 0 := (ENNReal.rpow_pos two_pos ENNReal.ofNat_ne_top).ne'
  have h2dtop : (2 : ℝ≥0∞) ^ d ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_ne_zero two_ne_zero ENNReal.ofNat_ne_top
  refine (Measure.measure_le_mul_hausdorffMeasure μ (ENNReal.div_pos hc0 h2dtop).ne'
    (ENNReal.div_lt_top hc h2d0).ne fun x hx ↦ ?_).trans_eq
    (by rw [ENNReal.mul_div_cancel h2d0 h2dtop])
  have hlt := upperBallDensity_eq_closedBall μ d x ▸ h x hx
  filter_upwards [self_mem_nhdsWithin, eventually_lt_of_limsup_lt hlt] with r (hr : 0 < r) hdiv
  refine ((ENNReal.div_le_iff_le_mul (Or.inl (ofReal_rpow_ne_zero hr d))
    (Or.inl (ofReal_rpow_ne_top hr d))).mp hdiv.le).trans_eq ?_
  rw [ofReal_mul_rpow_of_pos zero_lt_two hr d, ENNReal.ofReal_ofNat, ← mul_assoc,
    ENNReal.div_mul_cancel h2d0 h2dtop]

end AsymptoticallyDoubling

/-! ### Nontrivial Positive and Negative Witnesses -/

section Witnesses

private lemma tendsto_real_volume_ball_div (x : ℝ) :
    Tendsto (fun r : ℝ ↦ (volume : Measure ℝ) (Metric.ball x r) / ENNReal.ofReal r ^ (1 : ℝ))
      (𝓝[>] 0) (𝓝 2) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  rw [Real.ball_eq_Ioo, Real.volume_Ioo, show (x + r) - (x - r) = 2 * r by ring,
    ENNReal.rpow_one, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
    ENNReal.mul_div_cancel_right (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top]

/-- One-dimensional Lebesgue measure on $\mathbb{R}$ has lower $1$-density equal to $2$
everywhere. -/
theorem lowerBallDensity_real_volume (x : ℝ) : lowerBallDensity (volume : Measure ℝ) 1 x = 2 :=
  (tendsto_real_volume_ball_div x).liminf_eq

/-- One-dimensional Lebesgue measure on $\mathbb{R}$ has upper $1$-density equal to $2$
everywhere. -/
theorem upperBallDensity_real_volume (x : ℝ) : upperBallDensity (volume : Measure ℝ) 1 x = 2 :=
  (tendsto_real_volume_ball_div x).limsup_eq

/-- One-dimensional Lebesgue measure on $\mathbb{R}$ is asymptotically doubling. -/
theorem isAsymptoticallyDoubling_real_volume : IsAsymptoticallyDoubling (volume : Measure ℝ) :=
  isOpenBallAhlforsRegularWith_real_volume.isAsymptoticallyDoubling

/-- Outside the atom $x_0$, the Dirac measure $\delta_{x_0}$ has zero upper (and lower)
$\alpha$-density for every $\alpha \in \mathbb{R}$. -/
theorem upperBallDensity_dirac_of_ne {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {x₀ x : X} (hne : x ≠ x₀) (α : ℝ) :
    upperBallDensity (Measure.dirac x₀) α x = 0 := by
  refine Tendsto.limsup_eq (tendsto_const_nhds.congr' ?_)
  filter_upwards [Ioo_mem_nhdsGT (dist_pos.mpr hne)] with r hr
  have hnot : x₀ ∉ Metric.ball x r := by rw [Metric.mem_ball, dist_comm, not_lt]; exact hr.2.le
  rw [Measure.dirac_apply' x₀ Metric.isOpen_ball.measurableSet, Set.indicator_of_notMem hnot,
    ENNReal.zero_div]

/-- At the atom $x_0$, the Dirac measure $\delta_{x_0}$ has infinite lower (and upper)
$\alpha$-density whenever $\alpha > 0$. -/
theorem lowerBallDensity_dirac_self_of_pos {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (x₀ : X) {α : ℝ} (hα : 0 < α) :
    lowerBallDensity (Measure.dirac x₀) α x₀ = ⊤ := by
  have h0 : Tendsto (fun r : ℝ ↦ ENNReal.ofReal r ^ α) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun r : ℝ ↦ ENNReal.ofReal r ^ α) :=
      ENNReal.continuous_rpow_const.comp ENNReal.continuous_ofReal
    have hcont := hc.tendsto (0 : ℝ)
    rw [ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hα] at hcont
    exact hcont.mono_left nhdsWithin_le_nhds
  have htend : Tendsto (fun r : ℝ ↦ (ENNReal.ofReal r ^ α)⁻¹) (𝓝[>] 0) (𝓝 ⊤) := by
    simpa only [ENNReal.inv_zero, Function.comp_def] using tendsto_inv_iff.mpr h0
  refine Tendsto.liminf_eq (htend.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  rw [Measure.dirac_apply' x₀ Metric.isOpen_ball.measurableSet,
    Set.indicator_of_mem (Metric.mem_ball_self hr), Pi.one_apply, one_div]

private abbrev GrowingProductSpace : Type := ∀ n : ℕ, Fin (n + 2)

private noncomputable instance : MetricSpace GrowingProductSpace := PiNat.metricSpace

private noncomputable def growingFactorMeasure (n : ℕ) : Measure (Fin (n + 2)) :=
  ((n + 2 : ℝ≥0∞)⁻¹) • Measure.count

private instance (n : ℕ) : IsProbabilityMeasure (growingFactorMeasure n) := ⟨by
  simp only [growingFactorMeasure, smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  norm_cast; exact ENNReal.inv_mul_cancel (by simp) (by simp)⟩

/-- Compact nontrivial Borel probability space whose open balls all have positive finite measure
yet fails `IsAsymptoticallyDoubling` everywhere (`μ(B(x, 2r_n)) / μ(B(x, r_n)) = n + 2 → ∞`). -/
theorem exists_isProbabilityMeasure_not_isAsymptoticallyDoubling :
    ∃ (X : Type) (_ : MetricSpace X) (_ : Nontrivial X) (_ : MeasurableSpace X)
      (_ : BorelSpace X) (μ : Measure X),
      IsProbabilityMeasure μ ∧
      (∀ (x : X) {r : ℝ}, 0 < r → 0 < μ (Metric.ball x r) ∧ μ (Metric.ball x r) < ⊤) ∧
      ¬ IsAsymptoticallyDoubling μ := by
  have hnt : Nontrivial GrowingProductSpace :=
    ⟨⟨fun _ ↦ 0, fun _ ↦ 1, fun h ↦ Fin.zero_ne_one (congrFun h 0)⟩⟩
  have hcyl : ∀ (x : GrowingProductSpace) (n : ℕ),
      (Measure.infinitePi growingFactorMeasure) (PiNat.cylinder x n) =
        ∏ i ∈ Finset.range n, ((i + 2 : ℝ≥0∞)⁻¹) := fun x n ↦ by
    rw [PiNat.cylinder_eq_pi, Measure.infinitePi_pi _ (fun _ _ ↦ MeasurableSet.singleton _)]
    exact Finset.prod_congr rfl fun i _ ↦ by simp [growingFactorMeasure]
  have hb1 : ∀ (x : GrowingProductSpace) (n : ℕ),
      Metric.ball x ((3 / 4 : ℝ) * (1 / 2 : ℝ) ^ n) = PiNat.cylinder x (n + 1) := fun x n ↦ by
    have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
    ext y; rw [Metric.mem_ball, PiNat.mem_cylinder_iff_dist_le]
    rcases eq_or_ne y x with rfl | hne
    · simp only [dist_self]; exact ⟨fun _ ↦ by positivity, fun _ ↦ by positivity⟩
    · rw [PiNat.dist_eq_of_ne hne]
      exact ⟨fun hlt ↦ pow_le_pow_of_le_one (by norm_num) (by norm_num)
        ((pow_lt_pow_iff_right_of_lt_one₀ (by norm_num) (by norm_num)).mp
          (hlt.trans (by linarith))),
        fun hle ↦ hle.trans_lt (by rw [pow_succ']; linarith)⟩
  have hb2 : ∀ (x : GrowingProductSpace) (n : ℕ),
      Metric.ball x (2 * ((3 / 4 : ℝ) * (1 / 2 : ℝ) ^ n)) = PiNat.cylinder x n := fun x n ↦ by
    have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
    ext y; rw [Metric.mem_ball, PiNat.mem_cylinder_iff_dist_le]
    rcases eq_or_ne y x with rfl | hne
    · simp only [dist_self]; exact ⟨fun _ ↦ by positivity, fun _ ↦ by positivity⟩
    · refine ⟨fun hlt ↦ ?_, fun hle ↦ by linarith⟩
      cases n with
      | zero => simpa only [pow_zero] using PiNat.dist_le_one y x
      | succ m =>
        have hpm : (0 : ℝ) < (1 / 2 : ℝ) ^ m := by positivity
        rw [PiNat.dist_eq_of_ne hne] at hlt ⊢
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
          ((pow_lt_pow_iff_right_of_lt_one₀ (by norm_num) (by norm_num)).mp
            (hlt.trans (by rw [pow_succ']; linarith)))
  refine ⟨GrowingProductSpace, inferInstance, hnt, inferInstance, inferInstance,
    Measure.infinitePi growingFactorMeasure, inferInstance, ?_, ?_⟩
  · intro x r hr
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hr (by norm_num : (1 / 2 : ℝ) < 1)
    have hsub : PiNat.cylinder x n ⊆ Metric.ball x r := fun y hy ↦
      (PiNat.mem_cylinder_iff_dist_le.mp hy).trans_lt hn
    have hpos : 0 < (Measure.infinitePi growingFactorMeasure) (PiNat.cylinder x n) := by
      rw [hcyl, pos_iff_ne_zero]
      exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (ENNReal.inv_pos.mpr (by simp)).ne'
    exact ⟨hpos.trans_le (measure_mono hsub),
      measure_lt_top (Measure.infinitePi growingFactorMeasure) _⟩
  · intro hdoub
    rw [isAsymptoticallyDoubling_iff_exists_eventually_mul_le] at hdoub
    obtain ⟨x, C, hC⟩ := (hdoub.mono fun _ h ↦ h.2).exists
    let rseq : ℕ → ℝ := fun n ↦ (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ n
    have htend : Tendsto rseq atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa [rseq] using (tendsto_pow_atTop_nhds_zero_of_lt_one
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (3 / 4 : ℝ))
        (Eventually.of_forall fun n ↦ by change 0 < (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ n; positivity)
    obtain ⟨n, hn_le, hn_gt⟩ := ((htend.eventually hC).and
      (eventually_gt_atTop (Nat.ceil (C : ℝ)))).exists
    have hn_le' : (Measure.infinitePi growingFactorMeasure) (Metric.ball x (2 * rseq n)) ≤
        (C : ℝ≥0∞) * (Measure.infinitePi growingFactorMeasure) (Metric.ball x (rseq n)) := hn_le
    dsimp only [rseq] at hn_le'
    rw [hb2, hb1, hcyl, hcyl, Finset.prod_range_succ] at hn_le'
    set P : ℝ≥0∞ := ∏ i ∈ Finset.range n, ((i + 2 : ℝ≥0∞)⁻¹)
    have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ (ENNReal.inv_pos.mpr (by simp)).ne'
    have hPtop : P ≠ ⊤ :=
      (hcyl x n ▸ measure_lt_top (Measure.infinitePi growingFactorMeasure) (PiNat.cylinder x n)).ne
    have h1 : (1 : ℝ≥0∞) ≤ (C : ℝ≥0∞) * ((n + 2 : ℝ≥0∞)⁻¹) := by
      have hdiv : P / P ≤ (((C : ℝ≥0∞) * ((n + 2 : ℝ≥0∞)⁻¹)) * P) / P :=
        ENNReal.div_le_div_right (by
          simpa only [mul_assoc, mul_comm ((n + 2 : ℝ≥0∞)⁻¹) P] using hn_le') P
      rwa [ENNReal.div_self hP0 hPtop, ENNReal.mul_div_cancel_right hP0 hPtop] at hdiv
    have h2 : ((n + 2 : ℝ≥0∞)) ≤ (C : ℝ≥0∞) := by
      have hmul := mul_le_mul_of_nonneg_right h1 (zero_le : 0 ≤ ((n + 2 : ℝ≥0∞)))
      rwa [one_mul, mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), mul_one] at hmul
    have h3 : (n + 2 : ℝ) ≤ (C : ℝ) := by
      have htoReal := ENNReal.toReal_mono ENNReal.coe_ne_top h2
      rwa [ENNReal.toReal_add (by simp) (by simp), ENNReal.toReal_natCast, ENNReal.toReal_ofNat,
        ENNReal.coe_toReal] at htoReal
    have h4 : (C : ℝ) < (n : ℝ) := (Nat.le_ceil (C : ℝ)).trans_lt (Nat.cast_lt.mpr hn_gt)
    linarith

end Witnesses

end MeasureTheory
