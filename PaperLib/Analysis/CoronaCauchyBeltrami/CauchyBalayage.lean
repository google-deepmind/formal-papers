module

public import PaperLib.Analysis.CoronaCauchyBeltrami.CauchyRegular
public import PaperLib.Analysis.CoronaCauchyBeltrami.CauchyMaximal
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Big-Piece Weak-$(1, 1)$ Transfer via Horizontal Smearing Balayage

This module proves the horizontal smearing balayage theorem
(`Complex.mul_curveArcLengthMeasure_inter_graph_lt_smoothCauchyMaxOp_le`): for any $(1, D)$-ADR
set $\Gamma \subseteq \mathbb{C}$, unit vector $u$, $L_0$-Lipschitz function $\varphi$, scale
$\varepsilon_0 > 0$, and bounded compactly supported integrable $g$, the weak-$(1, 1)$ estimate
for `Complex.smoothCauchyMaxOp` holds on the rotated Lipschitz graph
$G = \{x_0 + u(t + i\varphi(t))\}$ with constant `Complex.cauchyBalayageConst L₀`.
-/

@[expose] public section

open Set Metric MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Complex

/-- Uniform weak-$(1, 1)$ transfer constant for `smoothCauchyMaxOp` restricted to an
$L_0$-Lipschitz graph $G = \{x_0 + u (t + i \varphi(t))\}$. -/
noncomputable def cauchyBalayageConst (L₀ : ℝ≥0) : ℝ :=
  2 * (1 + (L₀ : ℝ)) *
    (lipschitzCauchyMaxWeak1Const L₀ +
      (6 + 20 * (1 + (L₀ : ℝ)) +
        Real.sqrt (10 * (1 + (L₀ : ℝ))) * lipschitzCauchyMaxL2Const L₀))

theorem cauchyBalayageConst_def (L₀ : ℝ≥0) :
    cauchyBalayageConst L₀ =
      2 * (1 + (L₀ : ℝ)) *
        (lipschitzCauchyMaxWeak1Const L₀ +
          (6 + 20 * (1 + (L₀ : ℝ)) +
            Real.sqrt (10 * (1 + (L₀ : ℝ))) * lipschitzCauchyMaxL2Const L₀)) :=
  rfl

theorem cauchyBalayageConst_nonneg (L₀ : ℝ≥0) : 0 ≤ cauchyBalayageConst L₀ := by
  rw [cauchyBalayageConst_def]
  have := lipschitzCauchyMaxWeak1Const_nonneg L₀
  have := lipschitzCauchyMaxL2Const_nonneg L₀
  positivity

/-! ### Private geometry and analytic helpers for horizontal balayage -/

private noncomputable def balayageGraphMap (x₀ u : ℂ) (φ : ℝ → ℝ) (t : ℝ) : ℂ :=
  x₀ + u * lipschitzGraphPt φ t

private noncomputable def balayageGraphSet (x₀ u : ℂ) (φ : ℝ → ℝ) : Set ℂ :=
  (fun w : ℂ ↦ x₀ + u * w) '' Set.range (lipschitzGraphPt φ)

private noncomputable def balayageProj (x₀ u : ℂ) (ζ : ℂ) : ℝ :=
  ((ζ - x₀) * star u).re

private noncomputable def balayageSmearRad (x₀ u : ℂ) (L₀ : ℝ≥0) (φ : ℝ → ℝ) (ε₀ : ℝ)
    (η : ℂ) : ℝ :=
  max (Metric.infDist η (balayageGraphSet x₀ u φ)) (ε₀ / (4 * (1 + (L₀ : ℝ))))

private noncomputable abbrev balayageSmearIcc (x₀ u : ℂ) (L₀ : ℝ≥0) (φ : ℝ → ℝ) (ε₀ : ℝ)
    (η : ℂ) : Set ℝ :=
  Set.Icc (balayageProj x₀ u η - balayageSmearRad x₀ u L₀ φ ε₀ η)
    (balayageProj x₀ u η + balayageSmearRad x₀ u L₀ φ ε₀ η)

private noncomputable def balayageErrorKernel (x₀ u : ℂ) (L₀ : ℝ≥0) (φ : ℝ → ℝ) (ε₀ : ℝ)
    (η : ℂ) (t : ℝ) : ℝ≥0∞ :=
  ⨆ (ε : ℝ) (_ : ε₀ ≤ ε),
    ‖smoothCauchyKernel ε (η - balayageGraphMap x₀ u φ t) -
      ((2 * balayageSmearRad x₀ u L₀ φ ε₀ η)⁻¹ : ℂ) *
        ∫ s in balayageSmearIcc x₀ u L₀ φ ε₀ η,
          smoothCauchyKernel ε (balayageGraphMap x₀ u φ s - balayageGraphMap x₀ u φ t)‖ₑ

private lemma smoothCauchyKernel_unit_mul {u : ℂ} (hu : ‖u‖ = 1) (ε : ℝ) (z : ℂ) :
    smoothCauchyKernel ε (u * z) = star u * smoothCauchyKernel ε z := by
  have hu_inv : u⁻¹ = star u := by
    have h1 : u * star u = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; simp
    exact inv_eq_of_mul_eq_one_right h1
  simp only [smoothCauchyKernel_def, norm_mul, hu, one_mul]
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, hu_inv]
  ring

private lemma rnDeriv_ae_le_of_le_smul {ν : Measure ℝ} [IsFiniteMeasure ν] {C : ℝ≥0∞}
    (hC : C ≠ ∞) (hle : ν ≤ C • (volume : Measure ℝ)) :
    ν.rnDeriv volume ≤ᵐ[volume] fun _ ↦ C := by
  have hac : ν ≪ volume := Measure.AbsolutelyContinuous.mk fun s _ hs ↦
    le_antisymm ((hle s).trans (by simp [hs])) zero_le
  have hmeas : Measurable (ν.rnDeriv volume) := Measure.measurable_rnDeriv ν volume
  rw [Filter.EventuallyLE, ae_iff]
  have hcov : {x : ℝ | ¬ ν.rnDeriv volume x ≤ C} ⊆
      ⋃ (k : ℕ) (n : ℕ),
        {x : ℝ | C + ((k : ℝ≥0∞) + 1)⁻¹ ≤ ν.rnDeriv volume x} ∩ Set.Icc (-(n : ℝ)) n := by
    intro x hx
    simp only [Set.mem_ofPred_eq, not_le] at hx
    obtain ⟨k, hk⟩ : ∃ k : ℕ, C + ((k : ℝ≥0∞) + 1)⁻¹ ≤ ν.rnDeriv volume x := by
      by_cases htop : ν.rnDeriv volume x = ∞
      · exact ⟨0, htop ▸ le_top⟩
      · have hdiff_pos : 0 < (ν.rnDeriv volume x).toReal - C.toReal :=
          sub_pos.mpr ((ENNReal.toReal_lt_toReal hC htop).mpr hx)
        obtain ⟨k, hk⟩ := exists_nat_gt ((ν.rnDeriv volume x).toReal - C.toReal)⁻¹
        refine ⟨k, ?_⟩
        have hk_inv : ((k : ℝ) + 1)⁻¹ ≤ (ν.rnDeriv volume x).toReal - C.toReal := by
          have h1 : ((ν.rnDeriv volume x).toReal - C.toReal)⁻¹ < (k : ℝ) + 1 := by linarith
          exact (inv_le_comm₀ (by positivity) hdiff_pos).mpr h1.le
        have hcast : ((k : ℝ≥0∞) + 1)⁻¹ = ENNReal.ofReal ((k : ℝ) + 1)⁻¹ := by
          rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_add (Nat.cast_nonneg k)
            zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
        rw [hcast, ← ENNReal.ofReal_toReal hC, ← ENNReal.ofReal_toReal htop,
          ← ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by linarith)
    obtain ⟨n, hn⟩ := exists_nat_ge |x|
    exact Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨n, hk, abs_le.mp hn⟩⟩
  refine measure_mono_null hcov (measure_iUnion_null fun k ↦ measure_iUnion_null fun n ↦ ?_)
  set A : Set ℝ :=
    {x : ℝ | C + ((k : ℝ≥0∞) + 1)⁻¹ ≤ ν.rnDeriv volume x} ∩ Set.Icc (-(n : ℝ)) n
  have hA_meas : MeasurableSet A :=
    (measurableSet_le measurable_const hmeas).inter measurableSet_Icc
  have hA_fin : volume A ≠ ∞ :=
    ((measure_mono Set.inter_subset_right).trans_lt
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)).ne
  have h1 : (C + ((k : ℝ≥0∞) + 1)⁻¹) * volume A ≤ C * volume A := by
    calc (C + ((k : ℝ≥0∞) + 1)⁻¹) * volume A
        = ∫⁻ _ in A, C + ((k : ℝ≥0∞) + 1)⁻¹ := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ x in A, ν.rnDeriv volume x := setLIntegral_mono' hA_meas fun x hx ↦ hx.1
      _ = ν A := by
          rw [← withDensity_apply _ hA_meas, Measure.withDensity_rnDeriv_eq ν volume hac]
      _ ≤ (C • volume) A := hle A
      _ = C * volume A := rfl
  rw [add_mul] at h1
  have h2 : ((k : ℝ≥0∞) + 1)⁻¹ * volume A ≤ 0 := by
    have hfin : C * volume A ≠ ∞ := ENNReal.mul_ne_top hC hA_fin
    exact (ENNReal.add_le_add_iff_left hfin).mp (by simpa only [add_zero] using h1)
  have hzero : ((k : ℝ≥0∞) + 1)⁻¹ * volume A = 0 := nonpos_iff_eq_zero.mp h2
  have hk_ne : ((k : ℝ≥0∞) + 1)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr
    (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top k, ENNReal.one_ne_top⟩)
  exact (mul_eq_zero.mp hzero).resolve_left hk_ne

private lemma avg_Icc_eq_unit_interval (F : ℝ → ℂ) (c : ℝ) {r : ℝ} (hr : 0 < r) :
    ((2 * r)⁻¹ : ℂ) * (∫ s in Set.Icc (c - r) (c + r), F s) =
      (2 : ℂ)⁻¹ * (∫ v in Set.Icc (-1 : ℝ) 1, F (c + r * v)) := by
  have hle1 : c - r ≤ c + r := by linarith
  have hle2 : (-1 : ℝ) ≤ 1 := by norm_num
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hle1, ← intervalIntegral.integral_of_le hle2]
  have hsub := intervalIntegral.integral_comp_mul_add (f := F) (a := -1) (b := 1) (c := r)
    hr.ne' c
  have h1 : r * (-1) + c = c - r := by ring
  have h2 : r * 1 + c = c + r := by ring
  rw [h1, h2] at hsub
  have hfun : (fun x : ℝ ↦ F (c + r * x)) = fun x : ℝ ↦ F (r * x + c) := by
    ext x; ring_nf
  rw [hfun, hsub, Complex.real_smul]
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  push_cast
  field_simp [hr_ne]

private lemma balayageGraphMap_mem_graphSet (x₀ u : ℂ) (φ : ℝ → ℝ) (t : ℝ) :
    balayageGraphMap x₀ u φ t ∈ balayageGraphSet x₀ u φ :=
  ⟨lipschitzGraphPt φ t, ⟨t, rfl⟩, rfl⟩

private lemma balayageGraphSet_eq_range (x₀ u : ℂ) (φ : ℝ → ℝ) :
    balayageGraphSet x₀ u φ = Set.range (balayageGraphMap x₀ u φ) := by
  ext z; simp [balayageGraphSet, balayageGraphMap, Set.mem_image, Set.mem_range]

private lemma balayageGraphMap_lipschitz {x₀ u : ℂ} (hu : ‖u‖ = 1) {L₀ : ℝ≥0} {φ : ℝ → ℝ}
    (hφ : LipschitzWith L₀ φ) :
    LipschitzWith (1 + L₀) (balayageGraphMap x₀ u φ) := by
  refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
  rw [NNReal.coe_add, NNReal.coe_one, dist_eq_norm, Real.dist_eq]
  have hsub : balayageGraphMap x₀ u φ s - balayageGraphMap x₀ u φ t =
      u * (lipschitzGraphPt φ s - lipschitzGraphPt φ t) := by
    simp only [balayageGraphMap]; ring
  rw [hsub, norm_mul, hu, one_mul]
  exact norm_lipschitzGraphPt_sub_le hφ s t

private lemma balayageProj_graphMap {x₀ u : ℂ} (hu : ‖u‖ = 1) (φ : ℝ → ℝ) (t : ℝ) :
    balayageProj x₀ u (balayageGraphMap x₀ u φ t) = t := by
  have hustar : u * star u = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; simp
  simp only [balayageProj, balayageGraphMap, add_sub_cancel_left]
  have : u * lipschitzGraphPt φ t * star u = (u * star u) * lipschitzGraphPt φ t := by ring
  rw [this, hustar, one_mul, lipschitzGraphPt_re]

private lemma balayageGraphMap_proj {x₀ u : ℂ} (hu : ‖u‖ = 1) {φ : ℝ → ℝ} {z : ℂ}
    (hz : z ∈ balayageGraphSet x₀ u φ) :
    balayageGraphMap x₀ u φ (balayageProj x₀ u z) = z := by
  rcases hz with ⟨_, ⟨t, rfl⟩, rfl⟩
  exact congrArg (balayageGraphMap x₀ u φ) (balayageProj_graphMap hu φ t)

private lemma balayageProj_sub_le {x₀ u : ℂ} (hu : ‖u‖ = 1) (z₁ z₂ : ℂ) :
    |balayageProj x₀ u z₁ - balayageProj x₀ u z₂| ≤ ‖z₁ - z₂‖ := by
  have hstaru : ‖star u‖ = 1 := by simp [hu]
  have : balayageProj x₀ u z₁ - balayageProj x₀ u z₂ = ((z₁ - z₂) * star u).re := by
    simp only [balayageProj, ← Complex.sub_re, ← sub_mul, sub_sub_sub_cancel_right]
  rw [this]
  calc |((z₁ - z₂) * star u).re| ≤ ‖(z₁ - z₂) * star u‖ := Complex.abs_re_le_norm _
    _ = ‖z₁ - z₂‖ := by rw [norm_mul, hstaru, mul_one]

private lemma isClosed_balayageGraphSet {x₀ u : ℂ} (hu : ‖u‖ = 1) {L₀ : ℝ≥0} {φ : ℝ → ℝ}
    (hφ : LipschitzWith L₀ φ) : IsClosed (balayageGraphSet x₀ u φ) := by
  have hrot_isom : Isometry (fun w : ℂ ↦ x₀ + u * w) := Isometry.of_dist_eq fun w₁ w₂ ↦ by
    simp [dist_eq_norm, ← mul_sub, hu]
  have hcl : IsClosed (Set.range (lipschitzGraphPt φ)) := by
    have heq : Set.range (lipschitzGraphPt φ) = {z : ℂ | z.im = φ z.re} := by
      ext z
      simp only [Set.mem_range, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨t, rfl⟩; simp [lipschitzGraphPt_re, lipschitzGraphPt_im]
      · intro hz
        refine ⟨z.re, ?_⟩
        rw [lipschitzGraphPt_def, ← hz, mul_comm Complex.I]
        exact Complex.re_add_im z
    rw [heq]
    exact isClosed_eq Complex.continuous_im (hφ.continuous.comp Complex.continuous_re)
  exact hrot_isom.isClosedEmbedding.isClosedMap _ hcl

private lemma curveArcLengthMeasure_balayageGraphMap_image_le (Γ : Set ℂ) {x₀ u : ℂ} (hu : ‖u‖ = 1)
    {L₀ : ℝ≥0} {φ : ℝ → ℝ} (hφ : LipschitzWith L₀ φ) (A : Set ℝ) :
    curveArcLengthMeasure Γ (balayageGraphMap x₀ u φ '' A) ≤
      ENNReal.ofReal (1 + (L₀ : ℝ)) * volume A := by
  calc curveArcLengthMeasure Γ (balayageGraphMap x₀ u φ '' A)
      ≤ (μH[1] : Measure ℂ) (balayageGraphMap x₀ u φ '' A) := Measure.restrict_le_self _
    _ ≤ ((1 + L₀ : ℝ≥0) : ℝ≥0∞) ^ (1 : ℝ) * (μH[1] : Measure ℝ) A :=
        (balayageGraphMap_lipschitz hu hφ).hausdorffMeasure_image_le zero_le_one A
    _ = ENNReal.ofReal (1 + (L₀ : ℝ)) * volume A := by
        rw [ENNReal.rpow_one, hausdorffMeasure_real, ← ENNReal.ofReal_coe_nnreal]
        rfl

private lemma continuous_balayageProj (x₀ u : ℂ) : Continuous (balayageProj x₀ u) :=
  Complex.continuous_re.comp ((continuous_id.sub continuous_const).mul continuous_const)

private lemma continuous_balayageSmearRad (x₀ u : ℂ) (L₀ : ℝ≥0) (φ : ℝ → ℝ) (ε₀ : ℝ) :
    Continuous (balayageSmearRad x₀ u L₀ φ ε₀) :=
  (Metric.continuous_infDist_pt (balayageGraphSet x₀ u φ)).max continuous_const

private lemma balayageSmearRad_pos (x₀ u : ℂ) (L₀ : ℝ≥0) (φ : ℝ → ℝ) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (η : ℂ) : 0 < balayageSmearRad x₀ u L₀ φ ε₀ η := by
  have hL : 0 < 1 + (L₀ : ℝ) := by linarith [L₀.coe_nonneg]
  exact lt_of_lt_of_le (by positivity) (le_max_right _ _)

/-! ### Step 1: On-graph Radon–Nikodym projection -/

private lemma balayage_onGraph_projection {D : ℝ} {Γ : Set ℂ}
    (hΓ : IsAhlforsDavidOneRegularSet D Γ) {x₀ u : ℂ} (hu : ‖u‖ = 1) {L₀ : ℝ≥0} {φ : ℝ → ℝ}
    (hφ : LipschitzWith L₀ φ) {ε₀ M R₀ : ℝ} (hε₀ : 0 < ε₀) (hR₀_pos : 0 < R₀)
    {g g_b : ℂ → ℂ} (hg_b_meas : StronglyMeasurable g_b)
    (hg_ae_b : g =ᵐ[curveArcLengthMeasure Γ] g_b)
    (hg_b_M : ∀ η, ‖g_b η‖ ≤ M) (hg_b_supp : ∀ η, R₀ < ‖η‖ → g_b η = 0) :
    ∃ h_G : ℝ → ℂ,
      StronglyMeasurable h_G ∧ Integrable h_G volume ∧ MemLp h_G 2 volume ∧
      (∫⁻ s, ‖h_G s‖ₑ ≤ ∫⁻ η in balayageGraphSet x₀ u φ, ‖g η‖ₑ ∂curveArcLengthMeasure Γ) ∧
      ∀ (ε : ℝ), ε₀ ≤ ε → ∀ t : ℝ,
        smoothCauchyOp Γ ε ((balayageGraphSet x₀ u φ).indicator g) (balayageGraphMap x₀ u φ t) =
          star u * lipschitzCauchyOp φ ε h_G t := by
  let μ := curveArcLengthMeasure Γ
  let γ := balayageGraphMap x₀ u φ
  let G := balayageGraphSet x₀ u φ
  let π := balayageProj x₀ u
  set L₁ : ℝ := 1 + (L₀ : ℝ)
  have hL₁_pos : 0 < L₁ := by linarith [L₀.coe_nonneg]
  have hγ_cont : Continuous γ := (balayageGraphMap_lipschitz hu hφ).continuous
  have hπ_cont : Continuous π := continuous_balayageProj x₀ u
  have hG_meas : MeasurableSet G := (isClosed_balayageGraphSet hu hφ).measurableSet
  set K : Set ℂ := Metric.closedBall (0 : ℂ) R₀
  have hK_meas : MeasurableSet K := isClosed_closedBall.measurableSet
  let μ₀ : Measure ℂ := (μ.restrict G).restrict K
  have hμ₀_fin : μ₀ Set.univ < ⊤ := by
    calc μ₀ Set.univ = μ (K ∩ G) := by
          rw [Measure.restrict_apply_univ, Measure.restrict_apply hK_meas]
      _ ≤ μ K := measure_mono Set.inter_subset_left
      _ < ⊤ := (curveArcLengthMeasure_closedBall_le hΓ 0 hR₀_pos.le).trans_lt ENNReal.ofReal_lt_top
  have : IsFiniteMeasure μ₀ := ⟨hμ₀_fin⟩
  let ν_G : Measure ℝ := Measure.map π μ₀
  have : IsFiniteMeasure ν_G := Measure.isFiniteMeasure_map μ₀ π
  have hν_G_le : ν_G ≤ ENNReal.ofReal L₁ • (volume : Measure ℝ) := by
    refine Measure.le_iff.mpr fun A hA ↦ ?_
    rw [Measure.map_apply hπ_cont.measurable hA, Measure.restrict_apply (hπ_cont.measurable hA),
      Measure.restrict_apply ((hπ_cont.measurable hA).inter hK_meas)]
    have hsub : π ⁻¹' A ∩ K ∩ G ⊆ γ '' A := by
      rintro z ⟨⟨hzA, _⟩, hzG⟩
      exact ⟨π z, hzA, balayageGraphMap_proj hu hzG⟩
    exact (measure_mono hsub).trans (curveArcLengthMeasure_balayageGraphMap_image_le Γ hu hφ A)
  have hν_G_ac : ν_G ≪ volume := Measure.AbsolutelyContinuous.mk fun A _ hA ↦
    le_antisymm ((hν_G_le A).trans (by simp [hA])) zero_le
  have hrn_le : ν_G.rnDeriv volume ≤ᵐ[volume] fun _ ↦ ENNReal.ofReal L₁ :=
    rnDeriv_ae_le_of_le_smul ENNReal.ofReal_ne_top hν_G_le
  let h_G : ℝ → ℂ := fun s ↦ (ν_G.rnDeriv volume s).toReal • g_b (γ s)
  have hh_G_meas : StronglyMeasurable h_G :=
    (Measure.measurable_rnDeriv ν_G volume).ennreal_toReal.stronglyMeasurable.smul
      (hg_b_meas.comp_measurable hγ_cont.measurable)
  set R_G : ℝ := R₀ + ‖x₀‖
  have hR_G_pos : 0 < R_G := by linarith [norm_nonneg x₀]
  have hh_G_dom : ∀ᵐ s ∂volume, ‖h_G s‖ ≤
      (Set.Icc (-R_G) R_G).indicator (fun _ ↦ L₁ * M) s := by
    filter_upwards [hrn_le] with s hs
    by_cases hmem : s ∈ Set.Icc (-R_G) R_G
    · rw [Set.indicator_of_mem hmem]
      simp only [h_G, norm_smul, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      have hto : (ν_G.rnDeriv volume s).toReal ≤ L₁ := ENNReal.toReal_le_of_le_ofReal hL₁_pos.le hs
      exact mul_le_mul hto (hg_b_M _) (norm_nonneg _) hL₁_pos.le
    · rw [Set.indicator_of_notMem hmem]
      have habs : R_G < |s| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hmem
        rcases hmem with h | h
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_nonneg (by linarith)]; linarith
      have hγ_gt : R₀ < ‖γ s‖ := by
        have h1 : |s| ≤ ‖lipschitzGraphPt φ s‖ := by
          simpa [lipschitzGraphPt_re] using Complex.abs_re_le_norm (lipschitzGraphPt φ s)
        have h2 : ‖u * lipschitzGraphPt φ s‖ - ‖x₀‖ ≤ ‖x₀ + u * lipschitzGraphPt φ s‖ := by
          have := norm_sub_norm_le (u * lipschitzGraphPt φ s) (-x₀)
          rw [sub_neg_eq_add, add_comm, norm_neg] at this
          exact this
        have h3 : ‖u * lipschitzGraphPt φ s‖ = ‖lipschitzGraphPt φ s‖ := by
          rw [norm_mul, hu, one_mul]
        change R₀ < ‖x₀ + u * lipschitzGraphPt φ s‖
        linarith
      simp [h_G, hg_b_supp (γ s) hγ_gt]
  have hIcc_ne_top : volume (Set.Icc (-R_G) R_G) ≠ ∞ := by
    rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  have hh_G_int : Integrable h_G volume :=
    ((integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const hIcc_ne_top)).mono' hh_G_meas.aestronglyMeasurable hh_G_dom
  have hh_G_memLp2 : MemLp h_G 2 volume :=
    (memLp_indicator_const 2 measurableSet_Icc.nullMeasurableSet (L₁ * M)
      (Or.inr hIcc_ne_top)).mono' hh_G_meas.aestronglyMeasurable hh_G_dom
  have hG_ae_μ₀ : ∀ᵐ η ∂μ₀, η ∈ G := by
    rw [ae_iff]
    change μ₀ Gᶜ = 0
    have : μ₀ Gᶜ = μ (Gᶜ ∩ K ∩ G) := by
      rw [Measure.restrict_apply hG_meas.compl,
        Measure.restrict_apply (hG_meas.compl.inter hK_meas)]
    rw [this]
    have : Gᶜ ∩ K ∩ G = ∅ := by ext z; simp; tauto
    rw [this, measure_empty]
  have hh_G_L1 : ∫⁻ s, ‖h_G s‖ₑ ≤ ∫⁻ η in G, ‖g η‖ₑ ∂μ := by
    have h1 : ∀ᵐ s ∂volume, ‖h_G s‖ₑ = ν_G.rnDeriv volume s * ‖g_b (γ s)‖ₑ := by
      filter_upwards [Measure.rnDeriv_lt_top ν_G volume] with s hs
      simp only [h_G, eNorm_smul, Real.eNorm_eq_ofReal ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal hs.ne]
    rw [lintegral_congr_ae h1,
      MeasureTheory.lintegral_rnDeriv_mul hν_G_ac (f := fun s ↦ ‖g_b (γ s)‖ₑ)
        (hg_b_meas.comp_measurable hγ_cont.measurable).eNorm.aemeasurable]
    dsimp only [ν_G]
    rw [lintegral_map (f := fun s ↦ ‖g_b (γ s)‖ₑ)
      (hg_b_meas.comp_measurable hγ_cont.measurable).eNorm hπ_cont.measurable]
    have hcongr_μ₀ : ∫⁻ η, ‖g_b (γ (π η))‖ₑ ∂μ₀ = ∫⁻ η, ‖g_b η‖ₑ ∂μ₀ := by
      refine lintegral_congr_ae ?_
      filter_upwards [hG_ae_μ₀] with η hη
      exact congrArg (fun z ↦ ‖g_b z‖ₑ) (balayageGraphMap_proj hu hη)
    rw [hcongr_μ₀]
    calc ∫⁻ η, ‖g_b η‖ₑ ∂μ₀
        = ∫⁻ η in K, ‖g_b η‖ₑ ∂(μ.restrict G) := rfl
      _ ≤ ∫⁻ η in G, ‖g_b η‖ₑ ∂μ := setLIntegral_le_lintegral _ _
      _ = ∫⁻ η in G, ‖g η‖ₑ ∂μ := by
          refine lintegral_congr_ae ?_
          filter_upwards [ae_restrict_of_ae hg_ae_b] with η hη
          rw [hη]
  refine ⟨h_G, hh_G_meas, hh_G_int, hh_G_memLp2, hh_G_L1, fun ε hε₀ε t ↦ ?_⟩
  have hε : 0 < ε := hε₀.trans_le hε₀ε
  have h1 : smoothCauchyOp Γ ε (G.indicator g) (γ t) =
      ∫ η, smoothCauchyKernel ε (η - γ t) * g_b η ∂μ₀ := by
    rw [smoothCauchyOp_def]
    have hcongr1 : ∫ η, smoothCauchyKernel ε (η - γ t) * G.indicator g η ∂μ =
        ∫ η, smoothCauchyKernel ε (η - γ t) * G.indicator g_b η ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hg_ae_b] with η hη
      by_cases hηG : η ∈ G <;> simp [hηG, hη]
    rw [hcongr1]
    have hcongr2 : (fun η ↦ smoothCauchyKernel ε (η - γ t) * G.indicator g_b η) =
        (K ∩ G).indicator (fun η ↦ smoothCauchyKernel ε (η - γ t) * g_b η) := by
      ext η
      by_cases hηG : η ∈ G
      · by_cases hηK : η ∈ K
        · simp [hηG, hηK]
        · have hgt : R₀ < ‖η‖ := by
            simpa [K, Metric.mem_closedBall, dist_zero_right] using hηK
          simp [hηG, hηK, hg_b_supp η hgt]
      · simp [hηG]
    rw [hcongr2, integral_indicator (hK_meas.inter hG_meas), ← Measure.restrict_restrict hK_meas]
  rw [h1]
  have hcongr_γπ : ∫ η, smoothCauchyKernel ε (η - γ t) * g_b η ∂μ₀ =
      ∫ η, smoothCauchyKernel ε (γ (π η) - γ t) * g_b (γ (π η)) ∂μ₀ := by
    refine integral_congr_ae ?_
    filter_upwards [hG_ae_μ₀] with η hη
    exact congrArg (fun z ↦ smoothCauchyKernel ε (z - γ t) * g_b z)
      (balayageGraphMap_proj hu hη).symm
  rw [hcongr_γπ]
  have hF_meas : AEStronglyMeasurable
      (fun s : ℝ ↦ smoothCauchyKernel ε (γ s - γ t) * g_b (γ s)) ν_G :=
    (((continuous_smoothCauchyKernel hε).comp
      (hγ_cont.sub continuous_const)).aestronglyMeasurable.mul
      (hg_b_meas.comp_measurable hγ_cont.measurable).aestronglyMeasurable)
  rw [← integral_map hπ_cont.measurable.aemeasurable hF_meas,
    ← MeasureTheory.integral_rnDeriv_smul hν_G_ac, lipschitzCauchyOp_def, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
  dsimp only
  have hker : smoothCauchyKernel ε (γ s - γ t) =
      star u * smoothCauchyKernel ε (lipschitzGraphPt φ s - lipschitzGraphPt φ t) := by
    have : γ s - γ t = u * (lipschitzGraphPt φ s - lipschitzGraphPt φ t) := by
      simp only [γ, balayageGraphMap]; ring
    rw [this, smoothCauchyKernel_unit_mul hu]
  rw [hker]
  simp only [h_G, Complex.real_smul]
  ring

/-! ### Step 2: Off-graph horizontal smearing and Fubini identity -/

private lemma balayage_offGraph_smearing {D : ℝ} {Γ : Set ℂ}
    (hΓ : IsAhlforsDavidOneRegularSet D Γ) {x₀ u : ℂ} (hu : ‖u‖ = 1) {L₀ : ℝ≥0} {φ : ℝ → ℝ}
    (hφ : LipschitzWith L₀ φ) {ε₀ R₀ : ℝ} (hε₀ : 0 < ε₀) (hR₀_pos : 0 < R₀)
    {g g_b : ℂ → ℂ} (hg_int : Integrable g (curveArcLengthMeasure Γ))
    (hg_b_meas : StronglyMeasurable g_b) (hg_ae_b : g =ᵐ[curveArcLengthMeasure Γ] g_b)
    (hg_b_supp : ∀ η, R₀ < ‖η‖ → g_b η = 0) :
    ∃ h_off : ℝ → ℂ,
      StronglyMeasurable h_off ∧ Integrable h_off volume ∧ MemLp h_off 2 volume ∧
      (∫⁻ s, ‖h_off s‖ₑ ≤ ∫⁻ η in (balayageGraphSet x₀ u φ)ᶜ, ‖g η‖ₑ ∂curveArcLengthMeasure Γ) ∧
      ∀ (ε : ℝ), ε₀ ≤ ε → ∀ t : ℝ,
        star u * lipschitzCauchyOp φ ε h_off t =
          ∫ η, (((2 * balayageSmearRad x₀ u L₀ φ ε₀ η)⁻¹ : ℂ) *
            (∫ s in balayageSmearIcc x₀ u L₀ φ ε₀ η,
              smoothCauchyKernel ε (balayageGraphMap x₀ u φ s - balayageGraphMap x₀ u φ t))) *
            (balayageGraphSet x₀ u φ)ᶜ.indicator g_b η ∂curveArcLengthMeasure Γ := by
  let μ := curveArcLengthMeasure Γ
  have hΓ' : MeasureTheory.IsADRegularSetWith 1 D Γ := isAhlforsDavidOneRegularSet_iff.mp hΓ
  have : SigmaFinite μ := by
    have : IsLocallyFiniteMeasure μ := by
      simpa [μ, curveArcLengthMeasure_def, Nat.cast_one] using hΓ'.isLocallyFiniteMeasure_restrict
    infer_instance
  let γ := balayageGraphMap x₀ u φ
  let G := balayageGraphSet x₀ u φ
  let π := balayageProj x₀ u
  let r_sm := balayageSmearRad x₀ u L₀ φ ε₀
  let I_sm := balayageSmearIcc x₀ u L₀ φ ε₀
  set L₁ : ℝ := 1 + (L₀ : ℝ)
  have hL₁_pos : 0 < L₁ := by linarith [L₀.coe_nonneg]
  have hstaru_norm : ‖star u‖ = 1 := by simp [hu]
  have hγ_cont : Continuous γ := (balayageGraphMap_lipschitz hu hφ).continuous
  have hπ_cont : Continuous π := continuous_balayageProj x₀ u
  have hr_sm_cont : Continuous r_sm := continuous_balayageSmearRad x₀ u L₀ φ ε₀
  have hr_sm_ge_eps : ∀ η, ε₀ / (4 * L₁) ≤ r_sm η := fun η ↦ le_max_right _ _
  have hr_sm_pos : ∀ η, 0 < r_sm η := fun η ↦ balayageSmearRad_pos x₀ u L₀ φ hε₀ η
  have hG_meas : MeasurableSet G := (isClosed_balayageGraphSet hu hφ).measurableSet
  let g_off_b : ℂ → ℂ := Gᶜ.indicator g_b
  have hg_off_b_meas : StronglyMeasurable g_off_b := hg_b_meas.indicator hG_meas.compl
  have hg_off_ae : Gᶜ.indicator g =ᵐ[μ] g_off_b := by
    filter_upwards [hg_ae_b] with η hη
    by_cases h : η ∈ Gᶜ <;> simp [g_off_b, h, hη]
  have hg_off_b_int : Integrable g_off_b μ := (hg_int.indicator hG_meas.compl).congr hg_off_ae
  let h_off : ℝ → ℂ := fun s ↦
    ∫ η, ((2 * r_sm η)⁻¹ : ℂ) * ((I_sm η).indicator (fun _ ↦ (1 : ℂ)) s) * g_off_b η ∂μ
  have hS_sm_meas : MeasurableSet {p : ℝ × ℂ | p.1 ∈ I_sm p.2} := by
    have heq : {p : ℝ × ℂ | p.1 ∈ I_sm p.2} =
        {p : ℝ × ℂ | π p.2 - r_sm p.2 ≤ p.1} ∩ {p : ℝ × ℂ | p.1 ≤ π p.2 + r_sm p.2} := by
      ext p; rfl
    rw [heq]
    exact (isClosed_le ((hπ_cont.comp continuous_snd).sub (hr_sm_cont.comp continuous_snd))
      continuous_fst).measurableSet.inter
      (isClosed_le continuous_fst ((hπ_cont.comp continuous_snd).add
        (hr_sm_cont.comp continuous_snd))).measurableSet
  have hinv_cont : Continuous (fun η : ℂ ↦ ((2 * r_sm η)⁻¹ : ℂ)) :=
    (continuous_const.mul (Complex.continuous_ofReal.comp hr_sm_cont)).inv₀ fun η ↦
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr (hr_sm_pos η).ne')
  have hF_sm_meas : StronglyMeasurable
      (fun p : ℝ × ℂ ↦ ((2 * r_sm p.2)⁻¹ : ℂ) * ((I_sm p.2).indicator (fun _ ↦ (1 : ℂ)) p.1) *
        g_off_b p.2) := by
    have heq : (fun p : ℝ × ℂ ↦
          ((2 * r_sm p.2)⁻¹ : ℂ) * ((I_sm p.2).indicator (fun _ ↦ (1 : ℂ)) p.1) * g_off_b p.2) =
        {p : ℝ × ℂ | p.1 ∈ I_sm p.2}.indicator
          (fun p ↦ ((2 * r_sm p.2)⁻¹ : ℂ) * g_off_b p.2) := by
      ext ⟨s, η⟩; by_cases h : s ∈ I_sm η <;> simp [h]
    rw [heq]
    exact ((hinv_cont.comp continuous_snd).stronglyMeasurable.mul
      (hg_off_b_meas.comp_measurable measurable_snd)).indicator hS_sm_meas
  have hh_off_meas : StronglyMeasurable h_off := hF_sm_meas.integral_prod_right'
  set R_off : ℝ := 2 * R₀ + ‖x₀‖ + ‖γ 0‖ + ε₀ / (4 * L₁)
  have hR_off_pos : 0 < R_off := by
    have : 0 ≤ ‖x₀‖ := norm_nonneg _
    have : 0 ≤ ‖γ 0‖ := norm_nonneg _
    have : 0 < ε₀ / (4 * L₁) := by positivity
    linarith
  have hh_off_supp : ∀ s : ℝ, R_off < |s| → h_off s = 0 := by
    intro s hs
    have hzero : ∀ η : ℂ,
        ((2 * r_sm η)⁻¹ : ℂ) * ((I_sm η).indicator (fun _ ↦ (1 : ℂ)) s) * g_off_b η = 0 := by
      intro η
      by_cases hη : R₀ < ‖η‖
      · have hg0 : g_off_b η = 0 := by
          by_cases hmem : η ∈ Gᶜ <;> simp [g_off_b, hmem, hg_b_supp η hη]
        simp [hg0]
      · push Not at hη
        have hπ_le : |π η| ≤ R₀ + ‖x₀‖ := by
          calc |π η| = |((η - x₀) * star u).re| := rfl
            _ ≤ ‖(η - x₀) * star u‖ := Complex.abs_re_le_norm _
            _ = ‖η - x₀‖ := by rw [norm_mul, hstaru_norm, mul_one]
            _ ≤ ‖η‖ + ‖x₀‖ := norm_sub_le η x₀
            _ ≤ R₀ + ‖x₀‖ := by linarith
        have hdist_le : Metric.infDist η G ≤ R₀ + ‖γ 0‖ := by
          have hmemG : γ 0 ∈ G := balayageGraphMap_mem_graphSet x₀ u φ 0
          calc Metric.infDist η G ≤ dist η (γ 0) := Metric.infDist_le_dist_of_mem hmemG
            _ = ‖η - γ 0‖ := dist_eq_norm _ _
            _ ≤ ‖η‖ + ‖γ 0‖ := norm_sub_le _ _
            _ ≤ R₀ + ‖γ 0‖ := by linarith
        have hr_le : r_sm η ≤ R₀ + ‖γ 0‖ + ε₀ / (4 * L₁) :=
          max_le (by linarith [show 0 < ε₀ / (4 * L₁) by positivity])
            (by linarith [norm_nonneg (γ 0)])
        have hnot : s ∉ I_sm η := by
          intro hmem
          have h1 : |s - π η| ≤ r_sm η := by
            rw [abs_le]; exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
          have h2 : |s| ≤ |s - π η| + |π η| := by
            have := abs_add_le (s - π η) (π η); simpa using this
          linarith
        simp [hnot]
    simp only [h_off, hzero, integral_zero]
  set M_off : ℝ := (2 * L₁ / ε₀) * ∫ η, ‖g_off_b η‖ ∂μ
  have hh_off_bdd : ∀ s : ℝ, ‖h_off s‖ ≤ M_off := by
    intro s
    calc ‖h_off s‖
        ≤ ∫ η, ‖((2 * r_sm η)⁻¹ : ℂ) * ((I_sm η).indicator (fun _ ↦ (1 : ℂ)) s) *
            g_off_b η‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ η, (2 * L₁ / ε₀) * ‖g_off_b η‖ ∂μ := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
            (hg_off_b_int.norm.const_mul _) (Filter.Eventually.of_forall fun η ↦ ?_)
          dsimp only
          rw [norm_mul, norm_mul]
          have hind : ‖(I_sm η).indicator (fun _ ↦ (1 : ℂ)) s‖ ≤ 1 := by
            by_cases h : s ∈ I_sm η <;> simp [h]
          have hr_inv : ‖((2 * r_sm η)⁻¹ : ℂ)‖ ≤ 2 * L₁ / ε₀ := by
            rw [norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real,
              Real.norm_of_nonneg (hr_sm_pos η).le]
            have hhalf : ε₀ / (2 * L₁) = 2 * (ε₀ / (4 * L₁)) := by
              field_simp [hL₁_pos.ne']; ring
            have hge : ε₀ / (2 * L₁) ≤ 2 * r_sm η := by linarith [hr_sm_ge_eps η]
            calc (2 * r_sm η)⁻¹ ≤ (ε₀ / (2 * L₁))⁻¹ := inv_anti₀ (by positivity) hge
              _ = 2 * L₁ / ε₀ := inv_div _ _
          calc ‖((2 * r_sm η)⁻¹ : ℂ)‖ * ‖(I_sm η).indicator (fun _ ↦ (1 : ℂ)) s‖ * ‖g_off_b η‖
              ≤ (2 * L₁ / ε₀) * 1 * ‖g_off_b η‖ :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul hr_inv hind (norm_nonneg _) (by positivity)) (norm_nonneg _)
            _ = (2 * L₁ / ε₀) * ‖g_off_b η‖ := by ring
      _ = M_off := integral_const_mul _ _
  have hh_off_dom : ∀ s : ℝ, ‖h_off s‖ ≤
      (Set.Icc (-R_off) R_off).indicator (fun _ ↦ M_off) s := fun s ↦ by
    by_cases hmem : s ∈ Set.Icc (-R_off) R_off
    · rw [Set.indicator_of_mem hmem]; exact hh_off_bdd s
    · rw [Set.indicator_of_notMem hmem]
      have habs : R_off < |s| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hmem
        rcases hmem with h | h
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_nonneg (by linarith)]; linarith
      simp [hh_off_supp s habs]
  have hIoff_ne_top : volume (Set.Icc (-R_off) R_off) ≠ ∞ := by
    rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  have hh_off_int : Integrable h_off volume :=
    ((integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const hIoff_ne_top)).mono'
      hh_off_meas.aestronglyMeasurable (Filter.Eventually.of_forall hh_off_dom)
  have hh_off_memLp2 : MemLp h_off 2 volume :=
    (memLp_indicator_const 2 measurableSet_Icc.nullMeasurableSet M_off
      (Or.inr hIoff_ne_top)).mono' hh_off_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall hh_off_dom)
  have hh_off_L1 : ∫⁻ s, ‖h_off s‖ₑ ≤ ∫⁻ η in Gᶜ, ‖g η‖ₑ ∂μ := by
    let F_en : ℝ → ℂ → ℝ≥0∞ := fun s η ↦
      ENNReal.ofReal (2 * r_sm η)⁻¹ * ((I_sm η).indicator (fun _ ↦ (1 : ℝ≥0∞)) s) * ‖g_off_b η‖ₑ
    have hF_en_meas : Measurable (Function.uncurry F_en) := by
      have h1 : Measurable (fun p : ℝ × ℂ ↦ ENNReal.ofReal (2 * r_sm p.2)⁻¹ * ‖g_off_b p.2‖ₑ) :=
        ((((continuous_const.mul hr_sm_cont).inv₀ fun η ↦
          (mul_pos two_pos (hr_sm_pos η)).ne').comp continuous_snd).measurable.ennreal_ofReal).mul
          (hg_off_b_meas.comp_measurable measurable_snd).eNorm
      have heq : Function.uncurry F_en =
          {p : ℝ × ℂ | p.1 ∈ I_sm p.2}.indicator
            (fun p ↦ ENNReal.ofReal (2 * r_sm p.2)⁻¹ * ‖g_off_b p.2‖ₑ) := by
        ext ⟨s, η⟩; by_cases h : s ∈ I_sm η <;> simp [F_en, h]
      rw [heq]
      exact h1.indicator hS_sm_meas
    calc ∫⁻ s, ‖h_off s‖ₑ
        ≤ ∫⁻ s, ∫⁻ η, F_en s η ∂μ := by
          refine lintegral_mono fun s ↦ (eNorm_integral_le_lintegral_eNorm _).trans
            (lintegral_mono fun η ↦ ?_)
          rw [eNorm_mul, eNorm_mul]
          have hr_en : ‖((2 * r_sm η)⁻¹ : ℂ)‖ₑ = ENNReal.ofReal (2 * r_sm η)⁻¹ := by
            rw [← ofReal_norm, norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real,
              Real.norm_of_nonneg (hr_sm_pos η).le]
          have hind_en : ‖(I_sm η).indicator (fun _ ↦ (1 : ℂ)) s‖ₑ =
              (I_sm η).indicator (fun _ ↦ (1 : ℝ≥0∞)) s := by
            by_cases h : s ∈ I_sm η <;> simp [h]
          rw [hr_en, hind_en]
      _ = ∫⁻ η, (∫⁻ s, F_en s η) ∂μ := lintegral_lintegral_swap hF_en_meas.aemeasurable
      _ = ∫⁻ η, ‖g_off_b η‖ₑ ∂μ := by
          refine lintegral_congr fun η ↦ ?_
          have hpull : (fun s : ℝ ↦ F_en s η) =
              fun s : ℝ ↦ (ENNReal.ofReal (2 * r_sm η)⁻¹ * ‖g_off_b η‖ₑ) *
                (I_sm η).indicator (fun _ ↦ (1 : ℝ≥0∞)) s := by
            ext s; simp only [F_en]; ring
          rw [hpull, lintegral_const_mul _ (measurable_const.indicator measurableSet_Icc),
            lintegral_indicator measurableSet_Icc, setLIntegral_one, Real.volume_Icc]
          have hlen : π η + r_sm η - (π η - r_sm η) = 2 * r_sm η := by ring
          have h2r_pos : 0 < 2 * r_sm η := mul_pos two_pos (hr_sm_pos η)
          rw [hlen, mul_comm _ (‖g_off_b η‖ₑ), mul_assoc,
            ← ENNReal.ofReal_mul (inv_nonneg.mpr h2r_pos.le),
            inv_mul_cancel₀ h2r_pos.ne', ENNReal.ofReal_one, mul_one]
      _ = ∫⁻ η in Gᶜ, ‖g η‖ₑ ∂μ := by
          rw [← lintegral_indicator hG_meas.compl]
          refine lintegral_congr_ae ?_
          filter_upwards [hg_off_ae] with η hη
          rw [← hη]
          by_cases h : η ∈ Gᶜ <;> simp [h]
  refine ⟨h_off, hh_off_meas, hh_off_int, hh_off_memLp2, hh_off_L1, fun ε hε₀ε t ↦ ?_⟩
  have hε : 0 < ε := hε₀.trans_le hε₀ε
  rw [lipschitzCauchyOp_def, ← integral_const_mul]
  let Φ : ℝ × ℂ → ℂ := fun p ↦
    smoothCauchyKernel ε (γ p.1 - γ t) *
      (((2 * r_sm p.2)⁻¹ : ℂ) * ((I_sm p.2).indicator (fun _ ↦ (1 : ℂ)) p.1) * g_off_b p.2)
  have hΦ_sm : StronglyMeasurable Φ :=
    ((((continuous_smoothCauchyKernel hε).comp (hγ_cont.sub continuous_const)).comp
      continuous_fst).stronglyMeasurable).mul hF_sm_meas
  have hΦ_int : Integrable Φ (volume.prod μ) := by
    rw [integrable_prod_iff' hΦ_sm.aestronglyMeasurable]
    have hΦ_pt : ∀ (η : ℂ) (s : ℝ), ‖Φ (s, η)‖ ≤
        (I_sm η).indicator (fun _ ↦ ε⁻¹ * (2 * r_sm η)⁻¹ * ‖g_off_b η‖) s := fun η s ↦ by
      by_cases hmem : s ∈ I_sm η
      · rw [Set.indicator_of_mem hmem]
        simp only [Φ, Set.indicator_of_mem hmem, mul_one, norm_mul, norm_inv, Complex.norm_ofNat,
          Complex.norm_real, Real.norm_of_nonneg (hr_sm_pos η).le]
        have h2r_pos : 0 < 2 * r_sm η := mul_pos two_pos (hr_sm_pos η)
        calc ‖smoothCauchyKernel ε (γ s - γ t)‖ * ((2 * r_sm η)⁻¹ * ‖g_off_b η‖)
            ≤ ε⁻¹ * ((2 * r_sm η)⁻¹ * ‖g_off_b η‖) :=
              mul_le_mul_of_nonneg_right (norm_smoothCauchyKernel_le_inv_eps hε _)
                (mul_nonneg (inv_nonneg.mpr h2r_pos.le) (norm_nonneg _))
          _ = ε⁻¹ * (2 * r_sm η)⁻¹ * ‖g_off_b η‖ := by ring
      · simp [Φ, hmem]
    constructor
    · refine Filter.Eventually.of_forall fun η ↦ ?_
      have hI_fin : volume (I_sm η) ≠ ∞ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
      have hdom : Integrable ((I_sm η).indicator (fun _ ↦ ε⁻¹ * (2 * r_sm η)⁻¹ * ‖g_off_b η‖))
          volume := (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const hI_fin)
      exact hdom.mono'
        (hΦ_sm.comp_measurable (measurable_id.prodMk measurable_const)).aestronglyMeasurable
        (Filter.Eventually.of_forall (hΦ_pt η))
    · refine (hg_off_b_int.norm.const_mul ε⁻¹).mono'
        hΦ_sm.norm.integral_prod_left'.aestronglyMeasurable
        (Filter.Eventually.of_forall fun η ↦ ?_)
      have hI_fin : volume (I_sm η) ≠ ∞ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      calc ∫ s, ‖Φ (s, η)‖
          ≤ ∫ s, (I_sm η).indicator (fun _ ↦ ε⁻¹ * (2 * r_sm η)⁻¹ * ‖g_off_b η‖) s :=
            integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
              ((integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const hI_fin))
              (Filter.Eventually.of_forall (hΦ_pt η))
        _ = (volume (I_sm η)).toReal * (ε⁻¹ * (2 * r_sm η)⁻¹ * ‖g_off_b η‖) := by
            rw [integral_indicator_const _ measurableSet_Icc, smul_eq_mul, Measure.real]
        _ = ε⁻¹ * ‖g_off_b η‖ := by
            rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith [hr_sm_pos η])]
            have hlen : π η + r_sm η - (π η - r_sm η) = 2 * r_sm η := by ring
            rw [hlen]
            have hne : 2 * r_sm η ≠ 0 := (mul_pos two_pos (hr_sm_pos η)).ne'
            field_simp [hne, (hr_sm_pos η).ne']
  have hpull : (fun s : ℝ ↦
        star u * (smoothCauchyKernel ε (lipschitzGraphPt φ s - lipschitzGraphPt φ t) * h_off s)) =
      fun s : ℝ ↦ ∫ η, Φ (s, η) ∂μ := by
    ext s
    have hker : star u * smoothCauchyKernel ε (lipschitzGraphPt φ s - lipschitzGraphPt φ t) =
        smoothCauchyKernel ε (γ s - γ t) := by
      have : γ s - γ t = u * (lipschitzGraphPt φ s - lipschitzGraphPt φ t) := by
        simp only [γ, balayageGraphMap]; ring
      rw [this, smoothCauchyKernel_unit_mul hu]
    rw [← mul_assoc, hker, ← integral_const_mul]
  rw [hpull, MeasureTheory.integral_integral_swap hΦ_int]
  refine integral_congr_ae (Filter.Eventually.of_forall fun η ↦ ?_)
  dsimp only
  have hinner : (fun s : ℝ ↦ Φ (s, η)) =
      (I_sm η).indicator (fun s ↦ smoothCauchyKernel ε (γ s - γ t) *
        (((2 * r_sm η)⁻¹ : ℂ) * g_off_b η)) := by
    ext s; by_cases h : s ∈ I_sm η <;> simp [Φ, h, mul_assoc]
  rw [hinner, integral_indicator measurableSet_Icc, integral_mul_const]
  ring

/-! ### Step 3: Balayage error kernel measurability and uniform $L^1$ bound -/

private lemma balayage_errorKernel_measurable {x₀ u : ℂ} (hu : ‖u‖ = 1) {L₀ : ℝ≥0} {φ : ℝ → ℝ}
    (hφ : LipschitzWith L₀ φ) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    Measurable (fun p : ℂ × ℝ ↦ balayageErrorKernel x₀ u L₀ φ ε₀ p.1 p.2) := by
  let γ := balayageGraphMap x₀ u φ
  let π := balayageProj x₀ u
  let r_sm := balayageSmearRad x₀ u L₀ φ ε₀
  have hγ_cont : Continuous γ := (balayageGraphMap_lipschitz hu hφ).continuous
  have hπ_cont : Continuous π := continuous_balayageProj x₀ u
  have hr_sm_cont : Continuous r_sm := continuous_balayageSmearRad x₀ u L₀ φ ε₀
  have heq : (fun p : ℂ × ℝ ↦ balayageErrorKernel x₀ u L₀ φ ε₀ p.1 p.2) =
      fun p : ℂ × ℝ ↦ ⨆ ε : {ε : ℝ // ε₀ ≤ ε},
        ‖smoothCauchyKernel ε.val (p.1 - γ p.2) -
          (2 : ℂ)⁻¹ * ∫ v in Set.Icc (-1 : ℝ) 1,
            smoothCauchyKernel ε.val (γ (π p.1 + r_sm p.1 * v) - γ p.2)‖ₑ := by
    ext ⟨η, t⟩
    simp only [balayageErrorKernel, iSup_subtype']
    refine iSup_congr fun ε ↦ ?_
    rw [avg_Icc_eq_unit_interval (fun s ↦ smoothCauchyKernel ε.val (γ s - γ t)) (π η)
      (balayageSmearRad_pos x₀ u L₀ φ hε₀ η)]
  rw [heq]
  refine (lowerSemicontinuous_iSup fun ε ↦ ?_).measurable
  have hε : 0 < ε.val := hε₀.trans_le ε.property
  have hcont_int : Continuous (fun p : ℂ × ℝ ↦
      ∫ v in Set.Icc (-1 : ℝ) 1,
        smoothCauchyKernel ε.val (γ (π p.1 + r_sm p.1 * v) - γ p.2)) := by
    refine MeasureTheory.continuous_of_dominated (bound := fun _ ↦ ε.val⁻¹) ?_ ?_
      (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)) ?_
    · intro p
      exact ((continuous_smoothCauchyKernel hε).comp ((hγ_cont.comp (continuous_const.add
        (continuous_const.mul continuous_id))).sub continuous_const)).aestronglyMeasurable
    · intro p
      exact Filter.Eventually.of_forall fun v ↦ norm_smoothCauchyKernel_le_inv_eps hε _
    · refine Filter.Eventually.of_forall fun v ↦ ?_
      exact (continuous_smoothCauchyKernel hε).comp ((hγ_cont.comp
        ((hπ_cont.comp continuous_fst).add ((hr_sm_cont.comp continuous_fst).mul
          continuous_const))).sub (hγ_cont.comp continuous_snd))
  have hcont : Continuous (fun p : ℂ × ℝ ↦
      smoothCauchyKernel ε.val (p.1 - γ p.2) -
        (2 : ℂ)⁻¹ * ∫ v in Set.Icc (-1 : ℝ) 1,
          smoothCauchyKernel ε.val (γ (π p.1 + r_sm p.1 * v) - γ p.2)) :=
    ((continuous_smoothCauchyKernel hε).comp (continuous_fst.sub
      (hγ_cont.comp continuous_snd))).sub (continuous_const.mul hcont_int)
  exact (continuous_eNorm.comp hcont).lowerSemicontinuous

private lemma balayage_errorKernel_measurable_swap {x₀ u : ℂ} (hu : ‖u‖ = 1) {L₀ : ℝ≥0}
    {φ : ℝ → ℝ} (hφ : LipschitzWith L₀ φ) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    Measurable (fun p : ℝ × ℂ ↦ balayageErrorKernel x₀ u L₀ φ ε₀ p.2 p.1) := by
  have hcomp : (fun p : ℝ × ℂ ↦ balayageErrorKernel x₀ u L₀ φ ε₀ p.2 p.1) =
      (fun p : ℂ × ℝ ↦ balayageErrorKernel x₀ u L₀ φ ε₀ p.1 p.2) ∘ Prod.swap := by
    ext ⟨t, η⟩; rfl
  rw [hcomp]
  exact (balayage_errorKernel_measurable hu hφ hε₀).comp measurable_swap

private lemma balayage_errorKernel_lintegral_le {x₀ u : ℂ} (hu : ‖u‖ = 1) {L₀ : ℝ≥0} {φ : ℝ → ℝ}
    (hφ : LipschitzWith L₀ φ) {ε₀ : ℝ} (hε₀ : 0 < ε₀) (η : ℂ) :
    ∫⁻ t : ℝ, balayageErrorKernel x₀ u L₀ φ ε₀ η t ≤
      ENNReal.ofReal (6 + 20 * (1 + (L₀ : ℝ)) +
        Real.sqrt (10 * (1 + (L₀ : ℝ))) * lipschitzCauchyMaxL2Const L₀) := by
  let γ := balayageGraphMap x₀ u φ
  let G := balayageGraphSet x₀ u φ
  let π := balayageProj x₀ u
  set L₁ : ℝ := 1 + (L₀ : ℝ)
  have hL₁_ge : 1 ≤ L₁ := by linarith [L₀.coe_nonneg]
  have hL₁_pos : 0 < L₁ := by linarith
  have hstaru_norm : ‖star u‖ = 1 := by simp [hu]
  have hγ_lip : LipschitzWith (1 + L₀) γ := balayageGraphMap_lipschitz hu hφ
  have hγ_cont : Continuous γ := hγ_lip.continuous
  set r := balayageSmearRad x₀ u L₀ φ ε₀ η
  have hr_pos : 0 < r := balayageSmearRad_pos x₀ u L₀ φ hε₀ η
  let I_η : Set ℝ := Set.Icc (π η - r) (π η + r)
  set J : Set ℝ := Metric.ball (π η) (10 * L₁ * r)
  have hJ_meas : MeasurableSet J := isOpen_ball.measurableSet
  rw [← lintegral_add_compl _ hJ_meas]
  have hnear_pt : ∀ t : ℝ, balayageErrorKernel x₀ u L₀ φ ε₀ η t ≤
      ENNReal.ofReal r⁻¹ +
        ENNReal.ofReal (2 * r)⁻¹ *
          lipschitzCauchyMaxOp φ ε₀ (I_η.indicator (fun _ ↦ (1 : ℂ))) t := by
    intro t
    refine iSup₂_le fun ε hε₀ε ↦ ?_
    have hε : 0 < ε := hε₀.trans_le hε₀ε
    have h1 : ‖smoothCauchyKernel ε (η - γ t)‖ₑ ≤ ENNReal.ofReal r⁻¹ := by
      rw [← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      by_cases hcase : Metric.infDist η G ≤ ε₀ / (4 * L₁)
      · have hr_eq : r = ε₀ / (4 * L₁) := max_eq_right hcase
        have hle : r ≤ ε := by
          have : ε₀ / (4 * L₁) ≤ ε₀ := div_le_self hε₀.le (by linarith)
          linarith
        exact (norm_smoothCauchyKernel_le_inv_eps hε _).trans (inv_anti₀ hr_pos hle)
      · push Not at hcase
        have hr_eq : r = Metric.infDist η G := max_eq_left hcase.le
        have hdist : r ≤ ‖η - γ t‖ := by
          rw [hr_eq, ← dist_eq_norm]
          exact Metric.infDist_le_dist_of_mem (balayageGraphMap_mem_graphSet x₀ u φ t)
        exact (norm_smoothCauchyKernel_le_inv ε _).trans (inv_anti₀ hr_pos hdist)
    have h2 : ‖((2 * r)⁻¹ : ℂ) * ∫ s in I_η, smoothCauchyKernel ε (γ s - γ t)‖ₑ ≤
        ENNReal.ofReal (2 * r)⁻¹ *
          lipschitzCauchyMaxOp φ ε₀ (I_η.indicator (fun _ ↦ (1 : ℂ))) t := by
      have hrew : ∫ s in I_η, smoothCauchyKernel ε (γ s - γ t) =
          star u * lipschitzCauchyOp φ ε (I_η.indicator (fun _ ↦ (1 : ℂ))) t := by
        rw [lipschitzCauchyOp_def, ← integral_const_mul, ← integral_indicator measurableSet_Icc]
        refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
        have hker : smoothCauchyKernel ε (γ s - γ t) =
            star u * smoothCauchyKernel ε (lipschitzGraphPt φ s - lipschitzGraphPt φ t) := by
          have : γ s - γ t = u * (lipschitzGraphPt φ s - lipschitzGraphPt φ t) := by
            simp only [γ, balayageGraphMap]; ring
          rw [this, smoothCauchyKernel_unit_mul hu]
        by_cases hmem : s ∈ Set.Icc (π η - r) (π η + r)
        · simp [I_η, hmem, hker]
        · simp [I_η, hmem]
      rw [hrew, eNorm_mul, eNorm_mul]
      have hst : ‖star u‖ₑ = 1 := by rw [← ofReal_norm, hstaru_norm, ENNReal.ofReal_one]
      have hrc : ‖((2 * r)⁻¹ : ℂ)‖ₑ = ENNReal.ofReal (2 * r)⁻¹ := by
        rw [← ofReal_norm, norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg hr_pos.le]
      rw [hst, one_mul, hrc]
      exact mul_le_mul_right (enorm_lipschitzCauchyOp_le_lipschitzCauchyMaxOp φ hε₀ε _ t) _
    calc ‖smoothCauchyKernel ε (η - γ t) -
            ((2 * r)⁻¹ : ℂ) * ∫ s in I_η, smoothCauchyKernel ε (γ s - γ t)‖ₑ
        ≤ ‖smoothCauchyKernel ε (η - γ t)‖ₑ +
            ‖((2 * r)⁻¹ : ℂ) * ∫ s in I_η, smoothCauchyKernel ε (γ s - γ t)‖ₑ :=
          eNorm_sub_le
      _ ≤ ENNReal.ofReal r⁻¹ +
            ENNReal.ofReal (2 * r)⁻¹ *
              lipschitzCauchyMaxOp φ ε₀ (I_η.indicator (fun _ ↦ (1 : ℂ))) t :=
          add_le_add h1 h2
  have hnear : ∫⁻ t in J, balayageErrorKernel x₀ u L₀ φ ε₀ η t ≤
      ENNReal.ofReal (20 * L₁ + Real.sqrt (10 * L₁) * lipschitzCauchyMaxL2Const L₀) := by
    have hI_fin : volume I_η ≠ ∞ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
    have hind_mem : MemLp (I_η.indicator (fun _ ↦ (1 : ℂ))) 2 volume :=
      memLp_indicator_const 2 measurableSet_Icc.nullMeasurableSet 1 (Or.inr hI_fin)
    have hind_norm : eLpNorm (I_η.indicator (fun _ ↦ (1 : ℂ))) 2 volume =
        ENNReal.ofReal (Real.sqrt (2 * r)) := by
      rw [eLpNorm_indicator_const measurableSet_Icc.nullMeasurableSet (by norm_num) (by norm_num),
        eNorm_one, one_mul, ENNReal.toReal_ofNat, Real.volume_Icc]
      have hlen : π η + r - (π η - r) = 2 * r := by ring
      rw [hlen, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← Real.sqrt_eq_rpow]
    have hcs : ∫⁻ t in J, lipschitzCauchyMaxOp φ ε₀ (I_η.indicator (fun _ ↦ (1 : ℂ))) t ≤
        ENNReal.ofReal (Real.sqrt (20 * L₁ * r)) *
          eLpNorm (lipschitzCauchyMaxOp φ ε₀ (I_η.indicator (fun _ ↦ (1 : ℂ)))) 2 volume := by
      have hmeas_max := measurable_lipschitzCauchyMaxOp hφ hε₀ hind_mem
      have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ := volume)
        (f := J.indicator (fun _ ↦ (1 : ℝ≥0∞)))
        (p := 2) (q := 2) (Real.HolderConjugate.two_two)
        (measurable_const.indicator hJ_meas).aemeasurable hmeas_max.aemeasurable
      have hlhs : ∫⁻ t in J, lipschitzCauchyMaxOp φ ε₀ (I_η.indicator (fun _ ↦ (1 : ℂ))) t =
          ∫⁻ t, J.indicator (fun _ ↦ (1 : ℝ≥0∞)) t *
            lipschitzCauchyMaxOp φ ε₀ (I_η.indicator (fun _ ↦ (1 : ℂ))) t := by
        rw [← lintegral_indicator hJ_meas]
        refine lintegral_congr fun t ↦ ?_
        by_cases ht : t ∈ J <;> simp [ht]
      rw [hlhs]
      refine hhold.trans_eq ?_
      congr 1
      · have hind_sq : ∀ t : ℝ, J.indicator (fun _ ↦ (1 : ℝ≥0∞)) t ^ (2 : ℝ) =
            J.indicator (fun _ ↦ (1 : ℝ≥0∞)) t := fun t ↦ by
          by_cases ht : t ∈ J <;> simp [ht]
        simp_rw [hind_sq]
        rw [lintegral_indicator hJ_meas, setLIntegral_one, Real.volume_ball,
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← Real.sqrt_eq_rpow]
        congr 2; ring
      · rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
          hmeas_max.aestronglyMeasurable, ENNReal.toReal_ofNat]
        simp_rw [eNorm_eq_self]
    have hterm1 : ∫⁻ _ in J, ENNReal.ofReal r⁻¹ = ENNReal.ofReal (20 * L₁) := by
      rw [setLIntegral_const, Real.volume_ball, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; field_simp [hr_pos.ne']; ring
    have hterm2 : ENNReal.ofReal (2 * r)⁻¹ *
        ∫⁻ t in J, lipschitzCauchyMaxOp φ ε₀ (I_η.indicator (fun _ ↦ (1 : ℂ))) t ≤
        ENNReal.ofReal (Real.sqrt (10 * L₁) * lipschitzCauchyMaxL2Const L₀) := by
      calc ENNReal.ofReal (2 * r)⁻¹ *
            ∫⁻ t in J, lipschitzCauchyMaxOp φ ε₀ (I_η.indicator (fun _ ↦ (1 : ℂ))) t
          ≤ ENNReal.ofReal (2 * r)⁻¹ * (ENNReal.ofReal (Real.sqrt (20 * L₁ * r)) *
              (ENNReal.ofReal (lipschitzCauchyMaxL2Const L₀) *
                ENNReal.ofReal (Real.sqrt (2 * r)))) := by
            refine mul_le_mul_right (hcs.trans (mul_le_mul_right ?_ _)) _
            rw [← hind_norm]
            exact eLpNorm_lipschitzCauchyMaxOp_le hφ hε₀ hind_mem
        _ = ENNReal.ofReal (Real.sqrt (10 * L₁) * lipschitzCauchyMaxL2Const L₀) := by
            have hM2_nn := lipschitzCauchyMaxL2Const_nonneg L₀
            rw [← ENNReal.ofReal_mul hM2_nn, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            have hsq : Real.sqrt (20 * L₁ * r) * Real.sqrt (2 * r) =
                Real.sqrt (10 * L₁) * (2 * r) := by
              rw [← Real.sqrt_mul (by positivity),
                show 20 * L₁ * r * (2 * r) = (10 * L₁) * (2 * r) ^ 2 by ring,
                Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
            have h2r_ne : 2 * r ≠ 0 := (mul_pos two_pos hr_pos).ne'
            calc (2 * r)⁻¹ * (Real.sqrt (20 * L₁ * r) *
                    (lipschitzCauchyMaxL2Const L₀ * Real.sqrt (2 * r)))
                = (2 * r)⁻¹ * ((Real.sqrt (20 * L₁ * r) * Real.sqrt (2 * r)) *
                    lipschitzCauchyMaxL2Const L₀) := by ring
              _ = (2 * r)⁻¹ * ((Real.sqrt (10 * L₁) * (2 * r)) *
                    lipschitzCauchyMaxL2Const L₀) := by rw [hsq]
              _ = Real.sqrt (10 * L₁) * lipschitzCauchyMaxL2Const L₀ := by
                  field_simp [h2r_ne]
    calc ∫⁻ t in J, balayageErrorKernel x₀ u L₀ φ ε₀ η t
        ≤ ∫⁻ t in J, (ENNReal.ofReal r⁻¹ +
            ENNReal.ofReal (2 * r)⁻¹ *
              lipschitzCauchyMaxOp φ ε₀ (I_η.indicator (fun _ ↦ (1 : ℂ))) t) :=
          setLIntegral_mono' hJ_meas fun t _ ↦ hnear_pt t
      _ = (∫⁻ _ in J, ENNReal.ofReal r⁻¹) +
            ENNReal.ofReal (2 * r)⁻¹ *
              ∫⁻ t in J, lipschitzCauchyMaxOp φ ε₀ (I_η.indicator (fun _ ↦ (1 : ℂ))) t := by
          rw [lintegral_add_left measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal (20 * L₁) +
            ENNReal.ofReal (Real.sqrt (10 * L₁) * lipschitzCauchyMaxL2Const L₀) := by
          rw [hterm1]; exact add_le_add le_rfl hterm2
      _ = ENNReal.ofReal (20 * L₁ + Real.sqrt (10 * L₁) * lipschitzCauchyMaxL2Const L₀) := by
          rw [← ENNReal.ofReal_add (by positivity)
            (mul_nonneg (Real.sqrt_nonneg _) (lipschitzCauchyMaxL2Const_nonneg L₀))]
  have hfar_pt : ∀ t ∈ Jᶜ,
      balayageErrorKernel x₀ u L₀ φ ε₀ η t ≤ ENNReal.ofReal (30 * L₁ * r / |t - π η| ^ 2) := by
    intro t ht
    have hdist_t : 10 * L₁ * r ≤ |t - π η| := by
      simpa [J, Metric.mem_ball, Real.dist_eq] using ht
    have hinf_le_r : Metric.infDist η G ≤ r := le_max_left _ _
    have hlt_inf : Metric.infDist η G < 2 * r := by linarith
    have hG_ne : G.Nonempty := ⟨γ 0, balayageGraphMap_mem_graphSet x₀ u φ 0⟩
    obtain ⟨zstar, hzstarG, hzstar_lt⟩ := (Metric.infDist_lt_iff hG_ne).mp hlt_inf
    have hzstar_rng : zstar ∈ Set.range γ := (balayageGraphSet_eq_range x₀ u φ) ▸ hzstarG
    obtain ⟨tstar, rfl⟩ := hzstar_rng
    have hts_diff : |tstar - π η| < 2 * r := by
      have h1 := balayageProj_sub_le (x₀ := x₀) hu (γ tstar) η
      rw [balayageProj_graphMap hu, norm_sub_rev, ← dist_eq_norm] at h1
      exact h1.trans_lt hzstar_lt
    have hs_dist : ∀ s ∈ I_η, ‖γ s - η‖ ≤ 5 * L₁ * r := by
      intro s hs
      have hs_pi : |s - π η| ≤ r := by
        rw [abs_le]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hs_ts : |s - tstar| ≤ 3 * r := by
        have := abs_sub_le s (π η) tstar
        rw [abs_sub_comm (π η) tstar] at this
        linarith
      have hγ_diff : ‖γ s - γ tstar‖ ≤ 3 * L₁ * r := by
        have h1 := hγ_lip.dist_le_mul s tstar
        rw [NNReal.coe_add, NNReal.coe_one, dist_eq_norm, Real.dist_eq] at h1
        exact h1.trans (by nlinarith)
      calc ‖γ s - η‖ ≤ ‖γ s - γ tstar‖ + ‖γ tstar - η‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ 3 * L₁ * r + 2 * r := by
            have hzstar_norm : ‖γ tstar - η‖ ≤ 2 * r := by
              rw [norm_sub_rev, ← dist_eq_norm]; exact hzstar_lt.le
            exact add_le_add hγ_diff hzstar_norm
        _ ≤ 5 * L₁ * r := by nlinarith
    refine iSup₂_le fun ε hε₀ε ↦ ?_
    have hε : 0 < ε := hε₀.trans_le hε₀ε
    have havg_sub : smoothCauchyKernel ε (η - γ t) -
          ((2 * r)⁻¹ : ℂ) * ∫ s in I_η, smoothCauchyKernel ε (γ s - γ t) =
        ((2 * r)⁻¹ : ℂ) * ∫ s in I_η,
          (smoothCauchyKernel ε (η - γ t) - smoothCauchyKernel ε (γ s - γ t)) := by
      have hconst : ∫ _s in I_η, smoothCauchyKernel ε (η - γ t) =
          ((2 * r : ℝ) : ℂ) * smoothCauchyKernel ε (η - γ t) := by
        rw [setIntegral_const, Measure.real, Real.volume_Icc,
          ENNReal.toReal_ofReal (by linarith), Complex.real_smul]
        congr 2; ring
      have hint_ker : IntegrableOn (fun s ↦ smoothCauchyKernel ε (γ s - γ t)) I_η volume :=
        ((continuous_smoothCauchyKernel hε).comp
          (hγ_cont.sub continuous_const)).continuousOn.integrableOn_Icc
      rw [integral_sub (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
        hint_ker, hconst, mul_sub, ← mul_assoc]
      have h2r_ne : ((2 * r : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (mul_pos two_pos hr_pos).ne'
      push_cast at h2r_ne ⊢
      rw [inv_mul_cancel₀ h2r_ne, one_mul]
    rw [havg_sub, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [norm_mul, norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg hr_pos.le]
    have hpt_bd : ∀ s ∈ I_η,
        ‖smoothCauchyKernel ε (η - γ t) - smoothCauchyKernel ε (γ s - γ t)‖ ≤
          30 * L₁ * r / |t - π η| ^ 2 := by
      intro s hs
      have hlow : |t - π η| ≤ ‖η - γ t‖ := by
        have := balayageProj_sub_le (x₀ := x₀) hu η (γ t)
        rw [balayageProj_graphMap hu, abs_sub_comm] at this
        exact this
      have h2le : 2 * ‖(η - γ t) - (γ s - γ t)‖ ≤ ‖η - γ t‖ := by
        rw [sub_sub_sub_cancel_right, norm_sub_rev]
        linarith [hs_dist s hs]
      have hker_sub := norm_smoothCauchyKernel_sub_le hε h2le
      rw [sub_sub_sub_cancel_right, norm_sub_rev η (γ s)] at hker_sub
      have ht_pos : 0 < |t - π η| := by linarith [show 0 < 10 * L₁ * r by positivity]
      calc ‖smoothCauchyKernel ε (η - γ t) - smoothCauchyKernel ε (γ s - γ t)‖
          ≤ 6 * ‖γ s - η‖ / ‖η - γ t‖ ^ 2 := hker_sub
        _ ≤ 6 * (5 * L₁ * r) / |t - π η| ^ 2 := by
            refine div_le_div₀ (by positivity) (by linarith [hs_dist s hs])
              (sq_pos_of_pos ht_pos) (pow_le_pow_left₀ ht_pos.le hlow 2)
        _ = 30 * L₁ * r / |t - π η| ^ 2 := by ring
    have hint_sub : IntegrableOn
        (fun s ↦ smoothCauchyKernel ε (η - γ t) - smoothCauchyKernel ε (γ s - γ t))
        I_η volume :=
      (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).sub
        ((continuous_smoothCauchyKernel hε).comp
          (hγ_cont.sub continuous_const)).continuousOn.integrableOn_Icc
    have hint_norm : ‖∫ s in I_η,
          (smoothCauchyKernel ε (η - γ t) - smoothCauchyKernel ε (γ s - γ t))‖ ≤
        (2 * r) * (30 * L₁ * r / |t - π η| ^ 2) := by
      calc ‖∫ s in I_η, (smoothCauchyKernel ε (η - γ t) - smoothCauchyKernel ε (γ s - γ t))‖
          ≤ ∫ s in I_η, ‖smoothCauchyKernel ε (η - γ t) - smoothCauchyKernel ε (γ s - γ t)‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _s in I_η, (30 * L₁ * r / |t - π η| ^ 2) :=
            setIntegral_mono_on hint_sub.norm
              (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
              measurableSet_Icc hpt_bd
        _ = (2 * r) * (30 * L₁ * r / |t - π η| ^ 2) := by
            rw [setIntegral_const, Measure.real, Real.volume_Icc,
              ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
            congr 1; ring
    calc (2 * r)⁻¹ * ‖∫ s in I_η,
            (smoothCauchyKernel ε (η - γ t) - smoothCauchyKernel ε (γ s - γ t))‖
        ≤ (2 * r)⁻¹ * ((2 * r) * (30 * L₁ * r / |t - π η| ^ 2)) :=
          mul_le_mul_of_nonneg_left hint_norm (by positivity)
      _ = 30 * L₁ * r / |t - π η| ^ 2 := by
          rw [← mul_assoc, inv_mul_cancel₀ (mul_pos two_pos hr_pos).ne', one_mul]
  have hfar : ∫⁻ t in Jᶜ, balayageErrorKernel x₀ u L₀ φ ε₀ η t ≤ ENNReal.ofReal 6 := by
    set c : ℝ := 10 * L₁ * r
    have hc_pos : 0 < c := by positivity
    have hJc_split : Jᶜ = Set.Iic (π η - c) ∪ Set.Ici (π η + c) := by
      ext t
      simp only [J, Set.mem_compl_iff, Metric.mem_ball, Real.dist_eq, not_lt, Set.mem_union,
        Set.mem_Iic, Set.mem_Ici, le_abs]
      constructor
      · rintro (h | h)
        · exact Or.inr (by linarith)
        · exact Or.inl (by linarith)
      · rintro (h | h)
        · exact Or.inr (by linarith)
        · exact Or.inl (by linarith)
    have hint_side : ∫⁻ u in Set.Ioi c, ENNReal.ofReal (u ^ 2)⁻¹ = ENNReal.ofReal c⁻¹ :=
      lintegral_inv_sq_Ioi hc_pos
    have hright : ∫⁻ t in Set.Ici (π η + c), ENNReal.ofReal (|t - π η| ^ 2)⁻¹ =
        ENNReal.ofReal c⁻¹ := by
      have hae : (Set.Ici (π η + c) : Set ℝ) =ᵐ[volume] Set.Ioi (π η + c) := Ioi_ae_eq_Ici.symm
      rw [setLIntegral_congr hae]
      have hcomp : ∫⁻ t in Set.Ioi (π η + c), ENNReal.ofReal (|t - π η| ^ 2)⁻¹ =
          ∫⁻ u in Set.Ioi c, ENNReal.ofReal (u ^ 2)⁻¹ := by
        have hpre : (fun u : ℝ ↦ u + π η) ⁻¹' Set.Ioi (π η + c) = Set.Ioi c := by
          ext u; simp only [Set.mem_preimage, Set.mem_Ioi]; constructor <;> intro h <;> linarith
        rw [← (measurePreserving_add_right volume (π η)).setLIntegral_comp_preimage_emb
          (measurableEmbedding_addRight (π η)), hpre]
        refine setLIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
        rw [add_sub_cancel_right, sq_abs]
      rw [hcomp, hint_side]
    have hleft : ∫⁻ t in Set.Iic (π η - c), ENNReal.ofReal (|t - π η| ^ 2)⁻¹ =
        ENNReal.ofReal c⁻¹ := by
      have hae : (Set.Iic (π η - c) : Set ℝ) =ᵐ[volume] Set.Iio (π η - c) := Iio_ae_eq_Iic.symm
      rw [setLIntegral_congr hae]
      have hcomp : ∫⁻ t in Set.Iio (π η - c), ENNReal.ofReal (|t - π η| ^ 2)⁻¹ =
          ∫⁻ u in Set.Ioi c, ENNReal.ofReal (u ^ 2)⁻¹ := by
        have hpre : (fun u : ℝ ↦ π η - u) ⁻¹' Set.Iio (π η - c) = Set.Ioi c := by
          ext u; simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_Ioi]
          constructor <;> intro h <;> linarith
        have hmp : MeasurePreserving (fun u : ℝ ↦ π η - u) volume volume := by
          convert (measurePreserving_add_left (volume : Measure ℝ) (π η)).comp
            (Measure.measurePreserving_neg (volume : Measure ℝ)) using 1
          ext u; simp [Function.comp, sub_eq_add_neg]
        have hemb : MeasurableEmbedding (fun u : ℝ ↦ π η - u) :=
          (Homeomorph.subLeft (π η)).measurableEmbedding
        rw [← hmp.setLIntegral_comp_preimage_emb hemb, hpre]
        refine setLIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
        have : π η - u - π η = -u := by ring
        rw [this, abs_neg, sq_abs]
      rw [hcomp, hint_side]
    calc ∫⁻ t in Jᶜ, balayageErrorKernel x₀ u L₀ φ ε₀ η t
        ≤ ∫⁻ t in Jᶜ, ENNReal.ofReal (30 * L₁ * r) * ENNReal.ofReal (|t - π η| ^ 2)⁻¹ := by
          refine setLIntegral_mono' hJ_meas.compl fun t ht ↦ ?_
          refine (hfar_pt t ht).trans_eq ?_
          rw [div_eq_mul_inv, ENNReal.ofReal_mul (by positivity)]
      _ = ENNReal.ofReal (30 * L₁ * r) *
            ∫⁻ t in Jᶜ, ENNReal.ofReal (|t - π η| ^ 2)⁻¹ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (30 * L₁ * r) *
            ((∫⁻ t in Set.Iic (π η - c), ENNReal.ofReal (|t - π η| ^ 2)⁻¹) +
             (∫⁻ t in Set.Ici (π η + c), ENNReal.ofReal (|t - π η| ^ 2)⁻¹)) := by
          rw [hJc_split]
          exact mul_le_mul_right (lintegral_union_le _ _ _) _
      _ = ENNReal.ofReal (30 * L₁ * r) * (ENNReal.ofReal c⁻¹ + ENNReal.ofReal c⁻¹) := by
          rw [hleft, hright]
      _ = ENNReal.ofReal 6 := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; simp only [c]; field_simp [hr_pos.ne', hL₁_pos.ne']; ring
  calc (∫⁻ t in J, balayageErrorKernel x₀ u L₀ φ ε₀ η t) +
        (∫⁻ t in Jᶜ, balayageErrorKernel x₀ u L₀ φ ε₀ η t)
      ≤ ENNReal.ofReal (20 * L₁ + Real.sqrt (10 * L₁) * lipschitzCauchyMaxL2Const L₀) +
          ENNReal.ofReal 6 := add_le_add hnear hfar
    _ = ENNReal.ofReal (6 + 20 * L₁ + Real.sqrt (10 * L₁) * lipschitzCauchyMaxL2Const L₀) := by
        rw [← ENNReal.ofReal_add
          (add_nonneg (by positivity)
            (mul_nonneg (Real.sqrt_nonneg _) (lipschitzCauchyMaxL2Const_nonneg L₀)))
          (by norm_num)]
        congr 1; ring

private lemma balayage_pointwise_dom {Γ : Set ℂ} {x₀ u : ℂ} (hu : ‖u‖ = 1) {L₀ : ℝ≥0} {φ : ℝ → ℝ}
    (hφ : LipschitzWith L₀ φ) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {g g_off_b : ℂ → ℂ} {h_G h_off : ℝ → ℂ}
    (hg_int : Integrable g (curveArcLengthMeasure Γ))
    (hg_off_b_meas : StronglyMeasurable g_off_b)
    (hg_off_ae : (balayageGraphSet x₀ u φ)ᶜ.indicator g =ᵐ[curveArcLengthMeasure Γ] g_off_b)
    (hh_G_memLp2 : MemLp h_G 2 volume) (hh_off_memLp2 : MemLp h_off 2 volume)
    (hG_op_eq : ∀ ε, ε₀ ≤ ε → ∀ t,
      smoothCauchyOp Γ ε ((balayageGraphSet x₀ u φ).indicator g) (balayageGraphMap x₀ u φ t) =
        star u * lipschitzCauchyOp φ ε h_G t)
    (hoff_fubini : ∀ ε, ε₀ ≤ ε → ∀ t,
      star u * lipschitzCauchyOp φ ε h_off t =
        ∫ η, (((2 * balayageSmearRad x₀ u L₀ φ ε₀ η)⁻¹ : ℂ) *
          (∫ s in balayageSmearIcc x₀ u L₀ φ ε₀ η,
            smoothCauchyKernel ε (balayageGraphMap x₀ u φ s - balayageGraphMap x₀ u φ t))) *
          g_off_b η ∂curveArcLengthMeasure Γ) (t : ℝ) :
    smoothCauchyMaxOp Γ ε₀ g (balayageGraphMap x₀ u φ t) ≤
      lipschitzCauchyMaxOp φ ε₀ (fun s ↦ h_G s + h_off s) t +
        ∫⁻ η, ‖g_off_b η‖ₑ * balayageErrorKernel x₀ u L₀ φ ε₀ η t ∂curveArcLengthMeasure Γ := by
  let μ := curveArcLengthMeasure Γ
  let γ := balayageGraphMap x₀ u φ
  let G := balayageGraphSet x₀ u φ
  let π := balayageProj x₀ u
  let r_sm := balayageSmearRad x₀ u L₀ φ ε₀
  have hstaru_norm : ‖star u‖ = 1 := by simp [hu]
  have hγ_cont : Continuous γ := (balayageGraphMap_lipschitz hu hφ).continuous
  have hπ_cont : Continuous π := continuous_balayageProj x₀ u
  have hr_sm_cont : Continuous r_sm := continuous_balayageSmearRad x₀ u L₀ φ ε₀
  have hG_meas : MeasurableSet G := (isClosed_balayageGraphSet hu hφ).measurableSet
  have hg_G_int : Integrable (G.indicator g) μ := hg_int.indicator hG_meas
  have hg_off_int : Integrable (Gᶜ.indicator g) μ := hg_int.indicator hG_meas.compl
  have hg_off_b_int : Integrable g_off_b μ := hg_off_int.congr hg_off_ae
  have hg_split : g = fun η ↦ G.indicator g η + Gᶜ.indicator g η := by
    ext η; exact (congrFun (Set.indicator_self_add_compl G g) η).symm
  rw [smoothCauchyMaxOp_def]
  refine iSup₂_le fun ε hε₀ε ↦ ?_
  have hε : 0 < ε := hε₀.trans_le hε₀ε
  have hsplit_op : smoothCauchyOp Γ ε g (γ t) =
      star u * lipschitzCauchyOp φ ε (fun s ↦ h_G s + h_off s) t +
        (smoothCauchyOp Γ ε (Gᶜ.indicator g) (γ t) - star u * lipschitzCauchyOp φ ε h_off t) := by
    have h1 : smoothCauchyOp Γ ε g (γ t) =
        smoothCauchyOp Γ ε (G.indicator g) (γ t) + smoothCauchyOp Γ ε (Gᶜ.indicator g) (γ t) := by
      conv_lhs => rw [hg_split]
      exact smoothCauchyOp_add_of_integrable hε hg_G_int hg_off_int (γ t)
    rw [h1, hG_op_eq ε hε₀ε t,
      lipschitzCauchyOp_add_of_memLp hφ hε hh_G_memLp2 hh_off_memLp2 t]
    ring
  have hoff_err :
      ‖smoothCauchyOp Γ ε (Gᶜ.indicator g) (γ t) - star u * lipschitzCauchyOp φ ε h_off t‖ₑ ≤
        ∫⁻ η, ‖g_off_b η‖ₑ * balayageErrorKernel x₀ u L₀ φ ε₀ η t ∂μ := by
    have hcongr_off : smoothCauchyOp Γ ε (Gᶜ.indicator g) (γ t) =
        ∫ η, smoothCauchyKernel ε (η - γ t) * g_off_b η ∂μ := by
      rw [smoothCauchyOp_def]
      refine integral_congr_ae ?_
      filter_upwards [hg_off_ae] with η hη
      rw [hη]
    have heq_avg : ∀ η : ℂ,
        ((2 * r_sm η)⁻¹ : ℂ) *
          (∫ s in balayageSmearIcc x₀ u L₀ φ ε₀ η, smoothCauchyKernel ε (γ s - γ t)) =
        (2 : ℂ)⁻¹ * ∫ v in Set.Icc (-1 : ℝ) 1,
          smoothCauchyKernel ε (γ (π η + r_sm η * v) - γ t) := fun η ↦
      avg_Icc_eq_unit_interval (fun s ↦ smoothCauchyKernel ε (γ s - γ t)) (π η)
        (balayageSmearRad_pos x₀ u L₀ φ hε₀ η)
    have hint2 : Integrable (fun η ↦
        (((2 * r_sm η)⁻¹ : ℂ) *
          (∫ s in balayageSmearIcc x₀ u L₀ φ ε₀ η, smoothCauchyKernel ε (γ s - γ t))) *
          g_off_b η) μ := by
      refine (hg_off_b_int.norm.const_mul ε⁻¹).mono' ?_ (Filter.Eventually.of_forall fun η ↦ ?_)
      · have hcont_avg : Continuous (fun η : ℂ ↦
            (2 : ℂ)⁻¹ * ∫ v in Set.Icc (-1 : ℝ) 1,
              smoothCauchyKernel ε (γ (π η + r_sm η * v) - γ t)) := by
          refine continuous_const.mul (MeasureTheory.continuous_of_dominated
            (bound := fun _ ↦ ε⁻¹) ?_ ?_
            (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)) ?_)
          · intro η
            exact ((continuous_smoothCauchyKernel hε).comp ((hγ_cont.comp (continuous_const.add
              (continuous_const.mul continuous_id))).sub continuous_const)).aestronglyMeasurable
          · intro η
            exact Filter.Eventually.of_forall fun v ↦ norm_smoothCauchyKernel_le_inv_eps hε _
          · refine Filter.Eventually.of_forall fun v ↦ ?_
            exact (continuous_smoothCauchyKernel hε).comp ((hγ_cont.comp
              (hπ_cont.add (hr_sm_cont.mul continuous_const))).sub continuous_const)
        simp_rw [heq_avg]
        exact hcont_avg.aestronglyMeasurable.mul hg_off_b_meas.aestronglyMeasurable
      · rw [norm_mul, heq_avg η]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        rw [norm_mul, norm_inv, Complex.norm_ofNat]
        calc (2 : ℝ)⁻¹ * ‖∫ v in Set.Icc (-1 : ℝ) 1,
                smoothCauchyKernel ε (γ (π η + r_sm η * v) - γ t)‖
            ≤ (2 : ℝ)⁻¹ * ∫ v in Set.Icc (-1 : ℝ) 1,
                ‖smoothCauchyKernel ε (γ (π η + r_sm η * v) - γ t)‖ :=
              mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by norm_num)
          _ ≤ (2 : ℝ)⁻¹ * ∫ _v in Set.Icc (-1 : ℝ) 1, ε⁻¹ := by
              refine mul_le_mul_of_nonneg_left (setIntegral_mono_on ?_
                (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
                measurableSet_Icc fun v _ ↦ norm_smoothCauchyKernel_le_inv_eps hε _) (by norm_num)
              exact ((continuous_smoothCauchyKernel hε).comp ((hγ_cont.comp (continuous_const.add
                (continuous_const.mul continuous_id))).sub
                continuous_const)).norm.continuousOn.integrableOn_Icc
          _ = ε⁻¹ := by
              rw [setIntegral_const, Measure.real, Real.volume_Icc,
                ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]
              ring
    rw [hcongr_off, hoff_fubini ε hε₀ε t,
      ← integral_sub (integrable_smoothCauchyKernel_mul_of_integrable hε hg_off_b_int (γ t)) hint2]
    calc ‖∫ η, (smoothCauchyKernel ε (η - γ t) * g_off_b η -
            (((2 * r_sm η)⁻¹ : ℂ) *
              ∫ s in balayageSmearIcc x₀ u L₀ φ ε₀ η, smoothCauchyKernel ε (γ s - γ t)) *
              g_off_b η) ∂μ‖ₑ
        ≤ ∫⁻ η, ‖(smoothCauchyKernel ε (η - γ t) -
            ((2 * r_sm η)⁻¹ : ℂ) *
              ∫ s in balayageSmearIcc x₀ u L₀ φ ε₀ η, smoothCauchyKernel ε (γ s - γ t)) *
              g_off_b η‖ₑ ∂μ := by
          refine (eNorm_integral_le_lintegral_eNorm _).trans_eq ?_
          exact lintegral_congr fun η ↦ by rw [← sub_mul]
      _ ≤ ∫⁻ η, ‖g_off_b η‖ₑ * balayageErrorKernel x₀ u L₀ φ ε₀ η t ∂μ := by
          refine lintegral_mono fun η ↦ ?_
          rw [eNorm_mul, mul_comm]
          exact mul_le_mul_right (le_iSup₂ (f := fun ε (_ : ε₀ ≤ ε) ↦
            ‖smoothCauchyKernel ε (η - γ t) -
              ((2 * r_sm η)⁻¹ : ℂ) *
                ∫ s in balayageSmearIcc x₀ u L₀ φ ε₀ η, smoothCauchyKernel ε (γ s - γ t)‖ₑ)
            ε hε₀ε) _
  rw [hsplit_op]
  have hst : ‖star u * lipschitzCauchyOp φ ε (fun s ↦ h_G s + h_off s) t‖ₑ ≤
      lipschitzCauchyMaxOp φ ε₀ (fun s ↦ h_G s + h_off s) t := by
    rw [eNorm_mul, ← ofReal_norm, hstaru_norm, ENNReal.ofReal_one, one_mul]
    exact enorm_lipschitzCauchyOp_le_lipschitzCauchyMaxOp φ hε₀ε _ t
  exact (eNorm_add_le _ _).trans (add_le_add hst hoff_err)

/-! ### Step 4: Main big-piece weak-$(1, 1)$ balayage transfer theorem -/

/-- **Big-piece weak-$(1, 1)$ transfer via horizontal smearing balayage**: for any $(1, D)$-ADR set
$\Gamma$, unit vector $u$, $L_0$-Lipschitz function $\varphi$, scale $\varepsilon_0 > 0$, and
bounded compactly supported integrable $g$, the weak-$(1, 1)$ estimate for `smoothCauchyMaxOp`
holds on the rotated graph $G = \{x_0 + u(t + i\varphi(t))\}$ with constant
`cauchyBalayageConst L₀`. -/
theorem mul_curveArcLengthMeasure_inter_graph_lt_smoothCauchyMaxOp_le {D : ℝ} {Γ : Set ℂ}
    (hΓ : IsAhlforsDavidOneRegularSet D Γ) {x₀ u : ℂ} (hu : ‖u‖ = 1) {L₀ : ℝ≥0} {φ : ℝ → ℝ}
    (hφ : LipschitzWith L₀ φ) {ε₀ : ℝ} (hε₀ : 0 < ε₀) {g : ℂ → ℂ}
    (hg_int : Integrable g (curveArcLengthMeasure Γ))
    (hg_bdd : ∃ M : ℝ, ∀ z : ℂ, ‖g z‖ ≤ M)
    (hg_supp : ∃ R₀ : ℝ, ∀ z : ℂ, R₀ < ‖z‖ → g z = 0) (α : ℝ≥0∞) :
    α * curveArcLengthMeasure Γ
      ({ζ : ℂ | α < smoothCauchyMaxOp Γ ε₀ g ζ} ∩
        ((fun w : ℂ ↦ x₀ + u * w) '' Set.range (lipschitzGraphPt φ))) ≤
      ENNReal.ofReal (cauchyBalayageConst L₀) *
        ∫⁻ η, ‖g η‖ₑ ∂curveArcLengthMeasure Γ := by
  by_cases hα0 : α = 0
  · simp [hα0]
  by_cases hαtop : α = ∞
  · simp [hαtop]
  let μ := curveArcLengthMeasure Γ
  have hΓ' : MeasureTheory.IsADRegularSetWith 1 D Γ := isAhlforsDavidOneRegularSet_iff.mp hΓ
  have : SigmaFinite μ := by
    have : IsLocallyFiniteMeasure μ := by
      simpa [μ, curveArcLengthMeasure_def, Nat.cast_one] using hΓ'.isLocallyFiniteMeasure_restrict
    infer_instance
  obtain ⟨M₀, hM₀⟩ := hg_bdd
  set M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hg_M : ∀ z : ℂ, ‖g z‖ ≤ M := fun z ↦ (hM₀ z).trans (le_max_left _ _)
  obtain ⟨R₀', hR₀'⟩ := hg_supp
  set R₀ : ℝ := max R₀' 1
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hg_R₀ : ∀ z : ℂ, R₀ < ‖z‖ → g z = 0 := fun z hz ↦ hR₀' z ((le_max_left _ _).trans_lt hz)
  set L₁ : ℝ := 1 + (L₀ : ℝ)
  have hL₁_pos : 0 < L₁ := by linarith [L₀.coe_nonneg]
  let γ := balayageGraphMap x₀ u φ
  let G := balayageGraphSet x₀ u φ
  let π := balayageProj x₀ u
  have hG_meas : MeasurableSet G := (isClosed_balayageGraphSet hu hφ).measurableSet
  -- Construct a strongly measurable bounded compactly supported representative `g_b`.
  let g_mk : ℂ → ℂ := hg_int.aestronglyMeasurable.mk g
  have hg_mk_meas : StronglyMeasurable g_mk := hg_int.aestronglyMeasurable.stronglyMeasurable_mk
  have hg_ae_mk : g =ᵐ[μ] g_mk := hg_int.aestronglyMeasurable.ae_eq_mk
  let g_b : ℂ → ℂ := fun η ↦ if ‖η‖ ≤ R₀ ∧ ‖g_mk η‖ ≤ M then g_mk η else 0
  have hg_b_meas : StronglyMeasurable g_b := hg_mk_meas.ite
    ((measurableSet_le continuous_norm.measurable measurable_const).inter
      (measurableSet_le hg_mk_meas.norm.measurable measurable_const))
    stronglyMeasurable_const
  have hg_ae_b : g =ᵐ[μ] g_b := by
    filter_upwards [hg_ae_mk] with η hη
    by_cases hR : ‖η‖ ≤ R₀
    · have hMη : ‖g_mk η‖ ≤ M := hη ▸ hg_M η
      simp [g_b, hR, hMη, hη]
    · push Not at hR
      simp [g_b, not_le.mpr hR, hg_R₀ η hR]
  have hg_b_M : ∀ η, ‖g_b η‖ ≤ M := fun η ↦ by
    by_cases h : ‖η‖ ≤ R₀ ∧ ‖g_mk η‖ ≤ M
    · simp [g_b, h]
    · simp [g_b, h, hM_nn]
  have hg_b_supp : ∀ η, R₀ < ‖η‖ → g_b η = 0 := fun η hη ↦ by simp [g_b, not_le.mpr hη]
  obtain ⟨h_G, hh_G_meas, hh_G_int, hh_G_memLp2, hh_G_L1, hG_op_eq⟩ :=
    balayage_onGraph_projection hΓ hu hφ hε₀ hR₀_pos hg_b_meas hg_ae_b hg_b_M hg_b_supp
  obtain ⟨h_off, _hh_off_meas, hh_off_int, hh_off_memLp2, hh_off_L1, hoff_fubini⟩ :=
    balayage_offGraph_smearing hΓ hu hφ hε₀ hR₀_pos hg_int hg_b_meas hg_ae_b hg_b_supp
  set C_ker : ℝ := 6 + 20 * L₁ + Real.sqrt (10 * L₁) * lipschitzCauchyMaxL2Const L₀
  have hE_ker_int : ∀ η : ℂ,
      ∫⁻ t : ℝ, balayageErrorKernel x₀ u L₀ φ ε₀ η t ≤ ENNReal.ofReal C_ker :=
    balayage_errorKernel_lintegral_le hu hφ hε₀
  let g_off_b : ℂ → ℂ := Gᶜ.indicator g_b
  have hg_off_b_meas : StronglyMeasurable g_off_b := hg_b_meas.indicator hG_meas.compl
  have hg_off_ae : Gᶜ.indicator g =ᵐ[μ] g_off_b := by
    filter_upwards [hg_ae_b] with η hη
    by_cases h : η ∈ Gᶜ <;> simp [g_off_b, h, hη]
  let E_op : ℝ → ℝ≥0∞ := fun t ↦ ∫⁻ η, ‖g_off_b η‖ₑ * balayageErrorKernel x₀ u L₀ φ ε₀ η t ∂μ
  have hprod_meas : Measurable (fun p : ℝ × ℂ ↦
      ‖g_off_b p.2‖ₑ * balayageErrorKernel x₀ u L₀ φ ε₀ p.2 p.1) :=
    (hg_off_b_meas.comp_measurable measurable_snd).eNorm.mul
      (balayage_errorKernel_measurable_swap hu hφ hε₀)
  have hE_op_meas : Measurable E_op := hprod_meas.lintegral_prod_right'
  have hpt_G : ∀ t : ℝ,
      smoothCauchyMaxOp Γ ε₀ g (γ t) ≤
        lipschitzCauchyMaxOp φ ε₀ (fun s ↦ h_G s + h_off s) t + E_op t :=
    balayage_pointwise_dom hu hφ hε₀ hg_int hg_off_b_meas hg_off_ae hh_G_memLp2 hh_off_memLp2
      hG_op_eq hoff_fubini
  have h2_div : 2 * (α / 2) = α := ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top
  have hset_sub : {t : ℝ | α < smoothCauchyMaxOp Γ ε₀ g (γ t)} ⊆
      {t : ℝ | α / 2 < lipschitzCauchyMaxOp φ ε₀ (fun s ↦ h_G s + h_off s) t} ∪
        {t : ℝ | α / 2 < E_op t} := by
    intro t ht
    simp only [Set.mem_ofPred_eq, Set.mem_union] at ht ⊢
    by_contra hnot
    push Not at hnot
    have hle : smoothCauchyMaxOp Γ ε₀ g (γ t) ≤ α :=
      (hpt_G t).trans ((add_le_add hnot.1 hnot.2).trans_eq (by rw [← two_mul, h2_div]))
    exact not_lt_of_ge hle ht
  have hpiece1 : (α / 2) * volume
      {t : ℝ | α / 2 < lipschitzCauchyMaxOp φ ε₀ (fun s ↦ h_G s + h_off s) t} ≤
      ENNReal.ofReal (lipschitzCauchyMaxWeak1Const L₀) * ∫⁻ η, ‖g η‖ₑ ∂μ := by
    have hsum_L1 : ∫⁻ s, ‖h_G s + h_off s‖ₑ ≤ ∫⁻ η, ‖g η‖ₑ ∂μ := by
      calc ∫⁻ s, ‖h_G s + h_off s‖ₑ
          ≤ ∫⁻ s, (‖h_G s‖ₑ + ‖h_off s‖ₑ) := lintegral_mono fun s ↦ eNorm_add_le _ _
        _ = (∫⁻ s, ‖h_G s‖ₑ) + (∫⁻ s, ‖h_off s‖ₑ) := lintegral_add_left hh_G_meas.eNorm _
        _ ≤ (∫⁻ η in G, ‖g η‖ₑ ∂μ) + (∫⁻ η in Gᶜ, ‖g η‖ₑ ∂μ) := add_le_add hh_G_L1 hh_off_L1
        _ = ∫⁻ η, ‖g η‖ₑ ∂μ := lintegral_add_compl _ hG_meas
    exact (mul_volume_lt_lipschitzCauchyMaxOp_le hφ hε₀ (hh_G_int.add hh_off_int)
      (hh_G_memLp2.add hh_off_memLp2) (α / 2)).trans (mul_le_mul_right hsum_L1 _)
  have hpiece2 : (α / 2) * volume {t : ℝ | α / 2 < E_op t} ≤
      ENNReal.ofReal C_ker * ∫⁻ η, ‖g η‖ₑ ∂μ := by
    have hcheb : (α / 2) * volume {t : ℝ | α / 2 < E_op t} ≤ ∫⁻ t, E_op t := by
      calc (α / 2) * volume {t : ℝ | α / 2 < E_op t}
          ≤ (α / 2) * volume {t : ℝ | α / 2 ≤ E_op t} :=
            mul_le_mul_right (measure_mono fun _ ht ↦ by
              simp only [Set.mem_ofPred_eq] at ht ⊢; exact le_of_lt ht) _
        _ ≤ ∫⁻ t, E_op t := mul_meas_ge_le_lintegral₀ hE_op_meas.aemeasurable (α / 2)
    calc (α / 2) * volume {t : ℝ | α / 2 < E_op t}
        ≤ ∫⁻ t, ∫⁻ η, ‖g_off_b η‖ₑ * balayageErrorKernel x₀ u L₀ φ ε₀ η t ∂μ := hcheb
      _ = ∫⁻ η, (∫⁻ t, ‖g_off_b η‖ₑ * balayageErrorKernel x₀ u L₀ φ ε₀ η t) ∂μ :=
          lintegral_lintegral_swap hprod_meas.aemeasurable
      _ = ∫⁻ η, (‖g_off_b η‖ₑ * ∫⁻ t, balayageErrorKernel x₀ u L₀ φ ε₀ η t) ∂μ := by
          refine lintegral_congr fun η ↦ lintegral_const_mul' _ _ eNorm_ne_top
      _ ≤ ∫⁻ η, ‖g_off_b η‖ₑ * ENNReal.ofReal C_ker ∂μ :=
          lintegral_mono fun η ↦ mul_le_mul_right (hE_ker_int η) _
      _ = ENNReal.ofReal C_ker * ∫⁻ η, ‖g_off_b η‖ₑ ∂μ := by
          rw [lintegral_mul_const _ hg_off_b_meas.eNorm, mul_comm]
      _ ≤ ENNReal.ofReal C_ker * ∫⁻ η, ‖g η‖ₑ ∂μ := by
          refine mul_le_mul_right ?_ _
          have heq : ∫⁻ η, ‖g_off_b η‖ₑ ∂μ = ∫⁻ η in Gᶜ, ‖g η‖ₑ ∂μ := by
            rw [← lintegral_indicator hG_meas.compl]
            refine lintegral_congr_ae ?_
            filter_upwards [hg_off_ae] with η hη
            rw [← hη]
            by_cases h : η ∈ Gᶜ <;> simp [h]
          rw [heq]
          exact setLIntegral_le_lintegral _ _
  have himg_eq : {ζ : ℂ | α < smoothCauchyMaxOp Γ ε₀ g ζ} ∩ G =
      γ '' {t : ℝ | α < smoothCauchyMaxOp Γ ε₀ g (γ t)} := by
    ext ζ
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨hζ, hζG⟩
      exact ⟨π ζ, by dsimp only [γ, π]; rwa [balayageGraphMap_proj hu hζG],
        balayageGraphMap_proj hu hζG⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨ht, balayageGraphMap_mem_graphSet x₀ u φ t⟩
  calc α * μ ({ζ : ℂ | α < smoothCauchyMaxOp Γ ε₀ g ζ} ∩ G)
      ≤ α * (ENNReal.ofReal L₁ * volume {t : ℝ | α < smoothCauchyMaxOp Γ ε₀ g (γ t)}) := by
        rw [himg_eq]
        exact mul_le_mul_right (curveArcLengthMeasure_balayageGraphMap_image_le Γ hu hφ _) α
    _ = ENNReal.ofReal (2 * L₁) *
          ((α / 2) * volume {t : ℝ | α < smoothCauchyMaxOp Γ ε₀ g (γ t)}) := by
        rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
        calc α * (ENNReal.ofReal L₁ * volume {t | α < smoothCauchyMaxOp Γ ε₀ g (γ t)})
            = (2 * (α / 2)) *
                (ENNReal.ofReal L₁ * volume {t | α < smoothCauchyMaxOp Γ ε₀ g (γ t)}) := by
              rw [h2_div]
          _ = 2 * ENNReal.ofReal L₁ *
                ((α / 2) * volume {t | α < smoothCauchyMaxOp Γ ε₀ g (γ t)}) := by ring
    _ ≤ ENNReal.ofReal (2 * L₁) *
          ((α / 2) * volume {t | α / 2 < lipschitzCauchyMaxOp φ ε₀ (fun s ↦ h_G s + h_off s) t} +
           (α / 2) * volume {t | α / 2 < E_op t}) := by
        refine mul_le_mul_right ?_ _
        rw [← mul_add]
        exact mul_le_mul_right ((measure_mono hset_sub).trans (measure_union_le _ _)) _
    _ ≤ ENNReal.ofReal (2 * L₁) *
          (ENNReal.ofReal (lipschitzCauchyMaxWeak1Const L₀) * ∫⁻ η, ‖g η‖ₑ ∂μ +
           ENNReal.ofReal C_ker * ∫⁻ η, ‖g η‖ₑ ∂μ) :=
        mul_le_mul_right (add_le_add hpiece1 hpiece2) _
    _ = ENNReal.ofReal (cauchyBalayageConst L₀) * ∫⁻ η, ‖g η‖ₑ ∂μ := by
        have hC_ker_nn : 0 ≤ C_ker := by
          have := lipschitzCauchyMaxL2Const_nonneg L₀; positivity
        rw [← add_mul, ← ENNReal.ofReal_add (lipschitzCauchyMaxWeak1Const_nonneg L₀) hC_ker_nn,
          ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), cauchyBalayageConst_def]

end Complex
