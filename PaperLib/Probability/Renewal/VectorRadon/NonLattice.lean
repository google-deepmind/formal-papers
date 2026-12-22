module

public import PaperLib.Probability.Renewal.VectorRadon.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Non-Lattice Radon Renewal Reduction from Blackwell's Interval Limit

Non-lattice counterpart to `ProbabilityTheory.tendsto_radonRenewal_lattice_of_blackwell` in
`PaperLib.Probability.Renewal.VectorRadon.Basic`: derives the key renewal limit for matrix-valued
locally finite Borel renewal measures from Blackwell's interval-measure asymptotics and direct
Riemann integrability, together with vanishing at `+∞` of functions with `SummableUnitIntervalSup`.

## Main declarations

* `MeasureTheory.SummableUnitIntervalSup.tendsto_atTop_zero`: any function with
  `SummableUnitIntervalSup` tends to `0` at `+∞`.
* `ProbabilityTheory.tendsto_radonRenewal_nonLattice_of_blackwell`: non-lattice vector-valued Radon
  key renewal limit from Blackwell's interval limit.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Matrix NNReal ENNReal Topology MeasureTheory

namespace MeasureTheory

/-- Any function with `SummableUnitIntervalSup` tends to `0` at `+∞`. -/
theorem SummableUnitIntervalSup.tendsto_atTop_zero {g : ℝ → ℝ} (hg : SummableUnitIntervalSup g) :
    Tendsto g atTop (𝓝 0) := by
  have hle_cof : (atTop : Filter ℤ) ≤ cofinite :=
    Filter.le_cofinite_iff_compl_singleton_mem.mpr fun a ↦
      Filter.eventually_atTop.mpr ⟨a + 1, fun b hb hba ↦ by
        rw [Set.mem_singleton_iff] at hba; omega⟩
  have hcof : Tendsto (unitIntervalSup g) atTop (𝓝 0) :=
    hg.summable.tendsto_cofinite_zero.mono_left hle_cof
  have hceil : Tendsto (fun x : ℝ ↦ ⌈x⌉ - 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun n ↦ ⟨(n : ℝ) + 1, fun x hx ↦ by
      have : (n + 1 : ℤ) ≤ ⌈x⌉ := Int.cast_le (R := ℝ).mp (by push_cast; linarith [Int.le_ceil x])
      omega⟩
  refine squeeze_zero_norm (fun x ↦ ?_) (hcof.comp hceil)
  rw [Real.norm_eq_abs]
  refine hg.abs_le_unitIntervalSup ⟨?_, ?_⟩
  · push_cast; linarith [Int.ceil_lt_add_one x]
  · push_cast; linarith [Int.le_ceil x]

end MeasureTheory

namespace ProbabilityTheory

/-! ### 1. Non-lattice Radon renewal reduction from Blackwell's interval limit -/

section NonLatticeBlackwell

private lemma measureReal_Ioc_bdd_of_blackwell {μ : Measure ℝ} [IsLocallyFiniteMeasure μ] {b : ℝ}
    (hlim : ∀ h > 0, Tendsto (fun x : ℝ ↦ μ.real (Set.Ioc x (x + h))) atTop (𝓝 (h * b))) :
    ∃ M ≥ 0, ∀ y ≥ (-1 : ℝ), μ.real (Set.Ioc y (y + 1)) ≤ M := by
  obtain ⟨X₀, hX₀⟩ := (Metric.tendsto_atTop.mp (hlim 1 zero_lt_one) 1 zero_lt_one)
  set X : ℝ := max X₀ 0
  set M : ℝ := max (|b| + 1) (μ.real (Set.Icc (-1 : ℝ) (X + 1)))
  refine ⟨M, le_trans (by positivity) (le_max_left _ _), fun y hy ↦ ?_⟩
  by_cases hyX : X ≤ y
  · have hdist := hX₀ y (le_trans (le_max_left _ _) hyX)
    rw [Real.dist_eq, one_mul] at hdist
    have h1 : μ.real (Set.Ioc y (y + 1)) ≤ b + 1 := by linarith [(abs_lt.mp hdist).2]
    exact h1.trans ((by linarith [le_abs_self b] : b + 1 ≤ |b| + 1).trans (le_max_left _ _))
  · push Not at hyX
    have hsub : Set.Ioc y (y + 1) ⊆ Set.Icc (-1 : ℝ) (X + 1) :=
      fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact (measureReal_mono hsub isCompact_Icc.measure_lt_top.ne).trans (le_max_right _ _)

private lemma tendsto_measureReal_Ico_of_blackwell {μ : Measure ℝ} [IsLocallyFiniteMeasure μ]
    {b : ℝ} (hlim : ∀ h > 0, Tendsto (fun x : ℝ ↦ μ.real (Set.Ioc x (x + h))) atTop (𝓝 (h * b)))
    {u v : ℝ} (huv : u < v) :
    Tendsto (fun x : ℝ ↦ μ.real (Set.Ico (x - v) (x - u))) atTop (𝓝 ((v - u) * b)) := by
  have hb0 : 0 ≤ b := by
    have := ge_of_tendsto (hlim 1 zero_lt_one) (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    simpa using this
  rw [Metric.tendsto_atTop]; intro ε hε
  set δ : ℝ := min ((v - u) / 2) (ε / (2 * (b + 1)))
  have hδ_pos : 0 < δ := lt_min (by linarith) (div_pos hε (by positivity))
  have hvu_sub : 0 < v - u - δ := by linarith [min_le_left ((v - u) / 2) (ε / (2 * (b + 1)))]
  have hvu_add : 0 < v - u + δ := by linarith
  have hlo_lim := (hlim (v - u - δ) hvu_sub).comp
    (tendsto_id.atTop_add (tendsto_const_nhds (x := -v)))
  have hhi_lim := (hlim (v - u + δ) hvu_add).comp
    (tendsto_id.atTop_add (tendsto_const_nhds (x := -(v + δ))))
  obtain ⟨X₁, hX₁⟩ := Metric.tendsto_atTop.mp hlo_lim (ε / 2) (half_pos hε)
  obtain ⟨X₂, hX₂⟩ := Metric.tendsto_atTop.mp hhi_lim (ε / 2) (half_pos hε)
  refine ⟨max X₁ X₂, fun x hx ↦ ?_⟩
  have hsub1 : Set.Ioc (x - v) (x - v + (v - u - δ)) ⊆ Set.Ico (x - v) (x - u) :=
    fun t ht ↦ ⟨ht.1.le, by linarith [ht.2]⟩
  have hsub2 : Set.Ico (x - v) (x - u) ⊆ Set.Ioc (x - (v + δ)) (x - (v + δ) + (v - u + δ)) :=
    fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hfin1 : μ (Set.Ico (x - v) (x - u)) ≠ ⊤ :=
    (measure_mono Set.Ico_subset_Icc_self |>.trans_lt isCompact_Icc.measure_lt_top).ne
  have hfin2 : μ (Set.Ioc (x - (v + δ)) (x - (v + δ) + (v - u + δ))) ≠ ⊤ :=
    (measure_mono Set.Ioc_subset_Icc_self |>.trans_lt isCompact_Icc.measure_lt_top).ne
  have hle1 : μ.real (Set.Ioc (x - v) (x - v + (v - u - δ))) ≤ μ.real (Set.Ico (x - v) (x - u)) :=
    measureReal_mono hsub1 hfin1
  have hle2 : μ.real (Set.Ico (x - v) (x - u)) ≤
      μ.real (Set.Ioc (x - (v + δ)) (x - (v + δ) + (v - u + δ))) :=
    measureReal_mono hsub2 hfin2
  have hd1 := hX₁ x ((le_max_left _ _).trans hx)
  have hd2 := hX₂ x ((le_max_right _ _).trans hx)
  simp only [Function.comp_apply, id_eq, Real.dist_eq, ← sub_eq_add_neg] at hd1 hd2
  have hδb : δ * b < ε / 2 := by
    have h1 : δ ≤ ε / (2 * (b + 1)) := min_le_right _ _
    have h2 : δ * (b + 1) ≤ ε / 2 := by
      calc δ * (b + 1) ≤ (ε / (2 * (b + 1))) * (b + 1) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = ε / 2 := by field_simp [(by positivity : (0 : ℝ) < b + 1).ne']
    linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by nlinarith [(abs_lt.mp hd1).1], by nlinarith [(abs_lt.mp hd2).2]⟩

private lemma tendsto_measureReal_singleton_zero_of_blackwell {μ : Measure ℝ}
    [IsLocallyFiniteMeasure μ] {b : ℝ}
    (hlim : ∀ h > 0, Tendsto (fun x : ℝ ↦ μ.real (Set.Ioc x (x + h))) atTop (𝓝 (h * b))) :
    Tendsto (fun x : ℝ ↦ μ.real ({x} : Set ℝ)) atTop (𝓝 0) := by
  have hb0 : 0 ≤ b := by
    have := ge_of_tendsto (hlim 1 zero_lt_one) (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    simpa using this
  rw [Metric.tendsto_atTop]; intro ε hε
  set δ : ℝ := ε / (2 * (b + 1))
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hlimδ := (hlim δ hδ).comp (tendsto_id.atTop_add (tendsto_const_nhds (x := -δ)))
  obtain ⟨X, hX⟩ := Metric.tendsto_atTop.mp hlimδ (ε / 2) (half_pos hε)
  refine ⟨X, fun x hx ↦ ?_⟩
  have hsub : ({x} : Set ℝ) ⊆ Set.Ioc (x - δ) (x - δ + δ) :=
    Set.singleton_subset_iff.mpr ⟨by linarith, by linarith⟩
  have hfin : μ (Set.Ioc (x - δ) (x - δ + δ)) ≠ ⊤ :=
    (measure_mono Set.Ioc_subset_Icc_self |>.trans_lt isCompact_Icc.measure_lt_top).ne
  have hle : μ.real ({x} : Set ℝ) ≤ μ.real (Set.Ioc (x - δ) (x - δ + δ)) :=
    measureReal_mono hsub hfin
  have hd := hX x hx
  simp only [Function.comp_apply, id_eq, Real.dist_eq, ← sub_eq_add_neg] at hd
  have hδb : δ * b < ε / 2 := by
    have h2 : δ * (b + 1) = ε / 2 := by
      dsimp only [δ]; field_simp [(by positivity : (0 : ℝ) < b + 1).ne']
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  linarith [(abs_lt.mp hd).2]

private lemma exists_darboux_boxes_osc {g : ℝ → ℝ} {N : ℝ} (hN : 0 < N)
    (hg : IsRiemannIntegrableOn g 0 N) {ε : ℝ} (hε : 0 < ε) :
    ∃ π₀ : BoxIntegral.TaggedPrepartition (TauCeti.BoxIntegral.intervalBox 0 N hN),
      π₀.IsPartition ∧
      ∑ J ∈ π₀.boxes, (J.upper 0 - J.lower 0) *
        (sSup (g '' Set.Icc (J.lower 0) (J.upper 0)) -
          sInf (g '' Set.Icc (J.lower 0) (J.upper 0))) ≤ ε := by
  classical
  obtain ⟨Y, hY⟩ := hg hN
  let I := TauCeti.BoxIntegral.intervalBox 0 N hN
  obtain ⟨r, hr_cond, hr⟩ := BoxIntegral.hasIntegral_iff.mp hY (ε / 4) (by linarith)
  set δ : ℝ := (r 0 0 : ℝ); have hδ : 0 < δ := (r 0 0).property
  have hr₀_eq (x : Fin 1 → ℝ) : (r 0 x : ℝ) = δ := congr_arg Subtype.val (hr_cond 0 rfl x)
  obtain ⟨π₀, hπ₀_base, hπ₀p⟩ :=
    BoxIntegral.IntegrationParams.Riemann.exists_memBaseSet_isPartition I (le_refl I.distortion)
      (fun _ ↦ ⟨δ / 2, half_pos hδ⟩)
  set η : ℝ := ε / (4 * N); have hη : 0 < η := div_pos hε (by positivity)
  let m (J : BoxIntegral.Box (Fin 1)) : ℝ := sInf (g '' Set.Icc (J.lower 0) (J.upper 0))
  let M (J : BoxIntegral.Box (Fin 1)) : ℝ := sSup (g '' Set.Icc (J.lower 0) (J.upper 0))
  have hJ_ne (J : BoxIntegral.Box (Fin 1)) : (g '' Set.Icc (J.lower 0) (J.upper 0)).Nonempty :=
    ⟨g (J.upper 0), J.upper 0, ⟨(J.lower_lt_upper 0).le, le_rfl⟩, rfl⟩
  have h_hi (J : BoxIntegral.Box (Fin 1)) :
      ∃ u ∈ BoxIntegral.Box.Icc J, J ∈ π₀ → M J - η < g (u 0) := by
    by_cases hJ : J ∈ π₀
    · obtain ⟨_, ⟨x, hx, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup (hJ_ne J) (sub_lt_self (M J) hη)
      exact ⟨fun _ ↦ x, ⟨fun i ↦ Fin.eq_zero i ▸ hx.1, fun i ↦ Fin.eq_zero i ▸ hx.2⟩, fun _ ↦ hlt⟩
    · exact ⟨J.upper, J.upper_mem_Icc, fun h ↦ absurd h hJ⟩
  have h_lo (J : BoxIntegral.Box (Fin 1)) :
      ∃ v ∈ BoxIntegral.Box.Icc J, J ∈ π₀ → g (v 0) < m J + η := by
    by_cases hJ : J ∈ π₀
    · obtain ⟨_, ⟨x, hx, rfl⟩, hlt⟩ :=
        exists_lt_of_csInf_lt (hJ_ne J) (lt_add_of_pos_right (m J) hη)
      exact ⟨fun _ ↦ x, ⟨fun i ↦ Fin.eq_zero i ▸ hx.1, fun i ↦ Fin.eq_zero i ▸ hx.2⟩, fun _ ↦ hlt⟩
    · exact ⟨J.upper, J.upper_mem_Icc, fun h ↦ absurd h hJ⟩
  choose u hu_Icc hu_lt using h_hi; choose v hv_Icc hv_lt using h_lo
  let retag (w : BoxIntegral.Box (Fin 1) → (Fin 1 → ℝ))
      (hw : ∀ J ∈ π₀, w J ∈ BoxIntegral.Box.Icc J) : BoxIntegral.TaggedPrepartition I :=
    ⟨π₀.toPrepartition, fun J ↦ if J ∈ π₀ then w J else I.upper, fun J ↦ by
      split_ifs with hJ
      · exact BoxIntegral.Box.le_iff_Icc.mp (π₀.le_of_mem' J hJ) (hw J hJ)
      · exact I.upper_mem_Icc⟩
  have hbase (w : BoxIntegral.Box (Fin 1) → (Fin 1 → ℝ))
      (hw : ∀ J ∈ π₀, w J ∈ BoxIntegral.Box.Icc J) :
      BoxIntegral.IntegrationParams.Riemann.MemBaseSet I 0 (r 0) (retag w hw) := by
    refine ⟨fun J hJ z hz ↦ ?_, fun _ J hJ ↦ ?_, fun h ↦ Bool.noConfusion h,
      fun h ↦ Bool.noConfusion h⟩
    · have hmem : J ∈ π₀ := hJ
      simp only [retag, ite_eq_left hmem, Metric.mem_closedBall, hr₀_eq]
      have hz0 := Metric.mem_closedBall.mp (hπ₀_base.isSubordinate J hJ hz)
      have ht0 := Metric.mem_closedBall.mp (hπ₀_base.isSubordinate J hJ (hw J hJ))
      linarith [dist_triangle_right z (w J) (π₀.tag J)]
    · have hmem : J ∈ π₀ := hJ; simp only [retag, ite_eq_left hmem]; exact hw J hJ
  let πHi := retag u fun J _ ↦ hu_Icc J
  let πLo := retag v fun J _ ↦ hv_Icc J
  have hVolJ (J : BoxIntegral.Box (Fin 1)) :
      (volume : Measure (Fin 1 → ℝ)).real (J : Set (Fin 1 → ℝ)) = J.upper 0 - J.lower 0 := by
    rw [measureReal_def, J.volume_apply', Fin.prod_univ_one]
  have hSumVol : ∑ J ∈ π₀.boxes, (J.upper 0 - J.lower 0) = N := by
    calc ∑ J ∈ π₀.boxes, (J.upper 0 - J.lower 0)
        = ∑ J ∈ π₀.boxes, (volume : Measure (Fin 1 → ℝ)).real (J : Set (Fin 1 → ℝ)) :=
          Finset.sum_congr rfl fun J _ ↦ (hVolJ J).symm
      _ = (volume : Measure (Fin 1 → ℝ)).real (I : Set (Fin 1 → ℝ)) := by
          rw [← π₀.toPrepartition.measure_iUnion_toReal volume, hπ₀p.iUnion_eq]
      _ = N := by rw [hVolJ I]; simp [I]
  have hDist : BoxIntegral.integralSum (fun x ↦ g (x 0)) BoxIntegral.BoxAdditiveMap.volume πHi -
      BoxIntegral.integralSum (fun x ↦ g (x 0)) BoxIntegral.BoxAdditiveMap.volume πLo ≤ ε / 2 := by
    have h1 := hr 0 πHi (hbase u fun J _ ↦ hu_Icc J) hπ₀p
    have h2 := hr 0 πLo (hbase v fun J _ ↦ hv_Icc J) hπ₀p
    have htri := dist_triangle_right
      (BoxIntegral.integralSum (fun x ↦ g (x 0)) BoxIntegral.BoxAdditiveMap.volume πHi)
      (BoxIntegral.integralSum (fun x ↦ g (x 0)) BoxIntegral.BoxAdditiveMap.volume πLo) Y
    rw [Real.dist_eq] at htri
    linarith [le_abs_self
      (BoxIntegral.integralSum (fun x ↦ g (x 0)) BoxIntegral.BoxAdditiveMap.volume πHi -
        BoxIntegral.integralSum (fun x ↦ g (x 0)) BoxIntegral.BoxAdditiveMap.volume πLo)]
  have hDiffEq : ∑ J ∈ π₀.boxes, (J.upper 0 - J.lower 0) * (g (u J 0) - g (v J 0)) =
      BoxIntegral.integralSum (fun x ↦ g (x 0)) BoxIntegral.BoxAdditiveMap.volume πHi -
        BoxIntegral.integralSum (fun x ↦ g (x 0)) BoxIntegral.BoxAdditiveMap.volume πLo := by
    simp only [BoxIntegral.integralSum, πHi, πLo, retag, BoxIntegral.BoxAdditiveMap.volume,
      BoxIntegral.BoxAdditiveMap.toSMul_apply, Measure.toBoxAdditive_apply, smul_eq_mul,
      ← Finset.sum_sub_distrib, ← mul_sub]
    exact Finset.sum_congr rfl fun J hJ ↦ by
      have hmem : J ∈ π₀ := hJ; simp only [hVolJ J, ite_eq_left hmem]
  refine ⟨π₀, hπ₀p, ?_⟩
  calc ∑ J ∈ π₀.boxes, (J.upper 0 - J.lower 0) * (M J - m J)
      ≤ ∑ J ∈ π₀.boxes, (J.upper 0 - J.lower 0) * (g (u J 0) - g (v J 0) + 2 * η) :=
        Finset.sum_le_sum fun J hJ ↦ mul_le_mul_of_nonneg_left
          (by linarith [hu_lt J hJ, hv_lt J hJ]) (sub_nonneg.mpr (J.lower_lt_upper 0).le)
    _ = ∑ J ∈ π₀.boxes, (J.upper 0 - J.lower 0) * (g (u J 0) - g (v J 0)) +
          (∑ J ∈ π₀.boxes, (J.upper 0 - J.lower 0)) * (2 * η) := by
        simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
    _ ≤ ε / 2 + N * (2 * η) := by rw [hDiffEq, hSumVol]; linarith
    _ = ε := by dsimp only [η]; field_simp [hN.ne']; ring

private lemma tendsto_setIntegral_Ici_nonLattice_of_blackwell {μ : Measure ℝ}
    [IsLocallyFiniteMeasure μ] {b : ℝ}
    (hlim : ∀ h > 0, Tendsto (fun x : ℝ ↦ μ.real (Set.Ioc x (x + h))) atTop (𝓝 (h * b)))
    {g : ℝ → ℝ} (hg : IsDirectlyRiemannIntegrable g) (hg_meas : Measurable g)
    (hvan : ∀ y < 0, g y = 0) :
    Tendsto (fun x : ℝ ↦ ∫ t in Set.Ici (0 : ℝ), g (x - t) ∂μ) atTop
      (𝓝 (b * ∫ t in Set.Ioi (0 : ℝ), g t)) := by
  have hb0 : 0 ≤ b := by
    have := ge_of_tendsto (hlim 1 zero_lt_one) (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    simpa using this
  obtain ⟨M, hM0, hM⟩ := measureReal_Ioc_bdd_of_blackwell hlim
  have hM_Ico (y : ℝ) (hy : 0 ≤ y) : μ.real (Set.Ico y (y + 1)) ≤ 2 * M := by
    have hsub : Set.Ico y (y + 1) ⊆ Set.Ioc (y - 1) y ∪ Set.Ioc y (y + 1) := fun t ht ↦ by
      by_cases hty : t ≤ y
      · exact Or.inl ⟨by linarith [ht.1], hty⟩
      · exact Or.inr ⟨not_le.mp hty, ht.2.le⟩
    have hfin1 : μ (Set.Ioc (y - 1) y) ≠ ⊤ :=
      (measure_mono Set.Ioc_subset_Icc_self |>.trans_lt isCompact_Icc.measure_lt_top).ne
    have hfin2 : μ (Set.Ioc y (y + 1)) ≠ ⊤ :=
      (measure_mono Set.Ioc_subset_Icc_self |>.trans_lt isCompact_Icc.measure_lt_top).ne
    calc μ.real (Set.Ico y (y + 1))
        ≤ μ.real (Set.Ioc (y - 1) y ∪ Set.Ioc y (y + 1)) :=
          measureReal_mono hsub (measure_union_lt_top hfin1.lt_top hfin2.lt_top).ne
      _ ≤ μ.real (Set.Ioc (y - 1) y) + μ.real (Set.Ioc y (y + 1)) := measureReal_union_le _ _
      _ ≤ M + M := add_le_add (by simpa [sub_add_cancel] using hM (y - 1) (by linarith))
            (hM y (by linarith))
      _ = 2 * M := by ring
  obtain ⟨G, hG0, hG⟩ := hg.exists_bound
  have hint_sub (x : ℝ) {s : Set ℝ} (hs : s ⊆ Set.Icc 0 x) :
      IntegrableOn (fun t ↦ g (x - t)) s μ := by
    have hfin : μ s < ⊤ := (measure_mono hs).trans_lt isCompact_Icc.measure_lt_top
    have : IsFiniteMeasure (μ.restrict s) := ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
    exact Integrable.of_bound
      (hg_meas.comp (measurable_const.sub measurable_id)).aestronglyMeasurable G
      (Eventually.of_forall fun t ↦ by rw [Real.norm_eq_abs]; exact hG (x - t))
  have hIoc_lim : Tendsto (fun N : ℕ ↦ ∫ t in Set.Ioc (0 : ℝ) (N : ℝ), g t) atTop
      (𝓝 (∫ t in Set.Ioi (0 : ℝ), g t)) := by
    have hdom := tendsto_integral_filter_of_dominated_convergence
      (μ := volume.restrict (Set.Ioi (0 : ℝ)))
      (F := fun (N : ℕ) (t : ℝ) ↦ Set.indicator (Set.Iic (N : ℝ)) g t)
      (f := g) (bound := fun t ↦ |g t|)
      (Eventually.of_forall fun N ↦
        hg.integrable.aestronglyMeasurable.restrict.indicator measurableSet_Iic)
      (Eventually.of_forall fun N ↦ Eventually.of_forall fun t ↦ by
        rw [Real.norm_eq_abs]; by_cases ht : t ≤ (N : ℝ) <;> simp [ht])
      hg.integrable.abs.integrableOn
      (Eventually.of_forall fun t ↦ tendsto_const_nhds.congr' <| by
        obtain ⟨N₀, hN₀⟩ := exists_nat_ge t
        filter_upwards [eventually_ge_atTop N₀] with N hN
        exact (Set.indicator_of_mem (hN₀.trans (Nat.cast_le.mpr hN)) g).symm)
    refine hdom.congr fun N ↦ ?_
    rw [setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic]
  have hsup_nat : Summable (fun k : ℕ ↦ unitIntervalSup g (k : ℤ)) :=
    hg.summableUnitIntervalSup.summable.comp_injective Nat.cast_injective
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hIoc_lim (ε / (4 * (b + 1))) (by positivity)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp
    (tendsto_sum_nat_add (fun k : ℕ ↦ unitIntervalSup g (k : ℤ)))
    (ε / (4 * (2 * M + 1))) (by positivity)
  set N : ℕ := max (max N₁ N₂) 1
  have hN_pos : (0 : ℝ) < (N : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _))
  have htail_sup : (∑' k : ℕ, unitIntervalSup g ((k + N : ℕ) : ℤ)) < ε / (4 * (2 * M + 1)) := by
    have hdist := hN₂ N ((le_max_right N₁ N₂).trans (le_max_left _ _))
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (tsum_nonneg fun k ↦ unitIntervalSup_nonneg g _)] at hdist
    simpa [Nat.add_comm] using hdist
  have hIoc_err :
      b * |(∫ t in Set.Ioc (0 : ℝ) (N : ℝ), g t) - (∫ t in Set.Ioi (0 : ℝ), g t)| < ε / 4 := by
    have hdist := hN₁ N ((le_max_left N₁ N₂).trans (le_max_left _ _))
    rw [Real.dist_eq] at hdist
    have hmul :
        b * |(∫ t in Set.Ioc (0 : ℝ) (N : ℝ), g t) - (∫ t in Set.Ioi (0 : ℝ), g t)| ≤
        b * (ε / (4 * (b + 1))) := mul_le_mul_of_nonneg_left hdist.le hb0
    have hlt : b * (ε / (4 * (b + 1))) < ε / 4 := by
      have hbp : (0 : ℝ) < b + 1 := by positivity
      calc b * (ε / (4 * (b + 1)))
          < (b + 1) * (ε / (4 * (b + 1))) := mul_lt_mul_of_pos_right (lt_add_one b) (by positivity)
        _ = ε / 4 := by field_simp [hbp.ne']
    exact hmul.trans_lt hlt
  set δ_osc : ℝ := ε / (8 * (b + 1))
  obtain ⟨π₀, hπ₀p, hOsc⟩ := exists_darboux_boxes_osc hN_pos (hg.isRiemannIntegrableOn 0 N)
    (by positivity : 0 < δ_osc)
  let m (J : BoxIntegral.Box (Fin 1)) : ℝ := sInf (g '' Set.Icc (J.lower 0) (J.upper 0))
  let M_box (J : BoxIntegral.Box (Fin 1)) : ℝ := sSup (g '' Set.Icc (J.lower 0) (J.upper 0))
  have hJ_mem (J : BoxIntegral.Box (Fin 1)) (hJ : J ∈ π₀.boxes) :
      Set.Ioc (J.lower 0) (J.upper 0) ⊆ Set.Ioc (0 : ℝ) (N : ℝ) := fun y hy ↦
    TauCeti.BoxIntegral.mem_intervalBox.mp (π₀.le_of_mem' J hJ (fun i ↦ Fin.eq_zero i ▸ hy))
  have hJ_bddAbove (J : BoxIntegral.Box (Fin 1)) :
      BddAbove (g '' Set.Icc (J.lower 0) (J.upper 0)) :=
    ⟨G, by rintro _ ⟨y, _, rfl⟩; exact (le_abs_self _).trans (hG y)⟩
  have hJ_bddBelow (J : BoxIntegral.Box (Fin 1)) :
      BddBelow (g '' Set.Icc (J.lower 0) (J.upper 0)) :=
    ⟨-G, by rintro _ ⟨y, _, rfl⟩; linarith [neg_abs_le (g y), hG y]⟩
  have hsum_lim (c : BoxIntegral.Box (Fin 1) → ℝ) :
      Tendsto (fun x : ℝ ↦ ∑ J ∈ π₀.boxes, c J * μ.real (Set.Ico (x - J.upper 0) (x - J.lower 0)))
        atTop (𝓝 (b * ∑ J ∈ π₀.boxes, c J * (J.upper 0 - J.lower 0))) := by
    have h := tendsto_finsetSum π₀.boxes fun J _ ↦
      (tendsto_measureReal_Ico_of_blackwell hlim (J.lower_lt_upper 0)).const_mul (c J)
    rwa [show (∑ J ∈ π₀.boxes, c J * ((J.upper 0 - J.lower 0) * b)) =
        b * ∑ J ∈ π₀.boxes, c J * (J.upper 0 - J.lower 0) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun J _ ↦ by ring] at h
  have hsing_lim : Tendsto (fun x : ℝ ↦ |g 0| * μ.real ({x} : Set ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_measureReal_singleton_zero_of_blackwell hlim).const_mul |g 0|
  obtain ⟨X₁, hX₁⟩ := Metric.tendsto_atTop.mp (hsum_lim m) (ε / 8) (by positivity)
  obtain ⟨X₂, hX₂⟩ := Metric.tendsto_atTop.mp (hsum_lim M_box) (ε / 8) (by positivity)
  obtain ⟨X₃, hX₃⟩ := Metric.tendsto_atTop.mp hsing_lim (ε / 4) (by positivity)
  have hvol_sand :
      ∑ J ∈ π₀.boxes, m J * (J.upper 0 - J.lower 0) ≤ ∫ t in Set.Ioc (0 : ℝ) (N : ℝ), g t ∧
      ∫ t in Set.Ioc (0 : ℝ) (N : ℝ), g t ≤
        ∑ J ∈ π₀.boxes, M_box J * (J.upper 0 - J.lower 0) := by
    have hcov : Set.Ioc (0 : ℝ) (N : ℝ) = ⋃ J ∈ π₀.boxes, Set.Ioc (J.lower 0) (J.upper 0) := by
      ext y; simp only [Set.mem_iUnion]
      constructor
      · intro hy
        have hyI : (fun _ : Fin 1 ↦ y) ∈
            (TauCeti.BoxIntegral.intervalBox 0 (N : ℝ) hN_pos : Set (Fin 1 → ℝ)) :=
          TauCeti.BoxIntegral.mem_intervalBox.mpr hy
        rw [← hπ₀p.iUnion_eq, BoxIntegral.Prepartition.mem_iUnion] at hyI
        obtain ⟨J, hJ, hyJ⟩ := hyI; exact ⟨J, hJ, hyJ 0⟩
      · rintro ⟨J, hJ, hyJ⟩; exact hJ_mem J hJ hyJ
    have hdisj : Set.PairwiseDisjoint (π₀.boxes : Set (BoxIntegral.Box (Fin 1)))
        (fun J ↦ Set.Ioc (J.lower 0) (J.upper 0)) := fun J₁ hJ₁ J₂ hJ₂ hne ↦
      Set.disjoint_left.mpr fun y hy₁ hy₂ ↦
        Set.disjoint_left.mp (π₀.pairwiseDisjoint hJ₁ hJ₂ hne)
          (fun i ↦ Fin.eq_zero i ▸ hy₁) (fun i ↦ Fin.eq_zero i ▸ hy₂)
    rw [hcov, integral_biUnion_finset π₀.boxes (fun _ _ ↦ measurableSet_Ioc) hdisj
      (fun J _ ↦ (hg.isRiemannIntegrableOn (J.lower 0) (J.upper 0)).integrableOn_Ioc)]
    have hconst (J : BoxIntegral.Box (Fin 1)) (c : ℝ) :
        ∫ _ in Set.Ioc (J.lower 0) (J.upper 0), c = c * (J.upper 0 - J.lower 0) := by
      rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr (J.lower_lt_upper 0).le), mul_comm]
    have hfin (J : BoxIntegral.Box (Fin 1)) : volume (Set.Ioc (J.lower 0) (J.upper 0)) ≠ ⊤ := by
      rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
    exact ⟨Finset.sum_le_sum fun J _ ↦ (hconst J (m J)) ▸
        setIntegral_mono_on (integrableOn_const (hs := hfin J))
          (hg.isRiemannIntegrableOn (J.lower 0) (J.upper 0)).integrableOn_Ioc measurableSet_Ioc
          fun y hy ↦ csInf_le (hJ_bddBelow J) ⟨y, Set.Ioc_subset_Icc_self hy, rfl⟩,
      Finset.sum_le_sum fun J _ ↦ (hconst J (M_box J)) ▸
        setIntegral_mono_on (hg.isRiemannIntegrableOn (J.lower 0) (J.upper 0)).integrableOn_Ioc
          (integrableOn_const (hs := hfin J)) measurableSet_Ioc
          fun y hy ↦ le_csSup (hJ_bddAbove J) ⟨y, Set.Ioc_subset_Icc_self hy, rfl⟩⟩
  refine ⟨max (max X₁ X₂) (max X₃ ((N : ℝ) + 1)), fun x hx ↦ ?_⟩
  have hx1 : X₁ ≤ x := ((le_max_left _ _).trans (le_max_left _ _)).trans hx
  have hx2 : X₂ ≤ x := ((le_max_right _ _).trans (le_max_left _ _)).trans hx
  have hx3 : X₃ ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hxN : (N : ℝ) + 1 ≤ x := ((le_max_right _ _).trans (le_max_right _ _)).trans hx
  -- Split `Ici 0` into `Ico 0 (x - N) ∪ Ico (x - N) x ∪ {x} ∪ Ioi x`
  have hIci_eq : ∫ t in Set.Ici (0 : ℝ), g (x - t) ∂μ =
      (∫ t in Set.Ico (0 : ℝ) (x - (N : ℝ)), g (x - t) ∂μ) +
      (∫ t in Set.Ico (x - (N : ℝ)) x, g (x - t) ∂μ) +
      g 0 * μ.real ({x} : Set ℝ) := by
    have hsplit1 : Set.Ici (0 : ℝ) = Set.Icc (0 : ℝ) x ∪ Set.Ioi x :=
      (Set.Icc_union_Ioi_eq_Ici (by linarith)).symm
    have hvan_Ioi : ∫ t in Set.Ioi x, g (x - t) ∂μ = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ hvan _ (by linarith [Set.mem_Ioi.mp ht])
    have hint_Ioi : IntegrableOn (fun t ↦ g (x - t)) (Set.Ioi x) μ :=
      (integrableOn_zero (μ := μ) (s := Set.Ioi x)).congr_fun
        (fun t ht ↦ (hvan _ (by linarith [Set.mem_Ioi.mp ht])).symm) measurableSet_Ioi
    have hdisj1 : Disjoint (Set.Icc (0 : ℝ) x) (Set.Ioi x) :=
      Set.disjoint_left.mpr fun _ ht1 ht2 ↦ not_lt.mpr ht1.2 ht2
    have hstep1 : ∫ t in Set.Ici (0 : ℝ), g (x - t) ∂μ =
        ∫ t in Set.Icc (0 : ℝ) x, g (x - t) ∂μ := by
      rw [hsplit1, setIntegral_union hdisj1 measurableSet_Ioi
        (hint_sub x Subset.rfl) hint_Ioi, hvan_Ioi, add_zero]
    have hsplit2 : Set.Icc (0 : ℝ) x = Set.Ico (0 : ℝ) x ∪ ({x} : Set ℝ) :=
      (Set.Ico_union_right (by linarith)).symm
    have hstep2 : ∫ t in Set.Icc (0 : ℝ) x, g (x - t) ∂μ =
        (∫ t in Set.Ico (0 : ℝ) x, g (x - t) ∂μ) + g 0 * μ.real ({x} : Set ℝ) := by
      rw [hsplit2, setIntegral_union (Set.disjoint_singleton_right.mpr Set.right_notMem_Ico)
        (measurableSet_singleton x) (hint_sub x Set.Ico_subset_Icc_self)
        (hint_sub x (Set.singleton_subset_iff.mpr ⟨by linarith, le_rfl⟩))]
      congr 1
      rw [Measure.restrict_singleton, integral_smul_measure, integral_dirac, smul_eq_mul,
        Measure.real_def, sub_self, mul_comm]
    have hsplit3 : Set.Ico (0 : ℝ) x =
        Set.Ico (0 : ℝ) (x - (N : ℝ)) ∪ Set.Ico (x - (N : ℝ)) x :=
      (Set.Ico_union_Ico_eq_Ico (by linarith) (by linarith)).symm
    have hdisj3 : Disjoint (Set.Ico (0 : ℝ) (x - (N : ℝ))) (Set.Ico (x - (N : ℝ)) x) :=
      Set.disjoint_left.mpr fun _ ht1 ht2 ↦ not_le.mpr ht1.2 ht2.1
    rw [hstep1, hstep2, hsplit3,
      setIntegral_union hdisj3 measurableSet_Ico
        (hint_sub x (s := Set.Ico 0 (x - N)) fun t ht ↦ ⟨ht.1, by linarith [ht.2]⟩)
        (hint_sub x (s := Set.Ico (x - N) x) fun t ht ↦ ⟨by linarith [ht.1], ht.2.le⟩)]
  -- Bound the tail on `Ico 0 (x - N)`
  have htail_bound : |∫ t in Set.Ico (0 : ℝ) (x - (N : ℝ)), g (x - t) ∂μ| < ε / 4 := by
    let K : ℕ := Nat.floor x + 1
    have hcover : Set.Ico (0 : ℝ) (x - (N : ℝ)) ⊆
        ⋃ k ∈ Finset.Ico N K, Set.Ico (max 0 (x - ((k : ℝ) + 1))) (x - (k : ℝ)) := fun t ht ↦ by
      simp only [Set.mem_iUnion, Finset.mem_Ico]
      let k : ℕ := (⌈x - t⌉ - 1).toNat
      have hxt_gt : (N : ℝ) < x - t := by linarith [ht.2]
      have hxt_le : x - t ≤ x := by linarith [ht.1]
      have hk_int : (k : ℤ) = ⌈x - t⌉ - 1 := Int.toNat_of_nonneg (by
        have : (N : ℤ) < ⌈x - t⌉ := Int.lt_ceil.mpr (by exact_mod_cast hxt_gt)
        omega)
      have hk_ge : N ≤ k := by
        have : (N : ℤ) < ⌈x - t⌉ := Int.lt_ceil.mpr (by exact_mod_cast hxt_gt)
        omega
      have hk_lt : k < K := by
        have h1 : (⌈x - t⌉ - 1 : ℤ) < (K : ℤ) := by
          have : ((⌈x - t⌉ - 1 : ℤ) : ℝ) < x - t := by
            push_cast; linarith [Int.ceil_lt_add_one (x - t)]
          have : x < (K : ℝ) := by dsimp only [K]; push_cast; exact Nat.lt_floor_add_one x
          exact_mod_cast (by linarith : ((⌈x - t⌉ - 1 : ℤ) : ℝ) < (K : ℝ))
        omega
      refine ⟨k, ⟨hk_ge, hk_lt⟩, max_le ht.1 ?_, ?_⟩
      · have hle : x - t ≤ ((k : ℝ) + 1) := by
          have := Int.le_ceil (x - t)
          have hk' : (k : ℝ) = (⌈x - t⌉ : ℝ) - 1 := by exact_mod_cast hk_int
          linarith
        linarith
      · have hgt : (k : ℝ) < x - t := by
          have := Int.ceil_lt_add_one (x - t)
          have hk' : (k : ℝ) = (⌈x - t⌉ : ℝ) - 1 := by exact_mod_cast hk_int
          linarith
        linarith
    have hstep_le :
        |∫ t in Set.Ico (0 : ℝ) (x - (N : ℝ)), g (x - t) ∂μ| ≤
          ∑ k ∈ Finset.Ico N K,
            ∫ t in Set.Ico (max 0 (x - ((k : ℝ) + 1))) (x - (k : ℝ)), |g (x - t)| ∂μ := by
      have h1 : |∫ t in Set.Ico (0 : ℝ) (x - (N : ℝ)), g (x - t) ∂μ| ≤
          ∫ t in Set.Ico (0 : ℝ) (x - (N : ℝ)), |g (x - t)| ∂μ := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun t ↦ g (x - t))
      refine h1.trans ?_
      have hint_k (k : ℕ) (hk : k ∈ Finset.Ico N K) :
          IntegrableOn (fun t ↦ |g (x - t)|)
            (Set.Ico (max 0 (x - ((k : ℝ) + 1))) (x - (k : ℝ))) μ :=
        (hint_sub x (s := Set.Ico (max 0 (x - ((k : ℝ) + 1))) (x - (k : ℝ))) fun t ht ↦
          ⟨(le_max_left _ _).trans ht.1, by linarith [ht.2, Nat.cast_nonneg (α := ℝ) k]⟩).abs
      have hmono : ∫ t in Set.Ico (0 : ℝ) (x - (N : ℝ)), |g (x - t)| ∂μ ≤
          ∫ t in ⋃ k ∈ Finset.Ico N K, Set.Ico (max 0 (x - ((k : ℝ) + 1))) (x - (k : ℝ)),
            |g (x - t)| ∂μ :=
        setIntegral_mono_set ((integrableOn_finset_iUnion).mpr hint_k)
          (Eventually.of_forall fun _ ↦ abs_nonneg _) hcover.eventuallySubset
      have hdisj_k : Set.PairwiseDisjoint (Finset.Ico N K : Set ℕ)
          (fun k ↦ Set.Ico (max 0 (x - ((k : ℝ) + 1))) (x - (k : ℝ))) := fun k₁ _ k₂ _ hne ↦
        Set.disjoint_left.mpr fun t ht₁ ht₂ ↦ by
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hle : ((k₁ : ℝ) + 1) ≤ (k₂ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
            linarith [(le_max_right _ _).trans ht₁.1, ht₂.2]
          · have hle : ((k₂ : ℝ) + 1) ≤ (k₁ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
            linarith [(le_max_right _ _).trans ht₂.1, ht₁.2]
      refine hmono.trans_eq ?_
      exact integral_biUnion_finset (Finset.Ico N K) (fun _ _ ↦ measurableSet_Ico) hdisj_k hint_k
    have hterm_le (k : ℕ) :
        ∫ t in Set.Ico (max 0 (x - ((k : ℝ) + 1))) (x - (k : ℝ)), |g (x - t)| ∂μ ≤
          (2 * M) * unitIntervalSup g (k : ℤ) := by
      have hfin : μ (Set.Ico (max 0 (x - ((k : ℝ) + 1))) (x - (k : ℝ))) ≠ ⊤ :=
        (measure_mono Set.Ico_subset_Icc_self |>.trans_lt isCompact_Icc.measure_lt_top).ne
      have h1 : ∫ t in Set.Ico (max 0 (x - ((k : ℝ) + 1))) (x - (k : ℝ)), |g (x - t)| ∂μ ≤
          ∫ _ in Set.Ico (max 0 (x - ((k : ℝ) + 1))) (x - (k : ℝ)), unitIntervalSup g (k : ℤ) ∂μ :=
        setIntegral_mono_on
          ((hint_sub x (s := Set.Ico (max 0 (x - ((k : ℝ) + 1))) (x - (k : ℝ))) fun t ht ↦
            ⟨(le_max_left _ _).trans ht.1,
              by linarith [ht.2, Nat.cast_nonneg (α := ℝ) k]⟩).abs)
          (integrableOn_const (hs := hfin)) measurableSet_Ico fun t ht ↦
            hg.summableUnitIntervalSup.abs_le_unitIntervalSup
              ⟨by push_cast; linarith [ht.2],
               by push_cast; linarith [(le_max_right _ _).trans ht.1]⟩
      rw [setIntegral_const, smul_eq_mul] at h1
      refine h1.trans (mul_le_mul_of_nonneg_right ?_ (unitIntervalSup_nonneg g _))
      by_cases hneg : 0 ≤ x - ((k : ℝ) + 1)
      · rw [max_eq_right hneg, show x - (k : ℝ) = (x - ((k : ℝ) + 1)) + 1 by ring]
        exact hM_Ico (x - ((k : ℝ) + 1)) hneg
      · push Not at hneg
        rw [max_eq_left hneg.le]
        have hsub : Set.Ico (0 : ℝ) (x - (k : ℝ)) ⊆ Set.Ico (0 : ℝ) (0 + 1) :=
          fun t ht ↦ ⟨ht.1, by linarith [ht.2]⟩
        have hfin0 : μ (Set.Ico (0 : ℝ) (0 + 1)) ≠ ⊤ :=
          (measure_mono Set.Ico_subset_Icc_self |>.trans_lt isCompact_Icc.measure_lt_top).ne
        exact (measureReal_mono hsub hfin0).trans (hM_Ico 0 le_rfl)
    have hsum_le : ∑ k ∈ Finset.Ico N K, (2 * M) * unitIntervalSup g (k : ℤ) ≤
        (2 * M) * ∑' j : ℕ, unitIntervalSup g ((j + N : ℕ) : ℤ) := by
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hshift : ∑ k ∈ Finset.Ico N K, unitIntervalSup g (k : ℤ) =
          ∑ j ∈ Finset.range (K - N), unitIntervalSup g ((j + N : ℕ) : ℤ) := by
        refine Finset.sum_bij (fun k _ ↦ k - N) (fun k hk ↦ ?_) (fun a ha b hb h ↦ ?_)
          (fun j hj ↦ ⟨j + N, ?_, by omega⟩) (fun k hk ↦ ?_)
        · rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega
        · rw [Finset.mem_Ico] at ha hb; omega
        · rw [Finset.mem_range] at hj; rw [Finset.mem_Ico]; omega
        · rw [Finset.mem_Ico] at hk; congr 1; omega
      rw [hshift]
      exact (hsup_nat.comp_injective (add_left_injective N)).sum_le_tsum _
        fun _ _ ↦ unitIntervalSup_nonneg g _
    have hfinal : (2 * M) * (∑' j : ℕ, unitIntervalSup g ((j + N : ℕ) : ℤ)) < ε / 4 := by
      calc (2 * M) * (∑' j : ℕ, unitIntervalSup g ((j + N : ℕ) : ℤ))
          ≤ (2 * M) * (ε / (4 * (2 * M + 1))) :=
            mul_le_mul_of_nonneg_left htail_sup.le (by positivity)
        _ < (2 * M + 1) * (ε / (4 * (2 * M + 1))) :=
            mul_lt_mul_of_pos_right (lt_add_one _) (by positivity)
        _ = ε / 4 := by field_simp [(by positivity : (0 : ℝ) < 2 * M + 1).ne']
    exact (hstep_le.trans ((Finset.sum_le_sum fun k _ ↦ hterm_le k).trans hsum_le)).trans_lt hfinal
  -- Sandwich the main part on `Ico (x - N) x`
  have hmain_sand :
      (∑ J ∈ π₀.boxes, m J * μ.real (Set.Ico (x - J.upper 0) (x - J.lower 0))) ≤
        (∫ t in Set.Ico (x - (N : ℝ)) x, g (x - t) ∂μ) ∧
      (∫ t in Set.Ico (x - (N : ℝ)) x, g (x - t) ∂μ) ≤
        (∑ J ∈ π₀.boxes, M_box J * μ.real (Set.Ico (x - J.upper 0) (x - J.lower 0))) := by
    have hcov_x : Set.Ico (x - (N : ℝ)) x =
        ⋃ J ∈ π₀.boxes, Set.Ico (x - J.upper 0) (x - J.lower 0) := by
      ext t; simp only [Set.mem_iUnion]
      constructor
      · intro ht
        have hxt : x - t ∈ Set.Ioc (0 : ℝ) (N : ℝ) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
        have hyI : (fun _ : Fin 1 ↦ x - t) ∈
            (TauCeti.BoxIntegral.intervalBox 0 (N : ℝ) hN_pos : Set (Fin 1 → ℝ)) :=
          TauCeti.BoxIntegral.mem_intervalBox.mpr hxt
        rw [← hπ₀p.iUnion_eq, BoxIntegral.Prepartition.mem_iUnion] at hyI
        obtain ⟨J, hJ, hyJ⟩ := hyI
        exact ⟨J, hJ, by linarith [(hyJ 0).2], by linarith [(hyJ 0).1]⟩
      · rintro ⟨J, hJ, htJ⟩
        have hxt : x - t ∈ Set.Ioc (0 : ℝ) (N : ℝ) :=
          hJ_mem J hJ ⟨by linarith [htJ.2], by linarith [htJ.1]⟩
        exact ⟨by linarith [hxt.2], by linarith [hxt.1]⟩
    have hdisj_x : Set.PairwiseDisjoint (π₀.boxes : Set (BoxIntegral.Box (Fin 1)))
        (fun J ↦ Set.Ico (x - J.upper 0) (x - J.lower 0)) := fun J₁ hJ₁ J₂ hJ₂ hne ↦
      Set.disjoint_left.mpr fun t ht₁ ht₂ ↦ by
        have h1 : (fun _ : Fin 1 ↦ x - t) ∈ (J₁ : Set (Fin 1 → ℝ)) := fun i ↦ by
          rw [Fin.eq_zero i]; exact ⟨by linarith [ht₁.2], by linarith [ht₁.1]⟩
        have h2 : (fun _ : Fin 1 ↦ x - t) ∈ (J₂ : Set (Fin 1 → ℝ)) := fun i ↦ by
          rw [Fin.eq_zero i]; exact ⟨by linarith [ht₂.2], by linarith [ht₂.1]⟩
        exact Set.disjoint_left.mp (π₀.pairwiseDisjoint hJ₁ hJ₂ hne) h1 h2
    have hint_J (J : BoxIntegral.Box (Fin 1)) (hJ : J ∈ π₀.boxes) :
        IntegrableOn (fun t ↦ g (x - t)) (Set.Ico (x - J.upper 0) (x - J.lower 0)) μ :=
      hint_sub x (s := Set.Ico (x - J.upper 0) (x - J.lower 0)) fun t ht ↦ by
        have hxt : x - t ∈ Set.Ioc (0 : ℝ) (N : ℝ) :=
          hJ_mem J hJ ⟨by linarith [ht.2], by linarith [ht.1]⟩
        exact ⟨by linarith [hxt.2], by linarith [hxt.1]⟩
    rw [hcov_x, integral_biUnion_finset π₀.boxes (fun _ _ ↦ measurableSet_Ico) hdisj_x hint_J]
    constructor
    · refine Finset.sum_le_sum fun J hJ ↦ ?_
      have hfin : μ (Set.Ico (x - J.upper 0) (x - J.lower 0)) ≠ ⊤ :=
        (measure_mono Set.Ico_subset_Icc_self |>.trans_lt isCompact_Icc.measure_lt_top).ne
      rw [show m J * μ.real (Set.Ico (x - J.upper 0) (x - J.lower 0)) =
          ∫ _ in Set.Ico (x - J.upper 0) (x - J.lower 0), m J ∂μ by
        rw [setIntegral_const, smul_eq_mul, mul_comm]]
      exact setIntegral_mono_on (integrableOn_const (hs := hfin)) (hint_J J hJ) measurableSet_Ico
        fun t ht ↦ csInf_le (hJ_bddBelow J) ⟨x - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩
    · refine Finset.sum_le_sum fun J hJ ↦ ?_
      have hfin : μ (Set.Ico (x - J.upper 0) (x - J.lower 0)) ≠ ⊤ :=
        (measure_mono Set.Ico_subset_Icc_self |>.trans_lt isCompact_Icc.measure_lt_top).ne
      rw [show M_box J * μ.real (Set.Ico (x - J.upper 0) (x - J.lower 0)) =
          ∫ _ in Set.Ico (x - J.upper 0) (x - J.lower 0), M_box J ∂μ by
        rw [setIntegral_const, smul_eq_mul, mul_comm]]
      exact setIntegral_mono_on (hint_J J hJ) (integrableOn_const (hs := hfin)) measurableSet_Ico
        fun t ht ↦ le_csSup (hJ_bddAbove J) ⟨x - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩
  have hosc_b : b * (∑ J ∈ π₀.boxes, M_box J * (J.upper 0 - J.lower 0) -
      ∑ J ∈ π₀.boxes, m J * (J.upper 0 - J.lower 0)) < ε / 8 := by
    have hrew : ∑ J ∈ π₀.boxes, M_box J * (J.upper 0 - J.lower 0) -
        ∑ J ∈ π₀.boxes, m J * (J.upper 0 - J.lower 0) =
        ∑ J ∈ π₀.boxes, (J.upper 0 - J.lower 0) * (M_box J - m J) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun J _ ↦ by ring
    rw [hrew]
    calc b * ∑ J ∈ π₀.boxes, (J.upper 0 - J.lower 0) * (M_box J - m J)
        ≤ b * δ_osc := mul_le_mul_of_nonneg_left hOsc hb0
      _ < (b + 1) * δ_osc := mul_lt_mul_of_pos_right (lt_add_one b) (by positivity)
      _ = ε / 8 := by dsimp only [δ_osc]; field_simp [(by positivity : (0 : ℝ) < b + 1).ne']
  have hd1 := hX₁ x hx1; rw [Real.dist_eq, abs_lt] at hd1
  have hd2 := hX₂ x hx2; rw [Real.dist_eq, abs_lt] at hd2
  have hd3 := hX₃ x hx3
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (abs_nonneg _) measureReal_nonneg)] at hd3
  have hmain_err :
      |(∫ t in Set.Ico (x - (N : ℝ)) x, g (x - t) ∂μ) -
        b * (∫ t in Set.Ioc (0 : ℝ) (N : ℝ), g t)| < ε / 4 := by
    rw [abs_lt]
    constructor
    · nlinarith [hmain_sand.1, hvol_sand.2, hd1.1, hosc_b]
    · nlinarith [hmain_sand.2, hvol_sand.1, hd2.2, hosc_b]
  have hsing_err : |g 0 * μ.real ({x} : Set ℝ)| < ε / 4 := by
    rwa [abs_mul, abs_of_nonneg measureReal_nonneg]
  rw [Real.dist_eq, hIci_eq]
  have hsplit_err :
      (∫ t in Set.Ico (0 : ℝ) (x - (N : ℝ)), g (x - t) ∂μ) +
        (∫ t in Set.Ico (x - (N : ℝ)) x, g (x - t) ∂μ) +
        g 0 * μ.real ({x} : Set ℝ) - b * (∫ t in Set.Ioi (0 : ℝ), g t) =
      (∫ t in Set.Ico (0 : ℝ) (x - (N : ℝ)), g (x - t) ∂μ) +
        ((∫ t in Set.Ico (x - (N : ℝ)) x, g (x - t) ∂μ) -
          b * (∫ t in Set.Ioc (0 : ℝ) (N : ℝ), g t)) +
        g 0 * μ.real ({x} : Set ℝ) +
        b * ((∫ t in Set.Ioc (0 : ℝ) (N : ℝ), g t) - (∫ t in Set.Ioi (0 : ℝ), g t)) := by ring
  rw [hsplit_err]
  have htri1 := abs_add_le
    ((∫ t in Set.Ico (0 : ℝ) (x - (N : ℝ)), g (x - t) ∂μ) +
      ((∫ t in Set.Ico (x - (N : ℝ)) x, g (x - t) ∂μ) -
        b * (∫ t in Set.Ioc (0 : ℝ) (N : ℝ), g t)) +
      g 0 * μ.real ({x} : Set ℝ))
    (b * ((∫ t in Set.Ioc (0 : ℝ) (N : ℝ), g t) - (∫ t in Set.Ioi (0 : ℝ), g t)))
  have htri2 := abs_add_le
    ((∫ t in Set.Ico (0 : ℝ) (x - (N : ℝ)), g (x - t) ∂μ) +
      ((∫ t in Set.Ico (x - (N : ℝ)) x, g (x - t) ∂μ) -
        b * (∫ t in Set.Ioc (0 : ℝ) (N : ℝ), g t)))
    (g 0 * μ.real ({x} : Set ℝ))
  have htri3 := abs_add_le
    (∫ t in Set.Ico (0 : ℝ) (x - (N : ℝ)), g (x - t) ∂μ)
    ((∫ t in Set.Ico (x - (N : ℝ)) x, g (x - t) ∂μ) -
      b * (∫ t in Set.Ioc (0 : ℝ) (N : ℝ), g t))
  rw [abs_mul, abs_of_nonneg hb0] at htri1
  linarith

/-- **Non-lattice vector renewal theorem from Blackwell's interval limit**: given a matrix `W` of
locally finite Borel measures satisfying `W_{ij}(x, x + h] → h * B_{ij}` for every `h > 0`, and a
Borel-measurable directly Riemann integrable forcing vector `z` vanishing on `(-∞, 0)`,
`(W * z)_i(x) → ∑_j B_{ij} ∫_{(0, ∞)} z_j(t) dt` as `x → +∞`. -/
theorem tendsto_radonRenewal_nonLattice_of_blackwell {ι : Type*} [Fintype ι]
    {W : Matrix ι ι (Measure ℝ)} {B : Matrix ι ι ℝ}
    (hW_loc : ∀ i j, IsLocallyFiniteMeasure (W i j))
    (hW_lim : ∀ i j, ∀ h > 0,
      Tendsto (fun x : ℝ ↦ (W i j).real (Set.Ioc x (x + h))) atTop (𝓝 (h * B i j)))
    {z : ι → ℝ → ℝ} (hz : ∀ j, IsDirectlyRiemannIntegrable (z j))
    (hz_meas : ∀ j, Measurable (z j)) (hvan : ∀ j (y : ℝ), y < 0 → z j y = 0) (i : ι) :
    Tendsto (fun x : ℝ ↦ matrixConvVec W z i x) atTop
      (𝓝 (∑ j : ι, B i j * ∫ t in Set.Ioi (0 : ℝ), z j t)) := by
  have hsum := tendsto_finsetSum Finset.univ fun j _ ↦
    have _ := hW_loc i j
    tendsto_setIntegral_Ici_nonLattice_of_blackwell (hW_lim i j) (hz j) (hz_meas j) (hvan j)
  exact hsum.congr fun x ↦ (matrixConvVec_apply W z i x).symm

end NonLatticeBlackwell


end ProbabilityTheory
