module

public import PaperLib.Analysis.Calculus.LiquidDrop.Variational

import PaperLib.Geometry.MeasureTheory.IsoperimetricStability.Truncation

/-!
# Coulomb `L¹` Continuity and Large-Volume Coordinate-Hyperplane Splitting

Quantitative Coulomb continuity and large-volume splitting estimates for Gamow's three-dimensional
liquid-drop functional on `EuclideanSpace ℝ (Fin 3)`:

1. **Symmetric-difference continuity of Coulomb self-energy**: `abs_coulombEnergyReal_sub_le`
   bounds `|coulombEnergyReal s - coulombEnergyReal t|` linearly in `volume.real (s ∆ t)` via the
   Riesz–Talenti bathtub bound on `newtonianPotential`.
2. **Coordinate-hyperplane splitting above volume `192`**:
   `exists_coordinateCut_liquidDropEnergy_lt` proves that every Borel subset `Ω ⊆ ℝ³` of finite
   perimeter and volume `V > 192` admits a coordinate half-space cut into two pieces in
   `[V / 8, 7 * V / 8]` strictly lowering total liquid-drop energy.
3. **Volume reduction for specific binding energy**: `exists_volume_le_specificEnergy_le` iterates
   coordinate splitting to reduce specific-energy minimization to Borel sets of volume at most
   `192`.

## Main declarations

- `PaperLib.LiquidDrop.abs_coulombEnergyReal_sub_le`
- `PaperLib.LiquidDrop.exists_coordinateCut_liquidDropEnergy_lt`
- `PaperLib.LiquidDrop.exists_volume_le_specificEnergy_le`

## References

* Otis Chodosh, Ian Ruohoniemi, *On minimizers in the liquid drop model*, arXiv:2401.04822
  (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace PaperLib.LiquidDrop

open Filter MeasureTheory Metric Module Set TauCeti
open scoped ENNReal NNReal RealInnerProductSpace Topology symmDiff

/-! ### 1. Symmetric-Difference Continuity of the Three-Dimensional Coulomb Energy -/

section CoulombContinuity

private lemma monotone_ballRadiusOfVolume' : Monotone ballRadiusOfVolume := fun _ _ hab ↦ by
  rw [ballRadiusOfVolume_def, ballRadiusOfVolume_def]; gcongr

private lemma coulombEnergyReal_sub_inter_le
    {s t : Set (EuclideanSpace ℝ (Fin 3))}
    (hs : NullMeasurableSet s volume) (hs_fin : volume s ≠ ⊤)
    (ht : NullMeasurableSet t volume) :
    0 ≤ coulombEnergyReal s - coulombEnergyReal (s ∩ t) ∧
      coulombEnergyReal s - coulombEnergyReal (s ∩ t) ≤
        2 * Real.pi * ballRadiusOfVolume (volume.real s) ^ 2 * volume.real (s \ t) := by
  have hc : NullMeasurableSet (s ∩ t) volume := hs.inter ht
  have hd : NullMeasurableSet (s \ t) volume := hs.diff ht
  have hc_fin : volume (s ∩ t) ≠ ⊤ :=
    ((measure_mono inter_subset_left).trans_lt hs_fin.lt_top).ne
  have hd_fin : volume (s \ t) ≠ ⊤ :=
    ((measure_mono sdiff_subset).trans_lt hs_fin.lt_top).ne
  have hinter0 : volume ((s ∩ t) ∩ (s \ t)) = 0 := by
    rw [show (s ∩ t) ∩ (s \ t) = ∅ by ext x; simp, measure_empty]
  have hinter0' : volume ((s \ t) ∩ (s ∩ t)) = 0 := by rw [inter_comm]; exact hinter0
  have hunion : (s ∩ t) ∪ (s \ t) = s := inter_union_sdiff s t
  have hsplit : coulombEnergy s =
      coulombEnergy (s ∩ t) + (coulombEnergy (s \ t) + coulombInteraction (s ∩ t) (s \ t)) := by
    conv_lhs => rw [← hunion]
    rw [coulombEnergy_union hd hinter0, add_assoc]
  have hrem_le : coulombEnergy (s \ t) + coulombInteraction (s ∩ t) (s \ t) ≤
      coulombInteraction (s \ t) s := by
    calc coulombEnergy (s \ t) + coulombInteraction (s ∩ t) (s \ t)
        ≤ 1 * coulombInteraction (s \ t) (s \ t) + coulombInteraction (s \ t) (s ∩ t) := by
          rw [coulombEnergy_eq_half_coulombInteraction, coulombInteraction_comm (s ∩ t)]
          gcongr; norm_num
      _ = coulombInteraction (s \ t) ((s \ t) ∪ (s ∩ t)) := by
          rw [one_mul, coulombInteraction_union_right _ hc hinter0']
      _ = coulombInteraction (s \ t) s := by rw [union_comm, hunion]
  have hIs_fin : coulombInteraction (s \ t) s ≠ ⊤ :=
    coulombInteraction_ne_top hd hd_fin hs hs_fin
  have hrem_fin : coulombEnergy (s \ t) + coulombInteraction (s ∩ t) (s \ t) ≠ ⊤ :=
    (hrem_le.trans_lt hIs_fin.lt_top).ne
  have hDc_fin : coulombEnergy (s ∩ t) ≠ ⊤ := coulombEnergy_ne_top hc hc_fin
  have hsub_eq : coulombEnergyReal s - coulombEnergyReal (s ∩ t) =
      (coulombEnergy (s \ t) + coulombInteraction (s ∩ t) (s \ t)).toReal := by
    rw [coulombEnergyReal_def, coulombEnergyReal_def, hsplit,
      ENNReal.toReal_add hDc_fin hrem_fin, add_sub_cancel_left]
  refine ⟨hsub_eq ▸ ENNReal.toReal_nonneg, ?_⟩
  rw [hsub_eq]
  calc (coulombEnergy (s \ t) + coulombInteraction (s ∩ t) (s \ t)).toReal
      ≤ (coulombInteraction (s \ t) s).toReal := ENNReal.toReal_mono hIs_fin hrem_le
    _ = ∫ x in s \ t, newtonianPotential s x :=
        (setIntegral_newtonianPotential hs hs_fin hd hd_fin).symm
    _ ≤ ∫ _ in s \ t, (2 * Real.pi * ballRadiusOfVolume (volume.real s) ^ 2) := by
        refine setIntegral_mono_ae_restrict
          (integrableOn_newtonianPotential hs hs_fin hd hd_fin)
          (integrableOn_const hd_fin)
          (Eventually.of_forall fun x ↦
            newtonianPotential_le_two_pi_mul_ballRadiusOfVolume_sq hs hs_fin x)
    _ = 2 * Real.pi * ballRadiusOfVolume (volume.real s) ^ 2 * volume.real (s \ t) := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]

/-- **`L¹` Continuity Bound for Three-Dimensional Coulomb Self-Energy**: for any finite-volume
null-measurable sets `s, t ⊆ ℝ³`, `|coulombEnergyReal s - coulombEnergyReal t|` is bounded by
`2 * π * ballRadiusOfVolume (volume.real s + volume.real t) ^ 2 * volume.real (s ∆ t)`. -/
theorem abs_coulombEnergyReal_sub_le
    {s t : Set (EuclideanSpace ℝ (Fin 3))}
    (hs : NullMeasurableSet s volume) (hs_fin : volume s ≠ ⊤)
    (ht : NullMeasurableSet t volume) (ht_fin : volume t ≠ ⊤) :
    |coulombEnergyReal s - coulombEnergyReal t| ≤
      2 * Real.pi * ballRadiusOfVolume (volume.real s + volume.real t) ^ 2 *
        volume.real (s ∆ t) := by
  set R := ballRadiusOfVolume (volume.real s + volume.real t)
  have hsd_fin : volume (s ∆ t) ≠ ⊤ :=
    ((measure_mono symmDiff_subset_union).trans_lt
      ((measure_union_le s t).trans_lt (ENNReal.add_lt_top.mpr ⟨hs_fin.lt_top, ht_fin.lt_top⟩))).ne
  have hs_bound := coulombEnergyReal_sub_inter_le hs hs_fin ht
  have ht_bound := coulombEnergyReal_sub_inter_le ht ht_fin hs
  rw [inter_comm t s] at ht_bound
  have hRs : ballRadiusOfVolume (volume.real s) ≤ R :=
    monotone_ballRadiusOfVolume' (le_add_of_nonneg_right measureReal_nonneg)
  have hRt : ballRadiusOfVolume (volume.real t) ≤ R :=
    monotone_ballRadiusOfVolume' (le_add_of_nonneg_left measureReal_nonneg)
  have hds : volume.real (s \ t) ≤ volume.real (s ∆ t) :=
    measureReal_mono subset_union_left hsd_fin
  have hdt : volume.real (t \ s) ≤ volume.real (s ∆ t) :=
    measureReal_mono subset_union_right hsd_fin
  have h1 : coulombEnergyReal s - coulombEnergyReal (s ∩ t) ≤
      2 * Real.pi * R ^ 2 * volume.real (s ∆ t) :=
    hs_bound.2.trans (by have := ballRadiusOfVolume_nonneg (volume.real s); gcongr)
  have h2 : coulombEnergyReal t - coulombEnergyReal (s ∩ t) ≤
      2 * Real.pi * R ^ 2 * volume.real (s ∆ t) :=
    ht_bound.2.trans (by have := ballRadiusOfVolume_nonneg (volume.real t); gcongr)
  rw [abs_sub_le_iff]
  exact ⟨by linarith [hs_bound.1, ht_bound.1], by linarith [hs_bound.1, ht_bound.1]⟩

end CoulombContinuity

/-! ### 2. Coordinate-Hyperplane Splitting for Large-Volume Sets -/

section CoordinateSplitting

private lemma volume_coord_hyperplane_eq_zero (i : Fin 3) (c : ℝ) :
    volume {x : EuclideanSpace ℝ (Fin 3) | x i = c} = 0 := by
  let e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single i 1
  let L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ := (EuclideanSpace.proj i).toLinearMap
  let H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)) :=
    AffineSubspace.mk' (c • e) (LinearMap.ker L)
  have hH_ne : H ≠ ⊤ := by
    intro htop
    have hmem : ((c + 1) • e) ∈ H := htop ▸ AffineSubspace.mem_top ℝ _ ((c + 1) • e)
    rw [AffineSubspace.mem_mk', vsub_eq_sub, LinearMap.mem_ker] at hmem
    have : L ((c + 1) • e - c • e) = 1 := by simp [L, e]
    linarith
  have hsub : {x : EuclideanSpace ℝ (Fin 3) | x i = c} ⊆ (H : Set (EuclideanSpace ℝ (Fin 3))) := by
    intro x hx
    change x.ofLp i = c at hx
    rw [AffineSubspace.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, LinearMap.mem_ker]
    change x.ofLp i - (c • e).ofLp i = 0
    simp [e, hx]
  exact measure_mono_null hsub (Measure.addHaar_affineSubspace volume H hH_ne)

private lemma continuous_coord_sublevel_volume
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : MeasurableSet Ω) (hfin : volume Ω ≠ ⊤)
    (i : Fin 3) :
    Continuous (fun t : ℝ ↦ volume.real (Ω ∩ {x | x i ≤ t})) ∧
      Tendsto (fun t : ℝ ↦ volume.real (Ω ∩ {x | x i ≤ t})) atBot (𝓝 0) ∧
      Tendsto (fun t : ℝ ↦ volume.real (Ω ∩ {x | x i ≤ t})) atTop (𝓝 (volume.real Ω)) := by
  have hfin_μ : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hfin.lt_top⟩
  let ind (t : ℝ) : EuclideanSpace ℝ (Fin 3) → ℝ :=
    ({x : EuclideanSpace ℝ (Fin 3) | x i ≤ t}).indicator fun _ ↦ 1
  have heq (t : ℝ) : volume.real (Ω ∩ {x | x i ≤ t}) = ∫ x in Ω, ind t x := by
    have hm : MeasurableSet {x : EuclideanSpace ℝ (Fin 3) | x i ≤ t} :=
      measurableSet_le (EuclideanSpace.proj i).continuous.measurable measurable_const
    dsimp only [ind]
    rw [setIntegral_indicator hm, setIntegral_const, smul_eq_mul, mul_one, inter_comm]
  simp_rw [heq]
  have hmeas (t : ℝ) : AEStronglyMeasurable (ind t) (volume.restrict Ω) :=
    aestronglyMeasurable_const.indicator
      (measurableSet_le (EuclideanSpace.proj i).continuous.measurable measurable_const)
  have hbound (t : ℝ) : ∀ᵐ x ∂volume.restrict Ω, ‖ind t x‖ ≤ (1 : ℝ) :=
    Eventually.of_forall fun x ↦ by dsimp only [ind]; by_cases hx : x i ≤ t <;> simp [hx]
  refine ⟨continuous_iff_continuousAt.mpr fun t₀ ↦ ?_, ?_, ?_⟩
  · rw [ContinuousAt]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (Eventually.of_forall hmeas) (Eventually.of_forall hbound) (integrable_const 1) ?_
    have hnull : ∀ᵐ x ∂volume.restrict Ω, x i ≠ t₀ := by
      rw [ae_iff, Measure.restrict_apply' hΩ]
      simp only [not_not]
      exact measure_mono_null inter_subset_left (volume_coord_hyperplane_eq_zero i t₀)
    filter_upwards [hnull] with x hxne
    rcases lt_or_gt_of_ne hxne with hlt | hgt
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioi_mem_nhds hlt] with t ht
      have h1 : x ∈ {y : EuclideanSpace ℝ (Fin 3) | y i ≤ t₀} := hlt.le
      have h2 : x ∈ {y : EuclideanSpace ℝ (Fin 3) | y i ≤ t} := ht.le
      simp [ind, h1, h2]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [Iio_mem_nhds hgt] with t ht
      have h1 : x ∉ {y : EuclideanSpace ℝ (Fin 3) | y i ≤ t₀} := not_le.mpr hgt
      have h2 : x ∉ {y : EuclideanSpace ℝ (Fin 3) | y i ≤ t} := not_le.mpr ht
      simp [ind, h1, h2]
  · have h0 : ∫ _ : EuclideanSpace ℝ (Fin 3) in Ω, (0 : ℝ) = 0 := integral_zero _ _
    rw [← h0]
    exact tendsto_integral_filter_of_dominated_convergence (l := atBot) (fun _ ↦ (1 : ℝ))
      (Eventually.of_forall hmeas) (Eventually.of_forall hbound) (integrable_const 1)
      (Eventually.of_forall fun x ↦ tendsto_const_nhds.congr' <| by
        filter_upwards [Iio_mem_atBot (x i)] with t ht
        have h1 : x ∉ {y : EuclideanSpace ℝ (Fin 3) | y i ≤ t} := not_le.mpr ht
        simp [ind, h1])
  · have h1 : ∫ _ : EuclideanSpace ℝ (Fin 3) in Ω, (1 : ℝ) = volume.real Ω := by
      rw [setIntegral_const, smul_eq_mul, mul_one]
    rw [← h1]
    exact tendsto_integral_filter_of_dominated_convergence (l := atTop) (fun _ ↦ (1 : ℝ))
      (Eventually.of_forall hmeas) (Eventually.of_forall hbound) (integrable_const 1)
      (Eventually.of_forall fun x ↦ tendsto_const_nhds.congr' <| by
        filter_upwards [Ici_mem_atTop (x i)] with t ht
        have h2 : x ∈ {y : EuclideanSpace ℝ (Fin 3) | y i ≤ t} := ht
        simp [ind, h2])

private lemma norm_le_sum_abs_fin_three (z : EuclideanSpace ℝ (Fin 3)) :
    ‖z‖ ≤ |z 0| + |z 1| + |z 2| := by
  refine (sq_le_sq₀ (norm_nonneg z) (by positivity)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs]
  have h0 : |z 0| ^ 2 = (z 0) ^ 2 := sq_abs (z 0)
  have h1 : |z 1| ^ 2 = (z 1) ^ 2 := sq_abs (z 1)
  have h2 : |z 2| ^ 2 = (z 2) ^ 2 := sq_abs (z 2)
  nlinarith [abs_nonneg (z 0), abs_nonneg (z 1), abs_nonneg (z 2)]

private lemma lintegral_coord_coulombInteraction_ge
    {Ωcore Ω : Set (EuclideanSpace ℝ (Fin 3))} (hcore_meas : MeasurableSet Ωcore)
    {a b : Fin 3 → ℝ} (hab : ∀ x ∈ Ωcore, ∀ i : Fin 3, a i ≤ x i ∧ x i ≤ b i)
    (hsub : Ωcore ⊆ Ω) (i : Fin 3) :
    (∫⁻ x in Ωcore, ∫⁻ y in Ωcore, ENNReal.ofReal (y i - x i) * (‖x - y‖ₑ)⁻¹) ≤
      ∫⁻ t in Ioo (a i) (b i),
        coulombInteraction (Ω ∩ {x | x i ≤ t}) (Ω ∩ {x | t < x i}) := by
  have hm_x : Measurable fun x : EuclideanSpace ℝ (Fin 3) ↦ x i :=
    (EuclideanSpace.proj i).continuous.measurable
  let ker : (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) × ℝ → ℝ≥0∞ :=
    fun p ↦ (Ico (p.1.1 i) (p.1.2 i)).indicator (fun _ ↦ 1) p.2 * (‖p.1.1 - p.1.2‖ₑ)⁻¹
  have hK_meas : Measurable ker := by
    have hind : Measurable
        fun p : (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) × ℝ ↦
          (Ico (p.1.1 i) (p.1.2 i)).indicator (fun _ ↦ (1 : ℝ≥0∞)) p.2 := by
      rw [show (fun p : (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) × ℝ ↦
          (Ico (p.1.1 i) (p.1.2 i)).indicator (fun _ ↦ (1 : ℝ≥0∞)) p.2) =
          {p | p.1.1 i ≤ p.2 ∧ p.2 < p.1.2 i}.indicator (fun _ ↦ 1) by
        ext; simp [Set.indicator]]
      exact measurable_const.indicator
        ((measurableSet_le (hm_x.comp measurable_fst.fst) measurable_snd).inter
          (measurableSet_lt measurable_snd (hm_x.comp measurable_fst.snd)))
    exact hind.mul ((continuous_fst.fst.sub continuous_fst.snd).eNorm.measurable.inv)
  have hpt (t : ℝ) :
      (∫⁻ x in Ωcore, ∫⁻ y in Ωcore, ker ((x, y), t)) ≤
        coulombInteraction (Ω ∩ {x | x i ≤ t}) (Ω ∩ {x | t < x i}) := by
    have hm_le : MeasurableSet {x : EuclideanSpace ℝ (Fin 3) | x i ≤ t} :=
      measurableSet_le hm_x measurable_const
    have hm_gt : MeasurableSet {y : EuclideanSpace ℝ (Fin 3) | t < y i} :=
      measurableSet_lt measurable_const hm_x
    have hinner (x : EuclideanSpace ℝ (Fin 3)) :
        (∫⁻ y in Ωcore, ker ((x, y), t)) =
          {z : EuclideanSpace ℝ (Fin 3) | z i ≤ t}.indicator
            (fun z ↦ ∫⁻ y in Ωcore ∩ {y | t < y i}, (‖z - y‖ₑ)⁻¹) x := by
      by_cases hx : x i ≤ t
      · rw [indicator_of_mem hx, inter_comm Ωcore, ← Measure.restrict_restrict hm_gt,
          ← lintegral_indicator hm_gt]
        refine lintegral_congr fun y ↦ ?_
        dsimp only [ker]
        by_cases hy : t < y i <;> simp [hx, hy]
      · rw [indicator_of_notMem hx]
        have h0 : ∀ y, ker ((x, y), t) = 0 := fun y ↦ by dsimp only [ker]; simp [hx]
        simp [h0]
    simp_rw [hinner]
    rw [lintegral_indicator hm_le, Measure.restrict_restrict hm_le, inter_comm _ Ωcore]
    exact coulombInteraction_mono
      (inter_subset_inter_left _ hsub) (inter_subset_inter_left _ hsub)
  refine le_trans ?_ (lintegral_mono hpt)
  have houter_meas : Measurable
      (Function.uncurry fun (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) ↦
        ∫⁻ y in Ωcore, ker ((x, y), t)) := by
    have h1 : Measurable
        fun q : (ℝ × EuclideanSpace ℝ (Fin 3)) × EuclideanSpace ℝ (Fin 3) ↦
          ker ((q.1.2, q.2), q.1.1) :=
      hK_meas.comp ((measurable_fst.snd.prodMk measurable_snd).prodMk measurable_fst.fst)
    exact h1.lintegral_prod_right'
  rw [lintegral_lintegral_swap houter_meas.aemeasurable]
  refine lintegral_mono_ae ((ae_restrict_mem hcore_meas).mono fun x hx ↦ ?_)
  have hinner_meas : Measurable
      (Function.uncurry fun (t : ℝ) (y : EuclideanSpace ℝ (Fin 3)) ↦ ker ((x, y), t)) :=
    hK_meas.comp ((measurable_const.prodMk measurable_snd).prodMk measurable_fst)
  rw [lintegral_lintegral_swap hinner_meas.aemeasurable]
  refine lintegral_mono_ae ((ae_restrict_mem hcore_meas).mono fun y hy ↦ ?_)
  dsimp only [ker]
  rw [lintegral_mul_const _ (measurable_const.indicator measurableSet_Ico),
    lintegral_indicator measurableSet_Ico, Measure.restrict_restrict measurableSet_Ico]
  simp only [lintegral_const, Measure.restrict_apply_univ, one_mul]
  gcongr
  rw [← Real.volume_Ioo]
  exact measure_mono fun t ht ↦ ⟨⟨ht.1.le, ht.2⟩,
    (hab x hx i).1.trans_lt ht.1, ht.2.trans_le (hab y hy i).2⟩

private def coordTermKernel (i : Fin 3) (x y : EuclideanSpace ℝ (Fin 3)) : ℝ≥0∞ :=
  ENNReal.ofReal (y i - x i) * (‖x - y‖ₑ)⁻¹

private def coordSumKernel (x y : EuclideanSpace ℝ (Fin 3)) : ℝ≥0∞ :=
  coordTermKernel 0 x y + coordTermKernel 1 x y + coordTermKernel 2 x y

private lemma measurable_coordTermKernel_uncurry (i : Fin 3) :
    Measurable (Function.uncurry (coordTermKernel i)) := by
  have hm_x : Measurable fun x : EuclideanSpace ℝ (Fin 3) ↦ x i :=
    (EuclideanSpace.proj i).continuous.measurable
  exact (ENNReal.measurable_ofReal.comp
    ((hm_x.comp measurable_snd).sub (hm_x.comp measurable_fst))).mul
    ((continuous_fst.sub continuous_snd).eNorm.measurable.inv)

private lemma measurable_coordSumKernel_uncurry :
    Measurable (Function.uncurry coordSumKernel) := by
  change Measurable fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
    coordTermKernel 0 p.1 p.2 + coordTermKernel 1 p.1 p.2 + coordTermKernel 2 p.1 p.2
  exact Measurable.add
    (Measurable.add (measurable_coordTermKernel_uncurry 0) (measurable_coordTermKernel_uncurry 1))
    (measurable_coordTermKernel_uncurry 2)

private lemma one_le_coordSumKernel_add_swap {x y : EuclideanSpace ℝ (Fin 3)} (hyx : y ≠ x) :
    (1 : ℝ≥0∞) ≤ coordSumKernel x y + coordSumKernel y x := by
  have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx.symm)
  have h1 : (1 : ℝ≥0∞) = ENNReal.ofReal ‖x - y‖ * (‖x - y‖ₑ)⁻¹ := by
    rw [← ofReal_norm,
      ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top]
  have hrev : (‖y - x‖ₑ)⁻¹ = (‖x - y‖ₑ)⁻¹ := by
    rw [← ofReal_norm, ← ofReal_norm, norm_sub_rev]
  have habs_le (i : Fin 3) : ENNReal.ofReal |(x - y) i| ≤
      ENNReal.ofReal (y i - x i) + ENNReal.ofReal (x i - y i) := by
    change ENNReal.ofReal |x i - y i| ≤ _
    rcases le_total (x i) (y i) with hle | hge
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]; exact le_self_add
    · rw [abs_of_nonneg (sub_nonneg.mpr hge)]; exact le_add_self
  have hsum_ge : ENNReal.ofReal ‖x - y‖ ≤
      (ENNReal.ofReal (y 0 - x 0) + ENNReal.ofReal (y 1 - x 1) +
          ENNReal.ofReal (y 2 - x 2)) +
        (ENNReal.ofReal (x 0 - y 0) + ENNReal.ofReal (x 1 - y 1) +
          ENNReal.ofReal (x 2 - y 2)) := by
    calc ENNReal.ofReal ‖x - y‖
        ≤ ENNReal.ofReal (|(x - y) 0| + |(x - y) 1| + |(x - y) 2|) :=
          ENNReal.ofReal_le_ofReal (norm_le_sum_abs_fin_three (x - y))
      _ = ENNReal.ofReal |(x - y) 0| + ENNReal.ofReal |(x - y) 1| +
            ENNReal.ofReal |(x - y) 2| := by
          rw [ENNReal.ofReal_add (by positivity) (abs_nonneg _),
            ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
      _ ≤ (ENNReal.ofReal (y 0 - x 0) + ENNReal.ofReal (x 0 - y 0)) +
            (ENNReal.ofReal (y 1 - x 1) + ENNReal.ofReal (x 1 - y 1)) +
            (ENNReal.ofReal (y 2 - x 2) + ENNReal.ofReal (x 2 - y 2)) :=
          add_le_add (add_le_add (habs_le 0) (habs_le 1)) (habs_le 2)
      _ = (ENNReal.ofReal (y 0 - x 0) + ENNReal.ofReal (y 1 - x 1) +
              ENNReal.ofReal (y 2 - x 2)) +
            (ENNReal.ofReal (x 0 - y 0) + ENNReal.ofReal (x 1 - y 1) +
              ENNReal.ofReal (x 2 - y 2)) := by ac_rfl
  calc (1 : ℝ≥0∞)
      = ENNReal.ofReal ‖x - y‖ * (‖x - y‖ₑ)⁻¹ := h1
    _ ≤ ((ENNReal.ofReal (y 0 - x 0) + ENNReal.ofReal (y 1 - x 1) +
            ENNReal.ofReal (y 2 - x 2)) +
          (ENNReal.ofReal (x 0 - y 0) + ENNReal.ofReal (x 1 - y 1) +
            ENNReal.ofReal (x 2 - y 2))) * (‖x - y‖ₑ)⁻¹ :=
        mul_le_mul_left hsum_ge _
    _ = coordSumKernel x y + coordSumKernel y x := by
        simp only [coordSumKernel, coordTermKernel, hrev, add_mul]

private lemma sum_lintegral_coord_coulombInteraction_ge
    {Ωcore : Set (EuclideanSpace ℝ (Fin 3))} (hcore_meas : MeasurableSet Ωcore)
    (hcore_fin : volume Ωcore ≠ ⊤)
    {a b : Fin 3 → ℝ} (hab : ∀ x ∈ Ωcore, ∀ i : Fin 3, a i ≤ x i ∧ x i ≤ b i)
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hsub : Ωcore ⊆ Ω) :
    ENNReal.ofReal (volume.real Ωcore ^ 2 / 2) ≤
      ∑ i : Fin 3, ∫⁻ t in Ioo (a i) (b i),
        coulombInteraction (Ω ∩ {x | x i ≤ t}) (Ω ∩ {x | t < x i}) := by
  let S := ∑ i : Fin 3, ∫⁻ t in Ioo (a i) (b i),
    coulombInteraction (Ω ∩ {x | x i ≤ t}) (Ω ∩ {x | t < x i})
  let I := ∫⁻ x in Ωcore, ∫⁻ y in Ωcore, coordSumKernel x y
  have hmy (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
      Measurable (coordTermKernel i x) :=
    (measurable_coordTermKernel_uncurry i).comp (measurable_const.prodMk measurable_id)
  have hI_le_S : I ≤ S := by
    have hmy01 (x : EuclideanSpace ℝ (Fin 3)) :
        Measurable fun y ↦ coordTermKernel 0 x y + coordTermKernel 1 x y :=
      (hmy 0 x).add (hmy 1 x)
    have hmx (i : Fin 3) :
        Measurable fun x ↦ ∫⁻ y in Ωcore, coordTermKernel i x y :=
      (measurable_coordTermKernel_uncurry i).lintegral_prod_right'
    have hmx01 : Measurable fun x ↦
        (∫⁻ y in Ωcore, coordTermKernel 0 x y) + ∫⁻ y in Ωcore, coordTermKernel 1 x y :=
      (hmx 0).add (hmx 1)
    have h1 (x : EuclideanSpace ℝ (Fin 3)) :
        (∫⁻ y in Ωcore, coordSumKernel x y) =
          (∫⁻ y in Ωcore, coordTermKernel 0 x y) +
            (∫⁻ y in Ωcore, coordTermKernel 1 x y) +
            ∫⁻ y in Ωcore, coordTermKernel 2 x y := by
      dsimp only [coordSumKernel]
      rw [lintegral_add_left (hmy01 x), lintegral_add_left (hmy 0 x)]
    have hsplit_I : I = (∫⁻ x in Ωcore, ∫⁻ y in Ωcore, coordTermKernel 0 x y) +
        (∫⁻ x in Ωcore, ∫⁻ y in Ωcore, coordTermKernel 1 x y) +
        (∫⁻ x in Ωcore, ∫⁻ y in Ωcore, coordTermKernel 2 x y) := by
      dsimp only [I]
      simp_rw [h1]
      rw [lintegral_add_left hmx01, lintegral_add_left (hmx 0)]
    rw [hsplit_I]
    dsimp only [S]
    rw [Fin.sum_univ_three]
    exact add_le_add
      (add_le_add (lintegral_coord_coulombInteraction_ge hcore_meas hab hsub 0)
        (lintegral_coord_coulombInteraction_ge hcore_meas hab hsub 1))
      (lintegral_coord_coulombInteraction_ge hcore_meas hab hsub 2)
  have hswap_I : I = ∫⁻ x in Ωcore, ∫⁻ y in Ωcore, coordSumKernel y x :=
    lintegral_lintegral_swap measurable_coordSumKernel_uncurry.aemeasurable
  have hsq_le : volume Ωcore * volume Ωcore ≤ 2 * S := by
    have hm_xy (x : EuclideanSpace ℝ (Fin 3)) : Measurable (coordSumKernel x) := by
      unfold coordSumKernel
      exact ((hmy 0 x).add (hmy 1 x)).add (hmy 2 x)
    have hm_int_xy : Measurable fun x ↦ ∫⁻ y in Ωcore, coordSumKernel x y :=
      measurable_coordSumKernel_uncurry.lintegral_prod_right'
    calc volume Ωcore * volume Ωcore
        = ∫⁻ _ in Ωcore, ∫⁻ _ in Ωcore, (1 : ℝ≥0∞) := by simp
      _ ≤ ∫⁻ x in Ωcore, ∫⁻ y in Ωcore, (coordSumKernel x y + coordSumKernel y x) := by
          refine lintegral_mono fun x ↦ lintegral_mono_ae ?_
          filter_upwards [ae_restrict_of_ae (volume.ae_ne x)] with y hyx
          exact one_le_coordSumKernel_add_swap hyx
      _ = I + ∫⁻ x in Ωcore, ∫⁻ y in Ωcore, coordSumKernel y x := by
          have hinner_add (x : EuclideanSpace ℝ (Fin 3)) :
              (∫⁻ y in Ωcore, (coordSumKernel x y + coordSumKernel y x)) =
                (∫⁻ y in Ωcore, coordSumKernel x y) + ∫⁻ y in Ωcore, coordSumKernel y x :=
            lintegral_add_left (hm_xy x) _
          simp_rw [hinner_add]
          exact lintegral_add_left hm_int_xy _
      _ = 2 * I := by rw [← hswap_I, two_mul]
      _ ≤ 2 * S := mul_le_mul_right hI_le_S 2
  have hlhs : ENNReal.ofReal (volume.real Ωcore ^ 2) = volume Ωcore * volume Ωcore := by
    rw [sq, ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal hcore_fin]
  have hhalf : ENNReal.ofReal (volume.real Ωcore ^ 2 / 2) =
      (1 / 2 : ℝ≥0∞) * (volume Ωcore * volume Ωcore) := by
    rw [div_eq_inv_mul, ENNReal.ofReal_mul (by norm_num), hlhs, one_div,
      ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  rw [hhalf]
  calc (1 / 2 : ℝ≥0∞) * (volume Ωcore * volume Ωcore)
      ≤ (1 / 2 : ℝ≥0∞) * (2 * S) := mul_le_mul_right hsq_le _
    _ = S := by
        rw [one_div, ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

/-- **Coordinate-Hyperplane Splitting Above Volume `192`**: every Borel set `Ω ⊆ ℝ³` of finite
perimeter and finite volume `V = volume.real Ω > 192` admits a coordinate direction `i : Fin 3`
and threshold `t : ℝ` splitting `Ω` into `Ω⁻ = Ω ∩ {x | x i ≤ t}` and `Ω⁺ = Ω ∩ {x | t < x i}`
with volumes in `[V / 8, 7 * V / 8]` and strictly smaller total liquid-drop energy. -/
theorem exists_coordinateCut_liquidDropEnergy_lt
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : MeasurableSet Ω) (hfin : volume Ω ≠ ⊤)
    (hP : perimeter volume ⊤ Ω < ⊤) (hV : 192 < volume.real Ω) :
    ∃ (i : Fin 3) (t : ℝ),
      let Ω_lo := Ω ∩ {x : EuclideanSpace ℝ (Fin 3) | x i ≤ t}
      let Ω_hi := Ω ∩ {x : EuclideanSpace ℝ (Fin 3) | t < x i}
      volume.real Ω_lo ∈ Icc (volume.real Ω / 8) (7 * volume.real Ω / 8) ∧
        volume.real Ω_hi ∈ Icc (volume.real Ω / 8) (7 * volume.real Ω / 8) ∧
        perimeter volume ⊤ Ω_lo < ⊤ ∧ perimeter volume ⊤ Ω_hi < ⊤ ∧
        liquidDropEnergyReal Ω_lo + liquidDropEnergyReal Ω_hi < liquidDropEnergyReal Ω := by
  set V := volume.real Ω
  have hV_pos : 0 < V := by linarith
  let F : Fin 3 → ℝ → ℝ := fun i t ↦ volume.real (Ω ∩ {x | x i ≤ t})
  have hF_mono (i : Fin 3) : Monotone (F i) := fun t₁ t₂ hle ↦
    measureReal_mono (inter_subset_inter_right Ω fun _ hx ↦ le_trans hx hle)
      ((measure_mono inter_subset_left).trans_lt hfin.lt_top).ne
  have hF_sum (i : Fin 3) (t : ℝ) :
      F i t + volume.real (Ω ∩ {x | t < x i}) = V := by
    have hm : MeasurableSet {x : EuclideanSpace ℝ (Fin 3) | t < x i} :=
      measurableSet_lt measurable_const (EuclideanSpace.proj i).continuous.measurable
    have hd : Disjoint (Ω ∩ {x | x i ≤ t}) (Ω ∩ {x | t < x i}) :=
      disjoint_left.mpr fun x h1 h2 ↦
        not_lt_of_ge (show x i ≤ t from h1.2) (show t < x i from h2.2)
    have hu : (Ω ∩ {x | x i ≤ t}) ∪ (Ω ∩ {x | t < x i}) = Ω := by
      ext x; simp only [mem_union, mem_inter_iff, mem_ofPred_eq]
      exact ⟨fun h ↦ h.elim And.left And.left,
        fun hx ↦ (le_or_gt (x i) t).imp (fun h ↦ ⟨hx, h⟩) (fun h ↦ ⟨hx, h⟩)⟩
    rw [← measureReal_union hd (hΩ.inter hm)
      ((measure_mono inter_subset_left).trans_lt hfin.lt_top).ne
      ((measure_mono inter_subset_left).trans_lt hfin.lt_top).ne, hu]
  have hex_ab (i : Fin 3) : ∃ a b : ℝ, a < b ∧ F i a = V / 8 ∧ F i b = 7 * V / 8 := by
    obtain ⟨hcont, hbot, htop⟩ := continuous_coord_sublevel_volume hΩ hfin i
    obtain ⟨T₀, hT₀⟩ := (hbot.eventually (Iio_mem_nhds (by positivity : 0 < V / 8))).exists
    obtain ⟨T₁, hT₁⟩ := (htop.eventually (Ioi_mem_nhds (by linarith : 7 * V / 8 < V))).exists
    let T_hi := max T₀ T₁
    have hlo_hi : T₀ ≤ T_hi := le_max_left T₀ T₁
    have hFT_hi : 7 * V / 8 < F i T_hi := hT₁.trans_le (hF_mono i (le_max_right T₀ T₁))
    obtain ⟨a, ha_mem, ha_eq⟩ := intermediate_value_Icc hlo_hi hcont.continuousOn
      ⟨hT₀.le, by linarith⟩
    change F i a = V / 8 at ha_eq
    obtain ⟨b, hb_mem, hb_eq⟩ := intermediate_value_Icc ha_mem.2 hcont.continuousOn
      ⟨by dsimp only [F] at ha_eq ⊢; linarith, hFT_hi.le⟩
    change F i b = 7 * V / 8 at hb_eq
    have hab_lt : a < b := lt_of_le_of_ne hb_mem.1 fun h ↦ by subst h; linarith
    exact ⟨a, b, hab_lt, ha_eq, hb_eq⟩
  choose a b hab_lt hFa hFb using hex_ab
  let Ωcore : Set (EuclideanSpace ℝ (Fin 3)) := Ω ∩ {x | ∀ i : Fin 3, a i < x i ∧ x i ≤ b i}
  have hcore_meas : MeasurableSet Ωcore := by
    have h1 : {x : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, a i < x i ∧ x i ≤ b i} =
        ⋂ i : Fin 3, ({x | a i < x i} ∩ {x | x i ≤ b i}) := by ext x; simp
    dsimp only [Ωcore]; rw [h1]
    exact hΩ.inter (MeasurableSet.iInter fun i ↦
      (measurableSet_lt measurable_const (EuclideanSpace.proj i).continuous.measurable).inter
        (measurableSet_le (EuclideanSpace.proj i).continuous.measurable measurable_const))
  have hcore_fin : volume Ωcore ≠ ⊤ :=
    ((measure_mono inter_subset_left).trans_lt hfin.lt_top).ne
  have hcore_vol : V / 4 ≤ volume.real Ωcore := by
    let bad : Fin 3 → Set (EuclideanSpace ℝ (Fin 3)) := fun i ↦
      (Ω ∩ {x | x i ≤ a i}) ∪ (Ω ∩ {x | b i < x i})
    have hdiff_sub : Ω \ Ωcore ⊆ bad 0 ∪ bad 1 ∪ bad 2 := by
      intro x ⟨hxΩ, hxnot⟩
      have hex : ∃ i : Fin 3, x i ≤ a i ∨ b i < x i := by
        by_contra! hall
        exact hxnot ⟨hxΩ, fun i ↦ ⟨(hall i).1, (hall i).2⟩⟩
      rcases hex with ⟨i, hle | hgt⟩
      · fin_cases i
        · exact Or.inl (Or.inl (Or.inl ⟨hxΩ, hle⟩))
        · exact Or.inl (Or.inr (Or.inl ⟨hxΩ, hle⟩))
        · exact Or.inr (Or.inl ⟨hxΩ, hle⟩)
      · fin_cases i
        · exact Or.inl (Or.inl (Or.inr ⟨hxΩ, hgt⟩))
        · exact Or.inl (Or.inr (Or.inr ⟨hxΩ, hgt⟩))
        · exact Or.inr (Or.inr ⟨hxΩ, hgt⟩)
    have hbad_le (i : Fin 3) : volume.real (bad i) ≤ V / 4 := by
      have hgt : volume.real (Ω ∩ {x | b i < x i}) = V / 8 := by
        linarith [hF_sum i (b i), hFb i]
      calc volume.real (bad i)
          ≤ F i (a i) + volume.real (Ω ∩ {x | b i < x i}) := measureReal_union_le _ _
        _ = V / 4 := by rw [hFa i, hgt]; ring
    have hbad_union_fin : volume (bad 0 ∪ bad 1 ∪ bad 2) ≠ ⊤ := by
      have hb_sub : bad 0 ∪ bad 1 ∪ bad 2 ⊆ Ω :=
        union_subset (union_subset
          (union_subset inter_subset_left inter_subset_left)
          (union_subset inter_subset_left inter_subset_left))
          (union_subset inter_subset_left inter_subset_left)
      exact ((measure_mono hb_sub).trans_lt hfin.lt_top).ne
    have hdiff_le : volume.real (Ω \ Ωcore) ≤ 3 * V / 4 := by
      have h01 : volume.real (bad 0 ∪ bad 1) ≤ volume.real (bad 0) + volume.real (bad 1) :=
        measureReal_union_le (bad 0) (bad 1)
      calc volume.real (Ω \ Ωcore)
          ≤ volume.real (bad 0 ∪ bad 1 ∪ bad 2) := measureReal_mono hdiff_sub hbad_union_fin
        _ ≤ volume.real (bad 0 ∪ bad 1) + volume.real (bad 2) := measureReal_union_le _ _
        _ ≤ 3 * V / 4 := by linarith [hbad_le 0, hbad_le 1, hbad_le 2]
    have hpart : volume.real Ωcore + volume.real (Ω \ Ωcore) = V := by
      have hu : Ωcore ∪ (Ω \ Ωcore) = Ω := by
        ext x; by_cases hx : x ∈ Ωcore <;>
          simp [hx, show x ∈ Ωcore → x ∈ Ω from fun h ↦ h.1]
      rw [← measureReal_union disjoint_sdiff_self_right (hΩ.diff hcore_meas) hcore_fin
        ((measure_mono sdiff_subset).trans_lt hfin.lt_top).ne, hu]
    linarith
  have hcoul_lb : ENNReal.ofReal (V ^ 2 / 32) ≤
      ∑ i : Fin 3, ∫⁻ t in Ioo (a i) (b i),
        coulombInteraction (Ω ∩ {x | x i ≤ t}) (Ω ∩ {x | t < x i}) := by
    refine le_trans (ENNReal.ofReal_le_ofReal ?_)
      (sum_lintegral_coord_coulombInteraction_ge hcore_meas hcore_fin
        (fun x hx i ↦ ⟨(hx.2 i).1.le, (hx.2 i).2⟩) inter_subset_left)
    have hsq : (V / 4) ^ 2 ≤ volume.real Ωcore ^ 2 :=
      pow_le_pow_left₀ (by positivity) hcore_vol 2
    linarith
  have hcut_all (i : Fin 3) : ∃ m : ℝ → ℝ,
      Measurable m ∧ (∀ t, 0 ≤ m t) ∧ Integrable m volume ∧ ∫ t, m t ≤ 2 * V ∧
      ∀ᵐ t : ℝ, perimeter volume ⊤ (Ω ∩ {x | x i ≤ t}) < ⊤ ∧
        perimeter volume ⊤ (Ω ∩ {x | t < x i}) < ⊤ ∧
        (perimeter volume ⊤ (Ω ∩ {x | x i ≤ t})).toReal +
          (perimeter volume ⊤ (Ω ∩ {x | t < x i})).toReal ≤
          (perimeter volume ⊤ Ω).toReal + m t := by
    let e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single i 1
    have he : ‖e‖ = 1 := by simp [e]
    let g : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ ⟪e, x⟫
    have hg_eq : g = innerSL ℝ e := rfl
    have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g := hg_eq ▸ (innerSL ℝ e).contDiff
    have hg_norm (x : EuclideanSpace ℝ (Fin 3)) : ‖fderiv ℝ g x‖ = 1 := by
      rw [hg_eq, ContinuousLinearMap.fderiv, innerSL_apply_norm, he]
    have hg_int : IntegrableOn (fun x ↦ ‖fderiv ℝ g x‖) Ω volume := by
      simp_rw [hg_norm]; exact integrableOn_const hfin
    have hgx (x : EuclideanSpace ℝ (Fin 3)) : g x = x i := by
      simp [g, e, EuclideanSpace.inner_single_left]
    obtain ⟨m, hm1, hm2, hm3, hm4, hm5⟩ :=
      PaperLib.Geometry.MeasureTheory.exists_integrable_perimeter_sublevel_add_superlevel_le
        hΩ.nullMeasurableSet hP hg_cd hg_int
    simp_rw [hgx] at hm5
    have hint_val : ∫ x in Ω, ‖fderiv ℝ g x‖ = V := by
      simp_rw [hg_norm]; rw [setIntegral_const, smul_eq_mul, mul_one]
    rw [hint_val] at hm4
    exact ⟨m, hm1, hm2, hm3, hm4, hm5⟩
  choose m hm_meas hm_nn hm_int hm_le hm_ae using hcut_all
  have hm_sum_ub : ∑ i : Fin 3, ∫⁻ t in Ioo (a i) (b i), ENNReal.ofReal (m i t) ≤
      ENNReal.ofReal (6 * V) := by
    have h_each (i : Fin 3) :
        ∫⁻ t in Ioo (a i) (b i), ENNReal.ofReal (m i t) ≤ ENNReal.ofReal (2 * V) := by
      calc ∫⁻ t in Ioo (a i) (b i), ENNReal.ofReal (m i t)
          ≤ ∫⁻ t, ENNReal.ofReal (m i t) := setLIntegral_le_lintegral _ _
        _ = ENNReal.ofReal (∫ t, m i t) :=
            (ofReal_integral_eq_lintegral_ofReal (hm_int i) (ae_of_all _ (hm_nn i))).symm
        _ ≤ ENNReal.ofReal (2 * V) := ENNReal.ofReal_le_ofReal (hm_le i)
    calc ∑ i : Fin 3, ∫⁻ t in Ioo (a i) (b i), ENNReal.ofReal (m i t)
        ≤ ∑ _ : Fin 3, ENNReal.ofReal (2 * V) := Finset.sum_le_sum fun i _ ↦ h_each i
      _ = ENNReal.ofReal (6 * V) := by
          rw [Fin.sum_univ_three, ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  have hstrict_sum :
      ∑ i : Fin 3, ∫⁻ t in Ioo (a i) (b i), ENNReal.ofReal (m i t) <
        ∑ i : Fin 3, ∫⁻ t in Ioo (a i) (b i),
          coulombInteraction (Ω ∩ {x | x i ≤ t}) (Ω ∩ {x | t < x i}) :=
    hm_sum_ub.trans_lt
      (((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
        (by nlinarith : 6 * V < V ^ 2 / 32)).trans_le hcoul_lb)
  obtain ⟨i, -, hi_lt⟩ : ∃ i ∈ (Finset.univ : Finset (Fin 3)),
      ∫⁻ t in Ioo (a i) (b i), ENNReal.ofReal (m i t) <
        ∫⁻ t in Ioo (a i) (b i),
          coulombInteraction (Ω ∩ {x | x i ≤ t}) (Ω ∩ {x | t < x i}) := by
    by_contra! hall
    exact hstrict_sum.not_ge (Finset.sum_le_sum hall)
  have hnot_ae : ¬ ∀ᵐ t ∂volume.restrict (Ioo (a i) (b i)),
      coulombInteraction (Ω ∩ {x | x i ≤ t}) (Ω ∩ {x | t < x i}) ≤ ENNReal.ofReal (m i t) :=
    fun hae ↦ hi_lt.not_ge (lintegral_mono_ae hae)
  have hex_t : ∃ t ∈ Ioo (a i) (b i),
      ENNReal.ofReal (m i t) <
        coulombInteraction (Ω ∩ {x | x i ≤ t}) (Ω ∩ {x | t < x i}) ∧
      perimeter volume ⊤ (Ω ∩ {x | x i ≤ t}) < ⊤ ∧
      perimeter volume ⊤ (Ω ∩ {x | t < x i}) < ⊤ ∧
      (perimeter volume ⊤ (Ω ∩ {x | x i ≤ t})).toReal +
        (perimeter volume ⊤ (Ω ∩ {x | t < x i})).toReal ≤
        (perimeter volume ⊤ Ω).toReal + m i t := by
    by_contra! hall
    refine hnot_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae (hm_ae i)]
      with t htIoo ⟨hp1, hp2, hp3⟩
    by_contra! hgt
    exact absurd hp3 (not_le_of_gt (hall t htIoo hgt hp1 hp2))
  obtain ⟨t, htIoo, hJ_gt, hPlo, hPhi, hPcut⟩ := hex_t
  set Ω_lo := Ω ∩ {x : EuclideanSpace ℝ (Fin 3) | x i ≤ t}
  set Ω_hi := Ω ∩ {x : EuclideanSpace ℝ (Fin 3) | t < x i}
  have hv_lo : volume.real Ω_lo ∈ Icc (V / 8) (7 * V / 8) :=
    ⟨hFa i ▸ hF_mono i htIoo.1.le, hFb i ▸ hF_mono i htIoo.2.le⟩
  have hv_hi : volume.real Ω_hi ∈ Icc (V / 8) (7 * V / 8) := by
    have hsum := hF_sum i t
    change volume.real Ω_lo + volume.real Ω_hi = V at hsum
    exact ⟨by linarith [hv_lo.2], by linarith [hv_lo.1]⟩
  refine ⟨i, t, hv_lo, hv_hi, hPlo, hPhi, ?_⟩
  have hm_hi : NullMeasurableSet Ω_hi volume :=
    (hΩ.inter (measurableSet_lt measurable_const
      (EuclideanSpace.proj i).continuous.measurable)).nullMeasurableSet
  have hm_lo : NullMeasurableSet Ω_lo volume :=
    (hΩ.inter (measurableSet_le
      (EuclideanSpace.proj i).continuous.measurable measurable_const)).nullMeasurableSet
  have hfin_lo : volume Ω_lo ≠ ⊤ := ((measure_mono inter_subset_left).trans_lt hfin.lt_top).ne
  have hfin_hi : volume Ω_hi ≠ ⊤ := ((measure_mono inter_subset_left).trans_lt hfin.lt_top).ne
  have hinter0 : volume (Ω_lo ∩ Ω_hi) = 0 := by
    rw [show Ω_lo ∩ Ω_hi = ∅ from eq_empty_of_forall_notMem fun x ⟨h1, h2⟩ ↦
      not_lt_of_ge (show x i ≤ t from h1.2) (show t < x i from h2.2), measure_empty]
  have hunion : Ω_lo ∪ Ω_hi = Ω := by
    ext x; simp only [Ω_lo, Ω_hi, mem_union, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun h ↦ h.elim And.left And.left,
      fun hx ↦ (le_or_gt (x i) t).imp (fun h ↦ ⟨hx, h⟩) (fun h ↦ ⟨hx, h⟩)⟩
  have hD_lo : coulombEnergy Ω_lo ≠ ⊤ := coulombEnergy_ne_top hm_lo hfin_lo
  have hD_hi : coulombEnergy Ω_hi ≠ ⊤ := coulombEnergy_ne_top hm_hi hfin_hi
  have hD_Ω : coulombEnergy Ω ≠ ⊤ := coulombEnergy_ne_top hΩ.nullMeasurableSet hfin
  have hJ_fin : coulombInteraction Ω_lo Ω_hi ≠ ⊤ :=
    coulombInteraction_ne_top hm_lo hfin_lo hm_hi hfin_hi
  have hD_split : coulombEnergyReal Ω =
      coulombEnergyReal Ω_lo + coulombEnergyReal Ω_hi + (coulombInteraction Ω_lo Ω_hi).toReal := by
    rw [coulombEnergyReal_def, ← hunion, coulombEnergy_union hm_hi hinter0,
      ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hD_lo, hD_hi⟩) hJ_fin,
      ENNReal.toReal_add hD_lo hD_hi, ← coulombEnergyReal_def, ← coulombEnergyReal_def]
  have hJ_gt_real : m i t < (coulombInteraction Ω_lo Ω_hi).toReal :=
    (ENNReal.ofReal_lt_iff_lt_toReal (hm_nn i t) hJ_fin).mp hJ_gt
  rw [liquidDropEnergyReal_eq_add hPlo.ne hD_lo,
    liquidDropEnergyReal_eq_add hPhi.ne hD_hi,
    liquidDropEnergyReal_eq_add hP.ne hD_Ω]
  linarith

/-- **Reduction of Specific Energy to Volume at Most `192`**: for every Borel set `Ω₀ ⊆ ℝ³` with
`0 < volume Ω₀ < ⊤` and `liquidDropEnergy Ω₀ ≠ ⊤`, there exists a Borel subset `Ω ⊆ ℝ³` with
`0 < volume Ω`, `volume Ω ≤ ENNReal.ofReal 192`, `liquidDropEnergy Ω ≠ ⊤`, and
`liquidDropEnergyReal Ω / volume.real Ω ≤ liquidDropEnergyReal Ω₀ / volume.real Ω₀`. -/
theorem exists_volume_le_specificEnergy_le
    {Ω₀ : Set (EuclideanSpace ℝ (Fin 3))} (hΩ₀ : MeasurableSet Ω₀)
    (hpos₀ : 0 < volume Ω₀) (hfin₀ : volume Ω₀ ≠ ⊤) (hE₀ : liquidDropEnergy Ω₀ ≠ ⊤) :
    ∃ Ω : Set (EuclideanSpace ℝ (Fin 3)),
      MeasurableSet Ω ∧ 0 < volume Ω ∧ volume Ω ≤ ENNReal.ofReal 192 ∧ liquidDropEnergy Ω ≠ ⊤ ∧
        liquidDropEnergyReal Ω / volume.real Ω ≤ liquidDropEnergyReal Ω₀ / volume.real Ω₀ := by
  have hstep : ∀ n : ℕ, ∀ A : Set (EuclideanSpace ℝ (Fin 3)),
      MeasurableSet A → 0 < volume A → volume A ≠ ⊤ → liquidDropEnergy A ≠ ⊤ →
      volume.real A ≤ (8 / 7 : ℝ) ^ n * 192 →
      ∃ Ω : Set (EuclideanSpace ℝ (Fin 3)),
        MeasurableSet Ω ∧ 0 < volume Ω ∧ volume Ω ≤ ENNReal.ofReal 192 ∧
          liquidDropEnergy Ω ≠ ⊤ ∧
          liquidDropEnergyReal Ω / volume.real Ω ≤ liquidDropEnergyReal A / volume.real A := by
    intro n
    induction n with
    | zero =>
      intro A hA hposA hfinA hEA hvA
      rw [pow_zero, one_mul] at hvA
      exact ⟨A, hA, hposA, ofReal_measureReal hfinA ▸ ENNReal.ofReal_le_ofReal hvA, hEA, le_rfl⟩
    | succ n ih =>
      intro A hA hposA hfinA hEA hvA
      rcases le_or_gt (volume.real A) 192 with hle192 | hgt192
      · exact ⟨A, hA, hposA, ofReal_measureReal hfinA ▸ ENNReal.ofReal_le_ofReal hle192, hEA,
          le_rfl⟩
      have hPA : perimeter volume ⊤ A < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦
        hEA (by rw [liquidDropEnergy_def, htop, top_add])
      obtain ⟨i, t, hv_lo, hv_hi, hPlo, hPhi, hlt_sum⟩ :=
        exists_coordinateCut_liquidDropEnergy_lt hA hfinA hPA hgt192
      set A_lo := A ∩ {x : EuclideanSpace ℝ (Fin 3) | x i ≤ t}
      set A_hi := A ∩ {x : EuclideanSpace ℝ (Fin 3) | t < x i}
      have hm_lo : MeasurableSet A_lo :=
        hA.inter (measurableSet_le (EuclideanSpace.proj i).continuous.measurable measurable_const)
      have hm_hi : MeasurableSet A_hi :=
        hA.inter (measurableSet_lt measurable_const (EuclideanSpace.proj i).continuous.measurable)
      have hfin_lo : volume A_lo ≠ ⊤ := ((measure_mono inter_subset_left).trans_lt hfinA.lt_top).ne
      have hfin_hi : volume A_hi ≠ ⊤ := ((measure_mono inter_subset_left).trans_lt hfinA.lt_top).ne
      have hVA_pos : 0 < volume.real A := by linarith
      have hv_lo_pos : 0 < volume.real A_lo :=
        (by positivity : 0 < volume.real A / 8).trans_le hv_lo.1
      have hv_hi_pos : 0 < volume.real A_hi :=
        (by positivity : 0 < volume.real A / 8).trans_le hv_hi.1
      have hpos_lo : 0 < volume A_lo :=
        pos_iff_ne_zero.mpr fun h0 ↦ hv_lo_pos.ne' (by simp [measureReal_def, h0])
      have hpos_hi : 0 < volume A_hi :=
        pos_iff_ne_zero.mpr fun h0 ↦ hv_hi_pos.ne' (by simp [measureReal_def, h0])
      have hE_lo : liquidDropEnergy A_lo ≠ ⊤ :=
        ENNReal.add_ne_top.mpr ⟨hPlo.ne, coulombEnergy_ne_top hm_lo.nullMeasurableSet hfin_lo⟩
      have hE_hi : liquidDropEnergy A_hi ≠ ⊤ :=
        ENNReal.add_ne_top.mpr ⟨hPhi.ne, coulombEnergy_ne_top hm_hi.nullMeasurableSet hfin_hi⟩
      have hsum_V : volume.real A_lo + volume.real A_hi = volume.real A := by
        have hd : Disjoint A_lo A_hi :=
          disjoint_left.mpr fun x h1 h2 ↦
            not_lt_of_ge (show x i ≤ t from h1.2) (show t < x i from h2.2)
        have hu : A_lo ∪ A_hi = A := by
          ext x; simp only [A_lo, A_hi, mem_union, mem_inter_iff, mem_ofPred_eq]
          exact ⟨fun h ↦ h.elim And.left And.left,
            fun hx ↦ (le_or_gt (x i) t).imp (fun h ↦ ⟨hx, h⟩) (fun h ↦ ⟨hx, h⟩)⟩
        rw [← measureReal_union hd hm_hi hfin_lo hfin_hi, hu]
      have hbetter :
          liquidDropEnergyReal A_lo / volume.real A_lo ≤
            liquidDropEnergyReal A / volume.real A ∨
          liquidDropEnergyReal A_hi / volume.real A_hi ≤
            liquidDropEnergyReal A / volume.real A := by
        by_contra! hboth
        have h1 := (lt_div_iff₀ hv_lo_pos).mp hboth.1
        have h2 := (lt_div_iff₀ hv_hi_pos).mp hboth.2
        have hsum_ge : liquidDropEnergyReal A ≤
            liquidDropEnergyReal A_lo + liquidDropEnergyReal A_hi := by
          calc liquidDropEnergyReal A
              = (liquidDropEnergyReal A / volume.real A) *
                  (volume.real A_lo + volume.real A_hi) := by
                rw [hsum_V, div_mul_cancel₀ _ hVA_pos.ne']
            _ = (liquidDropEnergyReal A / volume.real A) * volume.real A_lo +
                  (liquidDropEnergyReal A / volume.real A) * volume.real A_hi := by ring
            _ ≤ liquidDropEnergyReal A_lo + liquidDropEnergyReal A_hi := by linarith
        linarith
      have hcap : 7 * volume.real A / 8 ≤ (8 / 7 : ℝ) ^ n * 192 := by
        calc 7 * volume.real A / 8
            ≤ 7 * ((8 / 7 : ℝ) ^ (n + 1) * 192) / 8 := by gcongr
          _ = (8 / 7 : ℝ) ^ n * 192 := by rw [pow_succ]; ring
      rcases hbetter with hlo | hhi
      · obtain ⟨Ω, h1, h2, h3, h4, h5⟩ :=
          ih A_lo hm_lo hpos_lo hfin_lo hE_lo (hv_lo.2.trans hcap)
        exact ⟨Ω, h1, h2, h3, h4, h5.trans hlo⟩
      · obtain ⟨Ω, h1, h2, h3, h4, h5⟩ :=
          ih A_hi hm_hi hpos_hi hfin_hi hE_hi (hv_hi.2.trans hcap)
        exact ⟨Ω, h1, h2, h3, h4, h5.trans hhi⟩
  have htop : Tendsto (fun n : ℕ ↦ (8 / 7 : ℝ) ^ n * 192) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).atTop_mul_const (by norm_num)
  obtain ⟨n, hn⟩ := (htop.eventually_ge_atTop (volume.real Ω₀)).exists
  exact hstep n Ω₀ hΩ₀ hpos₀ hfin₀ hE₀ hn

end CoordinateSplitting

end PaperLib.LiquidDrop
