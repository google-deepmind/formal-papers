module

public import PaperLib.MeasureTheory.Geometric.ConeFlattening
public import PaperLib.MeasureTheory.Geometric.AlbertiConeExhaustion
public import PaperLib.MeasureTheory.Geometric.EuclideanDavid
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Baire.Lemmas

import PaperLib.MeasureTheory.Covering.AsymptoticallyDoubling
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# Bate's Lipschitz Perturbation Theorem for Purely Unrectifiable Sets

This module combines `OneLipschitzContent`, `MixedChainPotential`, `ConeFlattening`,
`AlbertiDichotomy`, `AlbertiConeExhaustion`, and `EuclideanDavid` to prove
**Bate (2020) Theorem 1.1** (*Purely unrectifiable metric spaces and perturbations of
Lipschitz functions*, *Acta Math.* 224 (2020), Theorem 1.1; cited as Theorem 6.3
 in Bate (2022)):

- On any complete metric Borel space `X`, for all dimensions `m n: ℕ` and any purely
  `n`-unrectifiable subset `S ⊆ X` with `μH[n] S < ⊤` and `(μH[n].restrict S)`-almost everywhere
  positive `n`-dimensional lower ball density (`0 < lowerBallDensity ((μH[n]).restrict S) n x`), the
  set `{f: OneLipschitzMap X (EuclideanSpace ℝ (Fin m)) | μH[n] (f '' S) = 0}` contains a dense
  `Gδ` subset of `OneLipschitzMap X (EuclideanSpace ℝ (Fin m))`, hence is residual (comeager) and
  dense.

## Main declarations

- `MeasureTheory.hausdorffMeasure_eq_zero_iff_hausdorffContent_eq_zero`: for `0 ≤ d`,
  `μH[d] E = 0 ↔ hausdorffContent d E = 0` in any extended metric Borel space.
- `MeasureTheory.hausdorffMeasure_euclideanSpace_eq_zero_of_lt`: for `m < n`, `μH[n] E = 0` in
  `EuclideanSpace ℝ (Fin m)`.
- `MeasureTheory.dense_setOf_hausdorffContent_image_lt_of_isCompact`: on any metric Borel space
  `X` (`1 ≤ n ≤ m`), for compact purely `n`-unrectifiable `K ⊆ X` with `μH[n] K < ⊤` and a.e.
  positive `lowerBallDensity`, `{f: OneLipschitzMap X (EuclideanSpace ℝ (Fin m)) |
  hausdorffContent n (f '' K) < c}` is dense for every `c > 0`.
- `MeasureTheory.exists_dense_isGδ_oneLipschitzMap_hausdorffMeasure_image_eq_zero`,
  `MeasureTheory.mem_residual_oneLipschitzMap_hausdorffMeasure_image_eq_zero`,
  `MeasureTheory.mem_residual_oneLipschitzMap_hausdorffMeasure_image_eq_zero_of_liminf_pos`,
  `MeasureTheory.dense_oneLipschitzMap_hausdorffMeasure_image_eq_zero`,
  `MeasureTheory.exists_oneLipschitzMap_dist_lt_hausdorffMeasure_image_eq_zero`: Bate's Lipschitz
  perturbation theorem (`IsGδ` density, `residual` membership, `Dense`, and `ε`-perturbation).
- `MeasureTheory.lipschitzPerturbation_positiveWitness_singleton`,
  `MeasureTheory.lipschitzPerturbation_negativeWitness_unitInterval`: `[Nontrivial]` positive and
  negative witnesses demonstrating sharpness of `PurelyUnrectifiable`.

## References

* David Bate, *Characterising rectifiable metric spaces using tangent spaces*, arXiv:2109.12371
  (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Metric Set TopologicalSpace MeasureTheory Module
open scoped ENNReal NNReal Topology InnerProductSpace

namespace MeasureTheory

/-! ### Part 1: Hausdorff Content Nullity Equivalence and Edge Dimensions -/

section ContentNullity

/-- For `0 ≤ d`, `d`-dimensional Hausdorff measure vanishes on `E` if and only if `d`-dimensional
Hausdorff content vanishes on `E`: any countable cover of `d`-sum `< min ε (r ^ d)` automatically
consists of sets of diameter `≤ r`. -/
theorem hausdorffMeasure_eq_zero_iff_hausdorffContent_eq_zero {Y : Type*} [EMetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {d : ℝ} (hd : 0 ≤ d) (E : Set Y) :
    μH[d] E = 0 ↔ hausdorffContent d E = 0 := by
  refine ⟨fun h0 ↦ nonpos_iff_eq_zero.mp ((hausdorffContent_le_hausdorffMeasure d E).trans_eq h0),
    fun h0 ↦ ?_⟩
  rcases eq_or_lt_of_le hd with rfl | hd_pos
  · have hlt : hausdorffContent 0 E < 1 := h0 ▸ zero_lt_one
    rw [hausdorffContent_def] at hlt
    simp only [iInf_lt_iff, exists_prop] at hlt
    obtain ⟨t, hcov, hsum⟩ := hlt
    have hempty : E = ∅ := eq_empty_of_subset_empty fun x hx ↦ by
      obtain ⟨k, hxk⟩ := mem_iUnion.mp (hcov hx)
      have hge : (1 : ℝ≥0∞) ≤ ∑' m, ⨆ _ : (t m).Nonempty, ediam (t m) ^ (0 : ℝ) :=
        le_trans (by rw [iSup_pos ⟨x, hxk⟩, ENNReal.rpow_zero])
          (le_tsum (fun m ↦ ⨆ _ : (t m).Nonempty, ediam (t m) ^ (0 : ℝ)) k)
      exact absurd (hge.trans_lt hsum) (lt_irrefl _)
    simp [hempty]
  · rw [Measure.hausdorffMeasure_apply]
    refine nonpos_iff_eq_zero.mp (iSup₂_le fun r hr ↦ le_of_forall_gt fun ε hε ↦ ?_)
    have hr_pos : 0 < r ^ d := by
      rcases eq_or_ne r ⊤ with rfl | hr_top
      · simp [ENNReal.top_rpow_of_pos hd_pos]
      · exact ENNReal.rpow_pos hr hr_top
    have hlt : hausdorffContent d E < min ε (r ^ d) := h0 ▸ lt_min hε hr_pos
    rw [hausdorffContent_def] at hlt
    simp only [iInf_lt_iff, exists_prop] at hlt
    obtain ⟨t, hcov, hsum⟩ := hlt
    classical
    let u : ℕ → Set Y := fun k ↦ if (t k).Nonempty then t k else ∅
    have hu_cov : E ⊆ ⋃ k, u k := fun x hx ↦ by
      obtain ⟨k, hxk⟩ := mem_iUnion.mp (hcov hx)
      exact mem_iUnion.mpr ⟨k, by simp [u, show (t k).Nonempty from ⟨x, hxk⟩, hxk]⟩
    have hu_diam : ∀ k, ediam (u k) ≤ r := fun k ↦ by
      dsimp only [u]; split_ifs with hne
      · have hk_lt : ediam (t k) ^ d < r ^ d :=
          le_trans (by rw [iSup_pos hne])
            (le_tsum (fun m ↦ ⨆ _ : (t m).Nonempty, ediam (t m) ^ d) k) |>.trans_lt
            (hsum.trans_le (min_le_right _ _))
        exact ((ENNReal.rpow_lt_rpow_iff hd_pos).mp hk_lt).le
      · simp
    have hu_eq : ∀ k, (⨆ _ : (u k).Nonempty, ediam (u k) ^ d) =
        ⨆ _ : (t k).Nonempty, ediam (t k) ^ d := fun k ↦ by
      dsimp only [u]; split_ifs with hne <;> simp [hne]
    refine (iInf₂_le_of_le u hu_cov <| iInf_le_of_le hu_diam le_rfl).trans_lt ?_
    simp_rw [hu_eq]
    exact hsum.trans_le (min_le_left _ _)

/-- In Euclidean space `ℝ^m` with `m < n`, every set has `n`-dimensional Hausdorff measure zero. -/
theorem hausdorffMeasure_euclideanSpace_eq_zero_of_lt {m n : ℕ} (hmn : m < n)
    (E : Set (EuclideanSpace ℝ (Fin m))) : μH[(n : ℝ)] E = 0 := by
  have hzero : (μH[(n : ℝ)] : Measure (EuclideanSpace ℝ (Fin m))) = 0 :=
    Real.hausdorffMeasure_of_finrank_lt (by simpa [finrank_euclideanSpace_fin] using hmn)
  simp [hzero]

end ContentNullity

/-! ### Part 2: Compact Small-Content Density via Simultaneous Exhaustion and Euclidean David -/

section CompactContentDensity

/-- **Compact Small-Content Density**: for `1 ≤ n ≤ m` and any compact purely `n`-unrectifiable
subset `K ⊆ X` with `μH[n] K < ⊤` and `(μH[n].restrict K)`-almost everywhere positive lower ball
density, `{f : OneLipschitzMap X (EuclideanSpace ℝ (Fin m)) | hausdorffContent n (f '' K) < c}` is
dense in `OneLipschitzMap X (EuclideanSpace ℝ (Fin m))` for every `c > 0`. -/
theorem dense_setOf_hausdorffContent_image_lt_of_isCompact
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {m n : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m)
    {K : Set X} (hK : IsCompact K) (hK_pu : PurelyUnrectifiable n K) (hK_fin : μH[(n : ℝ)] K < ⊤)
    (hK_pos : ∀ᵐ x ∂((μH[(n : ℝ)]).restrict K),
      0 < lowerBallDensity ((μH[(n : ℝ)]).restrict K) n x)
    {c : ℝ≥0∞} (hc : 0 < c) :
    Dense {f : OneLipschitzMap X (EuclideanSpace ℝ (Fin m)) |
      hausdorffContent (n : ℝ) (f '' K) < c} := by
  classical
  rw [Metric.dense_iff]; intro f₀ ε hε
  rcases K.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨f₀, mem_ball_self hε, by simpa [hausdorffContent_empty] using hc⟩
  let c' : ℝ := (min c 1).toReal
  have hc'_pos : 0 < c' := ENNReal.toReal_pos (lt_min hc zero_lt_one).ne'
    (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right c 1))
  have hc'_le : ENNReal.ofReal c' ≤ c := by
    rw [ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right c 1))]
    exact min_le_left c 1
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hval_iso : Isometry (Subtype.val : K → X) := isometry_subtypeVal
  have hval_me : MeasurableEmbedding (Subtype.val : K → X) :=
    MeasurableEmbedding.subtypeVal hK.isClosed.measurableSet
  let μK : Measure K := μH[(n : ℝ)]
  have hμK_img : ∀ E : Set K, μK E = μH[(n : ℝ)] (Subtype.val '' E) := fun E ↦
    (hval_iso.hausdorffMeasure_image (Or.inl (Nat.cast_nonneg n)) E).symm
  have hμK_univ : μK univ = μH[(n : ℝ)] K := by simpa [Subtype.coe_image_univ] using hμK_img univ
  have : IsFiniteMeasure μK := ⟨hμK_univ ▸ hK_fin⟩
  have hμK_map : μK.map Subtype.val = (μH[(n : ℝ)]).restrict K := by
    ext s hs
    rw [Measure.map_apply continuous_subtypeVal.measurable hs, Measure.restrict_apply hs,
      hμK_img (Subtype.val ⁻¹' s)]
    congr 1; ext x; simp [and_comm]
  have hK_pu' : PurelyUnrectifiable n (univ : Set K) := by
    rwa [← hval_iso.purelyUnrectifiable_image_iff (k := n), Subtype.coe_image_univ]
  have hK_low : ∀ᵐ x : K ∂μK, 0 < lowerBallDensity μK n x := by
    have h1 : ∀ᵐ x ∂(μK.map Subtype.val),
        x ∈ {y : X | 0 < lowerBallDensity ((μH[(n : ℝ)]).restrict K) n y} := hμK_map ▸ hK_pos
    have hmeas_set : MeasurableSet {y : X | 0 < lowerBallDensity ((μH[(n : ℝ)]).restrict K) n y} :=
      measurable_lowerBallDensity _ _ measurableSet_Ioi
    have h2 := (ae_map_iff hval_me.measurable.aemeasurable hmeas_set).mp h1
    refine h2.mono fun x hx ↦ ?_
    have heq : lowerBallDensity μK n x = lowerBallDensity ((μH[(n : ℝ)]).restrict K) n x.val := by
      rw [lowerBallDensity_def, lowerBallDensity_def]; congr 1; ext r; congr 1
      rw [hμK_img (ball x r), Measure.restrict_apply isOpen_ball.measurableSet]
      congr 1; ext y; simp [mem_ball]
    exact heq.symm ▸ hx
  have hK_up_cb : ∀ᵐ x : K ∂μK,
      limsup (fun r : ℝ ↦ μK (closedBall x r) / ENNReal.ofReal (2 * r) ^ (n : ℝ))
        (𝓝[>] 0) ≤ 1 := by
    have h := ae_limsup_hausdorffMeasure_restrict_closedBall_div_le_one (Y := K)
      (Nat.cast_nonneg n) (E := univ) (hμK_univ ▸ hK_fin)
    simpa only [Measure.restrict_univ] using h
  have hK_up : ∀ᵐ x : K ∂μK, upperBallDensity μK n x < ⊤ := by
    have h2n_ne : (2 : ℝ≥0∞) ^ (n : ℝ) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (Nat.cast_nonneg n) ENNReal.ofNat_ne_top
    have h2n_pos : (2 : ℝ≥0∞) ^ (n : ℝ) ≠ 0 :=
      (ENNReal.rpow_pos two_pos ENNReal.ofNat_ne_top).ne'
    refine hK_up_cb.mono fun x hx ↦ ?_
    rw [upperBallDensity_eq_closedBall]
    have hscale : (fun r : ℝ ↦ μK (closedBall x r) / ENNReal.ofReal r ^ (n : ℝ)) =ᶠ[𝓝[>] 0]
        fun r : ℝ ↦ (2 : ℝ≥0∞) ^ (n : ℝ) *
          (μK (closedBall x r) / ENNReal.ofReal (2 * r) ^ (n : ℝ)) := by
      filter_upwards [self_mem_nhdsWithin] with r (_ : 0 < r)
      rw [ENNReal.ofReal_mul zero_le_two, ENNReal.mul_rpow_of_nonneg _ _ (Nat.cast_nonneg n),
        ENNReal.ofReal_ofNat, ← mul_div_assoc, ENNReal.mul_div_mul_left _ _ h2n_pos h2n_ne]
    rw [limsup_congr hscale, ENNReal.limsup_const_mul_of_ne_top h2n_ne]
    exact ((mul_le_mul_of_nonneg_left hx bot_le).trans_eq (mul_one _)).trans_lt h2n_ne.lt_top
  have hK_ad : IsAsymptoticallyDoubling μK :=
    isAsymptoticallyDoubling_of_ae_density (hK_low.and hK_up)
  let dc (p : ℕ) : Set K := densityControlSet μK n ((p : ℝ≥0∞) + 1) (1 / ((p : ℝ) + 1))
  have hdc_mono : Monotone dc := fun a b hab ↦
    densityControlSet_mono (by exact_mod_cast Nat.add_le_add_right hab 1)
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 1))
  have hdc_null : μK (univ \ ⋃ p : ℕ, dc p) = 0 :=
    measure_diff_iUnion_densityControlSet_eq_zero ((hK_low.and hK_up).mono fun _ h _ ↦ h)
  have hdc_tend : Tendsto (fun p : ℕ ↦ μK (univ \ dc p)) atTop (𝓝 0) := by
    have h1 := tendsto_measure_iInter_atTop
      (fun p ↦
        (MeasurableSet.univ.diff (measurableSet_densityControlSet μK n _ _)).nullMeasurableSet)
      (fun a b hab ↦ sdiff_subset_sdiff_right (hdc_mono hab)) ⟨0, measure_ne_top μK _⟩
    rwa [← Set.sdiff_iUnion, hdc_null] at h1
  obtain ⟨p₀, hp₀_err⟩ :=
    (hdc_tend.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity : 0 < c' / 8)))).exists
  let D₀ : Set K := dc p₀
  have hD₀_closed : IsClosed D₀ := isClosed_densityControlSet μK n _ _
  let r₀ : ℝ := 1 / ((p₀ : ℝ) + 1)
  have hr₀_pos : 0 < r₀ := by positivity
  let η_reg : ℝ := (((p₀ : ℝ) + 1)⁻¹) * ((1 / 2 : ℝ) ^ n)
  let C_reg : ℝ := (p₀ : ℝ) + 1
  have hη_reg : 0 < η_reg := by positivity
  have hC_reg : 0 < C_reg := by positivity
  have hD₀_lo : ∀ x ∈ D₀, ∀ r ∈ Ioo (0 : ℝ) r₀, ENNReal.ofReal (η_reg * r ^ n) ≤ μK (ball x r) := by
    intro x hx r hr
    have hr2 : r / 2 ∈ Ioo (0 : ℝ) r₀ := ⟨half_pos hr.1, (half_lt_self hr.1).trans hr.2⟩
    have h1 := (hx (r / 2) hr2).1
    have h2 : ENNReal.ofReal (η_reg * r ^ n) =
        ((p₀ : ℝ≥0∞) + 1)⁻¹ * ENNReal.ofReal (r / 2) ^ (n : ℝ) := by
      dsimp only [η_reg]
      rw [show (((p₀ : ℝ) + 1)⁻¹ * (1 / 2 : ℝ) ^ n * r ^ n) =
          ((p₀ : ℝ) + 1)⁻¹ * (r / 2) ^ n by ring,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by positivity),
        ENNReal.ofReal_add (Nat.cast_nonneg p₀) zero_le_one, ENNReal.ofReal_natCast,
        ENNReal.ofReal_one, ENNReal.rpow_natCast, ENNReal.ofReal_pow (half_pos hr.1).le]
    exact (h2 ▸ h1).trans (measure_mono (closedBall_subset_ball (half_lt_self hr.1)))
  have hD₀_up : ∀ x ∈ D₀, ∀ r ∈ Ioo (0 : ℝ) r₀, μK (ball x r) ≤ ENNReal.ofReal (C_reg * r ^ n) := by
    intro x hx r hr
    have h1 := (measure_mono ball_subset_closedBall).trans (hx r hr).2
    have h2 : ((p₀ : ℝ≥0∞) + 1) * ENNReal.ofReal r ^ (n : ℝ) = ENNReal.ofReal (C_reg * r ^ n) := by
      dsimp only [C_reg]
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (Nat.cast_nonneg p₀) zero_le_one,
        ENNReal.ofReal_natCast, ENNReal.ofReal_one, ENNReal.rpow_natCast,
        ENNReal.ofReal_pow hr.1.le]
    exact h1.trans_eq h2
  let R : ℝ := 10 * (Metric.diam K + 1)
  have hR_pos : 0 < R := by dsimp only [R]; linarith [Metric.diam_nonneg (s := K)]
  let δ : ℝ := min (1 / 8) (ε / (2 * R))
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ < 1 / 4 := (min_le_left _ _).trans_lt (by norm_num)
  have hδε : δ * (10 * (Metric.diam K + 1)) ≤ ε / 2 := by
    calc δ * R ≤ (ε / (2 * R)) * R := mul_le_mul_of_nonneg_right (min_le_right _ _) hR_pos.le
      _ = ε / 2 := by field_simp [hR_pos.ne']
  let k_fr : ℕ := m - n + 1
  let C_hc : ℝ := (2 : ℝ) ^ (2 * n - 1) * (m : ℝ) ^ ((n : ℝ) / 2)
  have hC_hc_pos : 0 < C_hc := by
    have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast lt_of_lt_of_le hn hnm
    positivity
  let β : ℝ := min (1 / 2)
    (min ((δ / 4) / (4 * (k_fr : ℝ))) ((c' / 4) / (C_hc * ((μH[(n : ℝ)] K).toReal + 1))))
  have hβ0 : 0 < β := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hβ1 : β ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hβ_sq : ((m - n + 1 : ℕ) : ℝ) * (2 * β + β ^ 2) ≤ δ - 3 * δ ^ 2 / 4 := by
    have hβ_δ : β ≤ (δ / 4) / (4 * (k_fr : ℝ)) := (min_le_right _ _).trans (min_le_left _ _)
    have hk_ne : (k_fr : ℝ) ≠ 0 := by positivity
    have h2 : 2 * β + β ^ 2 ≤ 3 * β := by nlinarith
    have h3 : (k_fr : ℝ) * (3 * β) ≤ 3 * (δ / 16) := by
      have h4 := mul_le_mul_of_nonneg_left hβ_δ (Nat.cast_nonneg k_fr)
      have h5 : (k_fr : ℝ) * ((δ / 4) / (4 * (k_fr : ℝ))) = δ / 16 := by field_simp [hk_ne]; ring
      linarith
    exact (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg k_fr)).trans (h3.trans (by nlinarith))
  have hβ_hc : ENNReal.ofReal (C_hc * β) * μH[(n : ℝ)] K < ENNReal.ofReal (c' / 2) := by
    have hβ_c : β ≤ (c' / 4) / (C_hc * ((μH[(n : ℝ)] K).toReal + 1)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hden : 0 < C_hc * ((μH[(n : ℝ)] K).toReal + 1) := by positivity
    have hreal : C_hc * β * (μH[(n : ℝ)] K).toReal < c' / 2 := by
      have h1 : C_hc * β * ((μH[(n : ℝ)] K).toReal + 1) ≤ c' / 4 := by
        calc C_hc * β * ((μH[(n : ℝ)] K).toReal + 1)
            = β * (C_hc * ((μH[(n : ℝ)] K).toReal + 1)) := by ring
          _ ≤ ((c' / 4) / (C_hc * ((μH[(n : ℝ)] K).toReal + 1))) *
                (C_hc * ((μH[(n : ℝ)] K).toReal + 1)) := mul_le_mul_of_nonneg_right hβ_c hden.le
          _ = c' / 4 := by field_simp [hden.ne']
      nlinarith [mul_pos hC_hc_pos hβ0]
    rw [← ENNReal.ofReal_toReal hK_fin.ne, ← ENNReal.ofReal_mul (by positivity)]
    exact (ENNReal.ofReal_lt_ofReal_iff (half_pos hc'_pos)).mpr hreal
  let η_dist : ℝ := β ^ 2 / 2
  have hη_dist : 0 < η_dist := by positivity
  let ζ : ℝ := orthSepConst η_dist n / 4
  have hζ : 0 < ζ := div_pos (orthSepConst_pos hη_dist n) (by norm_num)
  let σ₀ : ℝ := min (1 / 4) (ζ / (Real.sqrt 2 * (n : ℝ) + 1))
  have hσ₀ : 0 < σ₀ := lt_min (by norm_num) (by positivity)
  have hσ₀_lt : σ₀ < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
  have hσ₀_ζ : Real.sqrt 2 * (n : ℝ) * σ₀ ≤ ζ := by
    calc Real.sqrt 2 * (n : ℝ) * σ₀
        ≤ Real.sqrt 2 * (n : ℝ) * (ζ / (Real.sqrt 2 * (n : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ ≤ (Real.sqrt 2 * (n : ℝ) + 1) * (ζ / (Real.sqrt 2 * (n : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ζ := mul_div_cancel₀ ζ (by positivity)
  let δ_net : ℝ := min (β ^ 2 / 2) (σ₀ ^ 2 / 8)
  have hδ_net : 0 < δ_net := lt_min (by positivity) (by positivity)
  obtain ⟨E_set, hE_sub_set, hE_fin, hE_cov_set⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin m)) 1).elim_finite_subcover_image
      (fun e _ ↦ isOpen_ball (x := e) (ε := δ_net))
      fun e he ↦ mem_biUnion he (mem_ball_self hδ_net)
  let E_net : Finset (EuclideanSpace ℝ (Fin m)) := hE_fin.toFinset
  have hE_unit : ∀ e ∈ E_net, ‖e‖ = 1 := fun e he ↦
    mem_sphere_zero_iff_norm.mp (hE_sub_set (hE_fin.mem_toFinset.mp he))
  have hE_cov : sphere (0 : EuclideanSpace ℝ (Fin m)) 1 ⊆ ⋃ e ∈ E_net, ball e δ_net := by
    simpa [E_net] using hE_cov_set
  let fK : K → EuclideanSpace ℝ (Fin m) := fun x ↦ f₀ x.val
  have hfK : LipschitzWith 1 fK := LipschitzWith.of_dist_le_mul fun a b ↦ by
    rw [NNReal.coe_one, one_mul]; exact f₀.dist_le a.val b.val
  let Lmax : ℝ := Metric.diam (f₀ '' K) + 1
  let τ_e : ℝ := (c' / 8) / ((E_net.card : ℝ) + 1)
  have hτ_e : 0 < τ_e := by positivity
  choose De Fe hDe_meas hDe_disj hDe_rep hFe_comp hFe_disj hFe_err hFe_no using fun e : E_net ↦
    exists_disjoint_alberti_exhaustion_and_compact_avoidance μK
      (coneSpeedCurves fK (1 / β) Lmax e.val σ₀ (β / 2))
      (isClosed_coneSpeedCurves hfK.continuous _ _ _ _ _) hτ_e
  let B_pos (e : E_net) : Set K := ⋃ k : ℕ, De e k
  have hB_meas : ∀ e : E_net, MeasurableSet (B_pos e) := fun e ↦ .iUnion (hDe_meas e)
  let G₀ : Set K := D₀ ∩ ⋂ e : E_net, (B_pos e ∪ Fe e)
  have hG₀_meas : MeasurableSet G₀ := hD₀_closed.measurableSet.inter
    (.iInter fun e ↦ (hB_meas e).union (hFe_comp e).isClosed.measurableSet)
  have hD₀_G₀_err : μK (D₀ \ G₀) ≤ ENNReal.ofReal (c' / 8) := by
    have hsub : D₀ \ G₀ ⊆ ⋃ e : E_net, (univ \ B_pos e) \ Fe e := fun x ⟨hxD, hxG⟩ ↦ by
      have hnot : ¬ ∀ e : E_net, x ∈ B_pos e ∪ Fe e := fun hall ↦ hxG ⟨hxD, mem_iInter.mpr hall⟩
      push Not at hnot; obtain ⟨e, hxe⟩ := hnot
      exact mem_iUnion.mpr ⟨e, ⟨mem_univ x, fun hB ↦ hxe (Or.inl hB)⟩, fun hF ↦ hxe (Or.inr hF)⟩
    calc μK (D₀ \ G₀) ≤ ∑ e : E_net, μK ((univ \ B_pos e) \ Fe e) :=
          (measure_mono hsub).trans (measure_iUnion_fintype_le _ _)
      _ ≤ ∑ _e : E_net, ENNReal.ofReal τ_e := Finset.sum_le_sum fun e _ ↦ (hFe_err e).le
      _ = ENNReal.ofReal ((E_net.card : ℝ) * τ_e) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ENNReal.ofReal (c' / 8) := ENNReal.ofReal_le_ofReal (by
          dsimp only [τ_e]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith)
  let P (J : Finset (EuclideanSpace ℝ (Fin m))) : Set K :=
    {x ∈ G₀ | ∀ e : E_net, x ∈ B_pos e ↔ e.val ∈ J}
  have hP_meas : ∀ J ∈ E_net.powerset, MeasurableSet (P J) := fun J _ ↦ by
    have heq : P J = G₀ ∩ ⋂ e : E_net, if e.val ∈ J then B_pos e else (B_pos e)ᶜ := by
      ext x; simp only [P, mem_ofPred_eq, mem_inter_iff, mem_iInter]
      refine ⟨fun ⟨hxG, hxiff⟩ ↦ ⟨hxG, fun e ↦ ?_⟩, fun ⟨hxG, hxall⟩ ↦ ⟨hxG, fun e ↦ ?_⟩⟩
      · split_ifs with h <;> [exact (hxiff e).mpr h; exact fun hB ↦ h ((hxiff e).mp hB)]
      · have h := hxall e
        split_ifs at h with hJ
        · exact ⟨fun _ ↦ hJ, fun _ ↦ h⟩
        · exact ⟨fun hxB ↦ absurd hxB h, fun hxJ ↦ absurd hxJ hJ⟩
    rw [heq]
    exact hG₀_meas.inter (.iInter fun e ↦ by
      split_ifs <;> [exact hB_meas e; exact (hB_meas e).compl])
  have hP_disj : (E_net.powerset : Set (Finset (EuclideanSpace ℝ (Fin m)))).PairwiseDisjoint P := by
    intro J₁ hJ₁ J₂ hJ₂ hne
    refine disjoint_left.mpr fun x hx₁ hx₂ ↦ hne (Finset.ext fun u ↦ ?_)
    by_cases hu : u ∈ E_net
    · exact ((hx₁.2 ⟨u, hu⟩).symm.trans (hx₂.2 ⟨u, hu⟩))
    · constructor <;> intro huJ
      · exact False.elim (hu (Finset.mem_powerset.mp hJ₁ huJ))
      · exact False.elim (hu (Finset.mem_powerset.mp hJ₂ huJ))
  have hG₀_cov : G₀ ⊆ ⋃ J ∈ E_net.powerset, P J := fun x hxG ↦
    mem_biUnion (Finset.mem_powerset.mpr (Finset.filter_subset (fun u ↦ ∃ hu : u ∈ E_net,
      x ∈ B_pos ⟨u, hu⟩) E_net)) ⟨hxG, fun e ↦ by simp [e.property]⟩
  have hJ_frame : ∀ J ∈ E_net.powerset, 0 < μK (P J) →
      ∃ (W : Submodule ℝ (EuclideanSpace ℝ (Fin m)))
        (v : Fin (m - n + 1) → EuclideanSpace ℝ (Fin m)),
        (∀ u ∈ J, ‖Wᗮ.starProjection u‖ < η_dist) ∧ Orthonormal ℝ v ∧ ∀ s, v s ∈ Wᗮ := by
    intro J hJ hPJ_pos
    rcases exists_orth_seq_or_span_finrank_le J (η := η_dist) n with ⟨e, he_J, he_orth⟩ |
      ⟨W, hW_dim, hW_lt⟩
    · exfalso
      have he_E : ∀ i, e i ∈ E_net := fun i ↦ Finset.mem_powerset.mp hJ (he_J i)
      have he_unit : ∀ i, ‖e i‖ = 1 := fun i ↦ hE_unit (e i) (he_E i)
      let e_sub : Fin n → E_net := fun i ↦ ⟨e i, he_E i⟩
      have hPJ_sub : P J ⊆ ⋂ i : Fin n, ⋃ k : ℕ, De (e_sub i) k := fun x hx ↦
        mem_iInter.mpr fun i ↦ (hx.2 (e_sub i)).mpr (he_J i)
      have hex_k : ∃ k_sel : Fin n → ℕ, 0 < μK (P J ∩ ⋂ i : Fin n, De (e_sub i) (k_sel i)) := by
        have hind : ∀ r (hr : r ≤ n), ∃ k_sel : Fin n → ℕ,
            0 < μK (P J ∩ ⋂ i : Fin n, if i.val < r then De (e_sub i) (k_sel i) else univ) := by
          intro r hr; induction r with
          | zero =>
            refine ⟨fun _ ↦ 0, ?_⟩
            simpa using hPJ_pos
          | succ r ih =>
            obtain ⟨ks, hks_pos⟩ := ih (Nat.le_of_succ_le hr)
            let S_prev := P J ∩ ⋂ i : Fin n, if i.val < r then De (e_sub i) (ks i) else univ
            have hcov_r : S_prev ⊆ ⋃ k : ℕ, S_prev ∩ De (e_sub ⟨r, hr⟩) k := fun x hx ↦ by
              obtain ⟨k, hxk⟩ := mem_iUnion.mp (mem_iInter.mp (hPJ_sub hx.1) ⟨r, hr⟩)
              exact mem_iUnion.mpr ⟨k, hx, hxk⟩
            have hex_kr : ∃ kr : ℕ, 0 < μK (S_prev ∩ De (e_sub ⟨r, hr⟩) kr) := by
              by_contra! h0
              exact hks_pos.ne' (measure_mono_null hcov_r
                (measure_iUnion_null fun k ↦ nonpos_iff_eq_zero.mp (h0 k)))
            obtain ⟨kr, hkr_pos⟩ := hex_kr
            let ks' : Fin n → ℕ := fun i ↦ if i.val = r then kr else ks i
            refine ⟨ks', ?_⟩
            have heq_set : (P J ∩ ⋂ i : Fin n,
                if i.val < r + 1 then De (e_sub i) (ks' i) else univ) =
                S_prev ∩ De (e_sub ⟨r, hr⟩) kr := by
              ext x; simp only [S_prev, mem_inter_iff, mem_iInter]
              refine ⟨fun ⟨hxP, hall⟩ ↦ ⟨⟨hxP, fun i ↦ ?_⟩, ?_⟩,
                fun ⟨⟨hxP, hprev⟩, hlast⟩ ↦ ⟨hxP, fun i ↦ ?_⟩⟩
              · split_ifs with hir
                · have h1 := hall i
                  simp only [Nat.lt_succ_of_lt hir, ↓reduceIte] at h1
                  simpa [ks', hir.ne] using h1
                · trivial
              · have h1 := hall ⟨r, hr⟩
                simp only [Nat.lt_succ_self r, ↓reduceIte] at h1
                simpa [ks'] using h1
              · split_ifs with hir
                · rcases Nat.lt_succ_iff_lt_or_eq.mp hir with hlt | heq
                  · have h1 := hprev i
                    simp only [hlt, ↓reduceIte] at h1
                    simpa [ks', hlt.ne] using h1
                  · have hi_eq : i = ⟨r, hr⟩ := Fin.ext heq
                    subst hi_eq
                    simpa [ks'] using hlast
                · trivial
            rwa [heq_set]
        obtain ⟨k_sel, hpos⟩ := hind n le_rfl
        refine ⟨k_sel, ?_⟩
        convert hpos using 3
        ext x; simp
      obtain ⟨k_sel, hk_pos⟩ := hex_k
      let P' := P J ∩ ⋂ i : Fin n, De (e_sub i) (k_sel i)
      have hP'_meas : MeasurableSet P' := (hP_meas J hJ).inter
        (.iInter fun i ↦ hDe_meas (e_sub i) (k_sel i))
      obtain ⟨A, hA_sub, hA_comp, hA_lt⟩ :=
        hP'_meas.exists_lt_isCompact_of_ne_top (measure_ne_top μK P')
          (ENNReal.half_lt_self hk_pos.ne' (measure_ne_top μK P'))
      have hA_pos : 0 < μK A := pos_iff_ne_zero.mpr fun h0 ↦ by
        rw [h0] at hA_lt; exact hA_lt.not_ge bot_le
      have hA_D₀ : A ⊆ D₀ := hA_sub.trans (inter_subset_left.trans fun _ h ↦ h.1.1)
      have hDe_pos : ∀ i : Fin n, 0 < μK (De (e_sub i) (k_sel i)) := fun i ↦
        hA_pos.trans_le (measure_mono (hA_sub.trans
          (inter_subset_right.trans (iInter_subset _ i))))
      choose 𝒜 h𝒜_cone using fun i : Fin n ↦ hDe_rep (e_sub i) (k_sel i) (hDe_pos i)
      have he_sep : AreXiSeparatedVectors (4 * ζ) e := by
        simpa [ζ, mul_div_cancel₀ _ (by norm_num : (4 : ℝ) ≠ 0)] using
          areXiSeparatedVectors_of_orthProjection_ge hη_dist e he_unit he_orth
      obtain ⟨π, hπ_lip, hπ_unit, hπ_sep, hπ_in, hπ_cone⟩ :=
        exists_projection_preserving_albertiCones (by positivity : 0 < 4 * ζ) he_unit he_sep
      have hsep_cones : AreXiSeparatedCones (2 * ζ) (fun i ↦ albertiCone (π (e i)) σ₀) :=
        areXiSeparatedCones_albertiCone_of_vectors hn hζ hσ₀ hσ₀_ζ hπ_unit hπ_sep
      have hfπ_lip : LipschitzWith 1 (π ∘ fK) := by simpa using hπ_lip.comp hfK
      have hnot_pu := not_purelyUnrectifiable_of_n_independent_boundedBiLipAlbertiReps_on
        hn hK_ad hη_reg hC_reg hr₀_pos
        (fun x hx ↦ hD₀_lo x (hA_D₀ hx)) (fun x hx ↦ hD₀_up x (hA_D₀ hx))
        hA_comp hA_pos ((measure_mono (subset_univ A)).trans_lt (hμK_univ ▸ hK_fin))
        hfπ_lip hζ (half_pos hβ0) hsep_cones
        (fun i ↦ hA_sub.trans (inter_subset_right.trans (iInter_subset _ i))) 𝒜
        (fun i ↦ (h𝒜_cone i).mono fun γ hγ s t hst ↦ by
          have : π (fK (γ.toFun t)) - π (fK (γ.toFun s)) = π (fK (γ.toFun t) - fK (γ.toFun s)) :=
            (map_sub π _ _).symm
          rw [Function.comp_apply, Function.comp_apply, this]
          exact hπ_cone _ i (by nlinarith [hσ₀, hσ₀_lt]) (hγ.1 s t hst))
        (fun i ↦ (h𝒜_cone i).mono fun γ hγ s t hst ↦ by
          have : π (fK (γ.toFun t)) - π (fK (γ.toFun s)) = π (fK (γ.toFun t) - fK (γ.toFun s)) :=
            (map_sub π _ _).symm
          rw [Function.comp_apply, Function.comp_apply, this, hπ_in _ i]
          exact hγ.2 s t hst)
      exact hnot_pu (hK_pu'.mono (subset_univ A))
    · obtain ⟨v, hv_orth, hv_mem⟩ := exists_orthonormal_orthCompl_of_finrank_le hn hnm W hW_dim
      exact ⟨W, v, hW_lt, hv_orth, hv_mem⟩
  let I_pos := E_net.powerset.filter fun J ↦ 0 < μK (P J)
  let τ_J : ℝ := (c' / 8) / ((E_net.powerset.card : ℝ) + 1)
  have hτ_J : 0 < τ_J := by positivity
  have hFK_ex : ∀ J ∈ I_pos, ∃ FK : Set K, IsCompact FK ∧ FK ⊆ P J ∧
      μK (P J \ FK) < ENNReal.ofReal τ_J := fun J hJ ↦ by
    obtain ⟨hJ_pow, hJ_pos⟩ := Finset.mem_filter.mp hJ
    obtain ⟨FK, hFK_sub, hFK_comp, hFK_lt⟩ :=
      (hP_meas J hJ_pow).exists_lt_isCompact_of_ne_top (measure_ne_top μK (P J))
        (ENNReal.sub_lt_self (measure_ne_top μK (P J)) hJ_pos.ne'
          (ENNReal.ofReal_pos.mpr hτ_J).ne')
    refine ⟨FK, hFK_comp, hFK_sub, ?_⟩
    rw [measure_sdiff hFK_sub hFK_comp.measurableSet.nullMeasurableSet (measure_ne_top μK _)]
    exact ENNReal.sub_lt_of_sub_lt (measure_mono hFK_sub) (Or.inl (measure_ne_top μK _)) hFK_lt
  let FK (J : Finset (EuclideanSpace ℝ (Fin m))) : Set K :=
    if hJ : J ∈ I_pos then (hFK_ex J hJ).choose else ∅
  have hFK_comp : ∀ J ∈ I_pos, IsCompact (FK J) := fun J hJ ↦ by
    dsimp only [FK]; simp only [hJ, ↓reduceDIte]; exact (hFK_ex J hJ).choose_spec.1
  have hFK_sub : ∀ J ∈ I_pos, FK J ⊆ P J := fun J hJ ↦ by
    dsimp only [FK]; simp only [hJ, ↓reduceDIte]; exact (hFK_ex J hJ).choose_spec.2.1
  have hFK_err : ∀ J ∈ I_pos, μK (P J \ FK J) < ENNReal.ofReal τ_J := fun J hJ ↦ by
    dsimp only [FK]; simp only [hJ, ↓reduceDIte]; exact (hFK_ex J hJ).choose_spec.2.2
  let W_J (J : Finset (EuclideanSpace ℝ (Fin m))) : Submodule ℝ (EuclideanSpace ℝ (Fin m)) :=
    if hJ : J ∈ I_pos then
      (hJ_frame J (Finset.mem_filter.mp hJ).1 (Finset.mem_filter.mp hJ).2).choose
    else ⊥
  let v_J (J : Finset (EuclideanSpace ℝ (Fin m))) :
      Fin (m - n + 1) → EuclideanSpace ℝ (Fin m) :=
    if hJ : J ∈ I_pos then
      (hJ_frame J (Finset.mem_filter.mp hJ).1 (Finset.mem_filter.mp hJ).2).choose_spec.choose
    else fun _ ↦ 0
  have hv_orth : ∀ J ∈ I_pos, Orthonormal ℝ (v_J J) := fun J hJ ↦ by
    dsimp only [v_J]; simp only [hJ, ↓reduceDIte]
    exact (hJ_frame J (Finset.mem_filter.mp hJ).1
      (Finset.mem_filter.mp hJ).2).choose_spec.choose_spec.2.1
  let FX (J : Finset (EuclideanSpace ℝ (Fin m))) : Set X := Subtype.val '' FK J
  have hFX_sub : ∀ J ∈ I_pos, FX J ⊆ K := by
    rintro J _ _ ⟨x, _, rfl⟩
    exact x.property
  have hFX_comp : ∀ J ∈ I_pos, IsCompact (FX J) := fun J hJ ↦
    (hFK_comp J hJ).image continuous_subtypeVal
  have hFX_disj : (I_pos : Set (Finset (EuclideanSpace ℝ (Fin m)))).PairwiseDisjoint FX :=
    fun J₁ hJ₁ J₂ hJ₂ hne ↦ Set.disjoint_left.mpr fun _ ⟨a, ha, hax⟩ ⟨b, hb, hbx⟩ ↦
      Set.disjoint_left.mp
        (hP_disj (Finset.mem_filter.mp hJ₁).1 (Finset.mem_filter.mp hJ₂).1 hne)
        (hFK_sub J₁ hJ₁ ha)
        (Subtype.ext (hax.trans hbx.symm) ▸ hFK_sub J₂ hJ₂ hb)
  have havoidX : ∀ J ∈ I_pos, ∀ s : Fin (m - n + 1),
      ∀ γ : BoundedBiLipCurve (FX J) (1 / β) (Metric.diam (f₀ '' FX J) + 1),
        (∀ a b : γ.dom, (a : ℝ) ≤ (b : ℝ) →
          β * ((b : ℝ) - (a : ℝ)) ≤ ⟪f₀ (γ.toFun b) - f₀ (γ.toFun a), v_J J s⟫_ℝ) →
        volume γ.dom = 0 := by
    intro J hJ s γ hspd
    by_contra hne_vol
    have hdiam : Metric.diam (f₀ '' FX J) ≤ Metric.diam (f₀ '' K) :=
      Metric.diam_mono (image_mono (hFX_sub J hJ)) (hK.image (map_continuous f₀)).isBounded
    let γK : BoundedBiLipCurve K (1 / β) Lmax :=
      { dom := γ.dom, dom_nonempty := γ.dom_nonempty, dom_isCompact := γ.dom_isCompact
        dom_subset := γ.dom_subset.trans (Icc_subset_Icc_right (by dsimp only [Lmax]; linarith))
        toFun := fun t ↦ ⟨(γ.toFun t).val, hFX_sub J hJ (γ.toFun t).property⟩
        dist_ge := γ.dist_ge, dist_le := γ.dist_le }
    have hγK_img : γK.image ⊆ FK J := by
      rintro _ ⟨t, rfl⟩
      rcases (γ.toFun t).property with ⟨z, hz, hzeq⟩
      change (⟨(γ.toFun t).val, hFX_sub J hJ (γ.toFun t).property⟩ : K) ∈ FK J
      rwa [show (⟨(γ.toFun t).val, hFX_sub J hJ (γ.toFun t).property⟩ : K) =
          z from Subtype.ext hzeq.symm]
    have hspec := (hJ_frame J (Finset.mem_filter.mp hJ).1
      (Finset.mem_filter.mp hJ).2).choose_spec.choose_spec
    have hv_unit : ‖v_J J s‖ = 1 := (hv_orth J hJ).1 s
    have hv_memW : v_J J s ∈ (W_J J)ᗮ := by
      dsimp only [v_J, W_J]; simp only [hJ, ↓reduceDIte]; exact hspec.2.2 s
    obtain ⟨e, γ', he_E, he_orth, hγ'_img, hγ'_vol, hγ'_cone⟩ :=
      exists_subcurve_in_coneSpeedCurves_of_directionalSpeed hfK hβ0 hβ1 hσ₀ hσ₀_lt hδ_net le_rfl
        hE_unit hE_cov hv_unit hv_memW γK (pos_iff_ne_zero.mpr hne_vol) hspd
    have he_not_J : e ∉ J := fun heJ ↦ by
      have hlt : ‖(W_J J)ᗮ.starProjection e‖ < η_dist := by
        dsimp only [W_J]; simp only [hJ, ↓reduceDIte]; exact hspec.1 e heJ
      dsimp only [η_dist] at hlt
      linarith
    have hFK_Fe : FK J ⊆ Fe ⟨e, he_E⟩ := fun x hxFK ↦ by
      have hxP := hFK_sub J hJ hxFK
      have hx_or := mem_iInter.mp hxP.1.2 ⟨e, he_E⟩
      exact hx_or.resolve_left fun hxB ↦ he_not_J ((hxP.2 ⟨e, he_E⟩).mp hxB)
    exact hγ'_vol.ne' (hFe_no ⟨e, he_E⟩ γ' hγ'_cone (hγ'_img.trans (hγK_img.trans hFK_Fe)))
  obtain ⟨g, _, hg_dist, hg_hc⟩ := exists_oneLipschitzMap_globalConeFlattening_on_pieces
    hn hnm hK hx₀ hFX_sub hFX_comp hFX_disj hv_orth f₀ hε hδ0 hδ1 hδε hβ0 hβ_sq havoidX
  refine ⟨g, mem_ball.mpr hg_dist, ?_⟩
  have hsum_FX : ∑ J ∈ I_pos, μH[(n : ℝ)] (FX J) ≤ μH[(n : ℝ)] K := by
    rw [← measure_biUnion_finset hFX_disj (fun J hJ ↦ (hFX_comp J hJ).measurableSet)]
    exact measure_mono (iUnion₂_subset fun J hJ ↦ hFX_sub J hJ)
  have hrem_lt : μH[(n : ℝ)] (K \ ⋃ J ∈ I_pos, FX J) < ENNReal.ofReal (c' / 2) := by
    have heq : μH[(n : ℝ)] (K \ ⋃ J ∈ I_pos, FX J) = μK (univ \ ⋃ J ∈ I_pos, FK J) := by
      rw [hμK_img]; congr 1; ext x; simp [FX]
    rw [heq]
    have hcov_rem : univ \ ⋃ J ∈ I_pos, FK J ⊆
        (univ \ D₀) ∪ (D₀ \ G₀) ∪
          (⋃ J ∈ E_net.powerset.filter (fun J ↦ μK (P J) = 0), P J) ∪
          (⋃ J ∈ I_pos, P J \ FK J) := by
      intro x ⟨_, hx_not⟩
      by_cases hxD : x ∈ D₀
      · by_cases hxG : x ∈ G₀
        · obtain ⟨J, hJ_pow, hxPJ⟩ := mem_iUnion₂.mp (hG₀_cov hxG)
          by_cases hpos : 0 < μK (P J)
          · have hJ_in : J ∈ I_pos := Finset.mem_filter.mpr ⟨hJ_pow, hpos⟩
            exact Or.inr (mem_biUnion hJ_in ⟨hxPJ, fun hFK ↦ hx_not (mem_biUnion hJ_in hFK)⟩)
          · exact Or.inl (Or.inr (mem_biUnion (Finset.mem_filter.mpr
              ⟨hJ_pow, nonpos_iff_eq_zero.mp (not_lt.mp hpos)⟩) hxPJ))
        · exact Or.inl (Or.inl (Or.inr ⟨hxD, hxG⟩))
      · exact Or.inl (Or.inl (Or.inl ⟨trivial, hxD⟩))
    have hzero_P : μK (⋃ J ∈ E_net.powerset.filter (fun J ↦ μK (P J) = 0), P J) = 0 :=
      nonpos_iff_eq_zero.mp <| (measure_biUnion_finset_le _ _).trans_eq <|
        Finset.sum_eq_zero fun J hJ ↦ (Finset.mem_filter.mp hJ).2
    have hFK_sum : μK (⋃ J ∈ I_pos, P J \ FK J) ≤ ENNReal.ofReal (c' / 8) := by
      calc μK (⋃ J ∈ I_pos, P J \ FK J) ≤ ∑ J ∈ I_pos, μK (P J \ FK J) :=
            measure_biUnion_finset_le _ _
        _ ≤ ∑ _J ∈ I_pos, ENNReal.ofReal τ_J := Finset.sum_le_sum fun J hJ ↦ (hFK_err J hJ).le
        _ = ENNReal.ofReal ((I_pos.card : ℝ) * τ_J) := by
            rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        _ ≤ ENNReal.ofReal (c' / 8) := ENNReal.ofReal_le_ofReal (by
            have hle_card : (I_pos.card : ℝ) ≤ (E_net.powerset.card : ℝ) := by
              exact_mod_cast Finset.card_filter_le _ _
            have hc'_8 : 0 < c' / 8 := by positivity
            calc (I_pos.card : ℝ) * τ_J
                ≤ (E_net.powerset.card : ℝ) * τ_J :=
                  mul_le_mul_of_nonneg_right hle_card hτ_J.le
              _ = (c' / 8) *
                    ((E_net.powerset.card : ℝ) / ((E_net.powerset.card : ℝ) + 1)) := by
                  dsimp only [τ_J]; ring
              _ ≤ (c' / 8) * 1 := mul_le_mul_of_nonneg_left
                    ((div_le_one (by positivity)).mpr (by linarith)) hc'_8.le
              _ = c' / 8 := mul_one _)
    have hcov_1234 : μK (univ \ ⋃ J ∈ I_pos, FK J) ≤
        μK (univ \ D₀) + μK (D₀ \ G₀) +
          μK (⋃ J ∈ E_net.powerset.filter (fun J ↦ μK (P J) = 0), P J) +
          μK (⋃ J ∈ I_pos, P J \ FK J) := by
      refine (measure_mono hcov_rem).trans ?_
      refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
      refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
      exact measure_union_le _ _
    have hsum_3lt : μK (univ \ D₀) + μK (D₀ \ G₀) +
        μK (⋃ J ∈ E_net.powerset.filter (fun J ↦ μK (P J) = 0), P J) +
        μK (⋃ J ∈ I_pos, P J \ FK J) <
        ENNReal.ofReal (c' / 8) + ENNReal.ofReal (c' / 8) + ENNReal.ofReal (c' / 8) := by
      rw [hzero_P, add_zero]
      have h12 : μK (univ \ D₀) + μK (D₀ \ G₀) <
          ENNReal.ofReal (c' / 8) + ENNReal.ofReal (c' / 8) :=
        ENNReal.add_lt_add_of_lt_of_le (hD₀_G₀_err.trans_lt ENNReal.ofReal_lt_top).ne
          hp₀_err hD₀_G₀_err
      exact ENNReal.add_lt_add_of_lt_of_le (hFK_sum.trans_lt ENNReal.ofReal_lt_top).ne
        h12 hFK_sum
    have hsum_rhs : ENNReal.ofReal (c' / 8) + ENNReal.ofReal (c' / 8) + ENNReal.ofReal (c' / 8) ≤
        ENNReal.ofReal (c' / 2) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by linarith only [hc'_pos])
    exact (hcov_1234.trans_lt hsum_3lt).trans_le hsum_rhs
  calc hausdorffContent (n : ℝ) (g '' K)
      ≤ ENNReal.ofReal (C_hc * β) * (∑ J ∈ I_pos, μH[(n : ℝ)] (FX J)) +
          μH[(n : ℝ)] (K \ ⋃ J ∈ I_pos, FX J) := hg_hc
    _ ≤ ENNReal.ofReal (C_hc * β) * μH[(n : ℝ)] K + μH[(n : ℝ)] (K \ ⋃ J ∈ I_pos, FX J) :=
        add_le_add (mul_le_mul_of_nonneg_left hsum_FX bot_le) le_rfl
    _ < ENNReal.ofReal (c' / 2) + ENNReal.ofReal (c' / 2) := ENNReal.add_lt_add hβ_hc hrem_lt
    _ = ENNReal.ofReal c' := by
        rw [← ENNReal.ofReal_add (half_pos hc'_pos).le (half_pos hc'_pos).le, add_halves]
    _ ≤ c := hc'_le

end CompactContentDensity

/-! ### Part 3: Bate's 1-Lipschitz Perturbation Theorem (`Theorem 1.1` / `Theorem 6.3`) -/

section BatePerturbationTheorem

/-- **Bate's 1-Lipschitz Perturbation Theorem (Dense `Gδ` Form)**: on any complete metric Borel
space `X`, for all `m, n : ℕ` and any purely `n`-unrectifiable set `S ⊆ X` with `μH[n] S < ⊤` and
`(μH[n].restrict S)`-almost everywhere positive lower ball density, there exists a dense `Gδ` subset
`G ⊆ OneLipschitzMap X (EuclideanSpace ℝ (Fin m))` such that `μH[n] (f '' S) = 0` for every
`f ∈ G`. -/
theorem exists_dense_isGδ_oneLipschitzMap_hausdorffMeasure_image_eq_zero
    {X : Type*} [MetricSpace X] [CompleteSpace X] [MeasurableSpace X] [BorelSpace X]
    {m n : ℕ} {S : Set X}
    (hS_pu : PurelyUnrectifiable n S) (hS_fin : μH[(n : ℝ)] S < ⊤)
    (hS_pos : ∀ᵐ x ∂((μH[(n : ℝ)]).restrict S),
      0 < lowerBallDensity ((μH[(n : ℝ)]).restrict S) n x) :
    ∃ G : Set (OneLipschitzMap X (EuclideanSpace ℝ (Fin m))),
      IsGδ G ∧ Dense G ∧ ∀ f ∈ G, μH[(n : ℝ)] (f '' S) = 0 := by
  by_cases hn0 : n = 0
  · subst hn0
    have hS_emp : S = ∅ := purelyUnrectifiable_zero_iff.mp hS_pu
    exact ⟨univ, .univ, dense_univ, fun f _ ↦ by simp [hS_emp]⟩
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
  by_cases hmn : m < n
  · exact ⟨univ, .univ, dense_univ,
      fun f _ ↦ hausdorffMeasure_euclideanSpace_eq_zero_of_lt hmn (f '' S)⟩
  have hnm : n ≤ m := not_lt.mp hmn
  choose K hK_comp hK_sub hK_rem using fun j : ℕ ↦
    exists_isCompact_subset_toMeasurable_hausdorffMeasure (n := n) (S := S)
      (by simpa using hS_fin.ne) (ε := ((j : ℝ≥0∞) + 1)⁻¹) (ENNReal.inv_pos.mpr (by simp))
  have hT_pu : PurelyUnrectifiable n (toMeasurable μH[(n : ℝ)] S) :=
    purelyUnrectifiable_toMeasurable_of_ne_top (by simpa using hS_fin.ne) hS_pu
  have hrem_null : μH[(n : ℝ)] (toMeasurable μH[(n : ℝ)] S \ ⋃ j : ℕ, K j) = 0 := by
    refine nonpos_iff_eq_zero.mp (le_of_forall_gt fun b hb ↦ ?_)
    obtain ⟨j, hj⟩ := ENNReal.exists_inv_nat_lt hb.ne'
    calc μH[(n : ℝ)] (toMeasurable μH[(n : ℝ)] S \ ⋃ l : ℕ, K l)
        ≤ μH[(n : ℝ)] (toMeasurable μH[(n : ℝ)] S \ K j) :=
          measure_mono (sdiff_subset_sdiff_right (subset_iUnion K j))
      _ < ((j : ℝ≥0∞) + 1)⁻¹ := by simpa using hK_rem j
      _ ≤ (j : ℝ≥0∞)⁻¹ := ENNReal.inv_le_inv.mpr (by exact_mod_cast Nat.le_succ j)
      _ < b := hj
  let U : ℕ × ℕ → Set (OneLipschitzMap X (EuclideanSpace ℝ (Fin m))) := fun p ↦
    {f | hausdorffContent (n : ℝ) (f '' K p.1) < ((p.2 : ℝ≥0∞) + 1)⁻¹}
  have hU_open : ∀ p, IsOpen (U p) := fun p ↦
    isOpen_setOf_hausdorffContent_image_lt (hK_comp p.1) (Nat.cast_nonneg n) _
  have hU_dense : ∀ p, Dense (U p) := fun ⟨j, l⟩ ↦
    dense_setOf_hausdorffContent_image_lt_of_isCompact hn hnm (hK_comp j)
      (hT_pu.mono ((hK_sub j).trans inter_subset_left))
      ((measure_mono ((hK_sub j).trans inter_subset_left)).trans_lt
        (by rwa [measure_toMeasurable]))
      (ae_lowerBallDensity_restrict_pos_of_subset_toMeasurable (by simpa using hS_fin.ne)
        (hK_comp j).measurableSet ((hK_sub j).trans inter_subset_left) hS_pos)
      (ENNReal.inv_pos.mpr (by simp))
  refine ⟨⋂ p : ℕ × ℕ, U p, IsGδ.iInter_of_isOpen hU_open, dense_iInter_of_isOpen hU_open hU_dense,
    fun f hf ↦ ?_⟩
  have hfK : ∀ j : ℕ, μH[(n : ℝ)] (f '' K j) = 0 := fun j ↦ by
    rw [hausdorffMeasure_eq_zero_iff_hausdorffContent_eq_zero (Nat.cast_nonneg n)]
    refine nonpos_iff_eq_zero.mp (le_of_forall_gt fun b hb ↦ ?_)
    obtain ⟨l, hl⟩ := ENNReal.exists_inv_nat_lt hb.ne'
    exact (mem_iInter.mp hf (j, l)).trans_le
      ((ENNReal.inv_le_inv.mpr (by exact_mod_cast Nat.le_succ l)).trans hl.le)
  have hf_rem : μH[(n : ℝ)] (f '' (toMeasurable μH[(n : ℝ)] S \ ⋃ j : ℕ, K j)) = 0 :=
    nonpos_iff_eq_zero.mp <|
      (f.lipschitzWith.hausdorffMeasure_image_le (Nat.cast_nonneg n) _).trans_eq
        (by rw [hrem_null, mul_zero])
  have hS_cov : f '' S ⊆ (⋃ j : ℕ, f '' K j) ∪
      f '' (toMeasurable μH[(n : ℝ)] S \ ⋃ j : ℕ, K j) := by
    rintro _ ⟨x, hxS, rfl⟩
    by_cases hxU : x ∈ ⋃ j : ℕ, K j
    · obtain ⟨j, hxj⟩ := mem_iUnion.mp hxU; exact Or.inl (mem_iUnion.mpr ⟨j, x, hxj, rfl⟩)
    · exact Or.inr ⟨x, ⟨subset_toMeasurable μH[(n : ℝ)] S hxS, hxU⟩, rfl⟩
  exact measure_mono_null hS_cov (measure_union_null (measure_iUnion_null hfK) hf_rem)

/-- **Bate's 1-Lipschitz Perturbation Theorem (Residual Form, Bate 2020 Theorem 1.1 / Bate 2022
Theorem 6.3)**: on any complete metric Borel space `X`, for all `m, n : ℕ` and any purely
`n`-unrectifiable set `S ⊆ X` with `μH[n] S < ⊤` and `(μH[n].restrict S)`-a.e. positive lower ball
density, `{f : OneLipschitzMap X (EuclideanSpace ℝ (Fin m)) | μH[n] (f '' S) = 0}` is residual
(comeager) in `OneLipschitzMap X (EuclideanSpace ℝ (Fin m))`. -/
theorem mem_residual_oneLipschitzMap_hausdorffMeasure_image_eq_zero
    {X : Type*} [MetricSpace X] [CompleteSpace X] [MeasurableSpace X] [BorelSpace X]
    {m n : ℕ} {S : Set X}
    (hS_pu : PurelyUnrectifiable n S) (hS_fin : μH[(n : ℝ)] S < ⊤)
    (hS_pos : ∀ᵐ x ∂((μH[(n : ℝ)]).restrict S),
      0 < lowerBallDensity ((μH[(n : ℝ)]).restrict S) n x) :
    {f : OneLipschitzMap X (EuclideanSpace ℝ (Fin m)) | μH[(n : ℝ)] (f '' S) = 0} ∈
      residual (OneLipschitzMap X (EuclideanSpace ℝ (Fin m))) := by
  obtain ⟨G, hG_gδ, hG_dense, hG_sub⟩ :=
    exists_dense_isGδ_oneLipschitzMap_hausdorffMeasure_image_eq_zero hS_pu hS_fin hS_pos
  exact mem_of_superset (mem_residual.mpr ⟨G, Subset.rfl, hG_gδ, hG_dense⟩) hG_sub

/-- **Bate's 1-Lipschitz Perturbation Theorem (Density Form)**: under the hypotheses of
`mem_residual_oneLipschitzMap_hausdorffMeasure_image_eq_zero`, the set of `1`-Lipschitz maps
collapsing `S` to a `μH[n]`-null set is dense in `OneLipschitzMap X (EuclideanSpace ℝ (Fin m))`. -/
theorem dense_oneLipschitzMap_hausdorffMeasure_image_eq_zero
    {X : Type*} [MetricSpace X] [CompleteSpace X] [MeasurableSpace X] [BorelSpace X]
    {m n : ℕ} {S : Set X}
    (hS_pu : PurelyUnrectifiable n S) (hS_fin : μH[(n : ℝ)] S < ⊤)
    (hS_pos : ∀ᵐ x ∂((μH[(n : ℝ)]).restrict S),
      0 < lowerBallDensity ((μH[(n : ℝ)]).restrict S) n x) :
    Dense {f : OneLipschitzMap X (EuclideanSpace ℝ (Fin m)) | μH[(n : ℝ)] (f '' S) = 0} :=
  dense_of_mem_residual
    (mem_residual_oneLipschitzMap_hausdorffMeasure_image_eq_zero hS_pu hS_fin hS_pos)

/-- **Bate's 1-Lipschitz Perturbation Theorem (Uniform `ε`-Perturbation Form)**: for every
`f₀ : OneLipschitzMap X (EuclideanSpace ℝ (Fin m))` and `ε > 0`, there exists a `1`-Lipschitz map
`g : OneLipschitzMap X (EuclideanSpace ℝ (Fin m))` with `dist g f₀ < ε`, `∀ x, ‖g x - f₀ x‖ < ε`,
and `μH[n] (g '' S) = 0`. -/
theorem exists_oneLipschitzMap_dist_lt_hausdorffMeasure_image_eq_zero
    {X : Type*} [MetricSpace X] [CompleteSpace X] [MeasurableSpace X] [BorelSpace X]
    {m n : ℕ} {S : Set X}
    (hS_pu : PurelyUnrectifiable n S) (hS_fin : μH[(n : ℝ)] S < ⊤)
    (hS_pos : ∀ᵐ x ∂((μH[(n : ℝ)]).restrict S),
      0 < lowerBallDensity ((μH[(n : ℝ)]).restrict S) n x)
    (f₀ : OneLipschitzMap X (EuclideanSpace ℝ (Fin m))) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : OneLipschitzMap X (EuclideanSpace ℝ (Fin m)),
      dist g f₀ < ε ∧ (∀ x : X, ‖g x - f₀ x‖ < ε) ∧ μH[(n : ℝ)] (g '' S) = 0 := by
  let ε' : ℝ := min 1 ε
  obtain ⟨g, hg_ball, hg_null⟩ := Metric.dense_iff.mp
    (dense_oneLipschitzMap_hausdorffMeasure_image_eq_zero hS_pu hS_fin hS_pos)
    f₀ ε' (lt_min zero_lt_one hε)
  have hg_dist : dist g f₀ < ε' := mem_ball.mp hg_ball
  refine ⟨g, hg_dist.trans_le (min_le_right 1 ε), fun x ↦ ?_, hg_null⟩
  simpa [dist_eq_norm] using
    (OneLipschitzMap.dist_apply_lt_of_dist_lt (min_le_left 1 ε) hg_dist x).trans_le
      (min_le_right 1 ε)

/-- Convenience `(2r)^n`-normalized closed-ball `liminf` density variant of
`mem_residual_oneLipschitzMap_hausdorffMeasure_image_eq_zero` for `μH[n]`-null-measurable sets `S`,
matching Bate's $\Theta_*^n(S, x) = \liminf_{r \to 0^+} \mathcal{H}^n(S \cap \overline{B}(x, r)) /
(2r)^n > 0$ convention directly. -/
theorem mem_residual_oneLipschitzMap_hausdorffMeasure_image_eq_zero_of_liminf_pos
    {X : Type*} [MetricSpace X] [CompleteSpace X] [MeasurableSpace X] [BorelSpace X]
    {m n : ℕ} {S : Set X}
    (hS_meas : NullMeasurableSet S μH[(n : ℝ)])
    (hS_pu : PurelyUnrectifiable n S) (hS_fin : μH[(n : ℝ)] S < ⊤)
    (hS_pos : ∀ᵐ x ∂μH[(n : ℝ)], x ∈ S →
      0 < liminf (fun r : ℝ ↦ μH[(n : ℝ)] (S ∩ closedBall x r) / ENNReal.ofReal (2 * r) ^ (n : ℝ))
        (𝓝[>] 0)) :
    {f : OneLipschitzMap X (EuclideanSpace ℝ (Fin m)) | μH[(n : ℝ)] (f '' S) = 0} ∈
      residual (OneLipschitzMap X (EuclideanSpace ℝ (Fin m))) := by
  refine mem_residual_oneLipschitzMap_hausdorffMeasure_image_eq_zero hS_pu hS_fin ?_
  rw [ae_restrict_iff'₀ hS_meas]
  have h2n_pos : (2 : ℝ≥0∞) ^ (n : ℝ) ≠ 0 :=
    (ENNReal.rpow_pos two_pos ENNReal.ofNat_ne_top).ne'
  have h2n_ne : (2 : ℝ≥0∞) ^ (n : ℝ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (Nat.cast_nonneg n) ENNReal.ofNat_ne_top
  filter_upwards [hS_pos] with x hx hxS
  rw [lowerBallDensity_eq_closedBall]
  have hscale : (fun r : ℝ ↦ ((μH[(n : ℝ)]).restrict S) (closedBall x r) /
      ENNReal.ofReal r ^ (n : ℝ)) =ᶠ[𝓝[>] 0]
      fun r : ℝ ↦ (2 : ℝ≥0∞) ^ (n : ℝ) *
        (μH[(n : ℝ)] (S ∩ closedBall x r) / ENNReal.ofReal (2 * r) ^ (n : ℝ)) := by
    filter_upwards [self_mem_nhdsWithin] with r (_ : 0 < r)
    rw [Measure.restrict_apply isClosed_closedBall.measurableSet, inter_comm,
      ENNReal.ofReal_mul zero_le_two, ENNReal.mul_rpow_of_nonneg _ _ (Nat.cast_nonneg n),
      ENNReal.ofReal_ofNat, ← mul_div_assoc, ENNReal.mul_div_mul_left _ _ h2n_pos h2n_ne]
  rw [liminf_congr hscale, ENNReal.liminf_const_mul_of_ne_top h2n_ne]
  exact ENNReal.mul_pos h2n_pos (hx hxS).ne'

end BatePerturbationTheorem

/-! ### Part 4: `[Nontrivial]` Positive and Sharpness Negative Witnesses -/

section Witnesses

/-- `[Nontrivial]` positive witness (`m = 2, n = 1`): `{0} ⊆ ℝ^2` is purely `1`-unrectifiable with
finite `μH[1]`-measure, and `{f : OneLipschitzMap ℝ^2 ℝ^2 | μH[1] (f '' {0}) = 0}` is residual and
dense. -/
theorem lipschitzPerturbation_positiveWitness_singleton :
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
      {f : OneLipschitzMap (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) |
        μH[(1 : ℝ)] (f '' ({0} : Set (EuclideanSpace ℝ (Fin 2)))) = 0} ∈
        residual (OneLipschitzMap (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))) := by
  have hzero_singleton : μH[(1 : ℝ)] ({0} : Set (EuclideanSpace ℝ (Fin 2))) = 0 :=
    (Measure.hausdorffMeasure_zero_or_top (d₁ := (0 : ℝ)) (d₂ := 1) zero_lt_one
      ({0} : Set (EuclideanSpace ℝ (Fin 2)))).resolve_right fun h ↦ by
      rw [Measure.hausdorffMeasure_zero_singleton] at h
      exact ENNReal.one_ne_top h
  have hfin_singleton : μH[((1 : ℕ) : ℝ)] ({0} : Set (EuclideanSpace ℝ (Fin 2))) < ⊤ := by
    rw [Nat.cast_one, hzero_singleton]
    exact ENNReal.zero_lt_top
  have hae : ∀ᵐ x ∂((μH[((1 : ℕ) : ℝ)] : Measure (EuclideanSpace ℝ (Fin 2))).restrict {0}),
      0 < lowerBallDensity ((μH[((1 : ℕ) : ℝ)] :
        Measure (EuclideanSpace ℝ (Fin 2))).restrict {0}) ((1 : ℕ) : ℝ) x := by
    have hres : ((μH[((1 : ℕ) : ℝ)] : Measure (EuclideanSpace ℝ (Fin 2))).restrict {0}) = 0 :=
      Measure.restrict_eq_zero.mpr (by rw [Nat.cast_one]; exact hzero_singleton)
    rw [hres, ae_iff]
    rfl
  have hmain := mem_residual_oneLipschitzMap_hausdorffMeasure_image_eq_zero (m := 2) (n := 1)
    (purelyUnrectifiable_singleton_euclideanSpace_fin_two 0) hfin_singleton hae
  rw [Nat.cast_one] at hmain
  exact ⟨inferInstance, hmain⟩

/-- `[Nontrivial]` negative witness demonstrating sharpness of `PurelyUnrectifiable` (`m = 1,
n = 1`): `S = Icc (0 : ℝ) 1 ⊆ ℝ` satisfies `μH[1] S < ⊤` and `(μH[1].restrict S)`-everywhere
positive lower `1`-density, yet `¬ PurelyUnrectifiable 1 S`, and `{f : OneLipschitzMap ℝ ℝ^1 |
μH[1] (f '' Icc 0 1) = 0}` is **not** dense in `OneLipschitzMap ℝ (EuclideanSpace ℝ (Fin 1))`. -/
theorem lipschitzPerturbation_negativeWitness_unitInterval :
    Nontrivial ℝ ∧
      μH[(1 : ℝ)] (Set.Icc (0 : ℝ) 1) < ⊤ ∧
      ¬ PurelyUnrectifiable 1 (Set.Icc (0 : ℝ) 1) ∧
      ¬ Dense {f : OneLipschitzMap ℝ (EuclideanSpace ℝ (Fin 1)) |
        μH[(1 : ℝ)] (f '' Set.Icc (0 : ℝ) 1) = 0} := by
  refine ⟨inferInstance, ?_, not_purelyUnrectifiable_unitInterval_davidWitness.2, fun hdense ↦ ?_⟩
  · rw [hausdorffMeasure_real, Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  · let toE : ℝ → EuclideanSpace ℝ (Fin 1) := fun x ↦ EuclideanSpace.single 0 x
    let fromE : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ y 0
    have hto_iso : Isometry toE := fun a b ↦ by
      rw [edist_dist, edist_dist, dist_eq_norm, Real.dist_eq]
      have hsub : toE a - toE b = EuclideanSpace.single 0 (a - b) := by
        ext i; fin_cases i; simp [toE]
      rw [hsub, PiLp.norm_single, Real.norm_eq_abs]
    have hfrom_iso : Isometry fromE := fun a b ↦ by
      rw [edist_dist, edist_dist, Real.dist_eq, dist_eq_norm]
      have hnorm : ‖a - b‖ = |a 0 - b 0| := by
        have h1 : a - b = EuclideanSpace.single 0 (a 0 - b 0) := by
          ext i; fin_cases i; simp
        rw [h1, PiLp.norm_single, Real.norm_eq_abs]
      simp [fromE, hnorm]
    let f₀ : OneLipschitzMap ℝ (EuclideanSpace ℝ (Fin 1)) := ⟨toE, hto_iso.lipschitzWith⟩
    obtain ⟨g, hg_ball, hg_null⟩ := Metric.dense_iff.mp hdense f₀ (1 / 4) (by norm_num)
    have hpt : ∀ x : ℝ, |fromE (g x) - x| < 1 / 4 := fun x ↦ by
      have h1 := OneLipschitzMap.dist_apply_lt_of_dist_lt (by norm_num : (1 / 4 : ℝ) ≤ 1)
        (mem_ball.mp hg_ball) x
      have h2 : dist (fromE (g x)) x = dist (g x) (f₀ x) := by
        have hfx : x = fromE (f₀ x) := by simp [fromE, f₀, toE]
        nth_rw 1 [hfx]
        exact hfrom_iso.dist_eq (g x) (f₀ x)
      rw [← h2, Real.dist_eq] at h1
      exact h1
    have h0 : fromE (g 0) < 1 / 4 := by linarith [(abs_lt.mp (hpt 0)).2]
    have h1 : 3 / 4 < fromE (g 1) := by linarith [(abs_lt.mp (hpt 1)).1]
    have hcont : ContinuousOn (fun x ↦ fromE (g x)) (Set.Icc 0 1) :=
      (hfrom_iso.continuous.comp (map_continuous g)).continuousOn
    have hsub : Set.Icc (1 / 4 : ℝ) (3 / 4) ⊆ (fun x ↦ fromE (g x)) '' Set.Icc 0 1 :=
      (Set.Icc_subset_Icc h0.le h1.le).trans (intermediate_value_Icc zero_le_one hcont)
    have hpos : (0 : ℝ≥0∞) < μH[(1 : ℝ)] (Set.Icc (1 / 4 : ℝ) (3 / 4)) := by
      rw [hausdorffMeasure_real, Real.volume_Icc]
      exact ENNReal.ofReal_pos.mpr (by norm_num)
    have hzero : μH[(1 : ℝ)] ((fun x ↦ fromE (g x)) '' Set.Icc 0 1) = 0 := by
      change μH[(1 : ℝ)] ((fromE ∘ g) '' Set.Icc 0 1) = 0
      rw [Set.image_comp, hfrom_iso.hausdorffMeasure_image (Or.inl zero_le_one)]
      exact hg_null
    exact hpos.not_ge ((measure_mono hsub).trans hzero.le)

end Witnesses

end MeasureTheory
