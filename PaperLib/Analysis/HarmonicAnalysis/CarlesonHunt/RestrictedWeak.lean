module

public import PaperLib.Analysis.HarmonicAnalysis.CarlesonHunt.ForestPeeling

/-!
# Restricted Weak-Type Bounds for the Discrete Carleson Form

This module defines the affine-equivariant exceptional-set complement `goodSet F G` and combines
`ForestPeeling` with the `L^∞` and BMO energy estimates to prove the discrete Carleson restricted
weak-type `(p, p)` theorem `norm_carlesonForm_restricted_weak_type` for all `1 < p < ∞`, `p ≠ 2`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Real Set
open scoped ContDiff ENNReal Finset FourierTransform NNReal SchwartzMap Topology

namespace CarlesonHunt

/-! ### 3. The Exceptional-Set Complement `goodSet` and Affine Equivariance -/

/-- The good major subset `G' ⊆ G` of `G` with respect to `F`: when `|F| < |G|`, we excise the
Hardy–Littlewood maximal superlevel set `{M(1_F) > 8 |F| / |G|}`. -/
def goodSet (F G : Set ℝ) : Set ℝ :=
  if volume.real F < volume.real G then
    G \ maxSuperlevel F (8 * volume.real F / volume.real G)
  else
    G

lemma measurableSet_goodSet {F G : Set ℝ} (hG : MeasurableSet G) :
    MeasurableSet (goodSet F G) := by
  rw [goodSet]
  split_ifs
  · exact hG.diff (measurableSet_maxSuperlevel _ _)
  · exact hG

lemma goodSet_subset (F G : Set ℝ) : goodSet F G ⊆ G := by
  rw [goodSet]
  split_ifs
  · exact Set.sdiff_subset
  · exact Subset.rfl

@[simp]
lemma goodSet_self (F : Set ℝ) : goodSet F F = F := by
  rw [goodSet]
  simp only [lt_irrefl, ↓reduceIte]

@[simp]
lemma goodSet_empty_right (F : Set ℝ) : goodSet F ∅ = ∅ := by
  rw [goodSet]
  have hnot : ¬ volume.real F < volume.real (∅ : Set ℝ) := by
    simp only [Measure.real_def, measure_empty, ENNReal.toReal_zero, not_lt]
    exact ENNReal.toReal_nonneg
  simp only [hnot, ↓reduceIte]

/-- `goodSet F G` retains at least half the measure of `G`. -/
theorem half_volume_real_le_goodSet {F G : Set ℝ} (hF : MeasurableSet F)
    (hF_fin : volume F ≠ ⊤) (hG_fin : volume G ≠ ⊤) :
    volume.real G / 2 ≤ volume.real (goodSet F G) := by
  rw [goodSet]
  split_ifs with hlt
  · have hG_pos : 0 < volume.real G := lt_of_le_of_lt ENNReal.toReal_nonneg hlt
    by_cases hF0 : volume.real F = 0
    · have hF_vol0 : volume F = 0 := by
        rwa [Measure.real_def, ENNReal.toReal_eq_zero_iff, or_iff_left hF_fin] at hF0
      have hΩ_empty : maxSuperlevel F (8 * volume.real F / volume.real G) = ∅ := by
        ext x
        rw [mem_maxSuperlevel_iff]
        simp only [Set.mem_empty_iff_false, iff_false, not_lt]
        have hzero : TauCeti.maximalFunction volume (F.indicator (1 : ℝ → ℝ)) x = 0 := by
          rw [← nonpos_iff_eq_zero]
          by_contra hpos
          push Not at hpos
          rw [TauCeti.lt_maximalFunction_iff] at hpos
          rcases hpos with ⟨r, hr, hlt'⟩
          have hfun : (fun z => ‖F.indicator (1 : ℝ → ℝ) z‖ₑ) =
              F.indicator (fun _ => (1 : ℝ≥0∞)) := by
            ext z; by_cases hz : z ∈ F <;> simp [hz]
          rw [setLAverage_eq, hfun, lintegral_indicator hF, setLIntegral_const, one_mul,
            Measure.restrict_apply hF] at hlt'
          have hle0 : volume (F ∩ ball x r) = 0 :=
            measure_mono_null Set.inter_subset_left hF_vol0
          simp [hle0] at hlt'
        rw [hzero]; exact zero_le
      rw [hΩ_empty, Set.sdiff_empty]; linarith
    · have hF_pos : 0 < volume.real F := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hF0)
      let lam : ℝ := 8 * volume.real F / volume.real G
      have hlam_pos : 0 < lam := by positivity
      have hwk := TauCeti.mul_measure_lt_maximalFunction_le volume
        (F.indicator (1 : ℝ → ℝ)) (ENNReal.ofReal lam)
      have hfin : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
      rw [hfin, pow_one] at hwk
      have hF_int : ∫⁻ z, ‖F.indicator (1 : ℝ → ℝ) z‖ₑ = volume F := by
        have hfun : (fun z => ‖F.indicator (1 : ℝ → ℝ) z‖ₑ) =
            F.indicator (fun _ => (1 : ℝ≥0∞)) := by
          ext z; by_cases hz : z ∈ F <;> simp [hz]
        rw [hfun, lintegral_indicator hF, setLIntegral_const, one_mul]
      rw [hF_int] at hwk
      have hΩ_eq : maxSuperlevel F lam =
          {x | ENNReal.ofReal lam <
            TauCeti.maximalFunction volume (F.indicator (1 : ℝ → ℝ)) x} := by
        ext x; exact mem_maxSuperlevel_iff F lam x
      have hΩ_le : volume (maxSuperlevel F lam) ≤ ENNReal.ofReal (volume.real G / 2) := by
        have hlam_ne0 : ENNReal.ofReal lam ≠ 0 := (ENNReal.ofReal_pos.mpr hlam_pos).ne'
        rw [← ENNReal.mul_le_mul_iff_right hlam_ne0 ENNReal.ofReal_ne_top, hΩ_eq]
        refine hwk.trans ?_
        rw [← ENNReal.ofReal_mul hlam_pos.le,
          show lam * (volume.real G / 2) = 4 * volume.real F by
            dsimp only [lam]; field_simp [hG_pos.ne']; ring,
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
          Measure.real_def, ENNReal.ofReal_toReal hF_fin]
      have hΩ_fin : volume (maxSuperlevel F lam) ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top hΩ_le
      have hG_le_add : volume G ≤ volume (G \ maxSuperlevel F lam) + volume (maxSuperlevel F lam) :=
        (measure_mono (fun x hx => by
          by_cases h : x ∈ maxSuperlevel F lam
          · exact Or.inr h
          · exact Or.inl ⟨hx, h⟩)).trans (measure_union_le _ _)
      have hdiff_fin : volume (G \ maxSuperlevel F lam) ≠ ⊤ :=
        ne_top_of_le_ne_top hG_fin (measure_mono Set.sdiff_subset)
      have hreal_add : volume.real G ≤
          volume.real (G \ maxSuperlevel F lam) + volume.real (maxSuperlevel F lam) := by
        simpa only [Measure.real_def, ENNReal.toReal_add hdiff_fin hΩ_fin] using
          ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hdiff_fin, hΩ_fin⟩) hG_le_add
      have hΩ_real : volume.real (maxSuperlevel F lam) ≤ volume.real G / 2 := by
        rw [Measure.real_def, ← ENNReal.toReal_ofReal (by positivity : 0 ≤ volume.real G / 2)]
        exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hΩ_le
      linarith
  · have hG_nn : 0 ≤ volume.real G := ENNReal.toReal_nonneg
    linarith

/-- Lebesgue measure scaling under the affine preimage `z ↦ a * z + y` for `a > 0`. -/
lemma volume_preimage_affine {a : ℝ} (ha : 0 < a) (y : ℝ) (S : Set ℝ) :
    volume ((fun z : ℝ => a * z + y) ⁻¹' S) = ENNReal.ofReal a⁻¹ * volume S := by
  have hcomp : (fun z : ℝ => a * z + y) ⁻¹' S =
      (fun z : ℝ => a • z) ⁻¹' ((fun z : ℝ => z + y) ⁻¹' S) := rfl
  rw [hcomp, Measure.addHaar_preimage_smul volume ha.ne', measure_preimage_add_right volume y S,
    Module.finrank_self ℝ, pow_one, abs_of_pos (inv_pos.mpr ha)]

lemma volume_real_preimage_affine {a : ℝ} (ha : 0 < a) (y : ℝ) (S : Set ℝ) :
    volume.real ((fun z : ℝ => a * z + y) ⁻¹' S) = a⁻¹ * volume.real S := by
  rw [Measure.real_def, Measure.real_def, volume_preimage_affine ha y S, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (inv_nonneg.mpr ha.le)]

/-- `maxSuperlevel` commutes with affine preimages `z ↦ a * z + y` (`a > 0`). -/
lemma maxSuperlevel_preimage_affine {F : Set ℝ} (hF : MeasurableSet F)
    {a : ℝ} (ha : 0 < a) (y lam : ℝ) :
    maxSuperlevel ((fun z : ℝ => a * z + y) ⁻¹' F) lam =
      (fun z : ℝ => a * z + y) ⁻¹' maxSuperlevel F lam := by
  let φ : ℝ → ℝ := fun z => a * z + y
  have hφ_m : Measurable φ := (measurable_const.mul measurable_id).add measurable_const
  have hball_pre : ∀ (x r : ℝ), ball x r = φ ⁻¹' ball (φ x) (a * r) := fun x r => by
    ext z
    simp only [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, φ]
    rw [show a * z + y - (a * x + y) = a * (z - x) by ring, abs_mul, abs_of_pos ha,
      mul_lt_mul_iff_right₀ ha]
  have havg_eq : ∀ (x r : ℝ), 0 < r →
      (⨍⁻ z in ball x r, ‖(φ ⁻¹' F).indicator (1 : ℝ → ℝ) z‖ₑ ∂volume) =
        ⨍⁻ z in ball (φ x) (a * r), ‖F.indicator (1 : ℝ → ℝ) z‖ₑ ∂volume := fun x r hr => by
    have hfun1 : (fun z => ‖(φ ⁻¹' F).indicator (1 : ℝ → ℝ) z‖ₑ) =
        (φ ⁻¹' F).indicator (fun _ => (1 : ℝ≥0∞)) := by
      ext z; by_cases hz : z ∈ φ ⁻¹' F <;> simp [hz]
    have hfun2 : (fun z => ‖F.indicator (1 : ℝ → ℝ) z‖ₑ) =
        F.indicator (fun _ => (1 : ℝ≥0∞)) := by
      ext z; by_cases hz : z ∈ F <;> simp [hz]
    rw [setLAverage_eq, setLAverage_eq, hfun1, hfun2,
      lintegral_indicator (hφ_m hF), lintegral_indicator hF,
      setLIntegral_const, setLIntegral_const, one_mul, one_mul,
      Measure.restrict_apply (hφ_m hF), Measure.restrict_apply hF,
      hball_pre x r, ← Set.preimage_inter, volume_preimage_affine ha y,
      volume_preimage_affine ha y]
    exact ENNReal.mul_div_mul_left _ _ (ENNReal.ofReal_pos.mpr (inv_pos.mpr ha)).ne'
      ENNReal.ofReal_ne_top
  ext x
  simp only [Set.mem_preimage, mem_maxSuperlevel_iff, TauCeti.lt_maximalFunction_iff]
  constructor
  · rintro ⟨r, hr, hlt⟩
    exact ⟨a * r, mul_pos ha hr, havg_eq x r hr ▸ hlt⟩
  · rintro ⟨R, hR, hlt⟩
    refine ⟨R / a, div_pos hR ha, ?_⟩
    rw [havg_eq x (R / a) (div_pos hR ha), mul_div_cancel₀ R ha.ne']
    exact hlt

/-- **Affine Equivariance of `goodSet`**: for any `a > 0` and `y : ℝ`,
`goodSet (φ⁻¹' F) (φ⁻¹' G) = φ⁻¹' (goodSet F G)` where `φ z = a * z + y`. -/
theorem goodSet_preimage_affine {F : Set ℝ} (hF : MeasurableSet F) (G : Set ℝ)
    {a : ℝ} (ha : 0 < a) (y : ℝ) :
    goodSet ((fun z : ℝ => a * z + y) ⁻¹' F) ((fun z : ℝ => a * z + y) ⁻¹' G) =
      (fun z : ℝ => a * z + y) ⁻¹' goodSet F G := by
  simp only [goodSet, volume_real_preimage_affine ha y]
  have hiff : a⁻¹ * volume.real F < a⁻¹ * volume.real G ↔ volume.real F < volume.real G :=
    mul_lt_mul_iff_right₀ (inv_pos.mpr ha)
  by_cases h : volume.real F < volume.real G
  · have h' : a⁻¹ * volume.real F < a⁻¹ * volume.real G := hiff.mpr h
    simp only [h', h, ↓reduceIte]
    rw [show 8 * (a⁻¹ * volume.real F) / (a⁻¹ * volume.real G) =
        8 * volume.real F / volume.real G by
          rw [← mul_assoc, mul_comm 8 a⁻¹, mul_assoc,
            mul_div_mul_left _ _ (inv_pos.mpr ha).ne'],
      maxSuperlevel_preimage_affine hF ha y, Set.preimage_sdiff]
  · have h' : ¬ a⁻¹ * volume.real F < a⁻¹ * volume.real G := mt hiff.mp h
    simp only [h', h, ↓reduceIte]

/-! ### 4. Restricted Weak-Type `(p, p)` Theorem for the Discrete Carleson Form -/

/-- Constant for Case 1 (`|G| ≤ |F|`) in `norm_carlesonForm_restricted_weak_type`. -/
private def rwtCase1Const (p : ℝ) : ℝ :=
  let β : ℝ := if 2 < p then 1 / p else 1 / 3
  peelConst 1 β * treeConst 4 * lInfEnergyConst ^ (1 - 2 * β)

/-- Constant for Case 2 (`|F| < |G|`) in `norm_carlesonForm_restricted_weak_type`. -/
private def rwtCase2Const (p : ℝ) : ℝ :=
  let p' : ℝ := if p < 2 then p else 3 / 2
  let β : ℝ := 1 - 1 / p'
  let θ : ℝ := 1 - β / 2
  let K_dec : ℕ := Nat.ceil (4 / β) + 1
  let C0 : ℝ := peelConst 1 β * treeConst 4 * (bmoEnergyConst * 2 ^ 10 * 8) ^ (1 - 2 * β)
  let Cdeep : ℝ := peelConst θ β * (treeConst 4) ^ θ *
    (41472 * phiDecayConst (4 + K_dec)) ^ (1 - θ) *
    (bmoEnergyConst * 2 ^ 10 * 8) ^ (1 - 2 * β)
  C0 + 2 * Cdeep

/-- Explicit restricted weak-type constant for `norm_carlesonForm_restricted_weak_type`. -/
def carlesonFormConst (p : ℝ) : ℝ :=
  max (rwtCase1Const p) (rwtCase2Const p)

lemma carlesonFormConst_pos {p : ℝ} (_hp : 1 < p) (_hp2 : p ≠ 2) : 0 < carlesonFormConst p := by
  refine lt_of_lt_of_le ?_ (le_max_left _ _)
  rw [rwtCase1Const]
  split_ifs with h2p
  · have hβ0 : (0 : ℝ) < 1 / p := by positivity
    have hβ_half : 1 / p < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num) h2p
    have hθβ : 1 - 1 / p < 1 := by linarith
    positivity [peelConst_pos hβ0 hβ_half hθβ, treeConst_pos 4, lInfEnergyConst_pos]
  · have hβ0 : (0 : ℝ) < 1 / 3 := by norm_num
    have hβ_half : (1 / 3 : ℝ) < 1 / 2 := by norm_num
    have hθβ : (1 - 1 / 3 : ℝ) < 1 := by norm_num
    positivity [peelConst_pos hβ0 hβ_half hθβ, treeConst_pos 4, lInfEnergyConst_pos]

/-- **Discrete Carleson Restricted Weak-Type `(p, p)` Theorem**: for every `1 < p < ∞` with
`p ≠ 2`, measurable `N`, measurable finite-measure sets `F, G`, finite tile collection `P`,
and measurable functions `f, g` with `‖f‖ ≤ 1_F` and `‖g‖ ≤ 1_{goodSet F G}`,
`‖carlesonForm N P f g‖ ≤ carlesonFormConst p * |F|^(1/p) * |G|^(1 - 1/p)`. -/
theorem norm_carlesonForm_restricted_weak_type {p : ℝ} (hp : 1 < p) (hp2 : p ≠ 2)
    {N : ℝ → ℝ} (hN : Measurable N)
    {F G : Set ℝ} (hF : MeasurableSet F) (hG : MeasurableSet G)
    (hF_fin : volume F ≠ ⊤) (hG_fin : volume G ≠ ⊤)
    (P : Finset Tile) {f g : ℝ → ℂ} (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_le : ∀ x, ‖f x‖ ≤ F.indicator (1 : ℝ → ℝ) x)
    (hg_le : ∀ x, ‖g x‖ ≤ (goodSet F G).indicator (1 : ℝ → ℝ) x) :
    ‖carlesonForm N P f g‖ ≤
      carlesonFormConst p * (volume.real F) ^ (1 / p) * (volume.real G) ^ (1 - 1 / p) := by
  classical
  have hconst_pos := carlesonFormConst_pos hp hp2
  have hF_nn : 0 ≤ volume.real F := ENNReal.toReal_nonneg
  have hG_nn : 0 ≤ volume.real G := ENNReal.toReal_nonneg
  -- Degenerate case `|F| = 0`.
  by_cases hF0 : volume.real F = 0
  · have hF_vol0 : volume F = 0 := by
      rwa [Measure.real_def, ENNReal.toReal_eq_zero_iff, or_iff_left hF_fin] at hF0
    have hf_ae0 : f =ᵐ[volume] 0 := by
      filter_upwards [compl_mem_ae_iff.mpr hF_vol0] with x hx
      have h0 := hf_le x
      simp only [Set.indicator_of_notMem hx, norm_le_zero_iff] at h0
      exact h0
    have hcoeff0 : ∀ Q : Tile, tileCoeff f Q = 0 := fun Q => by
      rw [tileCoeff_def]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hf_ae0] with x hx; simp [hx]
    have hform0 : carlesonForm N P f g = 0 := by
      rw [carlesonForm_def]
      have hzero : (fun x => carlesonModel N P f x * star (g x)) = fun _ => 0 := by
        ext x; simp [carlesonModel_def, hcoeff0]
      rw [hzero, integral_zero]
    rw [hform0, norm_zero]
    exact mul_nonneg (mul_nonneg hconst_pos.le (Real.rpow_nonneg hF_nn _))
      (Real.rpow_nonneg hG_nn _)
  -- Degenerate case `|G| = 0`.
  by_cases hG0 : volume.real G = 0
  · have hG_vol0 : volume G = 0 := by
      rwa [Measure.real_def, ENNReal.toReal_eq_zero_iff, or_iff_left hG_fin] at hG0
    have hG'_vol0 : volume (goodSet F G) = 0 :=
      measure_mono_null (goodSet_subset F G) hG_vol0
    have hg_ae0 : g =ᵐ[volume] 0 := by
      filter_upwards [compl_mem_ae_iff.mpr hG'_vol0] with x hx
      have h0 := hg_le x
      simp only [Set.indicator_of_notMem hx, norm_le_zero_iff] at h0
      exact h0
    have hform0 : carlesonForm N P f g = 0 := by
      rw [carlesonForm_def]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hg_ae0] with x hx; simp [hx]
    rw [hform0, norm_zero]
    exact mul_nonneg (mul_nonneg hconst_pos.le (Real.rpow_nonneg hF_nn _))
      (Real.rpow_nonneg hG_nn _)
  -- Non-degenerate case: `0 < |F|` and `0 < |G|`.
  have hF_pos : 0 < volume.real F := lt_of_le_of_ne hF_nn (Ne.symm hF0)
  have hG_pos : 0 < volume.real G := lt_of_le_of_ne hG_nn (Ne.symm hG0)
  let G' : Set ℝ := goodSet F G
  have hG'_m : MeasurableSet G' := measurableSet_goodSet hG
  have hG'_sub : G' ⊆ G := goodSet_subset F G
  have hG'_fin : volume G' ≠ ⊤ := ne_top_of_le_ne_top hG_fin (measure_mono hG'_sub)
  have hG'_le : volume.real G' ≤ volume.real G := by
    rw [Measure.real_def, Measure.real_def]
    exact ENNReal.toReal_mono hG_fin (measure_mono hG'_sub)
  have hG'_pos : 0 < volume.real G' :=
    lt_of_lt_of_le (by linarith) (half_volume_real_le_goodSet hF hF_fin hG_fin)
  have hf_le_one : ∀ x, ‖f x‖ ≤ 1 := fun x => (hf_le x).trans (by
    by_cases hx : x ∈ F <;> simp [hx])
  have hg_supp : ∀ x, x ∉ G' → g x = 0 := fun x hx => by
    have h := hg_le x
    simpa [G', hx] using h
  have hg_norm : ∀ x, ‖g x‖ ≤ 1 := fun x => (hg_le x).trans (by
    by_cases hx : x ∈ G' <;> simp [G', hx])
  have hint_F : Integrable (F.indicator (1 : ℝ → ℝ)) volume :=
    (integrableOn_const (C := (1 : ℝ)) hF_fin).integrable_indicator hF
  have hint_f : Integrable (fun x => ‖f x‖ ^ 2) volume :=
    hint_F.mono' (hf_meas.norm.pow_const 2).aestronglyMeasurable (.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      by_cases hx : x ∈ F
      · simp only [Set.indicator_of_mem hx, Pi.one_apply]
        nlinarith [norm_nonneg (f x), hf_le_one x]
      · have h0 : f x = 0 := by have h := hf_le x; simpa [hx] using h
        simp [hx, h0])
  have hf_memLp : MemLp f 2 volume :=
    (memLp_two_iff_integrable_sq_norm hf_meas.aestronglyMeasurable).mpr hint_f
  have hf_L2_le : ∫ x, ‖f x‖ ^ 2 ≤ volume.real F := by
    calc ∫ x, ‖f x‖ ^ 2
        ≤ ∫ x, F.indicator (1 : ℝ → ℝ) x := by
          refine integral_mono hint_f hint_F fun x => ?_
          by_cases hx : x ∈ F
          · simp only [Set.indicator_of_mem hx, Pi.one_apply]
            nlinarith [norm_nonneg (f x), hf_le_one x]
          · have h0 : f x = 0 := by have h := hf_le x; simpa [hx] using h
            simp [hx, h0]
      _ = volume.real F := integral_indicator_one hF
  -- Split into Case 1 (`|G| ≤ |F|`) and Case 2 (`|F| < |G|`).
  by_cases hFG : volume.real F < volume.real G
  · -- Case 2: `|F| < |G|`.
    let lam : ℝ := 8 * volume.real F / volume.real G
    have hlam : 0 < lam := by positivity
    let Ω : Set ℝ := maxSuperlevel F lam
    have hG'_eq : G' = G \ Ω := by simp only [G', goodSet, hFG, ↓reduceIte, Ω, lam]
    have hG'_disj_Ω : Disjoint G' Ω := by rw [hG'_eq]; exact Set.disjoint_sdiff_left
    have hG'_ne : G'.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Measure.real_def, measure_empty, ENNReal.toReal_zero] at hG'_pos
      exact lt_irrefl 0 hG'_pos
    obtain ⟨x₀, hx₀G'⟩ := hG'_ne
    have hx₀_not_Ω : x₀ ∉ Ω := Set.disjoint_left.mp hG'_disj_Ω hx₀G'
    have hd_ex : ∀ Q : Tile, ∃ d : ℕ,
        ¬ (ball Q.spatialCenter ((2 : ℝ) ^ (d + 4) * (2 : ℝ) ^ Q.k) ⊆ Ω) := fun Q => by
      obtain ⟨d, hd⟩ := exists_nat_gt (|x₀ - Q.spatialCenter| / (2 : ℝ) ^ Q.k)
      refine ⟨d, fun hsub => hx₀_not_Ω (hsub ?_)⟩
      rw [Metric.mem_ball, Real.dist_eq]
      have h1 : (d : ℝ) < (2 : ℝ) ^ d := by exact_mod_cast Nat.lt_two_pow_self
      have h2 : (2 : ℝ) ^ d ≤ (2 : ℝ) ^ (d + 4) := pow_le_pow_right₀ (by norm_num) (by omega)
      have h3 := (div_lt_iff₀ (two_zpow_pos Q.k)).mp (hd.trans (lt_of_lt_of_le h1 h2))
      exact h3
    let dOf : Tile → ℕ := fun Q => Nat.find (hd_ex Q)
    let p' : ℝ := if p < 2 then p else 3 / 2
    have hp'1 : 1 < p' := by dsimp only [p']; split_ifs <;> linarith
    have hp'2 : p' < 2 := by dsimp only [p']; split_ifs <;> linarith
    have hp'_le_p : p' ≤ p := by
      dsimp only [p']; split_ifs with h
      · exact le_rfl
      · have : 2 < p := lt_of_le_of_ne (not_lt.mp h) hp2.symm
        linarith
    let β : ℝ := 1 - 1 / p'
    have hβ0 : 0 < β := by
      dsimp only [β]; rw [sub_pos, div_lt_one (by linarith)]; exact hp'1
    have hβ_half : β < 1 / 2 := by
      dsimp only [β]
      have : (1 : ℝ) / 2 < 1 / p' := one_div_lt_one_div_of_lt (by linarith) hp'2
      linarith
    let θ : ℝ := 1 - β / 2
    have hθ0 : 0 < θ := by dsimp only [θ]; linarith
    have hθ1 : θ < 1 := by dsimp only [θ]; linarith
    have hθβ : 1 - β < θ := by dsimp only [θ]; linarith
    let K_dec : ℕ := Nat.ceil (4 / β) + 1
    have hK_dec_ge : 4 / β ≤ (K_dec : ℝ) :=
      (Nat.le_ceil (4 / β)).trans (by dsimp only [K_dec]; push_cast; linarith)
    have hFG_lam : lam ^ (1 - 2 * β) * (volume.real F) ^ β * (volume.real G) ^ (1 - β) =
        8 ^ (1 - 2 * β) * (volume.real F) ^ (1 / p') * (volume.real G) ^ (1 - 1 / p') := by
      dsimp only [lam]
      rw [Real.div_rpow (by positivity) hG_pos.le,
        Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 8) hF_pos.le,
        div_eq_mul_inv ((8 : ℝ) ^ _ * _), ← Real.rpow_neg hG_pos.le]
      calc (8 : ℝ) ^ (1 - 2 * β) * (volume.real F) ^ (1 - 2 * β) *
              (volume.real G) ^ (-(1 - 2 * β)) *
              (volume.real F) ^ β * (volume.real G) ^ (1 - β)
          = (8 : ℝ) ^ (1 - 2 * β) *
              ((volume.real F) ^ (1 - 2 * β) * (volume.real F) ^ β) *
              ((volume.real G) ^ (-(1 - 2 * β)) * (volume.real G) ^ (1 - β)) := by ring
        _ = (8 : ℝ) ^ (1 - 2 * β) * (volume.real F) ^ (1 - β) * (volume.real G) ^ β := by
            rw [← Real.rpow_add hF_pos, ← Real.rpow_add hG_pos,
              show 1 - 2 * β + β = 1 - β by ring,
              show -(1 - 2 * β) + (1 - β) = β by ring]
        _ = (8 : ℝ) ^ (1 - 2 * β) * (volume.real F) ^ (1 / p') *
              (volume.real G) ^ (1 - 1 / p') := by
            rw [show 1 - β = 1 / p' by dsimp only [β]; ring]
    have hFG_mono : (volume.real F) ^ (1 / p') * (volume.real G) ^ (1 - 1 / p') ≤
        (volume.real F) ^ (1 / p) * (volume.real G) ^ (1 - 1 / p) := by
      have hexp : 0 ≤ 1 / p' - 1 / p :=
        sub_nonneg.mpr (one_div_le_one_div_of_le (by linarith) hp'_le_p)
      have hrat : (volume.real F / volume.real G) ^ (1 / p' - 1 / p) ≤ 1 :=
        Real.rpow_le_one (by positivity) ((div_le_one hG_pos).mpr hFG.le) hexp
      calc (volume.real F) ^ (1 / p') * (volume.real G) ^ (1 - 1 / p')
          = ((volume.real F) ^ (1 / p) * (volume.real G) ^ (1 - 1 / p)) *
              (volume.real F / volume.real G) ^ (1 / p' - 1 / p) := by
            rw [Real.div_rpow hF_pos.le hG_pos.le,
              div_eq_mul_inv (volume.real F ^ _), ← Real.rpow_neg hG_pos.le]
            calc (volume.real F) ^ (1 / p') * (volume.real G) ^ (1 - 1 / p')
                = ((volume.real F) ^ (1 / p) * (volume.real F) ^ (1 / p' - 1 / p)) *
                    ((volume.real G) ^ (1 - 1 / p) * (volume.real G) ^ (-(1 / p' - 1 / p))) := by
                  rw [← Real.rpow_add hF_pos, ← Real.rpow_add hG_pos,
                    show 1 / p + (1 / p' - 1 / p) = 1 / p' by ring,
                    show 1 - 1 / p + -(1 / p' - 1 / p) = 1 - 1 / p' by ring]
              _ = _ := by ring
        _ ≤ ((volume.real F) ^ (1 / p) * (volume.real G) ^ (1 - 1 / p)) * 1 :=
            mul_le_mul_of_nonneg_left hrat (by positivity)
        _ = _ := mul_one _
    let D : Finset ℕ := P.image dOf
    let Sd : ℕ → Finset Tile := fun d => P.filter (fun Q => dOf Q = d)
    have hP_part : carlesonForm N P f g = ∑ d ∈ D, carlesonForm N (Sd d) f g := by
      have hP_eq : P = D.biUnion Sd := by
        ext Q; simp only [D, Sd, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
        exact ⟨fun hQ => ⟨dOf Q, ⟨Q, hQ, rfl⟩, hQ, rfl⟩, fun ⟨_, _, hQ, _⟩ => hQ⟩
      have hdisj_Sd : (D : Set ℕ).PairwiseDisjoint Sd := fun d₁ _ d₂ _ hne => by
        rw [Function.onFun, Finset.disjoint_left]
        intro Q h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      rw [hP_eq]
      have haux : ∀ s : Finset ℕ, (s : Set ℕ).PairwiseDisjoint Sd →
          carlesonForm N (s.biUnion Sd) f g = ∑ d ∈ s, carlesonForm N (Sd d) f g := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro _; simp
        | insert a s ha ih =>
          intro hpw
          rw [Finset.biUnion_insert, Finset.sum_insert ha]
          have hdisj : Disjoint (Sd a) (s.biUnion Sd) := by
            rw [Finset.disjoint_biUnion_right]
            exact fun b hb => hpw (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hb)
              (fun h => ha (h ▸ hb))
          rw [carlesonForm_union_disjoint hN hdisj f g hg_meas hg_norm,
            ih (hpw.subset (Finset.subset_insert _ _))]
      exact haux D hdisj_Sd
    have hSd_E : ∀ d : ℕ,
        HasEnergyBound (Sd d) f (bmoEnergyConst * ((2 : ℝ) ^ (d + 10) * lam)) := fun d => by
      have hnot : ∀ Q ∈ Sd d,
          ¬ (Q.spatialInt ⊆ maxSuperlevel F ((2 : ℝ) ^ (d + 10) * lam)) := fun Q hQ => by
        have hd_eq : dOf Q = d := (Finset.mem_filter.mp hQ).2
        have hball : ¬ (ball Q.spatialCenter ((2 : ℝ) ^ (d + 4) * (2 : ℝ) ^ Q.k) ⊆ Ω) :=
          hd_eq ▸ Nat.find_spec (hd_ex Q)
        simpa only [show d + 4 + 6 = d + 10 by omega] using
          not_subset_maximal_superlevel_of_ball_not_subset hF hlam (d + 4) hball
      exact hasEnergyBound_of_not_subset_maximal_superlevel hF hf_meas hf_le (by positivity) hnot
    -- Bound for `d = 0`.
    have hS0_le : ‖carlesonForm N (Sd 0) f g‖ ≤
        (peelConst 1 β * treeConst 4 * (bmoEnergyConst * 2 ^ 10 * 8) ^ (1 - 2 * β)) *
          (volume.real F) ^ (1 / p') * (volume.real G) ^ (1 - 1 / p') := by
      have hpeel := norm_carlesonForm_peeling_le (θ := 1) (β := β) (K := treeConst 4)
        (E₀ := bmoEnergyConst * ((2 : ℝ) ^ 10 * lam)) one_pos hβ0 hβ_half (by linarith)
        (treeConst_pos 4).le (by positivity [bmoEnergyConst_pos]) hN hG'_m hG'_fin hf_memLp
        hg_meas hg_norm (by simpa using hSd_E 0) (fun T k n ξ E μ _ hT hE hμ => by
          simpa using norm_carlesonForm_tree_le (M := 4) (by omega) hN hG'_m hT hE hμ
            hg_meas hg_supp hg_norm)
      refine hpeel.trans ?_
      have hL2_pow : (∫ x, ‖f x‖ ^ 2) ^ β ≤ (volume.real F) ^ β :=
        Real.rpow_le_rpow (integral_nonneg fun _ => sq_nonneg _) hf_L2_le hβ0.le
      have hG'_pow : (volume.real G') ^ (1 - β) ≤ (volume.real G) ^ (1 - β) :=
        Real.rpow_le_rpow ENNReal.toReal_nonneg hG'_le (by linarith)
      have hE0_split : (bmoEnergyConst * ((2 : ℝ) ^ 10 * lam)) ^ (1 - 2 * β) =
          (bmoEnergyConst * (2 : ℝ) ^ 10) ^ (1 - 2 * β) * lam ^ (1 - 2 * β) := by
        rw [← mul_assoc, Real.mul_rpow (by positivity [bmoEnergyConst_pos]) hlam.le]
      have h8_merge : (bmoEnergyConst * (2 : ℝ) ^ 10) ^ (1 - 2 * β) * (8 : ℝ) ^ (1 - 2 * β) =
          (bmoEnergyConst * (2 : ℝ) ^ 10 * 8) ^ (1 - 2 * β) :=
        (Real.mul_rpow (by positivity [bmoEnergyConst_pos]) (by norm_num : (0 : ℝ) ≤ 8)).symm
      calc peelConst 1 β * treeConst 4 * (bmoEnergyConst * ((2 : ℝ) ^ 10 * lam)) ^ (1 - 2 * β) *
              (∫ x, ‖f x‖ ^ 2) ^ β * (volume.real G') ^ (1 - β)
          ≤ peelConst 1 β * treeConst 4 * (bmoEnergyConst * ((2 : ℝ) ^ 10 * lam)) ^ (1 - 2 * β) *
              (volume.real F) ^ β * (volume.real G) ^ (1 - β) := by
            have hfac_nn : 0 ≤ peelConst 1 β * treeConst 4 *
                (bmoEnergyConst * ((2 : ℝ) ^ 10 * lam)) ^ (1 - 2 * β) :=
              by positivity [peelConst_pos hβ0 hβ_half (by linarith : 1 - β < 1),
                treeConst_pos 4, bmoEnergyConst_pos]
            gcongr
        _ = peelConst 1 β * treeConst 4 * (bmoEnergyConst * (2 : ℝ) ^ 10) ^ (1 - 2 * β) *
              (lam ^ (1 - 2 * β) * (volume.real F) ^ β * (volume.real G) ^ (1 - β)) := by
            rw [hE0_split]; ring
        _ = (peelConst 1 β * treeConst 4 *
              ((bmoEnergyConst * (2 : ℝ) ^ 10) ^ (1 - 2 * β) * (8 : ℝ) ^ (1 - 2 * β))) *
              (volume.real F) ^ (1 / p') * (volume.real G) ^ (1 - 1 / p') := by
            rw [hFG_lam]; ring
        _ = _ := by rw [h8_merge]
    -- Bound for `d ≥ 1`.
    have hSd_le : ∀ d : ℕ, 1 ≤ d →
        ‖carlesonForm N (Sd d) f g‖ ≤
          (peelConst θ β * (treeConst 4) ^ θ * (41472 * phiDecayConst (4 + K_dec)) ^ (1 - θ) *
            (bmoEnergyConst * 2 ^ 10 * 8) ^ (1 - 2 * β)) *
            (volume.real F) ^ (1 / p') * (volume.real G) ^ (1 - 1 / p') *
            (2 : ℝ)⁻¹ ^ d := fun d hd1 => by
      have hDeep_d : ∀ Q ∈ Sd d, ball Q.spatialCenter ((2 : ℝ) ^ (d + 3) * (2 : ℝ) ^ Q.k) ⊆ Ω := by
        intro Q hQ
        have hd_eq : Nat.find (hd_ex Q) = d := (Finset.mem_filter.mp hQ).2
        have hlt_min : d - 1 < Nat.find (hd_ex Q) := by omega
        have hnotnot := Nat.find_min (hd_ex Q) hlt_min
        push Not at hnotnot
        simpa only [show d - 1 + 4 = d + 3 by omega] using hnotnot
      let Kd : ℝ := (treeConst 4) ^ θ * (41472 * phiDecayConst (4 + K_dec)) ^ (1 - θ) *
        (2 : ℝ)⁻¹ ^ (2 * d)
      have hKd_nn : 0 ≤ Kd := by positivity [treeConst_pos 4, phiDecayConst_pos (4 + K_dec)]
      have hTree_d : ∀ (T : Finset Tile) (k n : ℤ) (ξ : ℝ) (E μ : ℝ),
          T ⊆ Sd d → IsTree T k n ξ → HasEnergyBound T f E → HasMassBound 4 N G' T μ →
          ‖carlesonForm N T f g‖ ≤ Kd * E * μ ^ θ * (2 : ℝ) ^ k :=
        fun T k n ξ E μ hTS hT hE hμ => by
        have hA := norm_carlesonForm_tree_le (M := 4) (by omega) hN hG'_m hT hE hμ
          hg_meas hg_supp hg_norm
        have hB := norm_carlesonForm_tree_deep_le K_dec d hN hG'_m hG'_disj_Ω hT
          (fun Q hQ => hDeep_d Q (hTS hQ)) hE hg_meas hg_supp hg_norm
        have hcomb := le_rpow_mul_rpow_of_le (norm_nonneg _) hA hB hθ0 hθ1
        refine hcomb.trans ?_
        have hpow_dec : ((2 : ℝ)⁻¹ ^ (K_dec * (d + 3))) ^ (1 - θ) ≤ (2 : ℝ)⁻¹ ^ (2 * d) := by
          rw [← Real.rpow_natCast ((2 : ℝ)⁻¹) (K_dec * (d + 3)),
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹),
            ← Real.rpow_natCast ((2 : ℝ)⁻¹) (2 * d)]
          refine Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) ?_
          have h1mθ : 1 - θ = β / 2 := by dsimp only [θ]; ring
          rw [h1mθ]
          push_cast
          have hKβ : (2 : ℝ) ≤ (K_dec : ℝ) * (β / 2) := by
            have := (div_le_iff₀ hβ0).mp hK_dec_ge
            linarith
          have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
          nlinarith
        have hE_merge : E ^ θ * E ^ (1 - θ) = E := by
          by_cases hE0' : E = 0
          · rw [hE0', Real.zero_rpow hθ0.ne', zero_mul]
          · have hEp : 0 < E := lt_of_le_of_ne hE.1 (Ne.symm hE0')
            rw [← Real.rpow_add hEp, add_sub_cancel, Real.rpow_one]
        have h2k_merge : ((2 : ℝ) ^ k) ^ θ * ((2 : ℝ) ^ k) ^ (1 - θ) = (2 : ℝ) ^ k := by
          rw [← Real.rpow_add (two_zpow_pos k), add_sub_cancel, Real.rpow_one]
        have hA_eq : (treeConst 4 * E * μ * (2 : ℝ) ^ k) ^ θ =
            (treeConst 4) ^ θ * E ^ θ * μ ^ θ * ((2 : ℝ) ^ k) ^ θ := by
          rw [Real.mul_rpow (by positivity [treeConst_pos 4, hE.1, hμ.1]) (two_zpow_pos k).le,
            Real.mul_rpow (by positivity [treeConst_pos 4, hE.1]) hμ.1,
            Real.mul_rpow (treeConst_pos 4).le hE.1]
        have hB_eq : (41472 * phiDecayConst (4 + K_dec) * (2 : ℝ)⁻¹ ^ (K_dec * (d + 3)) * E *
              (2 : ℝ) ^ k) ^ (1 - θ) =
            (41472 * phiDecayConst (4 + K_dec)) ^ (1 - θ) *
              ((2 : ℝ)⁻¹ ^ (K_dec * (d + 3))) ^ (1 - θ) *
              E ^ (1 - θ) * ((2 : ℝ) ^ k) ^ (1 - θ) := by
          rw [Real.mul_rpow (by positivity [phiDecayConst_pos (4 + K_dec), hE.1])
              (two_zpow_pos k).le,
            Real.mul_rpow (by positivity [phiDecayConst_pos (4 + K_dec)]) hE.1,
            Real.mul_rpow (by positivity [phiDecayConst_pos (4 + K_dec)]) (by positivity)]
        rw [hA_eq, hB_eq]
        calc (treeConst 4) ^ θ * E ^ θ * μ ^ θ * ((2 : ℝ) ^ k) ^ θ *
              ((41472 * phiDecayConst (4 + K_dec)) ^ (1 - θ) *
                ((2 : ℝ)⁻¹ ^ (K_dec * (d + 3))) ^ (1 - θ) *
                E ^ (1 - θ) * ((2 : ℝ) ^ k) ^ (1 - θ))
            = (treeConst 4) ^ θ * (41472 * phiDecayConst (4 + K_dec)) ^ (1 - θ) *
                ((2 : ℝ)⁻¹ ^ (K_dec * (d + 3))) ^ (1 - θ) *
                (E ^ θ * E ^ (1 - θ)) * μ ^ θ * (((2 : ℝ) ^ k) ^ θ * ((2 : ℝ) ^ k) ^ (1 - θ)) := by
              ring
          _ = (treeConst 4) ^ θ * (41472 * phiDecayConst (4 + K_dec)) ^ (1 - θ) *
                ((2 : ℝ)⁻¹ ^ (K_dec * (d + 3))) ^ (1 - θ) * E * μ ^ θ * (2 : ℝ) ^ k := by
              rw [hE_merge, h2k_merge]
          _ ≤ Kd * E * μ ^ θ * (2 : ℝ) ^ k := by
              dsimp only [Kd]
              have hnn : 0 ≤ (treeConst 4) ^ θ * (41472 * phiDecayConst (4 + K_dec)) ^ (1 - θ) :=
                by positivity [treeConst_pos 4, phiDecayConst_pos (4 + K_dec)]
              have hnn2 : 0 ≤ E * μ ^ θ * (2 : ℝ) ^ k :=
                mul_nonneg (mul_nonneg hE.1 (Real.rpow_nonneg hμ.1 _)) (two_zpow_pos k).le
              have hle := mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hpow_dec hnn) hnn2
              linarith
      have hpeel := norm_carlesonForm_peeling_le hθ0 hβ0 hβ_half hθβ hKd_nn
        (by positivity [bmoEnergyConst_pos]) hN hG'_m hG'_fin hf_memLp hg_meas hg_norm
        (hSd_E d) hTree_d
      refine hpeel.trans ?_
      have hL2_pow : (∫ x, ‖f x‖ ^ 2) ^ β ≤ (volume.real F) ^ β :=
        Real.rpow_le_rpow (integral_nonneg fun _ => sq_nonneg _) hf_L2_le hβ0.le
      have hG'_pow : (volume.real G') ^ (1 - β) ≤ (volume.real G) ^ (1 - β) :=
        Real.rpow_le_rpow ENNReal.toReal_nonneg hG'_le (by linarith)
      have h2d_le : ((2 : ℝ) ^ d) ^ (1 - 2 * β) ≤ (2 : ℝ) ^ d := by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
        calc ((2 : ℝ) ^ d) ^ (1 - 2 * β) ≤ ((2 : ℝ) ^ d) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
          _ = (2 : ℝ) ^ d := Real.rpow_one _
      have h2d_cancel : (2 : ℝ)⁻¹ ^ (2 * d) * (2 : ℝ) ^ d = (2 : ℝ)⁻¹ ^ d := by
        rw [show 2 * d = d + d by omega, pow_add, mul_assoc, ← mul_pow,
          inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow, mul_one]
      have hEd_split : (bmoEnergyConst * ((2 : ℝ) ^ (d + 10) * lam)) ^ (1 - 2 * β) =
          (bmoEnergyConst * (2 : ℝ) ^ 10) ^ (1 - 2 * β) * ((2 : ℝ) ^ d) ^ (1 - 2 * β) *
            lam ^ (1 - 2 * β) := by
        rw [pow_add, show bmoEnergyConst * ((2 : ℝ) ^ d * (2 : ℝ) ^ 10 * lam) =
            (bmoEnergyConst * (2 : ℝ) ^ 10) * (2 : ℝ) ^ d * lam by ring,
          Real.mul_rpow (by positivity [bmoEnergyConst_pos]) hlam.le,
          Real.mul_rpow (by positivity [bmoEnergyConst_pos]) (by positivity)]
      have h8_merge : (bmoEnergyConst * (2 : ℝ) ^ 10) ^ (1 - 2 * β) * (8 : ℝ) ^ (1 - 2 * β) =
          (bmoEnergyConst * (2 : ℝ) ^ 10 * 8) ^ (1 - 2 * β) :=
        (Real.mul_rpow (by positivity [bmoEnergyConst_pos]) (by norm_num : (0 : ℝ) ≤ 8)).symm
      calc peelConst θ β * Kd * (bmoEnergyConst * ((2 : ℝ) ^ (d + 10) * lam)) ^ (1 - 2 * β) *
              (∫ x, ‖f x‖ ^ 2) ^ β * (volume.real G') ^ (1 - β)
          ≤ peelConst θ β * Kd * (bmoEnergyConst * ((2 : ℝ) ^ (d + 10) * lam)) ^ (1 - 2 * β) *
              (volume.real F) ^ β * (volume.real G) ^ (1 - β) := by
            have hfac_nn : 0 ≤ peelConst θ β * Kd *
                (bmoEnergyConst * ((2 : ℝ) ^ (d + 10) * lam)) ^ (1 - 2 * β) :=
              by positivity [peelConst_pos hβ0 hβ_half hθβ, bmoEnergyConst_pos]
            gcongr
        _ = (peelConst θ β * (treeConst 4) ^ θ * (41472 * phiDecayConst (4 + K_dec)) ^ (1 - θ) *
              (bmoEnergyConst * (2 : ℝ) ^ 10 * 8) ^ (1 - 2 * β) *
              (volume.real F) ^ (1 / p') * (volume.real G) ^ (1 - 1 / p')) *
              ((2 : ℝ)⁻¹ ^ (2 * d) * ((2 : ℝ) ^ d) ^ (1 - 2 * β)) := by
            rw [hEd_split, ← h8_merge]; dsimp only [Kd]
            have := hFG_lam
            linear_combination
              peelConst θ β * (treeConst 4) ^ θ * (41472 * phiDecayConst (4 + K_dec)) ^ (1 - θ) *
                (2 : ℝ)⁻¹ ^ (2 * d) * (bmoEnergyConst * (2 : ℝ) ^ 10) ^ (1 - 2 * β) *
                ((2 : ℝ) ^ d) ^ (1 - 2 * β) * this
        _ ≤ (peelConst θ β * (treeConst 4) ^ θ * (41472 * phiDecayConst (4 + K_dec)) ^ (1 - θ) *
              (bmoEnergyConst * (2 : ℝ) ^ 10 * 8) ^ (1 - 2 * β) *
              (volume.real F) ^ (1 / p') * (volume.real G) ^ (1 - 1 / p')) *
              ((2 : ℝ)⁻¹ ^ (2 * d) * (2 : ℝ) ^ d) := by
            have hfac_nn : 0 ≤ peelConst θ β * (treeConst 4) ^ θ *
                (41472 * phiDecayConst (4 + K_dec)) ^ (1 - θ) *
                (bmoEnergyConst * (2 : ℝ) ^ 10 * 8) ^ (1 - 2 * β) *
                (volume.real F) ^ (1 / p') * (volume.real G) ^ (1 - 1 / p') :=
              by positivity [peelConst_pos hβ0 hβ_half hθβ, treeConst_pos 4,
                phiDecayConst_pos (4 + K_dec), bmoEnergyConst_pos]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2d_le (by positivity))
              hfac_nn
        _ = _ := by rw [h2d_cancel]
    -- Sum over `d ∈ D` (`d = 0` + `d ≥ 1`).
    let C0 : ℝ := peelConst 1 β * treeConst 4 * (bmoEnergyConst * 2 ^ 10 * 8) ^ (1 - 2 * β)
    let Cdeep : ℝ := peelConst θ β * (treeConst 4) ^ θ *
      (41472 * phiDecayConst (4 + K_dec)) ^ (1 - θ) *
      (bmoEnergyConst * 2 ^ 10 * 8) ^ (1 - 2 * β)
    have hCdeep_nn : 0 ≤ Cdeep := by
      dsimp only [Cdeep]
      positivity [peelConst_pos hβ0 hβ_half hθβ, treeConst_pos 4,
        phiDecayConst_pos (4 + K_dec), bmoEnergyConst_pos]
    have hC0_nn : 0 ≤ C0 := by
      dsimp only [C0]
      positivity [peelConst_pos hβ0 hβ_half (by linarith : 1 - β < 1),
        treeConst_pos 4, bmoEnergyConst_pos]
    have hD_split : ∑ d ∈ D, ‖carlesonForm N (Sd d) f g‖ ≤
        (C0 + 2 * Cdeep) * (volume.real F) ^ (1 / p') * (volume.real G) ^ (1 - 1 / p') := by
      let Dpos := D.filter (fun d => 1 ≤ d)
      have hD_le : ∑ d ∈ D, ‖carlesonForm N (Sd d) f g‖ ≤
          ‖carlesonForm N (Sd 0) f g‖ + ∑ d ∈ Dpos, ‖carlesonForm N (Sd d) f g‖ := by
        by_cases h0 : (0 : ℕ) ∈ D
        · have heq : D = insert 0 Dpos := by
            ext d; simp only [Dpos, Finset.mem_insert, Finset.mem_filter]
            constructor
            · intro hd
              by_cases h : d = 0
              · exact Or.inl h
              · exact Or.inr ⟨hd, by omega⟩
            · rintro (rfl | ⟨hd, _⟩)
              · exact h0
              · exact hd
          have hnot0 : (0 : ℕ) ∉ Dpos := by simp [Dpos]
          rw [heq, Finset.sum_insert hnot0]
        · have heq : D = Dpos := by
            ext d; simp only [Dpos, Finset.mem_filter]
            exact ⟨fun hd => ⟨hd, by
              by_contra h
              have hd0 : d = 0 := by omega
              exact h0 (hd0 ▸ hd)⟩, fun h => h.1⟩
          rw [heq]; linarith [norm_nonneg (carlesonForm N (Sd 0) f g)]
      have hpos_sum : ∑ d ∈ Dpos, ‖carlesonForm N (Sd d) f g‖ ≤
          2 * Cdeep * (volume.real F) ^ (1 / p') * (volume.real G) ^ (1 - 1 / p') := by
        calc ∑ d ∈ Dpos, ‖carlesonForm N (Sd d) f g‖
            ≤ ∑ d ∈ Dpos, (Cdeep * (volume.real F) ^ (1 / p') * (volume.real G) ^ (1 - 1 / p')) *
                (2 : ℝ)⁻¹ ^ d :=
              Finset.sum_le_sum fun d hd => hSd_le d (Finset.mem_filter.mp hd).2
          _ = (Cdeep * (volume.real F) ^ (1 / p') * (volume.real G) ^ (1 - 1 / p')) *
                ∑ d ∈ Dpos, (2 : ℝ)⁻¹ ^ d := by rw [Finset.mul_sum]
          _ ≤ (Cdeep * (volume.real F) ^ (1 / p') * (volume.real G) ^ (1 - 1 / p')) * 2 :=
              mul_le_mul_of_nonneg_left (sum_inv_two_pow_le Dpos) (by positivity)
          _ = _ := by ring
      calc ∑ d ∈ D, ‖carlesonForm N (Sd d) f g‖
          ≤ C0 * (volume.real F) ^ (1 / p') * (volume.real G) ^ (1 - 1 / p') +
              2 * Cdeep * (volume.real F) ^ (1 / p') * (volume.real G) ^ (1 - 1 / p') :=
            hD_le.trans (add_le_add hS0_le hpos_sum)
        _ = _ := by ring
    have hC2_eq : C0 + 2 * Cdeep = rwtCase2Const p := rfl
    rw [hP_part]
    calc ‖∑ d ∈ D, carlesonForm N (Sd d) f g‖
        ≤ ∑ d ∈ D, ‖carlesonForm N (Sd d) f g‖ := norm_sum_le _ _
      _ ≤ (C0 + 2 * Cdeep) * ((volume.real F) ^ (1 / p') * (volume.real G) ^ (1 - 1 / p')) := by
          linarith [hD_split]
      _ ≤ rwtCase2Const p * ((volume.real F) ^ (1 / p) * (volume.real G) ^ (1 - 1 / p)) := by
          rw [hC2_eq]
          exact mul_le_mul_of_nonneg_left hFG_mono (by rw [← hC2_eq]; positivity)
      _ ≤ carlesonFormConst p * ((volume.real F) ^ (1 / p) * (volume.real G) ^ (1 - 1 / p)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      _ = _ := by ring
  · -- Case 1: `|G| ≤ |F|`.
    push Not at hFG
    let β : ℝ := if 2 < p then 1 / p else 1 / 3
    have hβ0 : 0 < β := by dsimp only [β]; split_ifs <;> positivity
    have hβ_half : β < 1 / 2 := by
      dsimp only [β]; split_ifs with h2p
      · exact one_div_lt_one_div_of_lt (by norm_num) h2p
      · norm_num
    have hP_E : HasEnergyBound P f lInfEnergyConst := by
      simpa only [mul_one] using hasEnergyBound_of_norm_le (C := 1) zero_le_one hf_meas hf_le_one
    have hpeel := norm_carlesonForm_peeling_le (θ := 1) (β := β) (K := treeConst 4)
      (E₀ := lInfEnergyConst) one_pos hβ0 hβ_half (by linarith) (treeConst_pos 4).le
      lInfEnergyConst_pos hN hG'_m hG'_fin hf_memLp hg_meas hg_norm hP_E
      (fun T k n ξ E μ _ hT hE hμ => by
        simpa using norm_carlesonForm_tree_le (M := 4) (by omega) hN hG'_m hT hE hμ
          hg_meas hg_supp hg_norm)
    have hFG_comp : (volume.real F) ^ β * (volume.real G) ^ (1 - β) ≤
        (volume.real F) ^ (1 / p) * (volume.real G) ^ (1 - 1 / p) := by
      dsimp only [β]
      split_ifs with h2p
      · exact le_rfl
      · have hp_lt2 : p < 2 := lt_of_le_of_ne (not_lt.mp h2p) hp2
        have hexp : 0 ≤ 1 / p - 1 / 3 := by
          have : (1 : ℝ) / 2 < 1 / p := one_div_lt_one_div_of_lt (by linarith) hp_lt2
          linarith
        have hrat : (volume.real G / volume.real F) ^ (1 / p - 1 / 3) ≤ 1 :=
          Real.rpow_le_one (by positivity) ((div_le_one hF_pos).mpr hFG) hexp
        calc (volume.real F) ^ (1 / 3 : ℝ) * (volume.real G) ^ (1 - 1 / 3 : ℝ)
            = ((volume.real F) ^ (1 / p) * (volume.real G) ^ (1 - 1 / p)) *
                (volume.real G / volume.real F) ^ (1 / p - 1 / 3) := by
              rw [Real.div_rpow hG_pos.le hF_pos.le,
                div_eq_mul_inv (volume.real G ^ _), ← Real.rpow_neg hF_pos.le]
              calc (volume.real F) ^ (1 / 3 : ℝ) * (volume.real G) ^ (1 - 1 / 3 : ℝ)
                  = ((volume.real F) ^ (1 / p) * (volume.real F) ^ (-(1 / p - 1 / 3))) *
                      ((volume.real G) ^ (1 - 1 / p) * (volume.real G) ^ (1 / p - 1 / 3)) := by
                    rw [← Real.rpow_add hF_pos, ← Real.rpow_add hG_pos,
                      show 1 / p + -(1 / p - 1 / 3) = (1 / 3 : ℝ) by ring,
                      show 1 - 1 / p + (1 / p - 1 / 3) = (1 - 1 / 3 : ℝ) by ring]
                _ = _ := by ring
          _ ≤ ((volume.real F) ^ (1 / p) * (volume.real G) ^ (1 - 1 / p)) * 1 :=
              mul_le_mul_of_nonneg_left hrat (by positivity)
          _ = _ := mul_one _
    have hL2_pow : (∫ x, ‖f x‖ ^ 2) ^ β ≤ (volume.real F) ^ β :=
      Real.rpow_le_rpow (integral_nonneg fun _ => sq_nonneg _) hf_L2_le hβ0.le
    have hG'_pow : (volume.real G') ^ (1 - β) ≤ (volume.real G) ^ (1 - β) :=
      Real.rpow_le_rpow ENNReal.toReal_nonneg hG'_le (by linarith)
    have hC1_eq : peelConst 1 β * treeConst 4 * lInfEnergyConst ^ (1 - 2 * β) =
        rwtCase1Const p := rfl
    have hC1_nn : 0 ≤ rwtCase1Const p := by
      rw [← hC1_eq]
      positivity [peelConst_pos hβ0 hβ_half (by linarith : 1 - β < 1),
        treeConst_pos 4, lInfEnergyConst_pos]
    calc ‖carlesonForm N P f g‖
        ≤ rwtCase1Const p * ((∫ x, ‖f x‖ ^ 2) ^ β * (volume.real G') ^ (1 - β)) := by
          rw [← hC1_eq]; linarith
      _ ≤ rwtCase1Const p * ((volume.real F) ^ β * (volume.real G) ^ (1 - β)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hL2_pow hG'_pow (Real.rpow_nonneg ENNReal.toReal_nonneg _) (by positivity))
            hC1_nn
      _ ≤ rwtCase1Const p * ((volume.real F) ^ (1 / p) * (volume.real G) ^ (1 - 1 / p)) :=
          mul_le_mul_of_nonneg_left hFG_comp hC1_nn
      _ ≤ carlesonFormConst p * ((volume.real F) ^ (1 / p) * (volume.real G) ^ (1 - 1 / p)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ = _ := by ring

end CarlesonHunt

end
