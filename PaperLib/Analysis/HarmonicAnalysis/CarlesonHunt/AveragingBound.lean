module

public import PaperLib.Analysis.HarmonicAnalysis.CarlesonHunt.Averaging
public import Mathlib.MeasureTheory.Function.Floor

/-!
# Affine Averaging Bound for the Scale-Truncated Carleson Operator

This module averages the discrete Carleson restricted weak-type bound
`norm_carlesonForm_restricted_weak_type` over dilations `a ∈ [1, 2]`, spatial translations
`y₀ ∈ [0, 2^K)`, and frequency shifts `η ∈ [0, 2^K)`, and passes to the spatial truncation limit
`R_n → ∞` to obtain the restricted weak-type bilinear form estimate
`norm_carlesonOpK_form_restricted_weak_type` for `carlesonOpK K (N x) f x`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Real Set
open scoped ContDiff ENNReal Finset FourierTransform NNReal SchwartzMap Topology

namespace CarlesonHunt

/-! ### 1. Tile Boxes and Affine-Modulated Discrete Forms -/

/-- The finite dyadic tile box `[-K, K] × [-R_n, R_n] × [-R_m, R_m]`. -/
def tileBox (K R_n R_m : ℕ) : Finset Tile :=
  (Finset.Icc (-(K : ℤ)) (K : ℤ)).biUnion fun k =>
    (Finset.Icc (-(R_n : ℤ)) (R_n : ℤ)).biUnion fun n =>
      (Finset.Icc (-(R_m : ℤ)) (R_m : ℤ)).image fun m => Tile.mk k n m

lemma sum_tileBox {M : Type*} [AddCommMonoid M] (K R_n R_m : ℕ) (F : Tile → M) :
    ∑ P ∈ tileBox K R_n R_m, F P =
      ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        ∑ n ∈ Finset.Icc (-(R_n : ℤ)) (R_n : ℤ),
          ∑ m ∈ Finset.Icc (-(R_m : ℤ)) (R_m : ℤ), F ⟨k, n, m⟩ := by
  unfold tileBox
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.sum_image]
      intro m₁ _ m₂ _ h
      exact (Tile.mk.inj h).2.2
    · intro n₁ _ n₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro P h1 h2
      rcases Finset.mem_image.mp h1 with ⟨m₁, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨m₂, _, h⟩
      exact hne (Tile.mk.inj h).2.1.symm
  · intro k₁ _ k₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro P h1 h2
    rcases Finset.mem_biUnion.mp h1 with ⟨n₁, _, h1'⟩
    rcases Finset.mem_image.mp h1' with ⟨m₁, _, rfl⟩
    rcases Finset.mem_biUnion.mp h2 with ⟨n₂, _, h2'⟩
    rcases Finset.mem_image.mp h2' with ⟨m₂, _, h⟩
    exact hne (Tile.mk.inj h).1.symm

/-- Affine-modulated pullback `u ↦ e^{-2πi η u} h(a (u + y₀))`. -/
def modAff (a y₀ η : ℝ) (h : ℝ → ℂ) (u : ℝ) : ℂ :=
  Complex.exp (↑(-2 * π * η * u) * Complex.I) * h (a * (u + y₀))

@[simp]
lemma modAff_zero (a y₀ η u : ℝ) : modAff a y₀ η 0 u = 0 := by
  simp [modAff]

/-- Affine-shifted frequency choice `u ↦ a N(a (u + y₀)) - η`. -/
def modAffN (a y₀ η : ℝ) (N : ℝ → ℝ) (u : ℝ) : ℝ :=
  a * N (a * (u + y₀)) - η

@[simp]
lemma modAffN_zero (a y₀ η u : ℝ) : modAffN a y₀ η 0 u = -η := by
  simp [modAffN]

lemma measurable_modAff (a y₀ η : ℝ) {h : ℝ → ℂ} (hh : Measurable h) :
    Measurable (modAff a y₀ η h) :=
  (Complex.continuous_exp.measurable.comp
    ((Complex.continuous_ofReal.measurable.comp
      (measurable_const.mul measurable_id)).mul measurable_const)).mul
    (hh.comp (measurable_const.mul (measurable_id.add measurable_const)))

lemma measurable_modAffN (a y₀ η : ℝ) {N : ℝ → ℝ} (hN : Measurable N) :
    Measurable (modAffN a y₀ η N) :=
  (measurable_const.mul
    (hN.comp (measurable_const.mul (measurable_id.add measurable_const)))).sub measurable_const

/-- Uniform affine-modulated restricted weak-type bound for `carlesonForm`. -/
lemma norm_carlesonForm_modAff_le {p : ℝ} (hp : 1 < p) (hp2 : p ≠ 2)
    {N : ℝ → ℝ} (hN : Measurable N)
    {F G : Set ℝ} (hF : MeasurableSet F) (hG : MeasurableSet G)
    (hF_fin : volume F ≠ ⊤) (hG_fin : volume G ≠ ⊤)
    (S : Finset Tile) {f g : ℝ → ℂ} (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_le : ∀ x, ‖f x‖ ≤ F.indicator (1 : ℝ → ℝ) x)
    (hg_le : ∀ x, ‖g x‖ ≤ (goodSet F G).indicator (1 : ℝ → ℝ) x)
    {a : ℝ} (ha : 0 < a) (y₀ η : ℝ) :
    ‖carlesonForm (modAffN a y₀ η N) S (modAff a y₀ η f) (modAff a y₀ η g)‖ ≤
      a⁻¹ * (carlesonFormConst p * (volume.real F) ^ (1 / p) * (volume.real G) ^ (1 - 1 / p)) := by
  let φ : ℝ → ℝ := fun u => a * u + a * y₀
  have hφ_m : Measurable φ := (measurable_const.mul measurable_id).add measurable_const
  have hφ_eq : ∀ u : ℝ, a * (u + y₀) = φ u := fun u => by dsimp only [φ]; ring
  have hF'_m : MeasurableSet (φ ⁻¹' F) := hφ_m hF
  have hG'_m : MeasurableSet (φ ⁻¹' G) := hφ_m hG
  have hF'_fin : volume (φ ⁻¹' F) ≠ ⊤ := by
    rw [volume_preimage_affine ha (a * y₀) F]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hF_fin
  have hG'_fin : volume (φ ⁻¹' G) ≠ ⊤ := by
    rw [volume_preimage_affine ha (a * y₀) G]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hG_fin
  have hf'_le : ∀ u, ‖modAff a y₀ η f u‖ ≤ (φ ⁻¹' F).indicator (1 : ℝ → ℝ) u := fun u => by
    rw [modAff, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, hφ_eq u]
    have h := hf_le (φ u)
    by_cases hu : φ u ∈ F
    · rw [Set.indicator_of_mem hu] at h
      rwa [Set.indicator_of_mem (Set.mem_preimage.mpr hu)]
    · rw [Set.indicator_of_notMem hu] at h
      rwa [Set.indicator_of_notMem (show u ∉ φ ⁻¹' F from hu)]
  have hg'_le : ∀ u, ‖modAff a y₀ η g u‖ ≤ (goodSet (φ ⁻¹' F) (φ ⁻¹' G)).indicator (1 : ℝ → ℝ) u :=
    fun u => by
      rw [goodSet_preimage_affine hF G ha (a * y₀), modAff, norm_mul,
        Complex.norm_exp_ofReal_mul_I, one_mul, hφ_eq u]
      have h := hg_le (φ u)
      by_cases hu : φ u ∈ goodSet F G
      · rw [Set.indicator_of_mem hu] at h
        rwa [Set.indicator_of_mem (Set.mem_preimage.mpr hu)]
      · rw [Set.indicator_of_notMem hu] at h
        rwa [Set.indicator_of_notMem (show u ∉ φ ⁻¹' goodSet F G from hu)]
  have hbd := norm_carlesonForm_restricted_weak_type hp hp2 (measurable_modAffN a y₀ η hN)
    hF'_m hG'_m hF'_fin hG'_fin S (measurable_modAff a y₀ η hf_meas)
    (measurable_modAff a y₀ η hg_meas) hf'_le hg'_le
  refine hbd.trans_eq ?_
  rw [volume_real_preimage_affine ha (a * y₀) F, volume_real_preimage_affine ha (a * y₀) G,
    Real.mul_rpow (inv_nonneg.mpr ha.le) measureReal_nonneg,
    Real.mul_rpow (inv_nonneg.mpr ha.le) measureReal_nonneg]
  have ha_pow : (a⁻¹) ^ (1 / p) * (a⁻¹) ^ (1 - 1 / p) = a⁻¹ := by
    rw [← Real.rpow_add (inv_pos.mpr ha), show 1 / p + (1 - 1 / p) = (1 : ℝ) by ring,
      Real.rpow_one]
  calc carlesonFormConst p * (a⁻¹ ^ (1 / p) * volume.real F ^ (1 / p)) *
        (a⁻¹ ^ (1 - 1 / p) * volume.real G ^ (1 - 1 / p))
      = (a⁻¹ ^ (1 / p) * a⁻¹ ^ (1 - 1 / p)) *
          (carlesonFormConst p * volume.real F ^ (1 / p) * volume.real G ^ (1 - 1 / p)) := by ring
    _ = a⁻¹ * (carlesonFormConst p * volume.real F ^ (1 / p) * volume.real G ^ (1 - 1 / p)) := by
          rw [ha_pow]

/-! ### 2. Exact `η`-Averaging and `y₀`-Averaging of Tile Factors -/

lemma mem_freqRight_iff (k n m : ℤ) (ξ : ℝ) :
    ξ ∈ (Tile.mk k n m).freqRight ↔
      ((m : ℝ) + 1 / 2) ≤ (2 : ℝ) ^ k * ξ ∧ (2 : ℝ) ^ k * ξ < (m : ℝ) + 1 := by
  rw [Tile.freqRight_eq, dyadicInt_def, Set.mem_Ico]
  have hpow : (2 : ℝ) ^ (-k - 1) = ((2 : ℝ) ^ k)⁻¹ * (1 / 2) := by
    rw [sub_eq_add_neg, zpow_add₀ two_ne_zero, zpow_neg, zpow_neg_one]; ring
  have hk_pos : (0 : ℝ) < (2 : ℝ) ^ k := two_zpow_pos k
  rw [hpow]
  push_cast
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · have := mul_le_mul_of_nonneg_left h1 hk_pos.le
      have hcalc : (2 : ℝ) ^ k * ((2 * (m : ℝ) + 1) * (((2 : ℝ) ^ k)⁻¹ * (1 / 2))) =
          (m : ℝ) + 1 / 2 := by field_simp [hk_pos.ne']
      linarith
    · have := mul_lt_mul_of_pos_left h2 hk_pos
      have hcalc : (2 : ℝ) ^ k * ((2 * (m : ℝ) + 1 + 1) * (((2 : ℝ) ^ k)⁻¹ * (1 / 2))) =
          (m : ℝ) + 1 := by field_simp [hk_pos.ne']; ring
      linarith
  · rintro ⟨h1, h2⟩
    constructor
    · have := mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hk_pos).le
      have hcalc : ((2 : ℝ) ^ k)⁻¹ * ((2 : ℝ) ^ k * ξ) = ξ := by field_simp [hk_pos.ne']
      linarith
    · have := mul_lt_mul_of_pos_left h2 (inv_pos.mpr hk_pos)
      have hcalc : ((2 : ℝ) ^ k)⁻¹ * ((2 : ℝ) ^ k * ξ) = ξ := by field_simp [hk_pos.ne']
      linarith

lemma freqLeftCenter_eq (k n m : ℤ) :
    (Tile.mk k n m).freqLeftCenter = ((m : ℝ) + 1 / 4) * (2 : ℝ) ^ (-k) := by
  rw [Tile.freqLeftCenter_eq, dyadicCenter_def]
  have hpow : (2 : ℝ) ^ (-k - 1) = (2 : ℝ) ^ (-k) * (1 / 2) := by
    rw [sub_eq_add_neg, zpow_add₀ two_ne_zero, zpow_neg_one]; ring
  rw [hpow]; push_cast; ring

/-- The frequency-shift factor for a single `(k, m)` tile after separating `e^{2πi N(x)(x-t)}`. -/
def freqFactor (k m : ℤ) (a η q z : ℝ) : ℂ :=
  ((Tile.mk k 0 m).freqRight).indicator
    (fun ξ => Complex.exp
      (↑(-2 * π * ((2 : ℝ) ^ k * ξ - (m : ℝ) - 1 / 4) * (z / (a * (2 : ℝ) ^ k))) * Complex.I))
    (a * q - η)

/-- `1`-periodic kernel profile `u ↦ 1_{[1/2, 1)}(fract u) e^{-2πi (fract u - 1/4) w}`. -/
private def periodicFreqProfile (w u : ℝ) : ℂ :=
  (Set.Ico (1 / 2 : ℝ) 1).indicator
    (fun s => Complex.exp (↑(-2 * π * (s - 1 / 4) * w) * Complex.I)) (Int.fract u)

private lemma periodicFreqProfile_periodic (w : ℝ) :
    Function.Periodic (periodicFreqProfile w) 1 := fun u => by
  simp only [periodicFreqProfile, Int.fract_add_one]

private lemma measurable_periodicFreqProfile (w : ℝ) :
    Measurable (periodicFreqProfile w) :=
  ((Complex.continuous_exp.measurable.comp
    ((Complex.continuous_ofReal.measurable.comp
      ((measurable_const.mul (measurable_id.sub measurable_const)).mul measurable_const)).mul
      measurable_const)).indicator measurableSet_Ico).comp measurable_fract

private lemma norm_periodicFreqProfile_le (w u : ℝ) : ‖periodicFreqProfile w u‖ ≤ 1 := by
  rw [periodicFreqProfile]
  by_cases h : Int.fract u ∈ Set.Ico (1 / 2 : ℝ) 1
  · rw [Set.indicator_of_mem h, Complex.norm_exp_ofReal_mul_I]
  · rw [Set.indicator_of_notMem h, norm_zero]; exact zero_le_one

private lemma intervalIntegrable_periodicFreqProfile (w a b : ℝ) :
    IntervalIntegrable (periodicFreqProfile w) volume a b := by
  rw [intervalIntegrable_iff]
  refine (integrableOn_const (by simp : volume (Set.uIoc a b) ≠ ⊤)).mono'
    (measurable_periodicFreqProfile w).aestronglyMeasurable
    (.of_forall fun u => norm_periodicFreqProfile_le w u)

/-- Exact evaluation of the `η`-average of `∑ m, freqFactor k m a η q z` when `R_m` is large
enough to capture all active frequencies for `|q| ≤ B`, `a ∈ [1, 2]`, `k ∈ [-K, K]`. -/
lemma eta_average_freqFactor {K R_m : ℕ} {k : ℤ} (hk : k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ))
    {a B q : ℝ} (ha : a ∈ Set.Icc (1 : ℝ) 2) (hq : |q| ≤ B)
    (hRm : (2 : ℝ) ^ K * (2 * B + (2 : ℝ) ^ K) + 1 ≤ (R_m : ℝ)) (z : ℝ) :
    ((((2 : ℝ) ^ K)⁻¹ : ℝ) : ℂ) *
        ∫ η in Set.Ico (0 : ℝ) ((2 : ℝ) ^ K),
          ∑ m ∈ Finset.Icc (-(R_m : ℤ)) (R_m : ℤ), freqFactor k m a η q z =
      ∫ s in Set.Ico (1 / 2 : ℝ) 1,
        Complex.exp (↑(-2 * π * (s - 1 / 4) * (z / (a * (2 : ℝ) ^ k))) * Complex.I) := by
  set L : ℝ := (2 : ℝ) ^ K
  have hL_pos : 0 < L := by positivity
  have hk_pos : (0 : ℝ) < (2 : ℝ) ^ k := two_zpow_pos k
  have hk_le : (2 : ℝ) ^ k ≤ L := by
    rw [Finset.mem_Icc] at hk
    have : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (K : ℤ) := zpow_le_zpow_right₀ one_le_two hk.2
    simpa [L, zpow_natCast] using this
  let M : ℕ := 2 ^ (K + k).toNat
  have hMk : (M : ℝ) = L * (2 : ℝ) ^ k := by
    rw [Finset.mem_Icc] at hk
    have hnn : 0 ≤ (K : ℤ) + k := by omega
    have hcast : ((K + k).toNat : ℤ) = (K : ℤ) + k := Int.toNat_of_nonneg hnn
    dsimp only [M, L]
    rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, hcast, zpow_add₀ two_ne_zero, zpow_natCast]
  have hM_pos : (0 : ℝ) < (M : ℝ) := by rw [hMk]; positivity
  set w : ℝ := z / (a * (2 : ℝ) ^ k)
  -- Pointwise equality on `η ∈ [0, L)` between the finite `m`-sum and `periodicFreqProfile w`.
  have hpt : Set.EqOn
      (fun η : ℝ => ∑ m ∈ Finset.Icc (-(R_m : ℤ)) (R_m : ℤ), freqFactor k m a η q z)
      (fun η : ℝ => periodicFreqProfile w ((2 : ℝ) ^ k * (a * q - η)))
      (Set.Ico 0 L) := by
    intro η hη
    set u : ℝ := (2 : ℝ) ^ k * (a * q - η)
    set m₀ : ℤ := ⌊u⌋
    have hu_abs : |u| ≤ (2 : ℝ) ^ K * (2 * B + (2 : ℝ) ^ K) := by
      have ha_abs : |a| ≤ 2 := by rw [abs_of_pos (by linarith [ha.1])]; exact ha.2
      have hη_abs : |η| ≤ L := by rw [abs_of_nonneg hη.1]; exact hη.2.le
      calc |u| = (2 : ℝ) ^ k * |a * q - η| := by rw [abs_mul, abs_of_pos hk_pos]
        _ ≤ L * (|a * q| + |η|) :=
            mul_le_mul hk_le (abs_sub _ _) (abs_nonneg _) hL_pos.le
        _ ≤ L * (2 * B + L) := by
            refine mul_le_mul_of_nonneg_left ?_ hL_pos.le
            rw [abs_mul]
            exact add_le_add (mul_le_mul ha_abs hq (abs_nonneg _) (by norm_num)) hη_abs
    have hm₀_mem : m₀ ∈ Finset.Icc (-(R_m : ℤ)) (R_m : ℤ) := by
      rw [Finset.mem_Icc]
      have h1 : (m₀ : ℝ) ≤ u := Int.floor_le u
      have h2 : u < (m₀ : ℝ) + 1 := Int.lt_floor_add_one u
      have habs_u := abs_le.mp hu_abs
      constructor
      · have : -(R_m : ℝ) ≤ (m₀ : ℝ) := by linarith
        exact_mod_cast this
      · have : (m₀ : ℝ) ≤ (R_m : ℝ) := by linarith
        exact_mod_cast this
    have hother : ∀ m ∈ Finset.Icc (-(R_m : ℤ)) (R_m : ℤ), m ≠ m₀ → freqFactor k m a η q z = 0 := by
      intro m _ hne
      rw [freqFactor, Set.indicator_of_notMem]
      intro hmem
      have hiff := (mem_freqRight_iff k 0 m (a * q - η)).mp hmem
      have heq : ⌊u⌋ = m := Int.floor_eq_iff.mpr ⟨by linarith [hiff.1], hiff.2⟩
      exact hne heq.symm
    dsimp only
    rw [Finset.sum_eq_single m₀ hother (fun h => absurd hm₀_mem h), freqFactor,
      periodicFreqProfile]
    have hfract : Int.fract u = u - (m₀ : ℝ) := rfl
    by_cases hmem : a * q - η ∈ (Tile.mk k 0 m₀).freqRight
    · rw [Set.indicator_of_mem hmem]
      have hiff := (mem_freqRight_iff k 0 m₀ (a * q - η)).mp hmem
      have hfr_mem : Int.fract u ∈ Set.Ico (1 / 2 : ℝ) 1 :=
        ⟨by linarith [hiff.1], by linarith [hiff.2]⟩
      rw [Set.indicator_of_mem hfr_mem]
      simp only [u, w, hfract]
    · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem]
      intro hfr_mem
      apply hmem
      rw [mem_freqRight_iff]
      exact ⟨by linarith [hfr_mem.1], by linarith [hfr_mem.2]⟩
  rw [setIntegral_congr_fun measurableSet_Ico hpt, MeasureTheory.integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hL_pos.le]
  have hcomp : ∫ η in (0 : ℝ)..L, periodicFreqProfile w ((2 : ℝ) ^ k * (a * q - η)) =
      ((2 : ℝ) ^ (-k) : ℝ) •
        ∫ u in ((2 : ℝ) ^ k * (a * q - L))..((2 : ℝ) ^ k * (a * q)), periodicFreqProfile w u := by
    have hfun : (fun η : ℝ => periodicFreqProfile w ((2 : ℝ) ^ k * (a * q - η))) =
        fun η : ℝ => periodicFreqProfile w (-((2 : ℝ) ^ k) * η + (2 : ℝ) ^ k * (a * q)) := by
      ext η; congr 1; ring
    rw [hfun, intervalIntegral.integral_comp_mul_add (fun u => periodicFreqProfile w u)
      (neg_ne_zero.mpr hk_pos.ne')]
    rw [inv_neg, neg_smul, ← smul_neg, ← intervalIntegral.integral_symm, zpow_neg]
    congr 2 <;> ring
  rw [hcomp]
  have hper := (periodicFreqProfile_periodic w).intervalIntegral_add_zsmul_eq (M : ℤ)
    ((2 : ℝ) ^ k * (a * q - L)) (intervalIntegrable_periodicFreqProfile w)
  have hend : (2 : ℝ) ^ k * (a * q - L) + (M : ℤ) • (1 : ℝ) = (2 : ℝ) ^ k * (a * q) := by
    rw [zsmul_eq_mul, mul_one, Int.cast_natCast, hMk]; ring
  rw [hend] at hper
  rw [hper, (periodicFreqProfile_periodic w).intervalIntegral_add_eq _ (0 : ℝ), zero_add]
  have hunit : ∫ u in (0 : ℝ)..1, periodicFreqProfile w u =
      ∫ s in Set.Ico (1 / 2 : ℝ) 1,
        Complex.exp (↑(-2 * π * (s - 1 / 4) * w) * Complex.I) := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← MeasureTheory.integral_Ico_eq_integral_Ioc]
    have hcongr : Set.EqOn (periodicFreqProfile w)
        ((Set.Ico (1 / 2 : ℝ) 1).indicator
          (fun s => Complex.exp (↑(-2 * π * (s - 1 / 4) * w) * Complex.I)))
        (Set.Ico (0 : ℝ) 1) := fun s hs => by
      simp only [periodicFreqProfile, Int.fract_eq_self.mpr hs]
    have hsub : Set.Ico (1 / 2 : ℝ) 1 ⊆ Set.Ico (0 : ℝ) 1 :=
      fun s hs => ⟨by linarith [hs.1], hs.2⟩
    rw [setIntegral_congr_fun measurableSet_Ico hcongr,
      MeasureTheory.setIntegral_indicator measurableSet_Ico, Set.inter_eq_right.mpr hsub]
  rw [hunit, zsmul_eq_mul, Int.cast_natCast, Complex.real_smul, ← mul_assoc, ← mul_assoc]
  have hcancel_r : L⁻¹ * (2 : ℝ) ^ (-k) * (M : ℝ) = 1 := by
    rw [hMk, zpow_neg]
    field_simp [hL_pos.ne', hk_pos.ne']
  have hcancel : ((L⁻¹ : ℝ) : ℂ) * (((2 : ℝ) ^ (-k) : ℝ) : ℂ) * (M : ℂ) = 1 := by
    exact_mod_cast hcancel_r
  rw [hcancel, one_mul]

/-- The spatial wave-packet factor for a single `(k, n)` tile at translation `y₀`. -/
def spatialFactor (k n : ℤ) (a y₀ x t : ℝ) : ℂ :=
  phi (x / (a * (2 : ℝ) ^ k) - y₀ / (2 : ℝ) ^ k - (n : ℝ) - 1 / 2) *
    star (phi (t / (a * (2 : ℝ) ^ k) - y₀ / (2 : ℝ) ^ k - (n : ℝ) - 1 / 2))

/-- The `y₀`-averaged spatial sum at truncation `R_n`. -/
def spatialAvg (K R_n : ℕ) (k : ℤ) (a x t : ℝ) : ℂ :=
  ((((2 : ℝ) ^ K)⁻¹ : ℝ) : ℂ) *
    ∫ y₀ in Set.Ico (0 : ℝ) ((2 : ℝ) ^ K),
      ∑ n ∈ Finset.Icc (-(R_n : ℤ)) (R_n : ℤ), spatialFactor k n a y₀ x t

/-- Adjacent `Ico` tiling sum `∑_{i=0}^{m-1} ∫_{Ico (c+i) (c+i+1)} = ∫_{Ico c (c+m)}`. -/
private lemma sum_setIntegral_Ico_add_nat {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (c : ℝ) (m : ℕ)
    (hf : ∀ i < m, IntegrableOn f (Set.Ico (c + i) (c + i + 1)) volume) :
    ∑ i ∈ Finset.range m, ∫ u in Set.Ico (c + (i : ℝ)) (c + (i : ℝ) + 1), f u =
      ∫ u in Set.Ico c (c + (m : ℝ)), f u := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))]
    have hdisj : Disjoint (Set.Ico c (c + (m : ℝ))) (Set.Ico (c + (m : ℝ)) (c + (m : ℝ) + 1)) :=
      Set.disjoint_left.mpr fun u h1 h2 => not_lt_of_ge h2.1 h1.2
    have hunion : Set.Ico c (c + (m : ℝ)) ∪ Set.Ico (c + (m : ℝ)) (c + (m : ℝ) + 1) =
        Set.Ico c (c + ((m + 1 : ℕ) : ℝ)) := by
      ext u; simp only [Set.mem_union, Set.mem_Ico, Nat.cast_add, Nat.cast_one]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, by linarith⟩
        · exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) m], by linarith⟩
      · rintro ⟨h1, h2⟩
        by_cases hm : u < c + (m : ℝ)
        · exact Or.inl ⟨h1, hm⟩
        · exact Or.inr ⟨not_lt.mp hm, by linarith⟩
    have hint1 : IntegrableOn f (Set.Ico c (c + (m : ℝ))) volume := by
      clear ih hunion hdisj
      induction m with
      | zero => simp
      | succ r ihr =>
        have h1 : IntegrableOn f (Set.Ico c (c + (r : ℝ))) volume :=
          ihr (fun i hi => hf i (by omega))
        have h2 : IntegrableOn f (Set.Ico (c + (r : ℝ)) (c + (r : ℝ) + 1)) volume :=
          hf r (by omega)
        have hsub : Set.Ico c (c + ((r + 1 : ℕ) : ℝ)) ⊆
            Set.Ico c (c + (r : ℝ)) ∪ Set.Ico (c + (r : ℝ)) (c + (r : ℝ) + 1) := by
          intro u hu
          rw [Set.mem_Ico, Nat.cast_add, Nat.cast_one] at hu
          by_cases h : u < c + (r : ℝ)
          · exact Or.inl ⟨hu.1, h⟩
          · exact Or.inr ⟨not_lt.mp h, by linarith [hu.2]⟩
        exact (h1.union h2).mono_set hsub
    rw [← setIntegral_union hdisj measurableSet_Ico hint1 (hf m (Nat.lt_succ_self m)), hunion]

/-- Explicit average-of-truncated-integrals representation of `spatialAvg`. -/
lemma spatialAvg_eq_avg_setIntegral {K R_n : ℕ} {k : ℤ}
    (hk : k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ)) (a x t : ℝ) :
    spatialAvg K R_n k a x t =
      (((2 ^ (K - k).toNat : ℕ) : ℂ)⁻¹) *
        ∑ j ∈ Finset.range (2 ^ (K - k).toNat),
          ∫ w in Set.Ioc
              (x / (a * (2 : ℝ) ^ k) - (j : ℝ) - 1 / 2 - (R_n : ℝ) - 1)
              (x / (a * (2 : ℝ) ^ k) - (j : ℝ) - 1 / 2 + (R_n : ℝ)),
            phi w * star (phi (w - (x - t) / (a * (2 : ℝ) ^ k))) := by
  set L : ℝ := (2 : ℝ) ^ K
  set z : ℝ := (x - t) / (a * (2 : ℝ) ^ k)
  set G : ℝ → ℂ := fun w => phi w * star (phi (w - z))
  have hG_cont : Continuous G :=
    phi.continuous.mul
      (continuous_star.comp (phi.continuous.comp (continuous_id.sub continuous_const)))
  have hL_pos : 0 < L := by positivity
  have hk_pos : (0 : ℝ) < (2 : ℝ) ^ k := two_zpow_pos k
  let Q : ℕ := 2 ^ (K - k).toNat
  have hQk : (Q : ℝ) = L * (2 : ℝ) ^ (-k) := by
    rw [Finset.mem_Icc] at hk
    have hnn : 0 ≤ (K : ℤ) - k := by omega
    have hcast : ((K - k).toNat : ℤ) = (K : ℤ) - k := Int.toNat_of_nonneg hnn
    dsimp only [Q, L]
    rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, hcast, sub_eq_add_neg,
      zpow_add₀ two_ne_zero, zpow_natCast]
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by rw [hQk]; positivity
  have hsf : ∀ (n : ℤ) (y₀ : ℝ),
      spatialFactor k n a y₀ x t =
        G (x / (a * (2 : ℝ) ^ k) - y₀ / (2 : ℝ) ^ k - (n : ℝ) - 1 / 2) := fun n y₀ => by
    simp only [spatialFactor, G, z]
    congr 2
    have : t / (a * (2 : ℝ) ^ k) - y₀ / (2 : ℝ) ^ k - (n : ℝ) - 1 / 2 =
        x / (a * (2 : ℝ) ^ k) - y₀ / (2 : ℝ) ^ k - (n : ℝ) - 1 / 2 -
          (x - t) / (a * (2 : ℝ) ^ k) := by ring
    rw [this]
  have hInt_n : ∀ n ∈ Finset.Icc (-(R_n : ℤ)) (R_n : ℤ),
      IntegrableOn (fun y₀ : ℝ => spatialFactor k n a y₀ x t) (Set.Ico 0 L) volume := fun n _ => by
    have hcont_n : Continuous (fun y₀ : ℝ => spatialFactor k n a y₀ x t) := by
      simp_rw [hsf n]
      exact hG_cont.comp
        ((((continuous_const.sub (continuous_id.div_const _)).sub continuous_const).sub
          continuous_const))
    exact hcont_n.continuousOn.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
  rw [spatialAvg, integral_finsetSum _ hInt_n]
  have hchg : ∀ n : ℤ,
      ∫ y₀ in Set.Ico (0 : ℝ) L, spatialFactor k n a y₀ x t =
        (((2 : ℝ) ^ k : ℝ) : ℂ) *
          ∑ j ∈ Finset.range Q,
            ∫ r in Set.Ico (0 : ℝ) 1,
              G (x / (a * (2 : ℝ) ^ k) - (j : ℝ) - 1 / 2 - ((n : ℝ) + r)) := fun n => by
    simp_rw [hsf n]
    rw [MeasureTheory.integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hL_pos.le]
    have hsub : ∫ y₀ in (0 : ℝ)..L,
          G (x / (a * (2 : ℝ) ^ k) - y₀ / (2 : ℝ) ^ k - (n : ℝ) - 1 / 2) =
        ((2 : ℝ) ^ k : ℝ) •
          ∫ s in (0 : ℝ)..(Q : ℝ), G (x / (a * (2 : ℝ) ^ k) - s - (n : ℝ) - 1 / 2) := by
      let H : ℝ → ℂ := fun s => G (x / (a * (2 : ℝ) ^ k) - s - (n : ℝ) - 1 / 2)
      have hfun : (fun y₀ : ℝ =>
            G (x / (a * (2 : ℝ) ^ k) - y₀ / (2 : ℝ) ^ k - (n : ℝ) - 1 / 2)) =
          fun y₀ : ℝ => H (((2 : ℝ) ^ k)⁻¹ * y₀) := by
        ext y₀; dsimp only [H]; congr 1; ring
      rw [hfun, intervalIntegral.integral_comp_mul_left H (inv_ne_zero hk_pos.ne'), inv_inv,
        mul_zero]
      have hQL : ((2 : ℝ) ^ k)⁻¹ * L = (Q : ℝ) := by
        rw [hQk, zpow_neg]; ring
      rw [hQL]
    rw [hsub, Complex.real_smul, intervalIntegral.integral_of_le hQ_pos.le,
      ← MeasureTheory.integral_Ico_eq_integral_Ioc]
    congr 1
    have hsplit := sum_setIntegral_Ico_add_nat
      (fun s : ℝ => G (x / (a * (2 : ℝ) ^ k) - s - (n : ℝ) - 1 / 2)) 0 Q
      (fun i _ => (hG_cont.comp
        (((continuous_const.sub continuous_id).sub continuous_const).sub
          continuous_const)).continuousOn.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self)
    rw [zero_add] at hsplit
    rw [← hsplit]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [zero_add, MeasureTheory.integral_Ico_eq_integral_Ioc,
      MeasureTheory.integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : (j : ℝ) ≤ (j : ℝ) + 1),
      ← intervalIntegral.integral_of_le zero_le_one]
    have hshift := intervalIntegral.integral_comp_add_left
      (fun s => G (x / (a * (2 : ℝ) ^ k) - s - (n : ℝ) - 1 / 2)) (j : ℝ) (a := (0 : ℝ)) (b := 1)
    rw [add_zero] at hshift
    rw [← hshift]
    refine intervalIntegral.integral_congr fun r _ => ?_
    congr 1; ring
  simp_rw [hchg, ← Finset.mul_sum]
  rw [← mul_assoc]
  have hfac_r : L⁻¹ * (2 : ℝ) ^ k = (Q : ℝ)⁻¹ := by
    rw [hQk, zpow_neg]
    field_simp [hL_pos.ne', hk_pos.ne']
  have hfac : ((L⁻¹ : ℝ) : ℂ) * (((2 : ℝ) ^ k : ℝ) : ℂ) = ((Q : ℂ)⁻¹) := by
    rw [← Complex.ofReal_mul, hfac_r, Complex.ofReal_inv, Complex.ofReal_natCast]
  rw [hfac, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  set c : ℝ := x / (a * (2 : ℝ) ^ k) - (j : ℝ) - 1 / 2
  have hsum_eq : ∑ n ∈ Finset.Icc (-(R_n : ℤ)) (R_n : ℤ),
      ∫ r in Set.Ico (0 : ℝ) 1, G (c - ((n : ℝ) + r)) =
      ∫ u in Set.Ico (-(R_n : ℝ)) (-(R_n : ℝ) + ((2 * R_n + 1 : ℕ) : ℝ)), G (c - u) := by
    rw [← sum_setIntegral_Ico_add_nat (fun u : ℝ => G (c - u)) (-(R_n : ℝ)) (2 * R_n + 1)
      (fun i _ => (hG_cont.comp (continuous_const.sub continuous_id)).continuousOn.integrableOn_Icc
        |>.mono_set Set.Ico_subset_Icc_self)]
    refine Finset.sum_bij (fun n _ => (n + (R_n : ℤ)).toNat) ?_ ?_ ?_ ?_
    · intro n hn
      rw [Finset.mem_Icc] at hn
      rw [Finset.mem_range]; omega
    · intro n₁ hn₁ n₂ hn₂ heq
      rw [Finset.mem_Icc] at hn₁ hn₂
      omega
    · intro i hi
      rw [Finset.mem_range] at hi
      exact ⟨(i : ℤ) - (R_n : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro n hn
      rw [Finset.mem_Icc] at hn
      have hcast : (((n + (R_n : ℤ)).toNat : ℕ) : ℝ) = (n : ℝ) + (R_n : ℝ) := by
        have h1 : ((n + (R_n : ℤ)).toNat : ℤ) = n + (R_n : ℤ) := Int.toNat_of_nonneg (by omega)
        exact_mod_cast h1
      rw [hcast, show -(R_n : ℝ) + ((n : ℝ) + (R_n : ℝ)) = (n : ℝ) by ring,
        MeasureTheory.integral_Ico_eq_integral_Ioc, MeasureTheory.integral_Ico_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le zero_le_one,
        ← intervalIntegral.integral_of_le (by linarith : (n : ℝ) ≤ (n : ℝ) + 1)]
      have hsh := intervalIntegral.integral_comp_add_left (fun u => G (c - u)) (n : ℝ)
        (a := (0 : ℝ)) (b := 1)
      rw [add_zero] at hsh
      exact hsh
  rw [hsum_eq, show -(R_n : ℝ) + ((2 * R_n + 1 : ℕ) : ℝ) = (R_n : ℝ) + 1 by push_cast; ring,
    MeasureTheory.integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -(R_n : ℝ) ≤ (R_n : ℝ) + 1)]
  have hsub_var := intervalIntegral.integral_comp_sub_left G c
    (a := -(R_n : ℝ)) (b := (R_n : ℝ) + 1)
  rw [hsub_var, intervalIntegral.integral_of_le
      (by linarith : c - ((R_n : ℝ) + 1) ≤ c - -(R_n : ℝ)),
    show c - ((R_n : ℝ) + 1) = c - (R_n : ℝ) - 1 by ring,
    show c - -(R_n : ℝ) = c + (R_n : ℝ) by ring]

lemma norm_spatialAvg_le {K R_n : ℕ} {k : ℤ}
    (hk : k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ)) (a x t : ℝ) :
    ‖spatialAvg K R_n k a x t‖ ≤
      2 * phiDecayConst 2 * phiDecayConst 4 * bumpWeight 2 0 0 ((x - t) / (a * (2 : ℝ) ^ k)) := by
  set z : ℝ := (x - t) / (a * (2 : ℝ) ^ k)
  set G : ℝ → ℂ := fun w => phi w * star (phi (w - z))
  have h1 : ∀ w : ℝ, ‖G w‖ ≤
      (phiDecayConst 2 * phiDecayConst 4 * bumpWeight 2 0 0 z) * bumpWeight 2 0 z w := fun w => by
    dsimp only [G]
    rw [norm_mul, norm_star]
    have hp1 := norm_phi_le 2 w
    have hp2 := norm_phi_le 4 (w - z)
    have hbw_w : (1 + |w|) ^ (-(2 : ℕ) : ℝ) = bumpWeight 2 0 0 w := by
      simp [bumpWeight_def]
    have hbw_wz : (1 + |w - z|) ^ (-(4 : ℕ) : ℝ) = bumpWeight 2 0 z w * bumpWeight 2 0 z w := by
      have h4 := bumpWeight_mul_add 2 2 0 z w
      simpa [bumpWeight_def] using h4
    rw [hbw_w] at hp1
    rw [hbw_wz] at hp2
    have htri : bumpWeight 2 0 0 w * bumpWeight 2 0 z w ≤ bumpWeight 2 0 0 z := by
      have hcomm : bumpWeight 2 0 z 0 = bumpWeight 2 0 0 z := by simp [bumpWeight_def]
      simpa only [hcomm] using bumpWeight_triangle 2 (le_rfl : (0 : ℤ) ≤ 0) z 0 w
    have hnn1 : 0 ≤ phiDecayConst 2 * bumpWeight 2 0 0 w :=
      mul_nonneg (phiDecayConst_pos 2).le (bumpWeight_pos 2 0 0 w).le
    calc ‖phi w‖ * ‖phi (w - z)‖
        ≤ (phiDecayConst 2 * bumpWeight 2 0 0 w) *
            (phiDecayConst 4 * (bumpWeight 2 0 z w * bumpWeight 2 0 z w)) :=
          mul_le_mul hp1 hp2 (norm_nonneg _) hnn1
      _ = phiDecayConst 2 * phiDecayConst 4 *
            (bumpWeight 2 0 0 w * bumpWeight 2 0 z w) * bumpWeight 2 0 z w := by ring
      _ ≤ phiDecayConst 2 * phiDecayConst 4 * bumpWeight 2 0 0 z * bumpWeight 2 0 z w :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left htri
              (mul_nonneg (phiDecayConst_pos 2).le (phiDecayConst_pos 4).le))
            (bumpWeight_pos 2 0 z w).le
  have hint_rhs : Integrable (fun w : ℝ =>
      (phiDecayConst 2 * phiDecayConst 4 * bumpWeight 2 0 0 z) * bumpWeight 2 0 z w) volume :=
    (integrable_bumpWeight (N := 2) le_rfl 0 z).const_mul _
  have hG_cont : Continuous G :=
    phi.continuous.mul
      (continuous_star.comp (phi.continuous.comp (continuous_id.sub continuous_const)))
  have hG_norm_int : Integrable (fun w : ℝ => ‖G w‖) volume :=
    hint_rhs.mono' hG_cont.norm.aestronglyMeasurable
      (.of_forall fun w => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact h1 w)
  have hInt_G : ∫ w : ℝ, ‖G w‖ ≤ 2 * phiDecayConst 2 * phiDecayConst 4 * bumpWeight 2 0 0 z := by
    calc ∫ w : ℝ, ‖G w‖
        ≤ ∫ w : ℝ, (phiDecayConst 2 * phiDecayConst 4 * bumpWeight 2 0 0 z) *
            bumpWeight 2 0 z w := integral_mono hG_norm_int hint_rhs h1
      _ = (phiDecayConst 2 * phiDecayConst 4 * bumpWeight 2 0 0 z) * (2 * (2 : ℝ) ^ (0 : ℤ)) := by
            rw [integral_const_mul, integral_bumpWeight_two]
      _ = 2 * phiDecayConst 2 * phiDecayConst 4 * bumpWeight 2 0 0 z := by norm_num; ring
  rw [spatialAvg_eq_avg_setIntegral hk a x t, norm_mul, norm_inv, Complex.norm_natCast]
  set Q : ℕ := 2 ^ (K - k).toNat
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by positivity
  calc (Q : ℝ)⁻¹ * ‖∑ j ∈ Finset.range Q,
          ∫ w in Set.Ioc (x / (a * (2 : ℝ) ^ k) - (j : ℝ) - 1 / 2 - (R_n : ℝ) - 1)
            (x / (a * (2 : ℝ) ^ k) - (j : ℝ) - 1 / 2 + (R_n : ℝ)), G w‖
      ≤ (Q : ℝ)⁻¹ * ∑ j ∈ Finset.range Q,
          ‖∫ w in Set.Ioc (x / (a * (2 : ℝ) ^ k) - (j : ℝ) - 1 / 2 - (R_n : ℝ) - 1)
            (x / (a * (2 : ℝ) ^ k) - (j : ℝ) - 1 / 2 + (R_n : ℝ)), G w‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hQ_pos.le)
    _ ≤ (Q : ℝ)⁻¹ * ∑ _j ∈ Finset.range Q,
          (2 * phiDecayConst 2 * phiDecayConst 4 * bumpWeight 2 0 0 z) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_)
          (inv_nonneg.mpr hQ_pos.le)
        calc ‖∫ w in Set.Ioc _ _, G w‖
            ≤ ∫ w in Set.Ioc _ _, ‖G w‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ w : ℝ, ‖G w‖ :=
              setIntegral_le_integral hG_norm_int (.of_forall fun _ => norm_nonneg _)
          _ ≤ 2 * phiDecayConst 2 * phiDecayConst 4 * bumpWeight 2 0 0 z := hInt_G
    _ = 2 * phiDecayConst 2 * phiDecayConst 4 * bumpWeight 2 0 0 z := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hQ_pos.ne', one_mul]

lemma tendsto_spatialAvg {K : ℕ} {k : ℤ} (hk : k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ))
    (a x t : ℝ) :
    Tendsto (fun R_n : ℕ => spatialAvg K R_n k a x t) atTop
      (𝓝 (phiAuto ((x - t) / (a * (2 : ℝ) ^ k)))) := by
  set z : ℝ := (x - t) / (a * (2 : ℝ) ^ k)
  set G : ℝ → ℂ := fun w => phi w * star (phi (w - z))
  have hG_cont : Continuous G :=
    phi.continuous.mul
      (continuous_star.comp (phi.continuous.comp (continuous_id.sub continuous_const)))
  have hG_int : Integrable G volume := by
    have h1 : ∀ w : ℝ, ‖G w‖ ≤
        (phiDecayConst 2 * phiDecayConst 4 * bumpWeight 2 0 0 z) * bumpWeight 2 0 z w := fun w => by
      dsimp only [G]; rw [norm_mul, norm_star]
      have hp1 := norm_phi_le 2 w
      have hp2 := norm_phi_le 4 (w - z)
      have hbw_w : (1 + |w|) ^ (-(2 : ℕ) : ℝ) = bumpWeight 2 0 0 w := by simp [bumpWeight_def]
      have hbw_wz : (1 + |w - z|) ^ (-(4 : ℕ) : ℝ) = bumpWeight 2 0 z w * bumpWeight 2 0 z w := by
        have h4 := bumpWeight_mul_add 2 2 0 z w
        simpa [bumpWeight_def] using h4
      rw [hbw_w] at hp1; rw [hbw_wz] at hp2
      have htri : bumpWeight 2 0 0 w * bumpWeight 2 0 z w ≤ bumpWeight 2 0 0 z := by
        have hcomm : bumpWeight 2 0 z 0 = bumpWeight 2 0 0 z := by simp [bumpWeight_def]
        simpa only [hcomm] using bumpWeight_triangle 2 (le_rfl : (0 : ℤ) ≤ 0) z 0 w
      calc ‖phi w‖ * ‖phi (w - z)‖
          ≤ (phiDecayConst 2 * bumpWeight 2 0 0 w) *
              (phiDecayConst 4 * (bumpWeight 2 0 z w * bumpWeight 2 0 z w)) :=
            mul_le_mul hp1 hp2 (norm_nonneg _)
              (mul_nonneg (phiDecayConst_pos 2).le (bumpWeight_pos 2 0 0 w).le)
        _ = phiDecayConst 2 * phiDecayConst 4 *
              (bumpWeight 2 0 0 w * bumpWeight 2 0 z w) * bumpWeight 2 0 z w := by ring
        _ ≤ phiDecayConst 2 * phiDecayConst 4 * bumpWeight 2 0 0 z * bumpWeight 2 0 z w :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left htri
                (mul_nonneg (phiDecayConst_pos 2).le (phiDecayConst_pos 4).le))
              (bumpWeight_pos 2 0 z w).le
    exact ((integrable_bumpWeight (N := 2) le_rfl 0 z).const_mul _).mono'
      hG_cont.aestronglyMeasurable (.of_forall h1)
  set Q : ℕ := 2 ^ (K - k).toNat
  have hQ_ne : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  have hterm : ∀ j ∈ Finset.range Q,
      Tendsto (fun R_n : ℕ =>
        ∫ w in Set.Ioc (x / (a * (2 : ℝ) ^ k) - (j : ℝ) - 1 / 2 - (R_n : ℝ) - 1)
          (x / (a * (2 : ℝ) ^ k) - (j : ℝ) - 1 / 2 + (R_n : ℝ)), G w)
        atTop (𝓝 (phiAuto z)) := fun j _ => by
    set c : ℝ := x / (a * (2 : ℝ) ^ k) - (j : ℝ) - 1 / 2
    have hrew : (fun R_n : ℕ => ∫ w in Set.Ioc (c - (R_n : ℝ) - 1) (c + (R_n : ℝ)), G w) =
        fun R_n : ℕ => ∫ w : ℝ, (Set.Ioc (c - (R_n : ℝ) - 1) (c + (R_n : ℝ))).indicator G w := by
      ext R_n; rw [MeasureTheory.integral_indicator measurableSet_Ioc]
    rw [hrew, phiAuto_def]
    refine tendsto_integral_of_dominated_convergence (fun w => ‖G w‖)
      (fun R_n => hG_cont.aestronglyMeasurable.indicator measurableSet_Ioc) hG_int.norm
      (fun R_n => .of_forall fun w => ?_) (.of_forall fun w => ?_)
    · by_cases hw : w ∈ Set.Ioc (c - (R_n : ℝ) - 1) (c + (R_n : ℝ))
      · rw [Set.indicator_of_mem hw]
      · rw [Set.indicator_of_notMem hw, norm_zero]; exact norm_nonneg _
    · refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil (|w - c| + 2)) fun R_n hR => ?_
      have hR_real : |w - c| + 2 ≤ (R_n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hR)
      have habs := abs_le.mp (show |w - c| ≤ (R_n : ℝ) - 2 by linarith)
      have hmem : w ∈ Set.Ioc (c - (R_n : ℝ) - 1) (c + (R_n : ℝ)) :=
        ⟨by linarith [habs.1], by linarith [habs.2]⟩
      rw [Set.indicator_of_mem hmem]
  have hfun : (fun R_n : ℕ => spatialAvg K R_n k a x t) =
      fun R_n : ℕ => ((Q : ℂ)⁻¹) * ∑ j ∈ Finset.range Q,
        ∫ w in Set.Ioc (x / (a * (2 : ℝ) ^ k) - (j : ℝ) - 1 / 2 - (R_n : ℝ) - 1)
          (x / (a * (2 : ℝ) ^ k) - (j : ℝ) - 1 / 2 + (R_n : ℝ)), G w :=
    funext fun R_n => spatialAvg_eq_avg_setIntegral hk a x t
  rw [hfun]
  have hsum_lim := tendsto_finsetSum (Finset.range Q) hterm
  have hlim := hsum_lim.const_mul ((Q : ℂ)⁻¹)
  simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hQ_ne, one_mul] using hlim

/-! ### 3. Coordinate Change, Fubini Averaging, and Restricted Weak-Type Theorem -/

/-- The factored discrete kernel in `(x, t)` coordinates for `tileBox K R_n R_m`. -/
private def discKernel (K R_n R_m : ℕ) (N : ℝ → ℝ) (a y₀ η x t : ℝ) : ℂ :=
  Complex.exp (↑(2 * π * N x * (x - t)) * Complex.I) *
    (((a⁻¹ : ℝ) : ℂ) * ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
      (((a * (2 : ℝ) ^ k)⁻¹ : ℝ) : ℂ) *
        (∑ m ∈ Finset.Icc (-(R_m : ℤ)) (R_m : ℤ), freqFactor k m a η (N x) (x - t)) *
        (∑ n ∈ Finset.Icc (-(R_n : ℤ)) (R_n : ℤ), spatialFactor k n a y₀ x t))

/-- The `(η, y₀, a)`-averaged kernel at finite spatial truncation `R_n`. -/
private def truncKernel (K R_n : ℕ) (x t : ℝ) : ℂ :=
  ∫ a in Set.Icc (1 : ℝ) 2, ((a⁻¹ : ℝ) : ℂ) *
    ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
      (((a * (2 : ℝ) ^ k)⁻¹ : ℝ) : ℂ) *
        ((∫ s in Set.Ico (1 / 2 : ℝ) 1,
            Complex.exp (↑(-2 * π * (s - 1 / 4) * ((x - t) / (a * (2 : ℝ) ^ k))) * Complex.I)) *
          spatialAvg K R_n k a x t)

private lemma norm_freqFactor_le_one (k m : ℤ) (a η ξ d : ℝ) :
    ‖freqFactor k m a η ξ d‖ ≤ 1 := by
  unfold freqFactor
  by_cases h : a * ξ - η ∈ (Tile.mk k 0 m).freqRight
  · rw [Set.indicator_of_mem h, Complex.norm_exp_ofReal_mul_I]
  · rw [Set.indicator_of_notMem h, norm_zero]; exact zero_le_one

private lemma norm_spatialFactor_le (k n : ℤ) (a y₀ x t : ℝ) :
    ‖spatialFactor k n a y₀ x t‖ ≤ phiDecayConst 0 * phiDecayConst 0 := by
  unfold spatialFactor
  rw [norm_mul, norm_star]
  exact mul_le_mul (by simpa using norm_phi_le 0 _) (by simpa using norm_phi_le 0 _)
    (norm_nonneg _) (phiDecayConst_pos 0).le

private lemma measurable_freqFactor_comp {α : Type*} [MeasurableSpace α] (k m : ℤ)
    {fa fη fξ fd : α → ℝ} (ha : Measurable fa) (hη : Measurable fη)
    (hξ : Measurable fξ) (hd : Measurable fd) :
    Measurable (fun z => freqFactor k m (fa z) (fη z) (fξ z) (fd z)) := by
  have harg : Measurable (fun z => fa z * fξ z - fη z) := (ha.mul hξ).sub hη
  have hset : MeasurableSet ((fun z => fa z * fξ z - fη z) ⁻¹' (Tile.mk k 0 m).freqRight) := by
    rw [Tile.freqRight_eq, dyadicInt_def]; exact harg measurableSet_Ico
  have hfn : Measurable (fun z =>
      Complex.exp (↑(-2 * π * ((2 : ℝ) ^ k * (fa z * fξ z - fη z) - (m : ℝ) - 1 / 4) *
        (fd z / (fa z * (2 : ℝ) ^ k))) * Complex.I)) :=
    Complex.continuous_exp.measurable.comp
      ((Complex.continuous_ofReal.measurable.comp
        ((measurable_const.mul
          (((measurable_const.mul harg).sub measurable_const).sub measurable_const)).mul
          (hd.div (ha.mul measurable_const)))).mul measurable_const)
  have heq : (fun z => freqFactor k m (fa z) (fη z) (fξ z) (fd z)) =
      ((fun z => fa z * fξ z - fη z) ⁻¹' (Tile.mk k 0 m).freqRight).indicator
        (fun z => Complex.exp (↑(-2 * π * ((2 : ℝ) ^ k * (fa z * fξ z - fη z) - (m : ℝ) - 1 / 4) *
          (fd z / (fa z * (2 : ℝ) ^ k))) * Complex.I)) := by
    ext z
    unfold freqFactor
    by_cases h : fa z * fξ z - fη z ∈ (Tile.mk k 0 m).freqRight
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem
        (show z ∈ (fun z => fa z * fξ z - fη z) ⁻¹' (Tile.mk k 0 m).freqRight from h)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem
        (show z ∉ (fun z => fa z * fξ z - fη z) ⁻¹' (Tile.mk k 0 m).freqRight from h)]
  rw [heq]
  exact hfn.indicator hset

private lemma measurable_spatialFactor_comp {α : Type*} [MeasurableSpace α] (k n : ℤ)
    {fa fy fx ft : α → ℝ} (ha : Measurable fa) (hy : Measurable fy)
    (hx : Measurable fx) (ht : Measurable ft) :
    Measurable (fun z => spatialFactor k n (fa z) (fy z) (fx z) (ft z)) := by
  unfold spatialFactor
  exact (phi.continuous.measurable.comp
    ((((hx.div (ha.mul measurable_const)).sub (hy.div_const _)).sub measurable_const).sub
      measurable_const)).mul
    (continuous_star.measurable.comp (phi.continuous.measurable.comp
      ((((ht.div (ha.mul measurable_const)).sub (hy.div_const _)).sub measurable_const).sub
        measurable_const)))

private lemma continuous_spatialFactor_y0 (k n : ℤ) (a x t : ℝ) :
    Continuous (fun y₀ : ℝ => spatialFactor k n a y₀ x t) := by
  unfold spatialFactor
  exact (phi.continuous.comp
    ((((continuous_const.sub (continuous_id.div_const _)).sub continuous_const).sub
      continuous_const))).mul
    (continuous_star.comp (phi.continuous.comp
      ((((continuous_const.sub (continuous_id.div_const _)).sub continuous_const).sub
        continuous_const))))

private lemma card_Icc_neg_nat (N : ℕ) :
    (Finset.Icc (-(N : ℤ)) (N : ℤ)).card = 2 * N + 1 := by
  rw [Int.card_Icc]; omega

private lemma norm_discKernel_sum_le (K R_n R_m : ℕ) (N : ℝ → ℝ) {a : ℝ} (ha : a ∈ Set.Icc 1 2)
    (y₀ η x t : ℝ) :
    ‖∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
      (((a * (2 : ℝ) ^ k)⁻¹ : ℝ) : ℂ) *
        (∑ m ∈ Finset.Icc (-(R_m : ℤ)) (R_m : ℤ), freqFactor k m a η (N x) (x - t)) *
        (∑ n ∈ Finset.Icc (-(R_n : ℤ)) (R_n : ℤ), spatialFactor k n a y₀ x t)‖ ≤
      ((2 * K + 1 : ℕ) : ℝ) * (2 : ℝ) ^ K * ((2 * R_m + 1 : ℕ) : ℝ) *
        ((2 * R_n + 1 : ℕ) : ℝ) * (phiDecayConst 0 * phiDecayConst 0) := by
  have ha_pos : 0 < a := by linarith [ha.1]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        ‖(((a * (2 : ℝ) ^ k)⁻¹ : ℝ) : ℂ) *
          (∑ m ∈ Finset.Icc (-(R_m : ℤ)) (R_m : ℤ), freqFactor k m a η (N x) (x - t)) *
          (∑ n ∈ Finset.Icc (-(R_n : ℤ)) (R_n : ℤ), spatialFactor k n a y₀ x t)‖
      ≤ ∑ _k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
          ((2 : ℝ) ^ K * ((2 * R_m + 1 : ℕ) : ℝ) * ((2 * R_n + 1 : ℕ) : ℝ) *
            (phiDecayConst 0 * phiDecayConst 0)) := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [Finset.mem_Icc] at hk
        rw [norm_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr (mul_pos ha_pos (two_zpow_pos k)).le)]
        have hak_le : (a * (2 : ℝ) ^ k)⁻¹ ≤ (2 : ℝ) ^ K := by
          rw [inv_le_comm₀ (mul_pos ha_pos (two_zpow_pos k)) (by positivity)]
          have h2k : ((2 : ℝ) ^ K)⁻¹ ≤ (2 : ℝ) ^ k := by
            rw [← zpow_natCast, ← zpow_neg]
            exact zpow_le_zpow_right₀ one_le_two hk.1
          nlinarith [ha.1, two_zpow_pos k]
        have hm_le : ‖∑ m ∈ Finset.Icc (-(R_m : ℤ)) (R_m : ℤ), freqFactor k m a η (N x) (x - t)‖ ≤
            ((2 * R_m + 1 : ℕ) : ℝ) :=
          (norm_sum_le _ _).trans ((Finset.sum_le_sum fun m _ =>
            norm_freqFactor_le_one k m a η (N x) (x - t)).trans_eq
            (by rw [Finset.sum_const, card_Icc_neg_nat, nsmul_eq_mul, mul_one]))
        have hn_le : ‖∑ n ∈ Finset.Icc (-(R_n : ℤ)) (R_n : ℤ), spatialFactor k n a y₀ x t‖ ≤
            ((2 * R_n + 1 : ℕ) : ℝ) * (phiDecayConst 0 * phiDecayConst 0) :=
          (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n _ =>
            norm_spatialFactor_le k n a y₀ x t).trans_eq
            (by rw [Finset.sum_const, card_Icc_neg_nat, nsmul_eq_mul]))
        have h1 := mul_le_mul hak_le hm_le (norm_nonneg _) (by positivity)
        have h2 := mul_le_mul h1 hn_le (norm_nonneg _) (by positivity)
        linarith
    _ = _ := by rw [Finset.sum_const, card_Icc_neg_nat, nsmul_eq_mul]; ring

private lemma integrable_modAff {a : ℝ} (ha : 0 < a) (y₀ η : ℝ) {f : ℝ → ℂ}
    (hf : Integrable f volume) : Integrable (modAff a y₀ η f) volume := by
  have hcomp : Integrable (fun u : ℝ => f (a * (u + y₀))) volume := by
    have h1 : Integrable (fun u : ℝ => f (a * u + a * y₀)) volume :=
      (hf.comp_add_right (a * y₀)).comp_mul_left' ha.ne'
    exact h1.congr (.of_forall fun u => by simp only [mul_add])
  refine hcomp.norm.mono' ((Complex.continuous_exp.measurable.comp
    ((Complex.continuous_ofReal.measurable.comp
      (measurable_const.mul measurable_id)).mul measurable_const)).aestronglyMeasurable.mul
    hcomp.aestronglyMeasurable) (.of_forall fun u => ?_)
  rw [modAff, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma integral_eq_inv_mul_comp_div_sub {a : ℝ} (ha : 0 < a) (y₀ : ℝ) (h : ℝ → ℂ) :
    ∫ u : ℝ, h u = ((a⁻¹ : ℝ) : ℂ) * ∫ x : ℝ, h (x / a - y₀) := by
  let H : ℝ → ℂ := fun w => h (w - y₀)
  have h1 : ∫ x : ℝ, h (x / a - y₀) = a • ∫ w : ℝ, H w := by
    have := Measure.integral_comp_div H a
    simpa only [H, abs_of_pos ha] using this
  have h2 : ∫ w : ℝ, H w = ∫ u : ℝ, h u :=
    MeasureTheory.integral_sub_right_eq_self h y₀
  rw [h1, h2, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ ha.ne',
    Complex.ofReal_one, one_mul]

private lemma star_cexp_ofReal_mul_I (r : ℝ) :
    star (Complex.exp (↑r * Complex.I)) = Complex.exp (↑(-r) * Complex.I) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp [mul_neg]

private lemma single_tile_factor_eq {a : ℝ} (ha : 0 < a) (y₀ η : ℝ) (N : ℝ → ℝ)
    (f g : ℝ → ℂ) (k n m : ℤ) (x t : ℝ) :
    ((a⁻¹ : ℝ) : ℂ) * ((a⁻¹ : ℝ) : ℂ) *
      (modAff a y₀ η f (t / a - y₀) * star (wavePacket ⟨k, n, m⟩ (t / a - y₀)) *
        wavePacket ⟨k, n, m⟩ (x / a - y₀) *
        (tileSet (modAffN a y₀ η N) ⟨k, n, m⟩).indicator (fun _ => (1 : ℂ)) (x / a - y₀) *
        star (modAff a y₀ η g (x / a - y₀))) =
      f t * star (g x) * Complex.exp (↑(2 * π * N x * (x - t)) * Complex.I) *
        ((a⁻¹ : ℝ) : ℂ) * (((a * (2 : ℝ) ^ k)⁻¹ : ℝ) : ℂ) *
        freqFactor k m a η (N x) (x - t) * spatialFactor k n a y₀ x t := by
  have hax : a * (x / a - y₀ + y₀) = x := by field_simp [ha.ne']; ring
  have hat : a * (t / a - y₀ + y₀) = t := by field_simp [ha.ne']; ring
  have hN_eq : modAffN a y₀ η N (x / a - y₀) = a * N x - η := by
    rw [modAffN, hax]
  have hmem_iff : x / a - y₀ ∈ tileSet (modAffN a y₀ η N) ⟨k, n, m⟩ ↔
      a * N x - η ∈ (Tile.mk k 0 m).freqRight := by
    rw [tileSet_def, Set.mem_ofPred_eq, hN_eq, Tile.freqRight_eq, Tile.freqRight_eq]
  by_cases hmem : a * N x - η ∈ (Tile.mk k 0 m).freqRight
  · have hmem' : x / a - y₀ ∈ tileSet (modAffN a y₀ η N) ⟨k, n, m⟩ := hmem_iff.mpr hmem
    rw [Set.indicator_of_mem hmem', freqFactor, Set.indicator_of_mem hmem]
    rw [modAff, modAff, hax, hat, star_mul', star_cexp_ofReal_mul_I,
      wavePacket_def, wavePacket_def, star_mul', star_mul', star_cexp_ofReal_mul_I,
      Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, spatialFactor]
    have h2sq : (2 : ℝ) ^ (-(k : ℝ) / 2) * (2 : ℝ) ^ (-(k : ℝ) / 2) = ((2 : ℝ) ^ k)⁻¹ := by
      rw [← Real.rpow_add two_pos, show -(k : ℝ) / 2 + -(k : ℝ) / 2 = -(k : ℝ) by ring,
        Real.rpow_neg zero_le_two, Real.rpow_intCast]
    have hamp : ((a⁻¹ : ℝ) : ℂ) * ((a⁻¹ : ℝ) : ℂ) *
        ((((2 : ℝ) ^ (-(k : ℝ) / 2) : ℝ) : ℂ) * (((2 : ℝ) ^ (-(k : ℝ) / 2) : ℝ) : ℂ)) =
        ((a⁻¹ : ℝ) : ℂ) * (((a * (2 : ℝ) ^ k)⁻¹ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, h2sq, ← Complex.ofReal_mul,
        ← Complex.ofReal_mul]
      congr 1; field_simp [ha.ne', (two_zpow_pos k).ne']
    have hwx : (x / a - y₀ - (Tile.mk k n m).spatialCenter) / (Tile.mk k n m).spatialLen =
        x / (a * (2 : ℝ) ^ k) - y₀ / (2 : ℝ) ^ k - (n : ℝ) - 1 / 2 := by
      rw [Tile.spatialCenter_eq, Tile.spatialLen_eq, dyadicCenter_def]
      field_simp [ha.ne', (two_zpow_pos k).ne']; ring
    have hwt : (t / a - y₀ - (Tile.mk k n m).spatialCenter) / (Tile.mk k n m).spatialLen =
        t / (a * (2 : ℝ) ^ k) - y₀ / (2 : ℝ) ^ k - (n : ℝ) - 1 / 2 := by
      rw [Tile.spatialCenter_eq, Tile.spatialLen_eq, dyadicCenter_def]
      field_simp [ha.ne', (two_zpow_pos k).ne']; ring
    rw [hwx, hwt]
    have hexp :
        Complex.exp (↑(-2 * π * η * (t / a - y₀)) * Complex.I) *
          Complex.exp (↑(-(2 * π * (Tile.mk k n m).freqLeftCenter * (t / a - y₀))) * Complex.I) *
          Complex.exp (↑(2 * π * (Tile.mk k n m).freqLeftCenter * (x / a - y₀)) * Complex.I) *
          Complex.exp (↑(-(-2 * π * η * (x / a - y₀))) * Complex.I) =
        Complex.exp (↑(2 * π * N x * (x - t)) * Complex.I) *
          Complex.exp (↑(-2 * π * ((2 : ℝ) ^ k * (a * N x - η) - (m : ℝ) - 1 / 4) *
            ((x - t) / (a * (2 : ℝ) ^ k))) * Complex.I) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      rw [freqLeftCenter_eq]
      have hreal :
          (-2 * π * η * (t / a - y₀)) +
            (-(2 * π * (((m : ℝ) + 1 / 4) * (2 : ℝ) ^ (-k)) * (t / a - y₀))) +
            (2 * π * (((m : ℝ) + 1 / 4) * (2 : ℝ) ^ (-k)) * (x / a - y₀)) +
            (-(-2 * π * η * (x / a - y₀))) =
          2 * π * N x * (x - t) +
            (-2 * π * ((2 : ℝ) ^ k * (a * N x - η) - (m : ℝ) - 1 / 4) *
              ((x - t) / (a * (2 : ℝ) ^ k))) := by
        rw [zpow_neg]
        field_simp [ha.ne', (two_zpow_pos k).ne']
        ring
      rw [← add_mul, ← add_mul, ← add_mul, ← add_mul, ← Complex.ofReal_add, ← Complex.ofReal_add,
        ← Complex.ofReal_add, ← Complex.ofReal_add]
      exact congrArg (fun r : ℝ => (r : ℂ) * Complex.I) hreal
    linear_combination
      (f t * star (g x) *
        phi (x / (a * (2 : ℝ) ^ k) - y₀ / (2 : ℝ) ^ k - (n : ℝ) - 1 / 2) *
        star (phi (t / (a * (2 : ℝ) ^ k) - y₀ / (2 : ℝ) ^ k - (n : ℝ) - 1 / 2))) *
        (Complex.exp (↑(-2 * π * η * (t / a - y₀)) * Complex.I) *
          Complex.exp (↑(-(2 * π * (Tile.mk k n m).freqLeftCenter * (t / a - y₀))) * Complex.I) *
          Complex.exp (↑(2 * π * (Tile.mk k n m).freqLeftCenter * (x / a - y₀)) * Complex.I) *
          Complex.exp (↑(-(-2 * π * η * (x / a - y₀))) * Complex.I) * hamp +
        ((a⁻¹ : ℝ) : ℂ) * (((a * (2 : ℝ) ^ k)⁻¹ : ℝ) : ℂ) * hexp)
  · have hmem' : x / a - y₀ ∉ tileSet (modAffN a y₀ η N) ⟨k, n, m⟩ := mt hmem_iff.mp hmem
    rw [Set.indicator_of_notMem hmem', freqFactor, Set.indicator_of_notMem hmem]
    ring

private lemma norm_wavePacket_le_const (P : Tile) (u : ℝ) :
    ‖wavePacket P u‖ ≤ phiDecayConst 0 * (2 : ℝ) ^ (-(P.k : ℝ) / 2) := by
  have h := norm_wavePacket_le 0 P u
  simpa [Tile.weight_eq, bumpWeight_def] using h

private lemma integrable_single_tile_prod {N : ℝ → ℝ} (hN : Measurable N)
    {f g : ℝ → ℂ} (hf_int : Integrable f volume) (hg_int : Integrable g volume)
    {a : ℝ} (ha : 0 < a) (y₀ η : ℝ) (P : Tile) :
    Integrable (fun p : ℝ × ℝ =>
      f p.2 * star (g p.1) * Complex.exp (↑(2 * π * N p.1 * (p.1 - p.2)) * Complex.I) *
        ((a⁻¹ : ℝ) : ℂ) * (((a * (2 : ℝ) ^ P.k)⁻¹ : ℝ) : ℂ) *
        freqFactor P.k P.m a η (N p.1) (p.1 - p.2) *
        spatialFactor P.k P.n a y₀ p.1 p.2) volume := by
  have hprod_int : Integrable (fun p : ℝ × ℝ => ‖g p.1‖ * ‖f p.2‖) volume :=
    hg_int.norm.mul_prod hf_int.norm
  have hmeas_p : AEStronglyMeasurable (fun p : ℝ × ℝ =>
      f p.2 * star (g p.1) * Complex.exp (↑(2 * π * N p.1 * (p.1 - p.2)) * Complex.I) *
        ((a⁻¹ : ℝ) : ℂ) * (((a * (2 : ℝ) ^ P.k)⁻¹ : ℝ) : ℂ) *
        freqFactor P.k P.m a η (N p.1) (p.1 - p.2) *
        spatialFactor P.k P.n a y₀ p.1 p.2) volume := by
    have hf2 : AEStronglyMeasurable (fun p : ℝ × ℝ => f p.2) volume :=
      hf_int.aestronglyMeasurable.comp_snd
    have hg1 : AEStronglyMeasurable (fun p : ℝ × ℝ => star (g p.1)) volume :=
      hg_int.aestronglyMeasurable.star.comp_fst
    have hexp : Measurable (fun p : ℝ × ℝ =>
        Complex.exp (↑(2 * π * N p.1 * (p.1 - p.2)) * Complex.I)) :=
      Complex.continuous_exp.measurable.comp
        ((Complex.continuous_ofReal.measurable.comp
          ((measurable_const.mul (hN.comp measurable_fst)).mul
            (measurable_fst.sub measurable_snd))).mul measurable_const)
    have hff := measurable_freqFactor_comp P.k P.m (fa := fun _ => a) (fη := fun _ => η)
      measurable_const measurable_const (hN.comp measurable_fst) (measurable_fst.sub measurable_snd)
    have hsf := measurable_spatialFactor_comp P.k P.n (fa := fun _ => a) (fy := fun _ => y₀)
      measurable_const measurable_const measurable_fst measurable_snd
    exact (((((hf2.mul hg1).mul hexp.aestronglyMeasurable).mul aestronglyMeasurable_const).mul
      aestronglyMeasurable_const).mul hff.aestronglyMeasurable).mul hsf.aestronglyMeasurable
  refine (hprod_int.const_mul
    (a⁻¹ * (a * (2 : ℝ) ^ P.k)⁻¹ * (phiDecayConst 0 * phiDecayConst 0))).mono'
    hmeas_p (.of_forall fun ⟨x, t⟩ => ?_)
  simp only [norm_mul, norm_star, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr ha.le),
    Real.norm_of_nonneg (inv_nonneg.mpr (mul_pos ha (two_zpow_pos P.k)).le)]
  have hnn : 0 ≤ ‖f t‖ * ‖g x‖ * a⁻¹ * (a * (2 : ℝ) ^ P.k)⁻¹ := by positivity [two_zpow_pos P.k]
  have h1 := mul_le_mul
    (mul_le_mul_of_nonneg_left (norm_freqFactor_le_one P.k P.m a η (N x) (x - t)) hnn)
    (norm_spatialFactor_le P.k P.n a y₀ x t) (norm_nonneg _) (mul_nonneg hnn zero_le_one)
  linarith

private lemma carlesonForm_modAff_eq_double_integral (K R_n R_m : ℕ)
    {N : ℝ → ℝ} (hN : Measurable N)
    {f g : ℝ → ℂ} (hf_int : Integrable f volume) (hg_int : Integrable g volume)
    {a : ℝ} (ha : 0 < a) (y₀ η : ℝ) :
    carlesonForm (modAffN a y₀ η N) (tileBox K R_n R_m) (modAff a y₀ η f) (modAff a y₀ η g) =
      ∫ p : ℝ × ℝ, f p.2 * star (g p.1) * discKernel K R_n R_m N a y₀ η p.1 p.2 := by
  have hg'_int : Integrable (modAff a y₀ η g) volume := integrable_modAff ha y₀ η hg_int
  have hterm_int : ∀ P : Tile, Integrable (fun u : ℝ =>
      tileCoeff (modAff a y₀ η f) P * wavePacket P u *
        (tileSet (modAffN a y₀ η N) P).indicator (fun _ => (1 : ℂ)) u *
        star (modAff a y₀ η g u)) volume := fun P => by
    have hts : MeasurableSet (tileSet (modAffN a y₀ η N) P) := by
      rw [tileSet_def, Tile.freqRight_eq, dyadicInt_def]
      exact (measurable_modAffN a y₀ η hN) measurableSet_Ico
    have hmeas : AEStronglyMeasurable (fun u : ℝ =>
        tileCoeff (modAff a y₀ η f) P * wavePacket P u *
          (tileSet (modAffN a y₀ η N) P).indicator (fun _ => (1 : ℂ)) u *
          star (modAff a y₀ η g u)) volume :=
      (((aestronglyMeasurable_const.mul (continuous_wavePacket P).aestronglyMeasurable).mul
        (aestronglyMeasurable_const.indicator hts)).mul hg'_int.aestronglyMeasurable.star)
    refine (hg'_int.norm.const_mul
      (‖tileCoeff (modAff a y₀ η f) P‖ * (phiDecayConst 0 * (2 : ℝ) ^ (-(P.k : ℝ) / 2)))).mono'
      hmeas (.of_forall fun u => ?_)
    rw [norm_mul, norm_mul, norm_mul, norm_star]
    have hind : ‖(tileSet (modAffN a y₀ η N) P).indicator (fun _ => (1 : ℂ)) u‖ ≤ 1 := by
      by_cases hu : u ∈ tileSet (modAffN a y₀ η N) P
      · rw [Set.indicator_of_mem hu, norm_one]
      · rw [Set.indicator_of_notMem hu, norm_zero]; exact zero_le_one
    have h1 : ‖tileCoeff (modAff a y₀ η f) P‖ * ‖wavePacket P u‖ *
        ‖(tileSet (modAffN a y₀ η N) P).indicator (fun _ => (1 : ℂ)) u‖ ≤
        ‖tileCoeff (modAff a y₀ η f) P‖ * (phiDecayConst 0 * (2 : ℝ) ^ (-(P.k : ℝ) / 2)) := by
      calc _ ≤ ‖tileCoeff (modAff a y₀ η f) P‖ * ‖wavePacket P u‖ * 1 :=
              mul_le_mul_of_nonneg_left hind (by positivity)
        _ = ‖tileCoeff (modAff a y₀ η f) P‖ * ‖wavePacket P u‖ := mul_one _
        _ ≤ _ := mul_le_mul_of_nonneg_left (norm_wavePacket_le_const P u) (norm_nonneg _)
    exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  have hprod_int_P := integrable_single_tile_prod hN hf_int hg_int ha y₀ η
  have hsingle_prod : ∀ P : Tile,
      ∫ u : ℝ, tileCoeff (modAff a y₀ η f) P * wavePacket P u *
          (tileSet (modAffN a y₀ η N) P).indicator (fun _ => (1 : ℂ)) u *
          star (modAff a y₀ η g u) =
        ∫ p : ℝ × ℝ, f p.2 * star (g p.1) *
          Complex.exp (↑(2 * π * N p.1 * (p.1 - p.2)) * Complex.I) *
          ((a⁻¹ : ℝ) : ℂ) * (((a * (2 : ℝ) ^ P.k)⁻¹ : ℝ) : ℂ) *
          freqFactor P.k P.m a η (N p.1) (p.1 - p.2) *
          spatialFactor P.k P.n a y₀ p.1 p.2 := fun P => by
    rw [integral_eq_inv_mul_comp_div_sub ha y₀]
    have hinner : ∀ x : ℝ,
        tileCoeff (modAff a y₀ η f) P * wavePacket P (x / a - y₀) *
            (tileSet (modAffN a y₀ η N) P).indicator (fun _ => (1 : ℂ)) (x / a - y₀) *
            star (modAff a y₀ η g (x / a - y₀)) =
          ((a⁻¹ : ℝ) : ℂ) * ∫ t : ℝ,
            modAff a y₀ η f (t / a - y₀) * star (wavePacket P (t / a - y₀)) *
              wavePacket P (x / a - y₀) *
              (tileSet (modAffN a y₀ η N) P).indicator (fun _ => (1 : ℂ)) (x / a - y₀) *
              star (modAff a y₀ η g (x / a - y₀)) := fun x => by
      rw [tileCoeff_def, integral_eq_inv_mul_comp_div_sub ha y₀]
      simp_rw [mul_assoc, ← integral_mul_const]
      congr 1; exact integral_congr_ae (.of_forall fun t => by ring)
    simp_rw [hinner, integral_const_mul, ← mul_assoc, ← integral_const_mul]
    have hpt : ∀ x t : ℝ,
        ((a⁻¹ : ℝ) : ℂ) * ((a⁻¹ : ℝ) : ℂ) *
          (modAff a y₀ η f (t / a - y₀) * star (wavePacket P (t / a - y₀)) *
            wavePacket P (x / a - y₀) *
            (tileSet (modAffN a y₀ η N) P).indicator (fun _ => (1 : ℂ)) (x / a - y₀) *
            star (modAff a y₀ η g (x / a - y₀))) =
        f t * star (g x) * Complex.exp (↑(2 * π * N x * (x - t)) * Complex.I) *
          ((a⁻¹ : ℝ) : ℂ) * (((a * (2 : ℝ) ^ P.k)⁻¹ : ℝ) : ℂ) *
          freqFactor P.k P.m a η (N x) (x - t) * spatialFactor P.k P.n a y₀ x t := fun x t => by
      rcases P with ⟨k, n, m⟩
      exact single_tile_factor_eq ha y₀ η N f g k n m x t
    simp_rw [hpt]
    exact (MeasureTheory.integral_prod _ (hprod_int_P P)).symm
  rw [carlesonForm_def]
  simp_rw [carlesonModel_def, Finset.sum_mul]
  rw [integral_finsetSum _ (fun P _ => hterm_int P)]
  simp_rw [hsingle_prod]
  rw [← integral_finsetSum _ (fun P _ => hprod_int_P P)]
  refine integral_congr_ae (.of_forall fun ⟨x, t⟩ => ?_)
  dsimp only
  rw [sum_tileBox, discKernel]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
  ring

private lemma continuousOn_truncKernel_integrand (K R_n : ℕ) (x t : ℝ) :
    ContinuousOn (fun a : ℝ => ((a⁻¹ : ℝ) : ℂ) *
      ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        (((a * (2 : ℝ) ^ k)⁻¹ : ℝ) : ℂ) *
          ((∫ s in Set.Ico (1 / 2 : ℝ) 1,
              Complex.exp (↑(-2 * π * (s - 1 / 4) * ((x - t) / (a * (2 : ℝ) ^ k))) * Complex.I)) *
            spatialAvg K R_n k a x t)) (Set.Icc (1 : ℝ) 2) := by
  refine ContinuousOn.mul
    (Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_inv₀.mono fun a ha => ne_of_gt (by linarith [ha.1])))
    (continuousOn_finsetSum _ fun k _ => ContinuousOn.mul
      (Complex.continuous_ofReal.comp_continuousOn
        ((continuousOn_id.mul continuousOn_const).inv₀ fun a ha =>
          mul_ne_zero (by dsimp; linarith [ha.1]) (two_zpow_pos k).ne'))
      (ContinuousOn.mul ?_ ?_))
  · have hphase : Continuous (fun z : ℝ => ∫ s in Set.Ico (1 / 2 : ℝ) 1,
        Complex.exp (↑(-2 * π * (s - 1 / 4) * z) * Complex.I)) :=
      continuous_of_dominated (bound := fun _ => (1 : ℝ))
        (fun z => (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          ((continuous_const.mul (continuous_id.sub continuous_const)).mul
            continuous_const)).mul continuous_const)).aestronglyMeasurable)
        (fun z => .of_forall fun _ => by rw [Complex.norm_exp_ofReal_mul_I])
        (integrableOn_const (by simp))
        (.of_forall fun s => Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          (continuous_const.mul continuous_id)).mul continuous_const))
    exact hphase.comp_continuousOn
      (continuousOn_const.div (continuousOn_id.mul continuousOn_const) fun a ha =>
        mul_ne_zero (by dsimp; linarith [ha.1]) (two_zpow_pos k).ne')
  · unfold spatialAvg
    refine continuousOn_const.mul (continuousOn_iff_continuous_domRestrict.mpr ?_)
    refine continuous_of_dominated
      (bound := fun _ => ((2 * R_n + 1 : ℕ) : ℝ) * (phiDecayConst 0 * phiDecayConst 0))
      (fun ⟨a, _⟩ => (continuous_finsetSum _ fun n _ =>
        continuous_spatialFactor_y0 k n a x t).aestronglyMeasurable)
      (fun ⟨a, _⟩ => .of_forall fun y₀ => (norm_sum_le _ _).trans
        ((Finset.sum_le_sum fun n _ => norm_spatialFactor_le k n a y₀ x t).trans_eq
          (by rw [Finset.sum_const, card_Icc_neg_nat, nsmul_eq_mul])))
      (integrableOn_const (by simp)) (.of_forall fun y₀ => continuous_finsetSum _ fun n _ => ?_)
    unfold spatialFactor
    have hden : Continuous (fun a : Set.Icc (1 : ℝ) 2 => (a : ℝ) * (2 : ℝ) ^ k) :=
      continuous_subtypeVal.mul continuous_const
    have hne : ∀ a : Set.Icc (1 : ℝ) 2, (a : ℝ) * (2 : ℝ) ^ k ≠ 0 := fun ⟨a, ha⟩ =>
      mul_ne_zero (by linarith [ha.1]) (two_zpow_pos k).ne'
    exact (phi.continuous.comp ((((continuous_const.div hden hne).sub continuous_const).sub
        continuous_const).sub continuous_const)).mul
      (continuous_star.comp (phi.continuous.comp
        ((((continuous_const.div hden hne).sub continuous_const).sub continuous_const).sub
          continuous_const)))

private lemma norm_truncKernel_integrand_le (K R_n : ℕ) {a : ℝ} (ha : a ∈ Set.Icc (1 : ℝ) 2)
    (x t : ℝ) :
    ‖((a⁻¹ : ℝ) : ℂ) * ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
      (((a * (2 : ℝ) ^ k)⁻¹ : ℝ) : ℂ) *
        ((∫ s in Set.Ico (1 / 2 : ℝ) 1,
            Complex.exp (↑(-2 * π * (s - 1 / 4) * ((x - t) / (a * (2 : ℝ) ^ k))) * Complex.I)) *
          spatialAvg K R_n k a x t)‖ ≤
      ((2 * K + 1 : ℕ) : ℝ) * (2 : ℝ) ^ K * (phiDecayConst 2 * phiDecayConst 4) := by
  have ha_pos : 0 < a := by linarith [ha.1]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr ha_pos.le)]
  have hsum : ‖∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
      (((a * (2 : ℝ) ^ k)⁻¹ : ℝ) : ℂ) *
        ((∫ s in Set.Ico (1 / 2 : ℝ) 1,
            Complex.exp (↑(-2 * π * (s - 1 / 4) * ((x - t) / (a * (2 : ℝ) ^ k))) * Complex.I)) *
          spatialAvg K R_n k a x t)‖ ≤
      ((2 * K + 1 : ℕ) : ℝ) * (2 : ℝ) ^ K * (phiDecayConst 2 * phiDecayConst 4) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
          ‖(((a * (2 : ℝ) ^ k)⁻¹ : ℝ) : ℂ) *
            ((∫ s in Set.Ico (1 / 2 : ℝ) 1,
                Complex.exp (↑(-2 * π * (s - 1 / 4) * ((x - t) / (a * (2 : ℝ) ^ k))) * Complex.I)) *
              spatialAvg K R_n k a x t)‖
        ≤ ∑ _k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
            ((2 : ℝ) ^ K * (phiDecayConst 2 * phiDecayConst 4)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [norm_mul, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (inv_nonneg.mpr (mul_pos ha_pos (two_zpow_pos k)).le)]
          have hak_le : (a * (2 : ℝ) ^ k)⁻¹ ≤ (2 : ℝ) ^ K := by
            rw [Finset.mem_Icc] at hk
            rw [inv_le_comm₀ (mul_pos ha_pos (two_zpow_pos k)) (by positivity)]
            have h2k : ((2 : ℝ) ^ K)⁻¹ ≤ (2 : ℝ) ^ k := by
              rw [← zpow_natCast, ← zpow_neg]
              exact zpow_le_zpow_right₀ one_le_two hk.1
            nlinarith [ha.1, two_zpow_pos k]
          have hexp_le : ‖∫ s in Set.Ico (1 / 2 : ℝ) 1,
              Complex.exp (↑(-2 * π * (s - 1 / 4) * ((x - t) / (a * (2 : ℝ) ^ k))) * Complex.I)‖ ≤
              1 / 2 := by
            calc _ ≤ ∫ _s in Set.Ico (1 / 2 : ℝ) 1, (1 : ℝ) := by
                    refine (norm_integral_le_integral_norm _).trans_eq ?_
                    simp_rw [Complex.norm_exp_ofReal_mul_I]
              _ = 1 / 2 := by
                    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def,
                      Real.volume_Ico, ENNReal.toReal_ofReal (by norm_num)]
                    norm_num
          have hsa_le : ‖spatialAvg K R_n k a x t‖ ≤ 2 * phiDecayConst 2 * phiDecayConst 4 :=
            (norm_spatialAvg_le hk a x t).trans
              (mul_le_of_le_one_right (by positivity [phiDecayConst_pos 2, phiDecayConst_pos 4])
                (bumpWeight_le_one 2 0 0 _))
          have h1 := mul_le_mul hexp_le hsa_le (norm_nonneg _) (by norm_num)
          have h2 := mul_le_mul hak_le h1 (by positivity) (by positivity)
          linarith
      _ = _ := by rw [Finset.sum_const, card_Icc_neg_nat, nsmul_eq_mul]; ring
  calc a⁻¹ * _
      ≤ 1 * _ := mul_le_mul (inv_le_one_of_one_le₀ ha.1) hsum (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

/-- **Restricted Weak-Type `(p, p)` Bilinear Form Bound for `carlesonOpK`**: for every
`1 < p < ∞` with `p ≠ 2`, truncation scale `K`, bounded measurable frequency choice `N`,
measurable finite-measure sets `F, G`, and measurable `f, g` with `‖f‖ ≤ 1_F` and
`‖g‖ ≤ 1_{goodSet F G}`,
`‖∫ x, carlesonOpK K (N x) f x * star (g x)‖ ≤ carlesonFormConst p * |F|^(1/p) * |G|^(1 - 1/p)`. -/
theorem norm_carlesonOpK_form_restricted_weak_type {p : ℝ} (hp : 1 < p) (hp2 : p ≠ 2)
    (K : ℕ) {N : ℝ → ℝ} (hN : Measurable N) (hN_bd : ∃ B : ℝ, ∀ x, |N x| ≤ B)
    {F G : Set ℝ} (hF : MeasurableSet F) (hG : MeasurableSet G)
    (hF_fin : volume F ≠ ⊤) (hG_fin : volume G ≠ ⊤)
    {f g : ℝ → ℂ} (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_le : ∀ x, ‖f x‖ ≤ F.indicator (1 : ℝ → ℝ) x)
    (hg_le : ∀ x, ‖g x‖ ≤ (goodSet F G).indicator (1 : ℝ → ℝ) x) :
    ‖∫ x : ℝ, carlesonOpK K (N x) f x * star (g x)‖ ≤
      carlesonFormConst p * (volume.real F) ^ (1 / p) * (volume.real G) ^ (1 - 1 / p) := by
  rcases hN_bd with ⟨B, hB⟩
  set L : ℝ := (2 : ℝ) ^ K
  have hL_pos : 0 < L := by positivity
  set R_m : ℕ := Nat.ceil (L * (2 * B + L) + 1)
  have hRm : (2 : ℝ) ^ K * (2 * B + (2 : ℝ) ^ K) + 1 ≤ (R_m : ℝ) := Nat.le_ceil _
  have hf_int : Integrable f volume :=
    ((integrableOn_const (by simpa : volume F ≠ ⊤) :
      IntegrableOn (fun _ : ℝ => (1 : ℝ)) F volume).integrable_indicator hF).mono'
      hf_meas.aestronglyMeasurable (.of_forall hf_le)
  have hg_int : Integrable g volume :=
    ((integrableOn_const (by simpa : volume G ≠ ⊤) :
      IntegrableOn (fun _ : ℝ => (1 : ℝ)) G volume).integrable_indicator hG).mono'
      hg_meas.aestronglyMeasurable (.of_forall fun x =>
        (hg_le x).trans (Set.indicator_le_indicator_of_subset (goodSet_subset F G)
          (fun _ => zero_le_one) x))
  set μ_a : Measure ℝ := volume.restrict (Set.Icc (1 : ℝ) 2)
  set μ_L : Measure ℝ := volume.restrict (Set.Ico (0 : ℝ) L)
  set μ_par : Measure (ℝ × ℝ × ℝ) := μ_a.prod (μ_L.prod μ_L)
  set μ_sp : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod (volume : Measure ℝ)
  have : IsFiniteMeasure μ_a := ⟨by simp [μ_a]⟩
  have : IsFiniteMeasure μ_L := ⟨by simp [μ_L]⟩
  have hμ_par_univ : μ_par Set.univ = ENNReal.ofReal (L * L) := by
    rw [← Set.univ_prod_univ, Measure.prod_prod, ← Set.univ_prod_univ, Measure.prod_prod]
    simp only [μ_a, μ_L, Measure.restrict_apply_univ, Real.volume_Icc, Real.volume_Ico,
      show (2 : ℝ) - 1 = 1 by norm_num, sub_zero, ENNReal.ofReal_one, one_mul,
      ENNReal.ofReal_mul hL_pos.le]
  let A : ℕ → ℂ := fun R_n =>
    (((L⁻¹ : ℝ) : ℂ) * ((L⁻¹ : ℝ) : ℂ)) *
      ∫ θ : ℝ × ℝ × ℝ,
        carlesonForm (modAffN θ.1 θ.2.1 θ.2.2 N) (tileBox K R_n R_m)
          (modAff θ.1 θ.2.1 θ.2.2 f) (modAff θ.1 θ.2.1 θ.2.2 g) ∂μ_par
  have hA_props : ∀ R_n : ℕ,
      ‖A R_n‖ ≤ carlesonFormConst p * (volume.real F) ^ (1 / p) * (volume.real G) ^ (1 - 1 / p) ∧
      A R_n = ∫ p : ℝ × ℝ, f p.2 * star (g p.1) *
        Complex.exp (↑(2 * π * N p.1 * (p.1 - p.2)) * Complex.I) *
        truncKernel K R_n p.1 p.2 := fun R_n => by
    let Φ : (ℝ × ℝ × ℝ) × (ℝ × ℝ) → ℂ := fun ⟨θ, p⟩ =>
      f p.2 * star (g p.1) * discKernel K R_n R_m N θ.1 θ.2.1 θ.2.2 p.1 p.2
    let C_box : ℝ := ((2 * K + 1 : ℕ) : ℝ) * (2 : ℝ) ^ K * ((2 * R_m + 1 : ℕ) : ℝ) *
      ((2 * R_n + 1 : ℕ) : ℝ) * (phiDecayConst 0 * phiDecayConst 0)
    have hΦ_bound : ∀ {a y₀ η x t : ℝ}, a ∈ Set.Icc (1 : ℝ) 2 →
        ‖Φ ((a, y₀, η), (x, t))‖ ≤ C_box * (‖g x‖ * ‖f t‖) := fun {a y₀ η x t} ha => by
      have ha_pos : 0 < a := by linarith [ha.1]
      dsimp only [Φ, discKernel]
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_star,
        Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr ha_pos.le)]
      have h1 : a⁻¹ * ‖∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
          (((a * (2 : ℝ) ^ k)⁻¹ : ℝ) : ℂ) *
            (∑ m ∈ Finset.Icc (-(R_m : ℤ)) (R_m : ℤ), freqFactor k m a η (N x) (x - t)) *
            (∑ n ∈ Finset.Icc (-(R_n : ℤ)) (R_n : ℤ), spatialFactor k n a y₀ x t)‖ ≤ C_box := by
        calc _ ≤ 1 * C_box := mul_le_mul (inv_le_one_of_one_le₀ ha.1)
                (norm_discKernel_sum_le K R_n R_m N ha y₀ η x t) (norm_nonneg _) zero_le_one
          _ = C_box := one_mul _
      have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (norm_nonneg (f t)) (norm_nonneg (g x)))
      linarith
    have hΦ_int : Integrable Φ (μ_par.prod μ_sp) := by
      have hm_a : Measurable (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ) => q.1.1) :=
        measurable_fst.comp measurable_fst
      have hm_y0 : Measurable (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ) => q.1.2.1) :=
        measurable_fst.comp (measurable_snd.comp measurable_fst)
      have hm_eta : Measurable (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ) => q.1.2.2) :=
        measurable_snd.comp (measurable_snd.comp measurable_fst)
      have hm_x : Measurable (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ) => q.2.1) :=
        measurable_fst.comp measurable_snd
      have hm_t : Measurable (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ) => q.2.2) :=
        measurable_snd.comp measurable_snd
      have hmeas_Φ : Measurable Φ := by
        unfold Φ discKernel
        refine ((hf_meas.comp hm_t).mul (continuous_star.measurable.comp (hg_meas.comp hm_x))).mul
          ((Complex.continuous_exp.measurable.comp
            ((Complex.continuous_ofReal.measurable.comp
              ((measurable_const.mul (hN.comp hm_x)).mul (hm_x.sub hm_t))).mul
              measurable_const)).mul
            ((Complex.continuous_ofReal.measurable.comp hm_a.inv).mul
              (Finset.measurable_sum _ fun k _ =>
                ((Complex.continuous_ofReal.measurable.comp (hm_a.mul measurable_const).inv).mul
                  (Finset.measurable_sum _ fun m _ =>
                    measurable_freqFactor_comp k m hm_a hm_eta (hN.comp hm_x) (hm_x.sub hm_t))).mul
                  (Finset.measurable_sum _ fun n _ =>
                    measurable_spatialFactor_comp k n hm_a hm_y0 hm_x hm_t))))
      have hdom : Integrable (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ) => C_box * (‖g q.2.1‖ * ‖f q.2.2‖))
          (μ_par.prod μ_sp) :=
        (integrable_const C_box).mul_prod (hg_int.norm.mul_prod hf_int.norm)
      have hae_a : ∀ᵐ q ∂(μ_par.prod μ_sp), q.1.1 ∈ Set.Icc (1 : ℝ) 2 :=
        Measure.quasiMeasurePreserving_fst.ae
          (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc))
      refine hdom.mono' hmeas_Φ.aestronglyMeasurable ?_
      filter_upwards [hae_a] with ⟨⟨a, y₀, η⟩, ⟨x, t⟩⟩ ha
      exact hΦ_bound ha
    have hae_θ : ∀ᵐ θ ∂μ_par, θ.1 ∈ Set.Icc (1 : ℝ) 2 :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
    have hcf_ae : (fun θ : ℝ × ℝ × ℝ =>
        carlesonForm (modAffN θ.1 θ.2.1 θ.2.2 N) (tileBox K R_n R_m)
          (modAff θ.1 θ.2.1 θ.2.2 f) (modAff θ.1 θ.2.1 θ.2.2 g)) =ᵐ[μ_par]
        fun θ : ℝ × ℝ × ℝ => ∫ p, Φ (θ, p) ∂μ_sp := by
      filter_upwards [hae_θ] with ⟨a, y₀, η⟩ ha
      exact carlesonForm_modAff_eq_double_integral K R_n R_m hN hf_int hg_int
        (by linarith [ha.1]) y₀ η
    constructor
    · have hInt_cf : Integrable (fun θ : ℝ × ℝ × ℝ =>
          carlesonForm (modAffN θ.1 θ.2.1 θ.2.2 N) (tileBox K R_n R_m)
            (modAff θ.1 θ.2.1 θ.2.2 f) (modAff θ.1 θ.2.1 θ.2.2 g)) μ_par :=
        hΦ_int.integral_prod_left.congr hcf_ae.symm
      set M_bd : ℝ :=
        carlesonFormConst p * (volume.real F) ^ (1 / p) * (volume.real G) ^ (1 - 1 / p)
      have hM_nn : 0 ≤ M_bd :=
        mul_nonneg (mul_nonneg (carlesonFormConst_pos hp hp2).le
          (Real.rpow_nonneg measureReal_nonneg _)) (Real.rpow_nonneg measureReal_nonneg _)
      have hnorm_ae : ∀ᵐ θ ∂μ_par,
          ‖carlesonForm (modAffN θ.1 θ.2.1 θ.2.2 N) (tileBox K R_n R_m)
            (modAff θ.1 θ.2.1 θ.2.2 f) (modAff θ.1 θ.2.1 θ.2.2 g)‖ ≤ M_bd := by
        filter_upwards [hae_θ] with ⟨a, y₀, η⟩ ha
        exact (norm_carlesonForm_modAff_le hp hp2 hN hF hG hF_fin hG_fin
          (tileBox K R_n R_m) hf_meas hg_meas hf_le hg_le (by linarith [ha.1]) y₀ η).trans
          (mul_le_of_le_one_left hM_nn (inv_le_one_of_one_le₀ ha.1))
      dsimp only [A]
      rw [norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hL_pos.le)]
      calc (L⁻¹ * L⁻¹) * ‖∫ θ : ℝ × ℝ × ℝ,
              carlesonForm (modAffN θ.1 θ.2.1 θ.2.2 N) (tileBox K R_n R_m)
                (modAff θ.1 θ.2.1 θ.2.2 f) (modAff θ.1 θ.2.1 θ.2.2 g) ∂μ_par‖
          ≤ (L⁻¹ * L⁻¹) * ∫ θ : ℝ × ℝ × ℝ, ‖carlesonForm (modAffN θ.1 θ.2.1 θ.2.2 N)
              (tileBox K R_n R_m) (modAff θ.1 θ.2.1 θ.2.2 f) (modAff θ.1 θ.2.1 θ.2.2 g)‖ ∂μ_par :=
            mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
        _ ≤ (L⁻¹ * L⁻¹) * ∫ _θ : ℝ × ℝ × ℝ, M_bd ∂μ_par :=
            mul_le_mul_of_nonneg_left
              (integral_mono_ae hInt_cf.norm (integrable_const M_bd) hnorm_ae) (by positivity)
        _ = (L⁻¹ * L⁻¹) * (L * L * M_bd) := by
            rw [integral_const, smul_eq_mul, Measure.real_def, hμ_par_univ,
              ENNReal.toReal_ofReal (by positivity)]
        _ = M_bd := by field_simp [hL_pos.ne']
    · dsimp only [A]
      rw [integral_congr_ae hcf_ae, MeasureTheory.integral_integral_swap hΦ_int,
        ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun ⟨x, t⟩ => ?_)
      dsimp only
      have hinner_int : Integrable (fun θ : ℝ × ℝ × ℝ => Φ (θ, (x, t))) μ_par := by
        have hmeas_θ : Measurable (fun θ : ℝ × ℝ × ℝ => Φ (θ, (x, t))) := by
          unfold Φ discKernel
          refine measurable_const.mul (measurable_const.mul
            ((Complex.continuous_ofReal.measurable.comp measurable_fst.inv).mul
              (Finset.measurable_sum _ fun k _ =>
                ((Complex.continuous_ofReal.measurable.comp
                  (measurable_fst.mul measurable_const).inv).mul
                  (Finset.measurable_sum _ fun m _ =>
                    measurable_freqFactor_comp k m (fξ := fun _ => N x) (fd := fun _ => x - t)
                      measurable_fst (measurable_snd.comp measurable_snd)
                      measurable_const measurable_const)).mul
                  (Finset.measurable_sum _ fun n _ =>
                    measurable_spatialFactor_comp k n (fx := fun _ => x) (ft := fun _ => t)
                      measurable_fst (measurable_fst.comp measurable_snd)
                      measurable_const measurable_const))))
        refine (integrable_const (C_box * (‖g x‖ * ‖f t‖))).mono' hmeas_θ.aestronglyMeasurable ?_
        filter_upwards [hae_θ] with ⟨a, y₀, η⟩ ha
        exact hΦ_bound ha
      rw [MeasureTheory.integral_prod _ hinner_int, ← integral_const_mul, truncKernel,
        ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Icc fun a ha => ?_
      have hint_n : ∀ k : ℤ, Integrable (fun y₀ : ℝ =>
          ∑ n ∈ Finset.Icc (-(R_n : ℤ)) (R_n : ℤ), spatialFactor k n a y₀ x t) μ_L := fun k =>
        integrable_finsetSum _ fun n _ =>
          (continuous_spatialFactor_y0 k n a x t).continuousOn.integrableOn_Icc.mono_set
            Set.Ico_subset_Icc_self
      have hint_m : ∀ k : ℤ, Integrable (fun η : ℝ =>
          ∑ m ∈ Finset.Icc (-(R_m : ℤ)) (R_m : ℤ), freqFactor k m a η (N x) (x - t)) μ_L :=
        fun k => integrable_finsetSum _ fun m _ =>
          (integrable_const (1 : ℝ)).mono'
            (measurable_freqFactor_comp k m (fa := fun _ => a) (fξ := fun _ => N x)
              (fd := fun _ => x - t) measurable_const measurable_id
              measurable_const measurable_const).aestronglyMeasurable
            (.of_forall fun η => norm_freqFactor_le_one k m a η (N x) (x - t))
      have hpair_int : Integrable (fun q : ℝ × ℝ => Φ ((a, q), (x, t))) (μ_L.prod μ_L) := by
        have h1 : ∀ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
            Integrable (fun q : ℝ × ℝ =>
              (∑ m ∈ Finset.Icc (-(R_m : ℤ)) (R_m : ℤ), freqFactor k m a q.2 (N x) (x - t)) *
              (∑ n ∈ Finset.Icc (-(R_n : ℤ)) (R_n : ℤ), spatialFactor k n a q.1 x t))
              (μ_L.prod μ_L) := fun k _ =>
          ((hint_n k).mul_prod (hint_m k)).congr (.of_forall fun ⟨y₀, η⟩ => mul_comm _ _)
        dsimp only [Φ, discKernel]
        refine ((integrable_finsetSum _ fun k hk =>
            (h1 k hk).const_mul ((((a * (2 : ℝ) ^ k)⁻¹ : ℝ) : ℂ))).const_mul
            (f t * star (g x) * Complex.exp (↑(2 * π * N x * (x - t)) * Complex.I) *
              ((a⁻¹ : ℝ) : ℂ))).congr (.of_forall fun ⟨y₀, η⟩ => by simp only [mul_assoc])
      rw [MeasureTheory.integral_prod _ hpair_int]
      dsimp only [Φ, discKernel]
      simp_rw [← mul_assoc]
      have hpull : ∀ y₀ : ℝ,
          (∫ η, f t * star (g x) * Complex.exp (↑(2 * π * N x * (x - t)) * Complex.I) *
              ((a⁻¹ : ℝ) : ℂ) * ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
                (((a * (2 : ℝ) ^ k)⁻¹ : ℝ) : ℂ) *
                  (∑ m ∈ Finset.Icc (-(R_m : ℤ)) (R_m : ℤ), freqFactor k m a η (N x) (x - t)) *
                  (∑ n ∈ Finset.Icc (-(R_n : ℤ)) (R_n : ℤ), spatialFactor k n a y₀ x t) ∂μ_L) =
            f t * star (g x) * Complex.exp (↑(2 * π * N x * (x - t)) * Complex.I) *
              ((a⁻¹ : ℝ) : ℂ) * ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
                (((a * (2 : ℝ) ^ k)⁻¹ : ℝ) : ℂ) *
                  (∫ η, ∑ m ∈ Finset.Icc (-(R_m : ℤ)) (R_m : ℤ),
                    freqFactor k m a η (N x) (x - t) ∂μ_L) *
                  (∑ n ∈ Finset.Icc (-(R_n : ℤ)) (R_n : ℤ), spatialFactor k n a y₀ x t) :=
        fun y₀ => by
          rw [integral_const_mul]; congr 1
          rw [integral_finsetSum _ fun k _ => ((hint_m k).const_mul _).mul_const _]
          exact Finset.sum_congr rfl fun k _ => by rw [integral_mul_const, integral_const_mul]
      simp_rw [hpull]
      rw [integral_const_mul, integral_finsetSum _ fun k _ => (hint_n k).const_mul _]
      simp_rw [integral_const_mul]
      have hstep : ∀ (C₀ : ℂ) (F₁ F₂ F₃ : ℤ → ℂ),
          (((L⁻¹ : ℝ) : ℂ) * ((L⁻¹ : ℝ) : ℂ)) *
            (C₀ * ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), F₁ k * F₂ k * F₃ k) =
          C₀ * ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
            F₁ k * (((L⁻¹ : ℝ) : ℂ) * F₂ k) * (((L⁻¹ : ℝ) : ℂ) * F₃ k) := fun C₀ F₁ F₂ F₃ => by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [hstep]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      have heta := eta_average_freqFactor hk ha (hB x) hRm (x - t)
      rw [show (∫ η, ∑ m ∈ Finset.Icc (-(R_m : ℤ)) (R_m : ℤ),
          freqFactor k m a η (N x) (x - t) ∂μ_L) =
          ∫ η in Set.Ico (0 : ℝ) ((2 : ℝ) ^ K),
            ∑ m ∈ Finset.Icc (-(R_m : ℤ)) (R_m : ℤ), freqFactor k m a η (N x) (x - t) from rfl,
        heta, spatialAvg]
  let C_K : ℝ := ((2 * K + 1 : ℕ) : ℝ) * (2 : ℝ) ^ K * (phiDecayConst 2 * phiDecayConst 4)
  have htrunc_bd : ∀ R_n : ℕ, ∀ x t : ℝ, ‖truncKernel K R_n x t‖ ≤ C_K := fun R_n x t => by
    rw [truncKernel]
    calc ‖∫ a in Set.Icc (1 : ℝ) 2, _‖
        ≤ ∫ a in Set.Icc (1 : ℝ) 2, ‖_‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _a in Set.Icc (1 : ℝ) 2, C_K :=
          setIntegral_mono_on (continuousOn_truncKernel_integrand K R_n x t).norm.integrableOn_Icc
            (integrableOn_const (by simp)) measurableSet_Icc
            fun a ha => norm_truncKernel_integrand_le K R_n ha x t
      _ = C_K := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
            ENNReal.toReal_ofReal (by norm_num)]; norm_num
  have htrunc_lim : ∀ x t : ℝ,
      Tendsto (fun R_n : ℕ => truncKernel K R_n x t) atTop (𝓝 (carlesonKernelK K (x - t))) :=
    fun x t => by
      simp_rw [truncKernel, carlesonKernelK_def]
      refine tendsto_integral_of_dominated_convergence (fun _ => C_K)
        (fun R_n => (continuousOn_truncKernel_integrand K R_n x t).aestronglyMeasurable
          measurableSet_Icc)
        (integrableOn_const (by simp))
        (fun R_n => by
          filter_upwards [ae_restrict_mem measurableSet_Icc] with a ha
          exact norm_truncKernel_integrand_le K R_n ha x t) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with a _ha
      refine (tendsto_finsetSum _ fun k hk => ?_).const_mul _
      rw [avgBaseKernel_def]
      exact ((tendsto_spatialAvg hk a x t).const_mul _).const_mul _
  have hmeas_fgN : Measurable (fun p : ℝ × ℝ =>
      f p.2 * star (g p.1) * Complex.exp (↑(2 * π * N p.1 * (p.1 - p.2)) * Complex.I)) :=
    ((hf_meas.comp measurable_snd).mul
      (continuous_star.measurable.comp (hg_meas.comp measurable_fst))).mul
      (Complex.continuous_exp.measurable.comp
        ((Complex.continuous_ofReal.measurable.comp
          ((measurable_const.mul (hN.comp measurable_fst)).mul
            (measurable_fst.sub measurable_snd))).mul measurable_const))
  have hlim_prod : Tendsto A atTop (𝓝 (∫ p : ℝ × ℝ, f p.2 * star (g p.1) *
      Complex.exp (↑(2 * π * N p.1 * (p.1 - p.2)) * Complex.I) *
      carlesonKernelK K (p.1 - p.2))) := by
    have hA_eq : A = fun R_n => ∫ p : ℝ × ℝ, f p.2 * star (g p.1) *
        Complex.exp (↑(2 * π * N p.1 * (p.1 - p.2)) * Complex.I) *
        truncKernel K R_n p.1 p.2 := funext fun R_n => (hA_props R_n).2
    rw [hA_eq]
    have hdom_sp : Integrable (fun p : ℝ × ℝ => C_K * (‖g p.1‖ * ‖f p.2‖)) μ_sp :=
      (hg_int.norm.mul_prod hf_int.norm).const_mul C_K
    refine tendsto_integral_of_dominated_convergence (fun p : ℝ × ℝ => C_K * (‖g p.1‖ * ‖f p.2‖))
      ?_ hdom_sp ?_ (.of_forall fun ⟨x, t⟩ => (htrunc_lim x t).const_mul _)
    · intro R_n
      have hmeas_tr : Measurable (fun p : ℝ × ℝ => truncKernel K R_n p.1 p.2) := by
        unfold truncKernel
        refine StronglyMeasurable.measurable (StronglyMeasurable.integral_prod_right ?_)
        refine ((Complex.continuous_ofReal.measurable.comp measurable_snd.inv).mul
          (Finset.measurable_sum _ fun k _ =>
            (Complex.continuous_ofReal.measurable.comp
              (measurable_snd.mul measurable_const).inv).mul
              (Measurable.mul ?_ ?_))).stronglyMeasurable
        · refine StronglyMeasurable.measurable (StronglyMeasurable.integral_prod_right ?_)
          exact (Complex.continuous_exp.measurable.comp
            ((Complex.continuous_ofReal.measurable.comp
              ((measurable_const.mul (measurable_snd.sub measurable_const)).mul
                (((measurable_fst.comp (measurable_fst.comp measurable_fst)).sub
                  (measurable_snd.comp (measurable_fst.comp measurable_fst))).div
                  ((measurable_snd.comp measurable_fst).mul measurable_const)))).mul
              measurable_const)).stronglyMeasurable
        · unfold spatialAvg
          refine measurable_const.mul (StronglyMeasurable.measurable
            (StronglyMeasurable.integral_prod_right
              (Finset.measurable_sum _ fun n _ =>
                measurable_spatialFactor_comp k n (measurable_snd.comp measurable_fst)
                  measurable_snd (measurable_fst.comp (measurable_fst.comp measurable_fst))
                  (measurable_snd.comp (measurable_fst.comp measurable_fst))).stronglyMeasurable))
      exact (hmeas_fgN.mul hmeas_tr).aestronglyMeasurable
    · intro R_n
      refine .of_forall fun ⟨x, t⟩ => ?_
      rw [norm_mul, norm_mul, norm_mul, norm_star, Complex.norm_exp_ofReal_mul_I, mul_one]
      have h1 := mul_le_mul_of_nonneg_left (htrunc_bd R_n x t)
        (mul_nonneg (norm_nonneg (f t)) (norm_nonneg (g x)))
      linarith
  have hlim_eq : ∫ p : ℝ × ℝ, f p.2 * star (g p.1) *
      Complex.exp (↑(2 * π * N p.1 * (p.1 - p.2)) * Complex.I) *
      carlesonKernelK K (p.1 - p.2) =
      ∫ x : ℝ, carlesonOpK K (N x) f x * star (g x) := by
    have hInt_lim : Integrable (fun p : ℝ × ℝ => f p.2 * star (g p.1) *
        Complex.exp (↑(2 * π * N p.1 * (p.1 - p.2)) * Complex.I) *
        carlesonKernelK K (p.1 - p.2)) volume := by
      have hmeas : Measurable (fun p : ℝ × ℝ => f p.2 * star (g p.1) *
          Complex.exp (↑(2 * π * N p.1 * (p.1 - p.2)) * Complex.I) *
          carlesonKernelK K (p.1 - p.2)) :=
        hmeas_fgN.mul
          ((continuous_carlesonKernelK K).measurable.comp (measurable_fst.sub measurable_snd))
      refine ((hg_int.norm.mul_prod hf_int.norm).const_mul (carlesonKernelConst K)).mono'
        hmeas.aestronglyMeasurable (.of_forall fun ⟨x, t⟩ => ?_)
      rw [norm_mul, norm_mul, norm_mul, norm_star, Complex.norm_exp_ofReal_mul_I, mul_one]
      have hk_bd : ‖carlesonKernelK K (x - t)‖ ≤ carlesonKernelConst K :=
        (norm_carlesonKernelK_le K (x - t)).trans
          (mul_le_of_le_one_right (carlesonKernelConst_pos K).le (bumpWeight_le_one 2 0 0 _))
      have h1 := mul_le_mul_of_nonneg_left hk_bd
        (mul_nonneg (norm_nonneg (f t)) (norm_nonneg (g x)))
      linarith
    rw [Measure.volume_eq_prod] at hInt_lim ⊢
    rw [MeasureTheory.integral_prod _ hInt_lim]
    refine integral_congr_ae (.of_forall fun x => ?_)
    dsimp only
    rw [carlesonOpK_def, ← integral_mul_const]
    exact integral_congr_ae (.of_forall fun t => by dsimp only; ring)
  rw [hlim_eq] at hlim_prod
  exact le_of_tendsto hlim_prod.norm (.of_forall fun R_n => (hA_props R_n).1)

end CarlesonHunt

end
