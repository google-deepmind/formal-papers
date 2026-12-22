module

public import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.FujiiWilson.Basic
public import TauCeti.MeasureTheory.Integral.DyadicMaximalFunction

import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Integral.Average.ChangeOfVariables
import TauCeti.MeasureTheory.Integral.CalderonZygmund.Decomposition

/-!
# Dyadic Maximal Dominance, Homothety, and Reverse Weak-Type `(1, 1)`

This module establishes the pointwise dyadic maximal dominance `M^d f ≤ M^u f`, the affine
homothety `fwCubeEquiv` mapping `ball c r` onto the unit dyadic cube `dyadicCube 0 0`, localized
Calderón–Zygmund bounds on `dyadicCube 0 0`, and the reverse weak-type `(1, 1)` inequality on
open balls in `(ι → ℝ)`.
-/


@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Dyadic Dominance, Homothety, and Calderón–Zygmund Localization -/

section DyadicHomothety

variable {ι : Type*} [Fintype ι]

/-- Pointwise dominance `M^d f ≤ M^u f` with constant `1` on `(ι → ℝ)` (equipped with the sup
norm and Lebesgue measure): every dyadic cube is approximated from outside by open balls. -/
theorem dyadicMaximalFunction_le_uncenteredMaximalFunction (f : (ι → ℝ) → ℝ≥0∞) (x : ι → ℝ) :
    TauCeti.dyadicMaximalFunction f x ≤ TauCeti.uncenteredMaximalFunction volume f x := by
  refine TauCeti.dyadicMaximalFunction_le fun k m hx ↦ ?_
  let z : ι → ℝ := fun i ↦ ((m i : ℝ) + 2⁻¹) * 2 ^ k
  have hk : (0 : ℝ) < 2 ^ k := zpow_pos two_pos k
  have hsub : ∀ δ : ℝ, 0 < δ → TauCeti.dyadicCube k m ⊆ ball z (2 ^ k / 2 + δ) := fun δ hδ ↦
    (TauCeti.dyadicCube_subset_closedBall k m).trans (closedBall_subset_ball (by linarith))
  have hbound : ∀ δ : ℝ, 0 < δ →
      (volume (TauCeti.dyadicCube k m) / volume (ball z (2 ^ k / 2 + δ))) *
        (⨍⁻ y in TauCeti.dyadicCube k m, ‖f y‖ₑ ∂volume) ≤
      TauCeti.uncenteredMaximalFunction volume f x := fun δ hδ ↦ by
    have hρ : 0 < 2 ^ k / 2 + δ := by positivity
    calc (volume (TauCeti.dyadicCube k m) / volume (ball z (2 ^ k / 2 + δ))) *
          (⨍⁻ y in TauCeti.dyadicCube k m, ‖f y‖ₑ ∂volume)
      _ = (∫⁻ y in TauCeti.dyadicCube k m, ‖f y‖ₑ ∂volume) /
            volume (ball z (2 ^ k / 2 + δ)) := by
          rw [setLAverage_eq, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
            ENNReal.div_eq_inv_mul, show ((volume (ball z (2 ^ k / 2 + δ)))⁻¹ *
                volume (TauCeti.dyadicCube k m)) * ((volume (TauCeti.dyadicCube k m))⁻¹ *
                  ∫⁻ y in TauCeti.dyadicCube k m, ‖f y‖ₑ ∂volume) =
              (volume (TauCeti.dyadicCube k m) * (volume (TauCeti.dyadicCube k m))⁻¹) *
                ((volume (ball z (2 ^ k / 2 + δ)))⁻¹ *
                  ∫⁻ y in TauCeti.dyadicCube k m, ‖f y‖ₑ ∂volume) by ring,
            ENNReal.mul_inv_cancel (TauCeti.volume_dyadicCube_pos k m).ne'
              (TauCeti.volume_dyadicCube_ne_top k m), one_mul]
      _ ≤ ⨍⁻ y in ball z (2 ^ k / 2 + δ), ‖f y‖ₑ ∂volume := by
          rw [setLAverage_eq]; exact ENNReal.div_le_div_right (lintegral_mono_set (hsub δ hδ)) _
      _ ≤ TauCeti.uncenteredMaximalFunction volume f x :=
          TauCeti.setLAverage_le_uncenteredMaximalFunction volume f (hsub δ hδ hx)
  have htend : Tendsto (fun n : ℕ ↦
      volume (TauCeti.dyadicCube k m) / volume (ball z (2 ^ k / 2 + ((n : ℝ) + 1)⁻¹)))
      atTop (𝓝 1) := by
    have hvol_tend : Tendsto (fun n : ℕ ↦ volume (ball z (2 ^ k / 2 + ((n : ℝ) + 1)⁻¹)))
        atTop (𝓝 (volume (TauCeti.dyadicCube k m))) := by
      have hreal : Tendsto (fun n : ℕ ↦ (2 * (2 ^ k / 2 + ((n : ℝ) + 1)⁻¹)) ^ Fintype.card ι)
          atTop (𝓝 ((2 ^ k) ^ Fintype.card ι)) := by
        have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have h1 : Tendsto (fun n : ℕ ↦ 2 * (2 ^ k / 2 + ((n : ℝ) + 1)⁻¹)) atTop (𝓝 (2 ^ k)) := by
          have h := ((tendsto_const_nhds (x := (2 : ℝ) ^ k / 2)).add h0).const_mul 2
          rwa [add_zero, mul_div_cancel₀ _ two_ne_zero] at h
        exact h1.pow (Fintype.card ι)
      have hconv := (ENNReal.continuous_ofReal.tendsto _).comp hreal
      rw [← TauCeti.volume_dyadicCube k m] at hconv
      refine hconv.congr fun n ↦ ?_
      dsimp; rw [Real.volume_pi_ball z (by positivity)]
    have hdiv := ENNReal.Tendsto.const_div (a := volume (TauCeti.dyadicCube k m)) hvol_tend
      (.inr (TauCeti.volume_dyadicCube_ne_top k m))
    rwa [ENNReal.div_self (TauCeti.volume_dyadicCube_pos k m).ne'
      (TauCeti.volume_dyadicCube_ne_top k m)] at hdiv
  by_cases htop : ⨍⁻ y in TauCeti.dyadicCube k m, ‖f y‖ₑ ∂volume = ∞
  · have hpos : (volume (TauCeti.dyadicCube k m) / volume (ball z (2 ^ k / 2 + 1))) ≠ 0 :=
      (ENNReal.div_pos (TauCeti.volume_dyadicCube_pos k m).ne' measure_ball_lt_top.ne).ne'
    have h1 := hbound 1 zero_lt_one
    rw [htop, ENNReal.mul_top hpos] at h1
    rwa [htop]
  · have hm := ENNReal.Tendsto.mul_const htend (.inr htop)
    rw [one_mul] at hm
    exact le_of_tendsto hm (Eventually.of_forall fun n ↦ hbound _ (by positivity))

/-- Affine measurable equivalence mapping `[0, 1]^ι` onto the cube centered at `c` with radius
`r`. -/
noncomputable def fwCubeEquiv (c : ι → ℝ) {r : ℝ} (hr : 0 < r) : (ι → ℝ) ≃ᵐ (ι → ℝ) :=
  ((Homeomorph.smulOfNeZero (2 * r) (by positivity)).trans
    (Homeomorph.addRight (c - fun _ ↦ r))).toMeasurableEquiv

lemma fwCubeEquiv_apply (c : ι → ℝ) {r : ℝ} (hr : 0 < r) (y : ι → ℝ) :
    fwCubeEquiv c hr y = (2 * r) • y + (c - fun _ ↦ r) := rfl

lemma map_fwCubeEquiv (c : ι → ℝ) {r : ℝ} (hr : 0 < r) :
    (volume : Measure (ι → ℝ)).map (fwCubeEquiv c hr) =
      ENNReal.ofReal ((2 * r) ^ Fintype.card ι)⁻¹ • volume := by
  have h : ⇑(fwCubeEquiv c hr) = (· + (c - fun _ ↦ r)) ∘ ((2 * r) • ·) :=
    funext (fwCubeEquiv_apply c hr)
  rw [h, ← Measure.map_map (measurable_add_const _) (measurable_const_smul _),
    Measure.map_addHaar_smul _ (by positivity), Measure.map_smul, map_add_right_eq_self,
    Module.finrank_fintype_fun_eq_card, abs_of_pos (by positivity)]
  exact (measurable_add_const _).aemeasurable

lemma preimage_fwCubeEquiv_ball (c : ι → ℝ) {r : ℝ} (hr : 0 < r) (z : ι → ℝ) (ρ : ℝ) :
    fwCubeEquiv c hr ⁻¹' ball (fwCubeEquiv c hr z) (2 * r * ρ) = ball z ρ := by
  ext y
  simp only [mem_preimage, mem_ball, dist_eq_norm, fwCubeEquiv_apply, add_sub_add_right_eq_sub,
    ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * r)]
  exact mul_lt_mul_iff_right₀ (by positivity)

lemma ball_ae_eq_closedBall_pi (c : ι → ℝ) {r : ℝ} (hr : 0 < r) :
    (ball c r : Set (ι → ℝ)) =ᵐ[volume] closedBall c r := by
  rw [ball_pi _ hr, closedBall_pi _ hr.le, volume_pi]
  exact Measure.ae_eq_set_pi fun i _ ↦ by
    rw [Real.ball_eq_Ioo, Real.closedBall_eq_Icc]; exact Ioo_ae_eq_Icc

lemma preimage_fwCubeEquiv_ball_ae_dyadicCube (c : ι → ℝ) {r : ℝ} (hr : 0 < r) :
    fwCubeEquiv c hr ⁻¹' ball c r =ᵐ[volume] TauCeti.dyadicCube 0 (0 : ι → ℤ) := by
  have hz : fwCubeEquiv c hr (fun i ↦ (((0 : ι → ℤ) i : ℝ) + 2⁻¹) * 2 ^ (0 : ℤ)) = c := by
    ext i; simp only [fwCubeEquiv_apply, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply,
      Int.cast_zero, zero_add, zpow_zero, mul_one, smul_eq_mul]; ring
  have hρ : 2 * r * ((2 : ℝ) ^ (0 : ℤ) / 2) = r := by rw [zpow_zero]; ring
  have hpre_ball : fwCubeEquiv c hr ⁻¹' ball c r =
      ball (fun i ↦ (((0 : ι → ℤ) i : ℝ) + 2⁻¹) * 2 ^ (0 : ℤ)) (2 ^ (0 : ℤ) / 2) := by
    have h := preimage_fwCubeEquiv_ball c hr
      (fun i ↦ (((0 : ι → ℤ) i : ℝ) + 2⁻¹) * 2 ^ (0 : ℤ)) (2 ^ (0 : ℤ) / 2)
    rwa [hz, hρ] at h
  rw [hpre_ball]
  exact (ball_ae_eq_closedBall_pi _ (by positivity)).trans
    (TauCeti.dyadicCube_ae_eq_closedBall 0 0).symm

lemma uncenteredMaximalFunction_comp_fwCubeEquiv (c : ι → ℝ) {r : ℝ} (hr : 0 < r)
    (w : (ι → ℝ) → ℝ≥0∞) (z : ι → ℝ) (ρ : ℝ) (y : ι → ℝ) :
    TauCeti.uncenteredMaximalFunction volume ((ball z ρ).indicator (w ∘ fwCubeEquiv c hr)) y =
      TauCeti.uncenteredMaximalFunction volume
        ((ball (fwCubeEquiv c hr z) (2 * r * ρ)).indicator w) (fwCubeEquiv c hr y) := by
  set e := fwCubeEquiv c hr
  have hmap := map_fwCubeEquiv c hr
  have hpre := preimage_fwCubeEquiv_ball c hr
  have ha0 : ENNReal.ofReal ((2 * r) ^ Fintype.card ι)⁻¹ ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hind : (ball z ρ).indicator (w ∘ e) = ((ball (e z) (2 * r * ρ)).indicator w) ∘ e := by
    funext u; by_cases hu : u ∈ ball z ρ <;>
      simp [hu, show e u ∈ ball (e z) (2 * r * ρ) ↔ u ∈ ball z ρ by rw [← mem_preimage, hpre]]
  rw [hind, TauCeti.uncenteredMaximalFunction_def, TauCeti.uncenteredMaximalFunction_def]
  refine le_antisymm (iSup₂_le fun a s ↦ iSup_le fun hy ↦ ?_)
    (iSup₂_le fun a' s' ↦ iSup_le fun hy' ↦ ?_)
  · have hy' : e y ∈ ball (e a) (2 * r * s) := by rwa [← mem_preimage, hpre a s]
    have havg := TauCeti.setLAverage_comp_preimage_of_map_eq_smul hmap ha0 ENNReal.ofReal_ne_top
      (fun u ↦ ‖(ball (e z) (2 * r * ρ)).indicator w u‖ₑ) (ball (e a) (2 * r * s))
    rw [hpre a s] at havg
    exact havg.le.trans (le_iSup_of_le (e a) (le_iSup_of_le (2 * r * s)
      (le_iSup_of_le hy' le_rfl)))
  · set a := e.symm a'
    set s := s' / (2 * r)
    have ha' : e a = a' := e.apply_symm_apply a'
    have hs' : 2 * r * s = s' := mul_div_cancel₀ s' (by positivity)
    have hy : y ∈ ball a s := by rw [← hpre a s, mem_preimage, ha', hs']; exact hy'
    have havg := TauCeti.setLAverage_comp_preimage_of_map_eq_smul hmap ha0 ENNReal.ofReal_ne_top
      (fun u ↦ ‖(ball (e z) (2 * r * ρ)).indicator w u‖ₑ) (ball a' s')
    rw [← ha', ← hs', hpre a s] at havg
    rw [← ha', ← hs']
    exact havg.symm.le.trans (le_iSup_of_le a (le_iSup_of_le s (le_iSup_of_le hy le_rfl)))

lemma fujiiWilsonConst_comp_fwCubeEquiv (c : ι → ℝ) {r : ℝ} (hr : 0 < r)
    (w : (ι → ℝ) → ℝ≥0∞) :
    fujiiWilsonConst volume (w ∘ fwCubeEquiv c hr) = fujiiWilsonConst volume w := by
  set e := fwCubeEquiv c hr
  have hmap := map_fwCubeEquiv c hr
  have hpre := preimage_fwCubeEquiv_ball c hr
  have ha0 : ENNReal.ofReal ((2 * r) ^ Fintype.card ι)⁻¹ ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hterm : ∀ (z : ι → ℝ) {ρ : ℝ}, 0 < ρ →
      fujiiWilsonTerm volume z ρ (w ∘ e) =
        fujiiWilsonTerm volume (e z) (2 * r * ρ) w := fun z ρ _ ↦ by
    have hdens : (volume.withDensity (w ∘ e)) (ball z ρ) =
        ENNReal.ofReal ((2 * r) ^ Fintype.card ι)⁻¹ *
          (volume.withDensity w) (ball (e z) (2 * r * ρ)) := by
      rw [withDensity_apply _ measurableSet_ball, withDensity_apply _ measurableSet_ball]
      have h := TauCeti.setLIntegral_comp_preimage_of_map_eq_smul hmap w (ball (e z) (2 * r * ρ))
      rwa [hpre z ρ] at h
    have hint : ∫⁻ y in ball z ρ,
          TauCeti.uncenteredMaximalFunction volume ((ball z ρ).indicator (w ∘ e)) y ∂volume =
        ENNReal.ofReal ((2 * r) ^ Fintype.card ι)⁻¹ *
          ∫⁻ y in ball (e z) (2 * r * ρ),
            TauCeti.uncenteredMaximalFunction volume
              ((ball (e z) (2 * r * ρ)).indicator w) y ∂volume := by
      have hM_eq : ∀ y,
          TauCeti.uncenteredMaximalFunction volume ((ball z ρ).indicator (w ∘ e)) y =
            TauCeti.uncenteredMaximalFunction volume
              ((ball (e z) (2 * r * ρ)).indicator w) (e y) :=
        uncenteredMaximalFunction_comp_fwCubeEquiv c hr w z ρ
      simp_rw [hM_eq]
      have h := TauCeti.setLIntegral_comp_preimage_of_map_eq_smul hmap
        (TauCeti.uncenteredMaximalFunction volume ((ball (e z) (2 * r * ρ)).indicator w))
        (ball (e z) (2 * r * ρ))
      rwa [hpre z ρ] at h
    rw [fujiiWilsonTerm_def, fujiiWilsonTerm_def, hdens, hint]
    by_cases htop : (volume.withDensity w) (ball (e z) (2 * r * ρ)) = ∞
    · simp only [htop, ENNReal.mul_top ha0, ↓reduceIte]
    · have hne : ENNReal.ofReal ((2 * r) ^ Fintype.card ι)⁻¹ *
          (volume.withDensity w) (ball (e z) (2 * r * ρ)) ≠ ∞ :=
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr htop)).ne
      simp only [hne, htop, ↓reduceIte,
        ENNReal.mul_div_mul_left _ _ ha0 ENNReal.ofReal_ne_top]
  rw [fujiiWilsonConst_def, fujiiWilsonConst_def]
  refine le_antisymm (iSup₂_le fun z ρ ↦ iSup_le fun hρ ↦ ?_)
    (iSup₂_le fun z' ρ' ↦ iSup_le fun hρ' ↦ ?_)
  · change fujiiWilsonTerm volume z ρ (w ∘ e) ≤ _
    rw [hterm z hρ]
    exact le_iSup_of_le (e z) (le_iSup_of_le (2 * r * ρ) (le_iSup_of_le (by positivity) le_rfl))
  · have hρ : 0 < ρ' / (2 * r) := by positivity
    have h := hterm (e.symm z') hρ
    rw [e.apply_symm_apply, mul_div_cancel₀ _ (by positivity)] at h
    change fujiiWilsonTerm volume z' ρ' w ≤ _
    rw [← h]
    exact le_iSup_of_le (e.symm z') (le_iSup_of_le (ρ' / (2 * r)) (le_iSup_of_le hρ le_rfl))

lemma volume_dyadicCube_zero :
    volume (TauCeti.dyadicCube 0 (0 : ι → ℤ)) = 1 := by
  have hz : (2 : ℝ) ^ (0 : ℤ) = 1 := zpow_zero 2
  rw [TauCeti.volume_dyadicCube, hz, one_pow, ENNReal.ofReal_one]

lemma setLAverage_ball_eq_dyadicCube_zero (c : ι → ℝ) {r : ℝ} (hr : 0 < r)
    (f : (ι → ℝ) → ℝ≥0∞) :
    ⨍⁻ y in ball c r, f y ∂volume =
      ∫⁻ y in TauCeti.dyadicCube 0 (0 : ι → ℤ), f (fwCubeEquiv c hr y) ∂volume := by
  have ha0 : ENNReal.ofReal ((2 * r) ^ Fintype.card ι)⁻¹ ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have h1 := TauCeti.setLAverage_comp_preimage_of_map_eq_smul
    (map_fwCubeEquiv c hr) ha0 ENNReal.ofReal_ne_top f (ball c r)
  rw [← h1, setLAverage_eq, setLIntegral_congr (preimage_fwCubeEquiv_ball_ae_dyadicCube c hr),
    measure_congr (preimage_fwCubeEquiv_ball_ae_dyadicCube c hr), volume_dyadicCube_zero, div_one]

lemma aemeasurable_comp_fwCubeEquiv (c : ι → ℝ) {r : ℝ} (hr : 0 < r)
    {w : (ι → ℝ) → ℝ≥0∞} (hw : AEMeasurable w volume) :
    AEMeasurable (w ∘ fwCubeEquiv c hr) volume := by
  have hmeas : AEMeasurable w ((volume : Measure (ι → ℝ)).map (fwCubeEquiv c hr)) := by
    rw [map_fwCubeEquiv c hr]; exact hw.smul_measure _
  exact hmeas.comp_measurable (fwCubeEquiv c hr).measurable

lemma ae_pos_lt_top_comp_fwCubeEquiv (c : ι → ℝ) {r : ℝ} (hr : 0 < r)
    {w : (ι → ℝ) → ℝ≥0∞} (hw : ∀ᵐ x ∂volume, 0 < w x ∧ w x < ∞) :
    ∀ᵐ y ∂volume, 0 < (w ∘ fwCubeEquiv c hr) y ∧ (w ∘ fwCubeEquiv c hr) y < ∞ := by
  obtain ⟨S, hsub, hSm, hS0⟩ := exists_measurable_superset_of_null (ae_iff.mp hw)
  have hpre : {y | ¬ (0 < w (fwCubeEquiv c hr y) ∧ w (fwCubeEquiv c hr y) < ∞)} ⊆
      fwCubeEquiv c hr ⁻¹' S := fun _ hy ↦ hsub hy
  refine ae_iff.mpr (measure_mono_null hpre ?_)
  have hmap_S : (volume : Measure (ι → ℝ)).map (fwCubeEquiv c hr) S = 0 := by
    rw [map_fwCubeEquiv c hr, smul_apply, hS0, smul_zero]
  rwa [Measure.map_apply (fwCubeEquiv c hr).measurable hSm] at hmap_S

lemma isFujiiWilsonWeight_comp_fwCubeEquiv (c : ι → ℝ) {r : ℝ} (hr : 0 < r)
    {w : (ι → ℝ) → ℝ≥0∞} (hw : IsFujiiWilsonWeight volume w) :
    IsFujiiWilsonWeight volume (w ∘ fwCubeEquiv c hr) :=
  ⟨aemeasurable_comp_fwCubeEquiv c hr hw.1, ae_pos_lt_top_comp_fwCubeEquiv c hr hw.2.1,
    (fujiiWilsonConst_comp_fwCubeEquiv c hr w).symm ▸ hw.2.2⟩

lemma setLIntegral_dyadicMaximalFunction_dyadicCube_le {v : (ι → ℝ) → ℝ≥0∞}
    (hv : AEMeasurable v volume) (k : ℤ) (m : ι → ℤ) :
    ∫⁻ y in TauCeti.dyadicCube k m,
        TauCeti.dyadicMaximalFunction ((TauCeti.dyadicCube k m).indicator v) y ∂volume ≤
      fujiiWilsonConst volume v * ∫⁻ y in TauCeti.dyadicCube k m, v y ∂volume := by
  let z : ι → ℝ := fun i ↦ ((m i : ℝ) + 2⁻¹) * 2 ^ k
  have hk : (0 : ℝ) < 2 ^ k / 2 := by positivity
  have hae : TauCeti.dyadicCube k m =ᵐ[volume] ball z (2 ^ k / 2) :=
    (TauCeti.dyadicCube_ae_eq_closedBall k m).trans (ball_ae_eq_closedBall_pi z hk).symm
  have hind_ae : (TauCeti.dyadicCube k m).indicator v =ᵐ[volume]
      (ball z (2 ^ k / 2)).indicator v :=
    hae.mono fun y hy ↦ by
      have hiff : y ∈ TauCeti.dyadicCube k m ↔ y ∈ ball z (2 ^ k / 2) := hy
      by_cases h : y ∈ TauCeti.dyadicCube k m
      · simp [h, hiff.mp h]
      · simp [h, mt hiff.mpr h]
  have hMu_eq : ∀ y,
      TauCeti.uncenteredMaximalFunction volume ((TauCeti.dyadicCube k m).indicator v) y =
        TauCeti.uncenteredMaximalFunction volume ((ball z (2 ^ k / 2)).indicator v) y :=
    fun y ↦ by
      rw [TauCeti.uncenteredMaximalFunction_def, TauCeti.uncenteredMaximalFunction_def]
      refine iSup_congr fun a ↦ iSup_congr fun ρ ↦ iSup_congr fun _ ↦ ?_
      exact laverage_congr ((ae_restrict_of_ae hind_ae).mono fun u hu ↦ by simp [hu])
  calc ∫⁻ y in TauCeti.dyadicCube k m,
        TauCeti.dyadicMaximalFunction ((TauCeti.dyadicCube k m).indicator v) y ∂volume
    _ ≤ ∫⁻ y in TauCeti.dyadicCube k m,
          TauCeti.uncenteredMaximalFunction volume
            ((TauCeti.dyadicCube k m).indicator v) y ∂volume :=
        lintegral_mono fun y ↦ dyadicMaximalFunction_le_uncenteredMaximalFunction _ y
    _ = ∫⁻ y in ball z (2 ^ k / 2),
          TauCeti.uncenteredMaximalFunction volume
            ((ball z (2 ^ k / 2)).indicator v) y ∂volume := by
        simp_rw [hMu_eq]; exact setLIntegral_congr hae
    _ ≤ fujiiWilsonConst volume v * (volume.withDensity v) (ball z (2 ^ k / 2)) :=
        setLIntegral_uncenteredMaximalFunction_le_fujiiWilsonConst_mul hv z hk
    _ = fujiiWilsonConst volume v * ∫⁻ y in TauCeti.dyadicCube k m, v y ∂volume := by
        rw [withDensity_apply _ measurableSet_ball, setLIntegral_congr hae]

lemma local_cz_level_set_eq [Nonempty ι] {v : (ι → ℝ) → ℝ≥0∞}
    (hv_fin : ∫⁻ y in TauCeti.dyadicCube 0 (0 : ι → ℤ), v y ∂volume ≠ ∞)
    {t : ℝ≥0∞} (ht0 : t ≠ 0)
    (ht : ⨍⁻ y in TauCeti.dyadicCube 0 (0 : ι → ℤ), v y ∂volume ≤ t) :
    {y ∈ TauCeti.dyadicCube 0 (0 : ι → ℤ) |
      t < TauCeti.dyadicMaximalFunction ((TauCeti.dyadicCube 0 (0 : ι → ℤ)).indicator v) y} =
      ⋃ q ∈ TauCeti.calderonZygmundCubes ((TauCeti.dyadicCube 0 (0 : ι → ℤ)).indicator v) t,
        TauCeti.dyadicCube q.1 q.2 := by
  have hind_fin : ∫⁻ y, ‖(TauCeti.dyadicCube 0 (0 : ι → ℤ)).indicator v y‖ₑ ∂volume ≠ ∞ := by
    simp only [eNorm_eq_self, lintegral_indicator (TauCeti.measurableSet_dyadicCube 0 0)]
    exact hv_fin
  have hM_eq := TauCeti.setOf_lt_dyadicMaximalFunction_eq
    (f := (TauCeti.dyadicCube 0 (0 : ι → ℤ)).indicator v) hind_fin ht0
  simp only [eNorm_eq_self] at hM_eq
  ext y; simp only [mem_sep_iff, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨_, hy⟩
    have : y ∈ {x | t < TauCeti.dyadicMaximalFunction
        ((TauCeti.dyadicCube 0 (0 : ι → ℤ)).indicator v) x} := hy
    rw [hM_eq] at this; simpa using this
  · rintro ⟨q, hq, hyq⟩
    refine ⟨TauCeti.dyadicCube_subset_of_mem_calderonZygmundCubes_indicator
      (q₀ := (0, 0)) ht hq hyq, ?_⟩
    have : y ∈ ⋃ q ∈ TauCeti.calderonZygmundCubes
        ((TauCeti.dyadicCube 0 (0 : ι → ℤ)).indicator v) t, TauCeti.dyadicCube q.1 q.2 :=
      mem_biUnion hq hyq
    rwa [← hM_eq] at this

lemma local_cz_max_eq_sub {v : (ι → ℝ) → ℝ≥0∞} {t : ℝ≥0∞} {q : ℤ × (ι → ℤ)}
    (ht : ⨍⁻ y in TauCeti.dyadicCube 0 (0 : ι → ℤ), v y ∂volume ≤ t)
    (hq : q ∈ TauCeti.calderonZygmundCubes ((TauCeti.dyadicCube 0 (0 : ι → ℤ)).indicator v) t)
    {P : Set (ι → ℝ)} (hQP : TauCeti.dyadicCube q.1 q.2 ⊆ P)
    (hPQ₀ : P ⊆ TauCeti.dyadicCube 0 (0 : ι → ℤ))
    {y : ι → ℝ} (hy : y ∈ TauCeti.dyadicCube q.1 q.2) :
    TauCeti.dyadicMaximalFunction (P.indicator v) y =
      TauCeti.dyadicMaximalFunction ((TauCeti.dyadicCube q.1 q.2).indicator v) y := by
  have hsub_Q₀ : TauCeti.dyadicCube q.1 q.2 ⊆ TauCeti.dyadicCube 0 (0 : ι → ℤ) :=
    TauCeti.dyadicCube_subset_of_mem_calderonZygmundCubes_indicator (q₀ := (0, 0)) ht hq
  refine le_antisymm (TauCeti.dyadicMaximalFunction_le fun j m hyj ↦ ?_)
    (TauCeti.dyadicMaximalFunction_le fun j m hyj ↦ ?_)
  · rcases le_or_gt j q.1 with hle | hlt
    · have hsub : TauCeti.dyadicCube j m ⊆ TauCeti.dyadicCube q.1 q.2 :=
        (TauCeti.dyadicCube_subset_or_disjoint hle m q.2).resolve_right
          (Set.not_disjoint_iff.mpr ⟨y, hyj, hy⟩)
      have hEq : (fun u ↦ ‖P.indicator v u‖ₑ) =ᵐ[volume.restrict (TauCeti.dyadicCube j m)]
          fun u ↦ ‖(TauCeti.dyadicCube q.1 q.2).indicator v u‖ₑ :=
        (ae_restrict_mem (TauCeti.measurableSet_dyadicCube j m)).mono fun u hu ↦ by
          simp [hsub hu, hQP (hsub hu)]
      rw [laverage_congr hEq]
      exact TauCeti.setLAverage_le_dyadicMaximalFunction _ hyj
    · have hsub : TauCeti.dyadicCube q.1 q.2 ⊆ TauCeti.dyadicCube j m :=
        (TauCeti.dyadicCube_subset_or_disjoint hlt.le q.2 m).resolve_right
          (Set.not_disjoint_iff.mpr ⟨y, hy, hyj⟩)
      have hle_t : ⨍⁻ u in TauCeti.dyadicCube j m, ‖P.indicator v u‖ₑ ∂volume ≤ t := by
        refine le_trans ?_ ((TauCeti.mem_calderonZygmundCubes.mp hq).2 j m hlt hsub)
        rw [setLAverage_eq, setLAverage_eq]
        refine ENNReal.div_le_div_right (lintegral_mono fun u ↦ ?_) _
        simp only [eNorm_eq_self]
        by_cases hu : u ∈ P
        · simp [hu, hPQ₀ hu]
        · simp [hu]
      have hlt_q : t < ⨍⁻ u in TauCeti.dyadicCube q.1 q.2,
          ‖(TauCeti.dyadicCube q.1 q.2).indicator v u‖ₑ ∂volume := by
        refine (TauCeti.lt_setLAverage_of_mem_calderonZygmundCubes hq).trans_eq (laverage_congr ?_)
        exact (ae_restrict_mem (TauCeti.measurableSet_dyadicCube q.1 q.2)).mono fun u hu ↦ by
          simp [hu, hsub_Q₀ hu]
      exact (hle_t.trans hlt_q.le).trans (TauCeti.setLAverage_le_dyadicMaximalFunction _ hy)
  · refine le_trans ?_ (TauCeti.setLAverage_le_dyadicMaximalFunction _ hyj)
    rw [setLAverage_eq, setLAverage_eq]
    refine ENNReal.div_le_div_right (lintegral_mono fun u ↦ ?_) _
    simp only [eNorm_eq_self]
    by_cases hu : u ∈ TauCeti.dyadicCube q.1 q.2
    · simp [hu, hQP hu]
    · simp [hu]

lemma local_cz_reverse_weak [Nonempty ι] {v : (ι → ℝ) → ℝ≥0∞}
    (hv_fin : ∫⁻ y in TauCeti.dyadicCube 0 (0 : ι → ℤ), v y ∂volume ≠ ∞)
    {t : ℝ≥0∞} (ht0 : t ≠ 0)
    (ht : ⨍⁻ y in TauCeti.dyadicCube 0 (0 : ι → ℤ), v y ∂volume ≤ t) :
    ∫⁻ y in {y ∈ TauCeti.dyadicCube 0 (0 : ι → ℤ) |
        t < TauCeti.dyadicMaximalFunction ((TauCeti.dyadicCube 0 (0 : ι → ℤ)).indicator v) y},
        v y ∂volume ≤
      2 ^ Fintype.card ι * t *
        volume {y ∈ TauCeti.dyadicCube 0 (0 : ι → ℤ) |
          t < TauCeti.dyadicMaximalFunction
            ((TauCeti.dyadicCube 0 (0 : ι → ℤ)).indicator v) y} := by
  let Q₀ := TauCeti.dyadicCube 0 (0 : ι → ℤ)
  let C := TauCeti.calderonZygmundCubes (Q₀.indicator v) t
  have hdisj := TauCeti.pairwiseDisjoint_calderonZygmundCubes (g := Q₀.indicator v) (t := t)
  rw [local_cz_level_set_eq hv_fin ht0 ht,
    lintegral_biUnion C.to_countable (fun q _ ↦ TauCeti.measurableSet_dyadicCube _ _) hdisj,
    measure_biUnion C.to_countable hdisj (fun q _ ↦ TauCeti.measurableSet_dyadicCube _ _),
    ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun q ↦ ?_
  have hsub := TauCeti.dyadicCube_subset_of_mem_calderonZygmundCubes_indicator (q₀ :=
      (0, 0)) ht q.property
  have hEq : ∫⁻ y in TauCeti.dyadicCube q.val.1 q.val.2, v y ∂volume =
      ∫⁻ y in TauCeti.dyadicCube q.val.1 q.val.2, Q₀.indicator v y ∂volume :=
    setLIntegral_congr_fun (TauCeti.measurableSet_dyadicCube _ _)
      fun y hy ↦ (Set.indicator_of_mem (hsub hy) v).symm
  rw [hEq, ← measure_mul_setLAverage _ (TauCeti.volume_dyadicCube_ne_top _ _), mul_comm]
  exact mul_le_mul_left (TauCeti.setLAverage_le_of_mem_calderonZygmundCubes q.property) _

lemma local_cz_max_le_fw [Nonempty ι] {v : (ι → ℝ) → ℝ≥0∞}
    (hv : AEMeasurable v volume)
    (hv_fin : ∫⁻ y in TauCeti.dyadicCube 0 (0 : ι → ℤ), v y ∂volume ≠ ∞)
    {t : ℝ≥0∞} (ht0 : t ≠ 0)
    (ht : ⨍⁻ y in TauCeti.dyadicCube 0 (0 : ι → ℤ), v y ∂volume ≤ t) :
    ∫⁻ y in {y ∈ TauCeti.dyadicCube 0 (0 : ι → ℤ) |
        t < TauCeti.dyadicMaximalFunction ((TauCeti.dyadicCube 0 (0 : ι → ℤ)).indicator v) y},
        TauCeti.dyadicMaximalFunction ((TauCeti.dyadicCube 0 (0 : ι → ℤ)).indicator v) y ∂volume ≤
      fujiiWilsonConst volume v *
        ∫⁻ y in {y ∈ TauCeti.dyadicCube 0 (0 : ι → ℤ) |
          t < TauCeti.dyadicMaximalFunction ((TauCeti.dyadicCube 0 (0 : ι → ℤ)).indicator v) y},
          v y ∂volume := by
  let Q₀ := TauCeti.dyadicCube 0 (0 : ι → ℤ)
  let C := TauCeti.calderonZygmundCubes (Q₀.indicator v) t
  have hdisj := TauCeti.pairwiseDisjoint_calderonZygmundCubes (g := Q₀.indicator v) (t := t)
  rw [local_cz_level_set_eq hv_fin ht0 ht,
    lintegral_biUnion C.to_countable (fun q _ ↦ TauCeti.measurableSet_dyadicCube _ _) hdisj,
    lintegral_biUnion C.to_countable (fun q _ ↦ TauCeti.measurableSet_dyadicCube _ _) hdisj,
    ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun q ↦ ?_
  have hsub := TauCeti.dyadicCube_subset_of_mem_calderonZygmundCubes_indicator (q₀ :=
      (0, 0)) ht q.property
  rw [setLIntegral_congr_fun (TauCeti.measurableSet_dyadicCube _ _) fun y hy ↦
    local_cz_max_eq_sub ht q.property hsub subset_rfl hy]
  exact setLIntegral_dyadicMaximalFunction_dyadicCube_le hv q.val.1 q.val.2

lemma local_cz_flat_parent [Nonempty ι] {v : (ι → ℝ) → ℝ≥0∞}
    (hv : AEMeasurable v volume)
    (hv_fin : ∫⁻ y in TauCeti.dyadicCube 0 (0 : ι → ℤ), v y ∂volume ≠ ∞)
    {t : ℝ≥0∞} (ht0 : t ≠ 0)
    (ht : ⨍⁻ y in TauCeti.dyadicCube 0 (0 : ι → ℤ), v y ∂volume ≤ t) :
    ∫⁻ y in {y ∈ TauCeti.dyadicCube 0 (0 : ι → ℤ) |
        t < TauCeti.dyadicMaximalFunction ((TauCeti.dyadicCube 0 (0 : ι → ℤ)).indicator v) y},
        TauCeti.dyadicMaximalFunction ((TauCeti.dyadicCube 0 (0 : ι → ℤ)).indicator v) y ∂volume ≤
      (1 + 2 ^ Fintype.card ι * (fujiiWilsonConst volume v - 1)) * t *
        volume {y ∈ TauCeti.dyadicCube 0 (0 : ι → ℤ) |
          t < TauCeti.dyadicMaximalFunction
            ((TauCeti.dyadicCube 0 (0 : ι → ℤ)).indicator v) y} := by
  let Q₀ := TauCeti.dyadicCube 0 (0 : ι → ℤ)
  let M := TauCeti.dyadicMaximalFunction (Q₀.indicator v)
  let B := {y ∈ Q₀ | t < M y}
  rcases eq_or_ne (fujiiWilsonConst volume v) ∞ with hAtop | hAfin
  · rcases eq_or_ne (volume B) 0 with hB0 | hB0
    · rw [setLIntegral_measure_zero _ _ hB0]; exact zero_le
    · rw [hAtop, ENNReal.top_sub ENNReal.one_ne_top,
        ENNReal.mul_top (pow_ne_zero _ two_ne_zero), add_top,
        ENNReal.top_mul ht0, ENNReal.top_mul hB0]
      exact le_top
  let C := TauCeti.calderonZygmundCubes (Q₀.indicator v) t
  have hdisj := TauCeti.pairwiseDisjoint_calderonZygmundCubes (g := Q₀.indicator v) (t := t)
  have hB_eq : B = ⋃ q ∈ C, TauCeti.dyadicCube q.1 q.2 := local_cz_level_set_eq hv_fin ht0 ht
  let parent : ℤ × (ι → ℤ) → ℤ × (ι → ℤ) := fun q ↦ (q.1 + 1, fun i ↦ q.2 i / 2)
  let Pset : Set (ℤ × (ι → ℤ)) := parent '' C
  let U : (ℤ × (ι → ℤ)) → Set (ι → ℝ) :=
    fun p ↦ ⋃ q ∈ {q ∈ C | parent q = p}, TauCeti.dyadicCube q.1 q.2
  have hU_meas : ∀ p, MeasurableSet (U p) := fun p ↦
    MeasurableSet.biUnion (to_countable _) fun q _ ↦ TauCeti.measurableSet_dyadicCube _ _
  have hU_disj : Pset.PairwiseDisjoint U := by
    intro p₁ _ p₂ _ hne
    change Disjoint (U p₁) (U p₂)
    rw [Set.disjoint_left]; intro y hy₁ hy₂
    simp only [U, mem_iUnion, mem_ofPred_eq, exists_prop] at hy₁ hy₂
    obtain ⟨q₁, ⟨hq₁, rfl⟩, hyq₁⟩ := hy₁; obtain ⟨q₂, ⟨hq₂, rfl⟩, hyq₂⟩ := hy₂
    exact Set.disjoint_left.mp (hdisj hq₁ hq₂ fun h ↦ hne (congrArg parent h)) hyq₁ hyq₂
  have hB_U : B = ⋃ p ∈ Pset, U p := by
    rw [hB_eq]; ext y; simp only [U, Pset, mem_iUnion, mem_image, mem_ofPred_eq, exists_prop]
    exact ⟨fun ⟨q, hq, hy⟩ ↦ ⟨parent q, ⟨q, hq, rfl⟩, q, ⟨hq, rfl⟩, hy⟩,
      fun ⟨_, _, q, ⟨hq, _⟩, hy⟩ ↦ ⟨q, hq, hy⟩⟩
  change ∫⁻ y in B, M y ∂volume ≤ _ * t * volume B
  rw [hB_U, lintegral_biUnion Pset.to_countable (fun p _ ↦ hU_meas p) hU_disj,
    measure_biUnion Pset.to_countable hU_disj (fun p _ ↦ hU_meas p), ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun p ↦ ?_
  obtain ⟨q₀, hq₀, hp_eq⟩ := p.property
  have hq_sub_p : ∀ q ∈ {q ∈ C | parent q = p.val},
      TauCeti.dyadicCube q.1 q.2 ⊆ TauCeti.dyadicCube p.val.1 p.val.2 := fun q ⟨_, hqp⟩ ↦ by
    obtain ⟨x, hx⟩ := TauCeti.dyadicCube_nonempty q.1 q.2
    have hsub := TauCeti.dyadicCube_subset_dyadicCube (lt_add_one q.1).le hx
    rw [TauCeti.dyadicIndex_add_one, TauCeti.mem_dyadicCube.mp hx] at hsub
    simpa [← hqp, parent] using hsub
  have hUp_sub_P : U p.val ⊆ TauCeti.dyadicCube p.val.1 p.val.2 := iUnion₂_subset hq_sub_p
  have hsub_q₀ : TauCeti.dyadicCube q₀.1 q₀.2 ⊆ Q₀ :=
    TauCeti.dyadicCube_subset_of_mem_calderonZygmundCubes_indicator (q₀ := (0, 0)) ht hq₀
  have hq₀_lt : q₀.1 < 0 := by
    by_contra hge; push Not at hge
    have hq₀_eq : q₀.1 = 0 := by
      by_contra hne
      have hpos : (0 : ℤ) < q₀.1 := lt_of_le_of_ne hge (Ne.symm hne)
      have hlt_vol : volume Q₀ < volume (TauCeti.dyadicCube q₀.1 q₀.2) := by
        rw [TauCeti.volume_dyadicCube, TauCeti.volume_dyadicCube,
          ENNReal.ofReal_lt_ofReal_iff (by positivity)]
        exact pow_lt_pow_left₀ (by simpa using zpow_lt_zpow_right₀ (one_lt_two (α := ℝ)) hpos)
          (by positivity) Fintype.card_ne_zero
      exact hlt_vol.not_ge (measure_mono hsub_q₀)
    obtain ⟨x, hx⟩ := TauCeti.dyadicCube_nonempty q₀.1 q₀.2
    have hm0 : q₀.2 = 0 := by
      rw [← TauCeti.mem_dyadicCube.mp hx, hq₀_eq]; exact TauCeti.mem_dyadicCube.mp (hsub_q₀ hx)
    have hlt := TauCeti.lt_setLAverage_of_mem_calderonZygmundCubes hq₀
    rw [hq₀_eq, hm0] at hlt
    have hEq : ⨍⁻ y in Q₀, Q₀.indicator v y ∂volume = ⨍⁻ y in Q₀, v y ∂volume :=
      laverage_congr ((ae_restrict_mem (TauCeti.measurableSet_dyadicCube 0 0)).mono
        fun y hy ↦ Set.indicator_of_mem hy v)
    exact ((hEq ▸ hlt).trans_le ht).false
  have hP_sub_Q₀ : TauCeti.dyadicCube p.val.1 p.val.2 ⊆ Q₀ := by
    have hp1_le : p.val.1 ≤ 0 := by rw [← hp_eq]; dsimp [parent]; omega
    obtain ⟨x, hx⟩ := TauCeti.dyadicCube_nonempty q₀.1 q₀.2
    have hsub := TauCeti.dyadicCube_subset_dyadicCube hp1_le (hq_sub_p q₀ ⟨hq₀, hp_eq⟩ hx)
    rwa [TauCeti.mem_dyadicCube.mp (hsub_q₀ hx)] at hsub
  have hP_avg_le : ⨍⁻ y in TauCeti.dyadicCube p.val.1 p.val.2, v y ∂volume ≤ t := by
    have hlt_p : q₀.1 < p.val.1 := by rw [← hp_eq]; dsimp [parent]; omega
    refine le_trans ?_ ((TauCeti.mem_calderonZygmundCubes.mp hq₀).2 p.val.1 p.val.2 hlt_p
      (hq_sub_p q₀ ⟨hq₀, hp_eq⟩))
    exact (laverage_congr ((ae_restrict_mem (TauCeti.measurableSet_dyadicCube _ _)).mono
      fun y hy ↦ by simp [hP_sub_Q₀ hy])).symm.le
  have hP_fin : ∫⁻ y in TauCeti.dyadicCube p.val.1 p.val.2, v y ∂volume ≠ ∞ :=
    ((lintegral_mono_set hP_sub_Q₀).trans_lt (lt_top_iff_ne_top.mpr hv_fin)).ne
  have hP_vol : volume (TauCeti.dyadicCube p.val.1 p.val.2) ≤
      2 ^ Fintype.card ι * volume (U p.val) := by
    calc volume (TauCeti.dyadicCube p.val.1 p.val.2)
      _ = 2 ^ Fintype.card ι * volume (TauCeti.dyadicCube q₀.1 q₀.2) := by
          rw [← hp_eq]; exact TauCeti.volume_dyadicCube_add_one q₀.1 q₀.2 _
      _ ≤ 2 ^ Fintype.card ι * volume (U p.val) :=
          mul_le_mul_right (measure_mono (subset_biUnion_of_mem
            (u := fun q : ℤ × (ι → ℤ) ↦ TauCeti.dyadicCube q.1 q.2) (x := q₀)
            (show q₀ ∈ {q ∈ C | parent q = p.val} from ⟨hq₀, hp_eq⟩))) _
  let MP := TauCeti.dyadicMaximalFunction ((TauCeti.dyadicCube p.val.1 p.val.2).indicator v)
  have hM_eq_MP : ∀ y ∈ U p.val, M y = MP y := fun y hy ↦ by
    simp only [U, mem_iUnion, mem_ofPred_eq, exists_prop] at hy
    obtain ⟨q, ⟨hq, hqp⟩, hyq⟩ := hy
    dsimp only [M, MP, Q₀]
    rw [local_cz_max_eq_sub ht hq (TauCeti.dyadicCube_subset_of_mem_calderonZygmundCubes_indicator
      (q₀ := (0, 0)) ht hq) subset_rfl hyq,
      ← local_cz_max_eq_sub ht hq (hq_sub_p q ⟨hq, hqp⟩) hP_sub_Q₀ hyq]
  have hP_split : ∫⁻ y in TauCeti.dyadicCube p.val.1 p.val.2, v y ∂volume ≤
      (⨍⁻ y in TauCeti.dyadicCube p.val.1 p.val.2, v y ∂volume) * volume (U p.val) +
        ∫⁻ y in TauCeti.dyadicCube p.val.1 p.val.2 \ U p.val, MP y ∂volume := by
    have hvol_add : volume (TauCeti.dyadicCube p.val.1 p.val.2) =
        volume (U p.val) + volume (TauCeti.dyadicCube p.val.1 p.val.2 \ U p.val) := by
      rw [← measure_union disjoint_sdiff_self_right
        ((TauCeti.measurableSet_dyadicCube _ _).diff (hU_meas p.val)), union_sdiff_cancel hUp_sub_P]
    rw [← measure_mul_setLAverage _ (TauCeti.volume_dyadicCube_ne_top _ _), hvol_add, mul_comm,
      mul_add]
    refine add_le_add_right ?_ _
    rw [← setLIntegral_const]
    refine setLIntegral_mono' ((TauCeti.measurableSet_dyadicCube _ _).diff (hU_meas p.val))
      fun y hy ↦ ?_
    have hEq : ⨍⁻ u in TauCeti.dyadicCube p.val.1 p.val.2, v u ∂volume =
        ⨍⁻ u in TauCeti.dyadicCube p.val.1 p.val.2,
          ‖(TauCeti.dyadicCube p.val.1 p.val.2).indicator v u‖ₑ ∂volume :=
      laverage_congr ((ae_restrict_mem (TauCeti.measurableSet_dyadicCube _ _)).mono
        fun u hu ↦ by simp [hu])
    rw [hEq]; exact TauCeti.setLAverage_le_dyadicMaximalFunction _ hy.1
  have hMP_split : ∫⁻ y in TauCeti.dyadicCube p.val.1 p.val.2, MP y ∂volume =
      (∫⁻ y in U p.val, M y ∂volume) +
        ∫⁻ y in TauCeti.dyadicCube p.val.1 p.val.2 \ U p.val, MP y ∂volume := by
    rw [setLIntegral_congr_fun (hU_meas p.val) hM_eq_MP,
      ← lintegral_union ((TauCeti.measurableSet_dyadicCube _ _).diff (hU_meas p.val))
        disjoint_sdiff_self_right, union_sdiff_cancel hUp_sub_P]
  have hsum_le : (∫⁻ y in TauCeti.dyadicCube p.val.1 p.val.2, v y ∂volume) +
        (∫⁻ y in U p.val, M y ∂volume) ≤
      (∫⁻ y in TauCeti.dyadicCube p.val.1 p.val.2, v y ∂volume) +
        (t * volume (U p.val) +
          (fujiiWilsonConst volume v -
              1) * ∫⁻ y in TauCeti.dyadicCube p.val.1 p.val.2, v y ∂volume) :=
    calc (∫⁻ y in TauCeti.dyadicCube p.val.1 p.val.2, v y ∂volume) + (∫⁻ y in U p.val, M y ∂volume)
      _ ≤ (⨍⁻ y in TauCeti.dyadicCube p.val.1 p.val.2, v y ∂volume) * volume (U p.val) +
            ∫⁻ y in TauCeti.dyadicCube p.val.1 p.val.2, MP y ∂volume := by
          rw [hMP_split, add_comm (∫⁻ y in U p.val, M y ∂volume), ← add_assoc]
          exact add_le_add_left hP_split _
      _ ≤ t * volume (U p.val) +
            fujiiWilsonConst volume v * ∫⁻ y in TauCeti.dyadicCube p.val.1 p.val.2, v y ∂volume :=
          add_le_add (mul_le_mul_left hP_avg_le _)
            (setLIntegral_dyadicMaximalFunction_dyadicCube_le hv p.val.1 p.val.2)
      _ ≤ t * volume (U p.val) +
            (1 + (fujiiWilsonConst volume v - 1)) *
              ∫⁻ y in TauCeti.dyadicCube p.val.1 p.val.2, v y ∂volume :=
          add_le_add_right (mul_le_mul_left le_add_tsub _) _
      _ = _ := by rw [add_mul, one_mul]; ring
  have hcancel := (ENNReal.add_le_add_iff_left hP_fin).mp hsum_le
  have hP_int_le : ∫⁻ y in TauCeti.dyadicCube p.val.1 p.val.2, v y ∂volume ≤
      2 ^ Fintype.card ι * t * volume (U p.val) := by
    rw [← measure_mul_setLAverage _ (TauCeti.volume_dyadicCube_ne_top _ _)]
    calc volume (TauCeti.dyadicCube p.val.1 p.val.2) *
          ⨍⁻ y in TauCeti.dyadicCube p.val.1 p.val.2, v y ∂volume
      _ ≤ (2 ^ Fintype.card ι * volume (U p.val)) * t := mul_le_mul' hP_vol hP_avg_le
      _ = 2 ^ Fintype.card ι * t * volume (U p.val) := by ring
  calc ∫⁻ y in U p.val, M y ∂volume
    _ ≤ t * volume (U p.val) +
          (fujiiWilsonConst volume v - 1) * (2 ^ Fintype.card ι * t * volume (U p.val)) :=
        hcancel.trans (add_le_add_right (mul_le_mul_right hP_int_le _) _)
    _ = (1 + 2 ^ Fintype.card ι * (fujiiWilsonConst volume v - 1)) * t * volume (U p.val) := by ring

lemma ae_le_dyadicMaximalFunction_indicator {v : (ι → ℝ) → ℝ≥0∞}
    (hv : AEMeasurable v volume)
    (hv_fin : ∫⁻ y in TauCeti.dyadicCube 0 (0 : ι → ℤ), v y ∂volume ≠ ∞) :
    ∀ᵐ y ∂volume.restrict (TauCeti.dyadicCube 0 (0 : ι → ℤ)),
      v y ≤ TauCeti.dyadicMaximalFunction ((TauCeti.dyadicCube 0 (0 : ι → ℤ)).indicator v) y := by
  have hQ₀ := TauCeti.measurableSet_dyadicCube 0 (0 : ι → ℤ)
  have hloc : LocallyIntegrable ((TauCeti.dyadicCube 0 (0 : ι → ℤ)).indicator v) volume :=
    Integrable.locallyIntegrable ⟨(hv.indicator hQ₀).aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_eNorm]
      simpa only [eNorm_eq_self, lintegral_indicator hQ₀] using hv_fin.lt_top⟩
  have hdiff := TauCeti.ae_tendsto_setLAverage_dyadicCube hloc
  filter_upwards [ae_restrict_of_ae hdiff, ae_restrict_mem hQ₀] with y hy hyQ
  have hle : (TauCeti.dyadicCube 0 (0 : ι → ℤ)).indicator v y ≤
      TauCeti.dyadicMaximalFunction ((TauCeti.dyadicCube 0 (0 : ι → ℤ)).indicator v) y :=
    le_of_tendsto hy (Eventually.of_forall fun k ↦ by
      simpa only [eNorm_eq_self] using TauCeti.setLAverage_le_dyadicMaximalFunction
        ((TauCeti.dyadicCube 0 (0 : ι → ℤ)).indicator v) (TauCeti.mem_dyadicCube_dyadicIndex k y))
  rwa [Set.indicator_of_mem hyQ] at hle

end DyadicHomothety

section ReverseWeakType

variable {ι : Type*} [Fintype ι]

private lemma uncenteredMaximalFunction_ball_comp_fwCubeEquiv (c : ι → ℝ) {r : ℝ} (hr : 0 < r)
    (w : (ι → ℝ) → ℝ≥0∞) (y : ι → ℝ) :
    TauCeti.uncenteredMaximalFunction volume
        ((TauCeti.dyadicCube 0 (0 : ι → ℤ)).indicator (w ∘ fwCubeEquiv c hr)) y =
      TauCeti.uncenteredMaximalFunction volume ((ball c r).indicator w) (fwCubeEquiv c hr y) := by
  let z₀ : ι → ℝ := fun i ↦ (((0 : ι → ℤ) i : ℝ) + 2⁻¹) * 2 ^ (0 : ℤ)
  have hz : fwCubeEquiv c hr z₀ = c := by
    ext i; simp only [z₀, fwCubeEquiv_apply, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
      Pi.zero_apply, Int.cast_zero, zero_add, zpow_zero, mul_one, smul_eq_mul]; ring
  have hρ : 2 * r * ((2 : ℝ) ^ (0 : ℤ) / 2) = r := by rw [zpow_zero]; ring
  have hae : TauCeti.dyadicCube 0 (0 : ι → ℤ) =ᵐ[volume] ball z₀ ((2 : ℝ) ^ (0 : ℤ) / 2) :=
    (TauCeti.dyadicCube_ae_eq_closedBall 0 0).trans
      (ball_ae_eq_closedBall_pi _ (by positivity)).symm
  have hind : (TauCeti.dyadicCube 0 (0 : ι → ℤ)).indicator (w ∘ fwCubeEquiv c hr) =ᵐ[volume]
      (ball z₀ ((2 : ℝ) ^ (0 : ℤ) / 2)).indicator (w ∘ fwCubeEquiv c hr) :=
    hae.mono fun u hu ↦ by
      have hiff : u ∈ TauCeti.dyadicCube 0 (0 : ι → ℤ) ↔ u ∈ ball z₀ ((2 : ℝ) ^ (0 : ℤ) / 2) :=
        hu
      by_cases h : u ∈ TauCeti.dyadicCube 0 (0 : ι → ℤ)
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hiff.mp h)]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hiff.mpr h)]
  have hMu_eq :
      TauCeti.uncenteredMaximalFunction volume
          ((TauCeti.dyadicCube 0 (0 : ι → ℤ)).indicator (w ∘ fwCubeEquiv c hr)) y =
        TauCeti.uncenteredMaximalFunction volume
          ((ball z₀ ((2 : ℝ) ^ (0 : ℤ) / 2)).indicator (w ∘ fwCubeEquiv c hr)) y := by
    rw [TauCeti.uncenteredMaximalFunction_def, TauCeti.uncenteredMaximalFunction_def]
    refine iSup_congr fun a ↦ iSup_congr fun ρ ↦ iSup_congr fun _ ↦ ?_
    exact laverage_congr ((ae_restrict_of_ae hind).mono fun u hu ↦ by simp [hu])
  rw [hMu_eq, uncenteredMaximalFunction_comp_fwCubeEquiv c hr w z₀ ((2 : ℝ) ^ (0 : ℤ) / 2) y,
    hz, hρ]

/-- **Reverse weak-type `(1, 1)` inequality** on an open ball `ball c r` (`0 < r`) in `(ι → ℝ)`
for any height `s` (`0 < s < ∞`) with `⨍⁻ y in ball c r, w y ∂volume ≤ s`. -/
theorem reverse_weak_type_one_one_ball {w : (ι → ℝ) → ℝ≥0∞} (hw : AEMeasurable w volume)
    (c : ι → ℝ) {r : ℝ} (hr : 0 < r) {s : ℝ≥0∞} (hs0 : s ≠ 0) (hstop : s ≠ ∞)
    (hs_ge : ⨍⁻ y in ball c r, w y ∂volume ≤ s) :
    s⁻¹ * ∫⁻ y in {y ∈ ball c r | s < w y}, w y ∂volume ≤
      2 ^ Fintype.card ι * volume {y ∈ ball c r |
        s < TauCeti.uncenteredMaximalFunction volume ((ball c r).indicator w) y} := by
  rcases isEmpty_or_nonempty ι with hE | hNE
  · have huniv : ball c r = univ := eq_univ_of_forall fun y ↦ by
      rw [Subsingleton.elim y c]; exact mem_ball_self hr
    have hconst : ∀ y, w y = w c := fun y ↦ by rw [Subsingleton.elim y c]
    have havg : ⨍⁻ y in ball c r, w y ∂volume = w c := by
      rw [huniv, setLAverage_eq, Measure.restrict_univ]
      have heq : (fun y ↦ w y) = fun _ ↦ w c := funext hconst
      have hvol1 : (volume : Measure (ι → ℝ)) univ = 1 := by simp [volume_pi]
      rw [heq, lintegral_const, hvol1, mul_one, div_one]
    have hempty : {y ∈ ball c r | s < w y} = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun y hy ↦ (hconst y ▸ havg ▸ hs_ge).not_gt hy.2
    rw [hempty, setLIntegral_empty, mul_zero]; exact zero_le
  · let w₀ : (ι → ℝ) → ℝ≥0∞ := hw.mk w
    have hw₀_meas : Measurable w₀ := hw.measurable_mk
    have hw_eq : w =ᵐ[volume] w₀ := hw.ae_eq_mk
    have hM_eq : TauCeti.uncenteredMaximalFunction volume ((ball c r).indicator w) =
        TauCeti.uncenteredMaximalFunction volume ((ball c r).indicator w₀) := by
      ext y
      rw [TauCeti.uncenteredMaximalFunction_def, TauCeti.uncenteredMaximalFunction_def]
      refine iSup_congr fun a ↦ iSup_congr fun ρ ↦ iSup_congr fun _ ↦ laverage_congr ?_
      exact (ae_restrict_of_ae hw_eq).mono fun u hu ↦ by
        by_cases huB : u ∈ ball c r <;> simp [huB, hu]
    have hS_ae : ({y ∈ ball c r | s < w y} : Set (ι → ℝ)) =ᵐ[volume] {y ∈ ball c r | s < w₀ y} :=
      hw_eq.mono fun y hy ↦ by simp [hy]
    have havg₀ : ⨍⁻ y in ball c r, w₀ y ∂volume ≤ s :=
      (laverage_congr (ae_restrict_of_ae hw_eq.symm)).trans_le hs_ge
    rw [setLIntegral_congr hS_ae, lintegral_congr_ae (ae_restrict_of_ae hw_eq)]
    set e := fwCubeEquiv c hr
    let Q₀ := TauCeti.dyadicCube 0 (0 : ι → ℤ)
    let v : (ι → ℝ) → ℝ≥0∞ := w₀ ∘ e
    have hv_meas : Measurable v := hw₀_meas.comp e.measurable
    have hv_avg : ⨍⁻ y in Q₀, v y ∂volume ≤ s := by
      rw [setLAverage_eq, volume_dyadicCube_zero, div_one]
      dsimp only [Q₀, v, e, Function.comp_apply]
      rw [← setLAverage_ball_eq_dyadicCube_zero c hr w₀]
      exact havg₀
    have hv_fin : ∫⁻ y in Q₀, v y ∂volume ≠ ∞ := by
      have h : ∫⁻ y in Q₀, v y ∂volume ≤ s := by
        rw [setLAverage_eq, volume_dyadicCube_zero, div_one] at hv_avg
        exact hv_avg
      exact (h.trans_lt (lt_top_iff_ne_top.mpr hstop)).ne
    have hcz := local_cz_reverse_weak hv_fin hs0 hv_avg
    have hdiff := ae_le_dyadicMaximalFunction_indicator hv_meas.aemeasurable hv_fin
    let S₁ : Set (ι → ℝ) := {y ∈ Q₀ | s < v y}
    let S₂ : Set (ι → ℝ) :=
      {y ∈ Q₀ | s < TauCeti.dyadicMaximalFunction (Q₀.indicator v) y}
    let S₃ : Set (ι → ℝ) :=
      {y ∈ Q₀ | s < TauCeti.uncenteredMaximalFunction volume ((ball c r).indicator w₀) (e y)}
    have hQ₀ := TauCeti.measurableSet_dyadicCube 0 (0 : ι → ℤ)
    have hS₁_m : MeasurableSet S₁ := hQ₀.inter (measurableSet_lt measurable_const hv_meas)
    have hS₂_m : MeasurableSet S₂ :=
      hQ₀.inter (measurableSet_lt measurable_const (TauCeti.measurable_dyadicMaximalFunction _))
    have hS₁₂ : ∫⁻ y in S₁, v y ∂volume ≤ ∫⁻ y in S₂, v y ∂volume := by
      rw [← lintegral_indicator hS₁_m, ← lintegral_indicator hS₂_m]
      refine lintegral_mono_ae ?_
      have hae : ∀ᵐ y ∂volume, y ∈ Q₀ → v y ≤ TauCeti.dyadicMaximalFunction (Q₀.indicator v) y :=
        (ae_restrict_iff' hQ₀).mp hdiff
      filter_upwards [hae] with y hy
      by_cases hyQ : y ∈ Q₀
      · by_cases h1 : s < v y
        · have h2 : s < TauCeti.dyadicMaximalFunction (Q₀.indicator v) y := h1.trans_le (hy hyQ)
          simp [S₁, S₂, hyQ, h1, h2]
        · simp [S₁, hyQ, h1]
      · simp [S₁, S₂, hyQ]
    have hS₂₃ : S₂ ⊆ S₃ := fun y ⟨hyQ, hyM⟩ ↦ ⟨hyQ, hyM.trans_le <| by
      rw [← uncenteredMaximalFunction_ball_comp_fwCubeEquiv c hr w₀ y]
      exact dyadicMaximalFunction_le_uncenteredMaximalFunction _ y⟩
    have ha0 : ENNReal.ofReal ((2 * r) ^ Fintype.card ι)⁻¹ ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    have hmap := map_fwCubeEquiv c hr
    let T_lhs : Set (ι → ℝ) := {x ∈ ball c r | s < w₀ x}
    let T_rhs : Set (ι → ℝ) :=
      {x ∈ ball c r | s < TauCeti.uncenteredMaximalFunction volume ((ball c r).indicator w₀) x}
    have hT_rhs_m : MeasurableSet T_rhs :=
      measurableSet_ball.inter (measurableSet_lt measurable_const
        (TauCeti.measurable_uncenteredMaximalFunction _ _))
    have hpre_lhs : e ⁻¹' T_lhs =ᵐ[volume] S₁ :=
      (preimage_fwCubeEquiv_ball_ae_dyadicCube c hr).mono fun y hy ↦
        and_congr_left fun _ ↦ hy
    have hpre_rhs : e ⁻¹' T_rhs =ᵐ[volume] S₃ :=
      (preimage_fwCubeEquiv_ball_ae_dyadicCube c hr).mono fun y hy ↦
        and_congr_left fun _ ↦ hy
    have hL_eq : ∫⁻ y in S₁, v y ∂volume =
        ENNReal.ofReal ((2 * r) ^ Fintype.card ι)⁻¹ * ∫⁻ x in T_lhs, w₀ x ∂volume := by
      rw [← setLIntegral_congr hpre_lhs]
      simpa only [v, e, Function.comp_apply] using
        TauCeti.setLIntegral_comp_preimage_of_map_eq_smul hmap w₀ T_lhs
    have hR_eq : volume S₃ = ENNReal.ofReal ((2 * r) ^ Fintype.card ι)⁻¹ * volume T_rhs := by
      rw [← measure_congr hpre_rhs, ← Measure.map_apply e.measurable hT_rhs_m, hmap,
        smul_apply, smul_eq_mul]
    have hcz_s : s⁻¹ * ∫⁻ y in S₂, v y ∂volume ≤ 2 ^ Fintype.card ι * volume S₂ := by
      rw [ENNReal.inv_mul_le_iff hs0 hstop]
      exact hcz.trans (le_of_eq (by ring))
    have hscaled :
        ENNReal.ofReal ((2 * r) ^ Fintype.card ι)⁻¹ * (s⁻¹ * ∫⁻ x in T_lhs, w₀ x ∂volume) ≤
        ENNReal.ofReal ((2 * r) ^ Fintype.card ι)⁻¹ * (2 ^ Fintype.card ι * volume T_rhs) :=
      calc ENNReal.ofReal ((2 * r) ^ Fintype.card ι)⁻¹ * (s⁻¹ * ∫⁻ x in T_lhs, w₀ x ∂volume)
        _ = s⁻¹ * (ENNReal.ofReal ((2 * r) ^ Fintype.card ι)⁻¹ *
              ∫⁻ x in T_lhs, w₀ x ∂volume) := by ring
        _ = s⁻¹ * ∫⁻ y in S₁, v y ∂volume := by rw [hL_eq]
        _ ≤ s⁻¹ * ∫⁻ y in S₂, v y ∂volume := mul_le_mul_right hS₁₂ _
        _ ≤ 2 ^ Fintype.card ι * volume S₂ := hcz_s
        _ ≤ 2 ^ Fintype.card ι * volume S₃ := mul_le_mul_right (measure_mono hS₂₃) _
        _ = ENNReal.ofReal ((2 * r) ^ Fintype.card ι)⁻¹ * (2 ^ Fintype.card ι * volume T_rhs) := by
            rw [hR_eq]; ring
    have hres := (ENNReal.mul_le_mul_iff_right ha0 ENNReal.ofReal_ne_top).mp hscaled
    simpa only [hM_eq] using hres

/-- Real-threshold form of the reverse weak-type `(1, 1)` inequality on `ball c r`. -/
theorem reverse_weak_type_one_one_ball_ofReal {w : (ι → ℝ) → ℝ≥0∞} (hw : AEMeasurable w volume)
    (c : ι → ℝ) {r : ℝ} (hr : 0 < r) {t : ℝ} (ht_pos : 0 < t)
    (ht_ge : ⨍⁻ y in ball c r, w y ∂volume ≤ ENNReal.ofReal t) :
    (ENNReal.ofReal t)⁻¹ * ∫⁻ y in {y ∈ ball c r | ENNReal.ofReal t < w y}, w y ∂volume ≤
      2 ^ Fintype.card ι * volume {y ∈ ball c r |
        ENNReal.ofReal t < TauCeti.uncenteredMaximalFunction volume ((ball c r).indicator w) y} :=
  reverse_weak_type_one_one_ball hw c hr (ENNReal.ofReal_pos.mpr ht_pos).ne'
    ENNReal.ofReal_ne_top ht_ge


end ReverseWeakType

end MeasureTheory
