module

public import PaperLib.Analysis.NonlinearParabolicRegularity.InteriorDeGiorgi.Caccioppoli
public import PaperLib.Analysis.Sobolev.ParabolicEmbedding
public import PaperLib.MeasureTheory.Function.MixedLp
public import TauCeti.Analysis.Sobolev.W1p.Zero

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.ContDiff
import TauCeti.Analysis.Sobolev.W1p.Truncation

/-!
# Parabolic Cylinder Cutoffs, Dirichlet Slices, and Anisotropic Hölder--Sobolev Pairing

Provides homogeneous Dirichlet `W^{1,2}_0(B_R)` slice regularity
(`PDE.exists_w1p0_posPartAbove_mul_cutoff`), subcritical parabolic Sobolev exponent arithmetic,
`V_2` slice energy bounds, and anisotropic Hölder--Sobolev pairing estimates for interior
parabolic De Giorgi regularity.

## Main declarations

* `PDE.exists_w1p0_posPartAbove_mul_cutoff`:
  homogeneous Dirichlet `W^{1,2}_0(B_R)` slice regularity of localized upper truncations
  `(v(t, ·) - k)_+ * η`.
* `PDE.isParabolicSobolevPair_diag`, `PDE.exists_subcritical_exponents`:
  diagonal and subcritical parabolic Sobolev exponent bundles.
* `PDE.hasParabolicW1p0Slices_and_v2_bound`:
  `HasParabolicW1p0Slices` and `parabolicV2Norm` estimates from `sup_t L^2` and `L^2_t H^1_x`
  bounds.
* `PDE.integral_mul_rpow_le_mixedLpNorm_parabolicV2Norm`,
  `PDE.integral_rpow_diag_le_parabolicV2Norm`:
  anisotropic Hölder--Sobolev pairing bounds for `∫∫ g |w|^p` and `∫∫ |w|^{2(N+2)/N}`.

## References

* Mohamed Ali Hamza, Hatem Zaag, *The Blow-Up Rate for a Non-Scaling Invariant Semilinear Heat
  Equation*, arXiv:2102.00768 (2021) (source licensed under CC0 1.0).
-/

public section

noncomputable section

namespace PDE

open Filter InnerProductSpace Laplacian _root_.MeasureTheory Metric Module Set TauCeti
  TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal Topology

/-! ### Homogeneous Dirichlet Sobolev slice regularity `W^{1,2}_0(B_R)` -/

section SobolevSlices

/-- For a classical solution `v` on `Ioi 0 ×ˢ ball 0 R`, level `k ≥ 0`, radii `0 < r₁ < r₂ < R`,
and `t > 0`, the localized truncation `x ↦ max (v t x - k) 0 * caccioppoliSpatialCutoff r₁ r₂ x`
lies in `W^{1,2}_0(B_R)` with weak gradient
`x ↦ (if k < v t x then η x • ∇ (v t) x else 0) + max (v t x - k) 0 • ∇ η x`. -/
theorem exists_w1p0_posPartAbove_mul_cutoff {N : ℕ} {R k r₁ r₂ t : ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {H v : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hv : IsClassicalParabolicDriftSolOn R b H v)
    (hk : 0 ≤ k) (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr₂R : r₂ < R) (ht : 0 < t) :
    let E := EuclideanSpace ℝ (Fin N)
    let Ω : Opens E := ⟨ball 0 R, isOpen_ball⟩
    let η : E → ℝ := caccioppoliSpatialCutoff r₁ r₂
    ∃ U : W1p (volume : Measure E) Ω 2,
      U ∈ w1p0Submodule (volume : Measure E) Ω 2 ∧
      (W1p.value U : E → ℝ) =ᵐ[(volume : Measure E).restrict Ω]
        (fun x ↦ max (v t x - k) 0 * η x) ∧
      (W1p.gradient U : E → E) =ᵐ[(volume : Measure E).restrict Ω]
        (fun x ↦ (if k < v t x then η x • ∇ (v t) x else 0) + max (v t x - k) 0 • ∇ η x) := by
  intro E Ω η
  have hη_cd : ContDiff ℝ (⊤ : ℕ∞) η := contDiff_caccioppoliSpatialCutoff r₁ r₂
  have hη_cpt : HasCompactSupport η := hasCompactSupport_caccioppoliSpatialCutoff hr₁ hr₁₂
  have hη_ts_cl : tsupport η ⊆ closedBall 0 r₂ :=
    tsupport_caccioppoliSpatialCutoff_subset_closedBall hr₁ hr₁₂
  set r₃ : ℝ := (r₂ + R) / 2
  have hr₂₃ : r₂ < r₃ := by dsimp [r₃]; linarith
  have hr₃R : r₃ < R := by dsimp [r₃]; linarith
  let V : Opens E := ⟨ball 0 r₃, isOpen_ball⟩
  have hV_le_Ω : V ≤ Ω := ball_subset_ball hr₃R.le
  obtain ⟨W, hWv, hWg⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (mu := (volume : Measure E)) (Omega := V) (p := 2) isOpen_ball
    ((hv.2.1 t ht).of_le one_le_two) (isCompact_closedBall (0 : E) r₃)
    ball_subset_closedBall (closedBall_subset_ball hr₃R)
  let Wk : W1p (volume : Measure E) V 2 := W1p.posPartAbove ENNReal.ofNat_ne_top hk W
  set M : ℝ := max 1 (caccioppoliCutoffConst / (r₂ - r₁))
  have hM0 : 0 ≤ M := le_trans zero_le_one (le_max_left _ _)
  have hηM : ∀ x ∈ (V : Set E), |η x| ≤ M := fun x _ ↦ by
    rw [abs_of_nonneg (caccioppoliSpatialCutoff_mem_Icc r₁ r₂ x).1]
    exact (caccioppoliSpatialCutoff_mem_Icc r₁ r₂ x).2.trans (le_max_left _ _)
  have hηgM : ∀ x ∈ (V : Set E), ‖∇ η x‖ ≤ M := fun x _ ↦
    (norm_gradient_caccioppoliSpatialCutoff_le hr₁ hr₁₂ x).trans (le_max_right _ _)
  have hη_ts_V : tsupport η ⊆ (V : Set E) := hη_ts_cl.trans (closedBall_subset_ball hr₂₃)
  have hWkη_zero :
      W1p.contDiffSMul η hη_cd hM0 hηM hηgM Wk ∈ w1p0Submodule (volume : Measure E) V 2 :=
    W1p.contDiffSMul_mem_w1p0Submodule_of_hasCompactSupport ENNReal.ofNat_ne_top hη_cd hM0 hηM hηgM
      hη_cpt hη_ts_V Wk
  let U : W1p (volume : Measure E) Ω 2 :=
    (W1p0.extendByZeroL hV_le_Ω ⟨_, hWkη_zero⟩ : W1p (volume : Measure E) Ω 2)
  have hV_val_ae : ∀ᵐ x ∂(volume : Measure E).restrict V,
      W1p.value Wk x = max (v t x - k) 0 := by
    filter_upwards [W1p.value_posPartAbove_ae ENNReal.ofNat_ne_top hk W, hWv] with x hx1 hx2
    rw [hx1, hx2]
  have hV_grad_ae : ∀ᵐ x ∂(volume : Measure E).restrict V,
      W1p.gradient Wk x = if k < v t x then ∇ (v t) x else 0 := by
    filter_upwards [W1p.gradient_posPartAbove_ae ENNReal.ofNat_ne_top hk W, hWv, hWg]
      with x hx1 hx2 hx3
    rw [hx1]
    by_cases hlt : k < v t x
    · rw [indicator_of_mem (by rwa [hx2] : k < W1p.value W x), ite_eq_left hlt, hx3]
    · rw [indicator_of_notMem (by rwa [hx2] : ¬ k < W1p.value W x), ite_eq_right hlt]
  have hV_val_Ω : ∀ᵐ x ∂(volume : Measure E).restrict Ω,
      x ∈ (V : Set E) → W1p.value Wk x = max (v t x - k) 0 :=
    ae_restrict_of_ae ((ae_restrict_iff' isOpen_ball.measurableSet).mp hV_val_ae)
  have hV_grad_Ω : ∀ᵐ x ∂(volume : Measure E).restrict Ω,
      x ∈ (V : Set E) → W1p.gradient Wk x = if k < v t x then ∇ (v t) x else 0 :=
    ae_restrict_of_ae ((ae_restrict_iff' isOpen_ball.measurableSet).mp hV_grad_ae)
  have hU_val : (W1p.value U : E → ℝ) =ᵐ[(volume : Measure E).restrict Ω]
      (fun x ↦ max (v t x - k) 0 * η x) := by
    filter_upwards [W1p.value_extendByZeroL_contDiffSMul_ae hV_le_Ω hη_cd hM0 hηM hηgM Wk
        hWkη_zero, hV_val_Ω] with x hx1 hx2
    rw [hx1]
    by_cases hxV : x ∈ (V : Set E)
    · rw [indicator_of_mem hxV, hx2 hxV, mul_comm]
    · have hη0 : η x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hxV (hη_ts_V h)
      rw [indicator_of_notMem hxV, hη0, mul_zero]
  have hU_grad : (W1p.gradient U : E → E) =ᵐ[(volume : Measure E).restrict Ω]
      (fun x ↦ (if k < v t x then η x • ∇ (v t) x else 0) + max (v t x - k) 0 • ∇ η x) := by
    filter_upwards [W1p.gradient_extendByZeroL_contDiffSMul_ae hV_le_Ω hη_cd hM0 hηM hηgM Wk
        hWkη_zero, hV_val_Ω, hV_grad_Ω] with x hx1 hx2 hx3
    rw [hx1]
    by_cases hxV : x ∈ (V : Set E)
    · rw [indicator_of_mem hxV, hx2 hxV, hx3 hxV]; congr 1; split_ifs <;> simp
    · have hη0 : η x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hxV (hη_ts_V h)
      have hηg0 : ∇ η x = 0 := TauCeti.gradient_of_notMem_tsupport fun h ↦ hxV (hη_ts_V h)
      rw [indicator_of_notMem hxV, hη0, hηg0]; simp
  have hU_mem : U ∈ w1p0Submodule (volume : Measure E) Ω 2 := by
    refine W1p.mem_w1p0Submodule_of_isCompact ENNReal.ofNat_ne_top (isCompact_closedBall 0 r₂)
      (closedBall_subset_ball hr₂R) ?_
    filter_upwards [hU_val] with x hx hxK
    rw [hx, image_eq_zero_of_notMem_tsupport fun h ↦ hxK (hη_ts_cl h), mul_zero]
  exact ⟨U, hU_mem, hU_val, hU_grad⟩

end SobolevSlices

/-! ### Exponent arithmetic and space-time parabolic Sobolev estimates -/

section ParabolicHelpers

/-- Admissible diagonal parabolic Sobolev pair `(2(N+2)/N, 2(N+2)/N)` for `1 ≤ N`. -/
lemma isParabolicSobolevPair_diag {N : ℕ} (hN : 1 ≤ N) :
    IsParabolicSobolevPair N (ENNReal.ofReal (2 * ((N : ℝ) + 2) / (N : ℝ)))
      (ENNReal.ofReal (2 * ((N : ℝ) + 2) / (N : ℝ))) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set q : ℝ := 2 * ((N : ℝ) + 2) / (N : ℝ)
  have hq_ge2 : 2 ≤ q := by dsimp [q]; rw [le_div_iff₀ hN_pos]; linarith
  have hq_pos : 0 < q := lt_of_lt_of_le two_pos hq_ge2
  refine ⟨hN, ?_, ?_, ?_, fun _ ↦ ENNReal.ofReal_ne_top⟩
  · simpa [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hq_ge2
  · simpa [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hq_ge2
  · rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hq_pos.le]; dsimp [q]; field_simp; ring

/-- Subcritical parabolic Sobolev exponent bundle for `g ∈ L^{α', β'}` with
`1 / β' + N / (2 α') < 1`. -/
lemma exists_subcritical_exponents {N : ℕ} (hN : 1 ≤ N) {α' β' : ℝ}
    (hα' : 1 ≤ α') (hβ' : 0 < β') (hsub : 1 / β' + (N : ℝ) / (2 * α') < 1) :
    let κ := 1 - (1 / β' + (N : ℝ) / (2 * α'))
    let σ := 2 * κ / (N : ℝ)
    let p_α := ENNReal.ofReal α'
    let p_β := ENNReal.ofReal β'
    ∃ (α₁ β₁ q_s r_s q_σ r_σ : ℝ≥0∞),
      0 < κ ∧ 0 < σ ∧ 1 < β' ∧
      ENNReal.HolderConjugate p_α α₁ ∧
      ENNReal.HolderConjugate p_β β₁ ∧
      β₁ ≠ 0 ∧
      IsParabolicSobolevPair N q_s r_s ∧
      IsParabolicSobolevPair N q_σ r_σ ∧
      ENNReal.ofReal 2 * α₁ = q_s ∧
      ENNReal.ofReal 2 * β₁ ≤ r_s ∧
      ((ENNReal.ofReal 2 * β₁)⁻¹).toReal - (r_s⁻¹).toReal = κ / 2 ∧
      ENNReal.ofReal (2 + 2 * σ) * α₁ = q_σ ∧
      ENNReal.ofReal (2 + 2 * σ) * β₁ = r_σ := by
  intro κ σ p_α p_β
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hα'_pos : 0 < α' := lt_of_lt_of_le one_pos hα'
  have hκ_pos : 0 < κ := sub_pos.mpr hsub
  have hσ_pos : 0 < σ := by positivity
  have h1β_lt1 : 1 / β' < 1 := by
    have hpos : 0 < (N : ℝ) / (2 * α') := by positivity
    linarith
  have hβ'_gt1 : 1 < β' := by rwa [div_lt_one hβ'] at h1β_lt1
  have hNα_lt1 : (N : ℝ) / (2 * α') < 1 := by
    have hpos : 0 < 1 / β' := by positivity
    linarith
  let α₁ : ℝ≥0∞ := if α' = 1 then ∞ else ENNReal.ofReal (α' / (α' - 1))
  let β₁ : ℝ≥0∞ := ENNReal.ofReal (β' / (β' - 1))
  have hβ₁_pos : 0 < β' / (β' - 1) := div_pos hβ' (sub_pos.mpr hβ'_gt1)
  have hβ₁_gt1 : 1 < β' / (β' - 1) := by rw [one_lt_div (sub_pos.mpr hβ'_gt1)]; linarith
  have hβ₁_ne0 : β₁ ≠ 0 := (ENNReal.ofReal_pos.mpr hβ₁_pos).ne'
  have hconj_β : ENNReal.HolderConjugate p_β β₁ := by
    refine ⟨?_⟩
    rw [show p_β = ENNReal.ofReal β' from rfl, show β₁ = ENNReal.ofReal (β' / (β' - 1)) from rfl,
      ← ENNReal.ofReal_inv_of_pos hβ', ← ENNReal.ofReal_inv_of_pos hβ₁_pos,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    have h1 : β' - 1 ≠ 0 := (sub_pos.mpr hβ'_gt1).ne'
    rw [show β'⁻¹ + (β' / (β' - 1))⁻¹ = 1 by field_simp [hβ'.ne', h1]; ring, ENNReal.ofReal_one,
      inv_one]
  have hconj_α : ENNReal.HolderConjugate p_α α₁ := by
    refine ⟨?_⟩
    by_cases hα1 : α' = 1
    · subst hα1; simp [p_α, α₁]
    · have hα_gt1 : 1 < α' := lt_of_le_of_ne hα' (Ne.symm hα1)
      have hα₁_pos : 0 < α' / (α' - 1) := div_pos hα'_pos (sub_pos.mpr hα_gt1)
      simp only [p_α, α₁, ite_eq_right hα1]
      rw [← ENNReal.ofReal_inv_of_pos hα'_pos, ← ENNReal.ofReal_inv_of_pos hα₁_pos,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      have h1 : α' - 1 ≠ 0 := (sub_pos.mpr hα_gt1).ne'
      rw [show α'⁻¹ + (α' / (α' - 1))⁻¹ = 1 by field_simp [hα'_pos.ne', h1]; ring,
        ENNReal.ofReal_one, inv_one]
  have hα₁_inv : (α₁⁻¹).toReal = 1 - 1 / α' := by
    by_cases hα1 : α' = 1
    · subst hα1; simp [α₁]
    · have hα_gt1 : 1 < α' := lt_of_le_of_ne hα' (Ne.symm hα1)
      have hα₁_pos : 0 < α' / (α' - 1) := div_pos hα'_pos (sub_pos.mpr hα_gt1)
      simp only [α₁, ite_eq_right hα1]
      rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hα₁_pos.le]
      field_simp [hα'_pos.ne', (sub_pos.mpr hα_gt1).ne']
  have hβ₁_inv : (β₁⁻¹).toReal = 1 - 1 / β' := by
    dsimp [β₁]; rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hβ₁_pos.le]
    field_simp [hβ'.ne', (sub_pos.mpr hβ'_gt1).ne']
  have hα₁_ge1 : 1 ≤ α₁ := by
    by_cases hα1 : α' = 1
    · simp [α₁, hα1]
    · have hα_gt1 : 1 < α' := lt_of_le_of_ne hα' (Ne.symm hα1)
      simp only [α₁, ite_eq_right hα1]; rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by rw [le_div_iff₀ (sub_pos.mpr hα_gt1)]; linarith)
  have hβ₁_ge1 : 1 ≤ β₁ := by
    dsimp [β₁]; rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hβ₁_gt1.le
  let q_s : ℝ≥0∞ := ENNReal.ofReal 2 * α₁
  let r_s : ℝ≥0∞ := ENNReal.ofReal (4 * α' / (N : ℝ))
  let q_σ : ℝ≥0∞ := ENNReal.ofReal (2 + 2 * σ) * α₁
  let r_σ : ℝ≥0∞ := ENNReal.ofReal (2 + 2 * σ) * β₁
  have h2_ge : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (2 + 2 * σ) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hN2_α : N = 2 → α' ≠ 1 := fun hN2 hα1 ↦ by subst hN2 hα1; norm_num at hNα_lt1
  have hqs_pair : IsParabolicSobolevPair N q_s r_s := by
    have hrs_ge2 : 2 ≤ 4 * α' / (N : ℝ) := by
      rw [le_div_iff₀ hN_pos]; rw [div_lt_one (by positivity)] at hNα_lt1; linarith
    refine ⟨hN, ?_, ?_, ?_, fun hN2 ↦ ?_⟩
    · calc (2 : ℝ≥0∞) = ENNReal.ofReal 2 * 1 := by norm_num
        _ ≤ ENNReal.ofReal 2 * α₁ := mul_le_mul_right hα₁_ge1 _
    · rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
      exact ENNReal.ofReal_le_ofReal hrs_ge2
    · have hrs_inv : (r_s⁻¹).toReal = (N : ℝ) / (4 * α') := by
        dsimp [r_s]; rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal (by positivity)]; field_simp
      have hqs_inv : (q_s⁻¹).toReal = (1 - 1 / α') / 2 := by
        dsimp [q_s]
        rw [ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl ENNReal.ofReal_ne_top),
          ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal zero_le_two, hα₁_inv]
        ring
      rw [hrs_inv, hqs_inv]; field_simp [hα'_pos.ne']; ring
    · dsimp [q_s, α₁]; rw [ite_eq_right (hN2_α hN2)]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hqσ_pair : IsParabolicSobolevPair N q_σ r_σ := by
    have h2σ_pos : 0 < 2 + 2 * σ := by linarith
    refine ⟨hN, ?_, ?_, ?_, fun hN2 ↦ ?_⟩
    · calc (2 : ℝ≥0∞) = 2 * 1 := (mul_one 2).symm
        _ ≤ ENNReal.ofReal (2 + 2 * σ) * α₁ := mul_le_mul h2_ge hα₁_ge1 zero_le_one (by positivity)
    · calc (2 : ℝ≥0∞) = 2 * 1 := (mul_one 2).symm
        _ ≤ ENNReal.ofReal (2 + 2 * σ) * β₁ := mul_le_mul h2_ge hβ₁_ge1 zero_le_one (by positivity)
    · have hqσ_inv : (q_σ⁻¹).toReal = (1 - 1 / α') / (2 + 2 * σ) := by
        dsimp [q_σ]
        rw [ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr h2σ_pos).ne')
            (Or.inl ENNReal.ofReal_ne_top),
          ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal h2σ_pos.le, hα₁_inv]
        ring
      have hrσ_inv : (r_σ⁻¹).toReal = (1 - 1 / β') / (2 + 2 * σ) := by
        dsimp [r_σ]
        rw [ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr h2σ_pos).ne')
            (Or.inl ENNReal.ofReal_ne_top),
          ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal h2σ_pos.le, hβ₁_inv]
        ring
      rw [hqσ_inv, hrσ_inv]
      have hnum : (1 - 1 / β') + (N : ℝ) / 2 * (1 - 1 / α') = (N : ℝ) / 4 * (2 + 2 * σ) := by
        dsimp only [σ, κ]; field_simp [hN_pos.ne']; ring
      calc (1 - 1 / β') / (2 + 2 * σ) + (N : ℝ) / 2 * ((1 - 1 / α') / (2 + 2 * σ))
          = ((1 - 1 / β') + (N : ℝ) / 2 * (1 - 1 / α')) / (2 + 2 * σ) := by ring
        _ = ((N : ℝ) / 4 * (2 + 2 * σ)) / (2 + 2 * σ) := by rw [hnum]
        _ = (N : ℝ) / 4 := mul_div_cancel_right₀ _ h2σ_pos.ne'
    · dsimp [q_σ, α₁]; rw [ite_eq_right (hN2_α hN2)]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have h2β₁_le_rs : ENNReal.ofReal 2 * β₁ ≤ r_s := by
    dsimp [β₁, r_s]; rw [← ENNReal.ofReal_mul zero_le_two]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_div_assoc', div_le_div_iff₀ (sub_pos.mpr hβ'_gt1) hN_pos]
    have h1 : (N : ℝ) / (2 * α') < (β' - 1) / β' := by
      have : 1 - 1 / β' = (β' - 1) / β' := by field_simp [hβ'.ne']
      linarith
    rw [div_lt_div_iff₀ (by positivity) hβ'] at h1; nlinarith
  have hdiff : ((ENNReal.ofReal 2 * β₁)⁻¹).toReal - (r_s⁻¹).toReal = κ / 2 := by
    have hrs_inv : (r_s⁻¹).toReal = (N : ℝ) / (4 * α') := by
      dsimp [r_s]; rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal (by positivity)]; field_simp
    have h2β_inv : ((ENNReal.ofReal 2 * β₁)⁻¹).toReal = (1 - 1 / β') / 2 := by
      rw [ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl ENNReal.ofReal_ne_top),
        ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal zero_le_two, hβ₁_inv]
      ring
    rw [h2β_inv, hrs_inv]; dsimp only [κ]; ring
  exact ⟨α₁, β₁, q_s, r_s, q_σ, r_σ, hκ_pos, hσ_pos, hβ'_gt1, hconj_α, hconj_β, hβ₁_ne0,
    hqs_pair, hqσ_pair, rfl, h2β₁_le_rs, hdiff, rfl, rfl⟩

/-- Bound `eLpNorm f 2 μ ≤ ENNReal.ofReal (Real.sqrt M)` from `∫ ‖f‖^2 ≤ M`. -/
lemma eLpNorm_two_le_ofReal_sqrt {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {f : α → E} (hf : AEStronglyMeasurable f μ)
    (hsq_int : Integrable (fun x ↦ ‖f x‖ ^ 2) μ) {M : ℝ} (hbd : ∫ x, ‖f x‖ ^ 2 ∂μ ≤ M) :
    eLpNorm f 2 μ ≤ ENNReal.ofReal (Real.sqrt M) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hf]
  simp only [ENNReal.toReal_ofNat]
  have hlint : ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ = ENNReal.ofReal (∫ x, ‖f x‖ ^ 2 ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hsq_int (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    refine lintegral_congr fun x ↦ ?_
    rw [← ofReal_norm, ← Real.rpow_two, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two]
  rw [hlint]
  have h1 : ENNReal.ofReal (∫ x, ‖f x‖ ^ 2 ∂μ) ^ (1 / (2 : ℝ)) =
      ENNReal.ofReal ((∫ x, ‖f x‖ ^ 2 ∂μ) ^ (1 / (2 : ℝ))) :=
    ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [h1, ← Real.sqrt_eq_rpow]
  exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt hbd)

/-- Convert `eLpNorm f 2 μ ≤ ENNReal.ofReal √M` into `Integrable (f^2)` and `∫ f^2 ≤ M`. -/
lemma integrable_sq_and_integral_sq_le_of_eLpNorm_two {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : AEStronglyMeasurable f μ) {M : ℝ} (hM : 0 ≤ M)
    (hle : eLpNorm f 2 μ ≤ ENNReal.ofReal (Real.sqrt M)) :
    Integrable (fun x ↦ (f x) ^ 2) μ ∧ ∫ x, (f x) ^ 2 ∂μ ≤ M := by
  have hmem : MemLp f 2 μ :=
    (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).mpr (hle.trans_lt ENNReal.ofReal_lt_top)
  have hsq_int : Integrable (fun x ↦ (f x) ^ 2) μ := by
    simpa only [Real.norm_eq_abs, sq_abs] using hmem.integrable_norm_pow two_ne_zero
  refine ⟨hsq_int, ?_⟩
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hf] at hle
  simp only [ENNReal.toReal_ofNat] at hle
  have hlint : ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ = ENNReal.ofReal (∫ x, (f x) ^ 2 ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hsq_int (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    refine lintegral_congr fun x ↦ ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two,
      Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [hlint] at hle
  have hpow := ENNReal.rpow_le_rpow hle zero_le_two
  rw [← ENNReal.rpow_mul, one_div_mul_cancel two_ne_zero, ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg M) zero_le_two, Real.rpow_two,
    Real.sq_sqrt hM] at hpow
  exact (ENNReal.ofReal_le_ofReal_iff hM).mp hpow

/-- Space-time `HasParabolicW1p0Slices` and finite `V_2` norm for `w(x, s) = (v(s, x) - k)_+ φ`
on `B_R × (t_a, t_b)`, with `parabolicV2Norm w Dw ≤ √M_sup + √M_grad`. -/
lemma hasParabolicW1p0Slices_and_v2_bound {N : ℕ} {R k r₁ r₂ t_a t_b : ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {H v : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    {ζ : ℝ → ℝ}
    (hv : IsClassicalParabolicDriftSolOn R b H v)
    (hk : 0 ≤ k) (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr₂R : r₂ < R) (ht_a : 0 < t_a)
    (hζ_cont : Continuous ζ) (hζ_Icc : ∀ s, ζ s ∈ Icc (0 : ℝ) 1)
    {M_sup M_grad : ℝ}
    (hsup_bd : ∀ s ∈ Ioo t_a t_b,
      ∫ x in ball 0 R, (max (v s x - k) 0 * (ζ s * caccioppoliSpatialCutoff r₁ r₂ x)) ^ 2 ≤ M_sup)
    (hgrad_bd : ∫ s in Ioo t_a t_b, ∫ x in ball 0 R,
      ‖(if k < v s x then (ζ s * caccioppoliSpatialCutoff r₁ r₂ x) • ∇ (v s) x else 0) +
        (max (v s x - k) 0 * ζ s) • ∇ (caccioppoliSpatialCutoff r₁ r₂) x‖ ^ 2 ≤ M_grad) :
    let E := EuclideanSpace ℝ (Fin N)
    let Ω : Opens E := ⟨ball 0 R, isOpen_ball⟩
    let μ_B := (volume : Measure E).restrict Ω
    let ν_I := (volume : Measure ℝ).restrict (Ioo t_a t_b)
    let η := caccioppoliSpatialCutoff (N := N) r₁ r₂
    let w : E × ℝ → ℝ := fun z ↦ max (v z.2 z.1 - k) 0 * (ζ z.2 * η z.1)
    let Dw : E × ℝ → E := fun z ↦
      (if k < v z.2 z.1 then (ζ z.2 * η z.1) • ∇ (v z.2) z.1 else 0) +
        (max (v z.2 z.1 - k) 0 * ζ z.2) • ∇ η z.1
    HasParabolicW1p0Slices w Dw volume Ω ν_I ∧
      MemMixedLp w 2 ∞ μ_B ν_I ∧ MemLp Dw 2 (μ_B.prod ν_I) ∧
      parabolicV2Norm w Dw μ_B ν_I ≤ Real.sqrt M_sup + Real.sqrt M_grad := by
  intro E Ω μ_B ν_I η w Dw
  have hη_cd : ContDiff ℝ (⊤ : ℕ∞) η := contDiff_caccioppoliSpatialCutoff r₁ r₂
  have hη_cd1 : ContDiff ℝ 1 η := hη_cd.of_le (by simp)
  have hη_ts_cl : tsupport η ⊆ closedBall 0 r₂ :=
    tsupport_caccioppoliSpatialCutoff_subset_closedBall hr₁ hr₁₂
  have hη0_out : ∀ x ∉ closedBall (0 : E) r₂, η x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hx (hη_ts_cl h)
  have hηg0_out : ∀ x ∉ closedBall (0 : E) r₂, ∇ η x = 0 := fun x hx ↦
    TauCeti.gradient_of_notMem_tsupport fun h ↦ hx (hη_ts_cl h)
  have : IsFiniteMeasure μ_B := isFiniteMeasure_restrict.mpr Metric.isBounded_ball.measure_lt_top.ne
  have : IsFiniteMeasure ν_I :=
    isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have hμ_eq :
      μ_B.prod ν_I = (volume : Measure (E × ℝ)).restrict (ball (0 : E) R ×ˢ Ioo t_a t_b) := by
    change (volume.restrict (ball 0 R)).prod (volume.restrict (Ioo t_a t_b)) =
      (volume.prod volume).restrict (ball 0 R ×ˢ Ioo t_a t_b)
    exact Measure.prod_restrict _ _
  have hswap_maps : MapsTo Prod.swap (ball (0 : E) R ×ˢ Ioo t_a t_b) (Ioi 0 ×ˢ ball 0 R) :=
    fun ⟨_, _⟩ ⟨hx, hs⟩ ↦ ⟨lt_trans ht_a hs.1, hx⟩
  have hv_cont_sw : ContinuousOn (fun z : E × ℝ ↦ v z.2 z.1) (ball 0 R ×ˢ Ioo t_a t_b) :=
    hv.1.comp continuous_swap.continuousOn hswap_maps
  have hgv_cont_sw : ContinuousOn (fun z : E × ℝ ↦ ∇ (v z.2) z.1) (ball 0 R ×ˢ Ioo t_a t_b) :=
    hv.2.2.1.comp continuous_swap.continuousOn hswap_maps
  have hw_cont : ContinuousOn w (ball 0 R ×ˢ Ioo t_a t_b) :=
    ((continuous_id.max continuous_const).comp_continuousOn (hv_cont_sw.sub continuousOn_const)).mul
      ((hζ_cont.comp continuous_snd).mul (hη_cd.continuous.comp continuous_fst)).continuousOn
  have hw_meas : AEStronglyMeasurable w (μ_B.prod ν_I) := by
    rw [hμ_eq]; exact hw_cont.aestronglyMeasurable (measurableSet_ball.prod measurableSet_Ioo)
  have hDw_meas : AEStronglyMeasurable Dw (μ_B.prod ν_I) := by
    have hv_m : AEStronglyMeasurable (fun z : E × ℝ ↦ v z.2 z.1) (μ_B.prod ν_I) := by
      rw [hμ_eq]; exact hv_cont_sw.aestronglyMeasurable (measurableSet_ball.prod measurableSet_Ioo)
    have ht1_m : AEStronglyMeasurable (fun z : E × ℝ ↦ (ζ z.2 * η z.1) • ∇ (v z.2) z.1)
        (μ_B.prod ν_I) := by
      rw [hμ_eq]
      exact (((hζ_cont.comp continuous_snd).mul
        (hη_cd.continuous.comp continuous_fst)).continuousOn.smul hgv_cont_sw).aestronglyMeasurable
        (measurableSet_ball.prod measurableSet_Ioo)
    have hset : NullMeasurableSet {z : E × ℝ | k < v z.2 z.1} (μ_B.prod ν_I) :=
      nullMeasurableSet_lt (aemeasurable_const (b := k)) hv_m.aemeasurable
    have ht1_ind : AEStronglyMeasurable
        (fun z : E × ℝ ↦ if k < v z.2 z.1 then (ζ z.2 * η z.1) • ∇ (v z.2) z.1 else 0)
        (μ_B.prod ν_I) :=
      (ht1_m.indicator₀ hset).congr
        (Eventually.of_forall fun z ↦ by by_cases h : k < v z.2 z.1 <;> simp [h])
    have ht2_m : AEStronglyMeasurable
        (fun z : E × ℝ ↦ (max (v z.2 z.1 - k) 0 * ζ z.2) • ∇ η z.1) (μ_B.prod ν_I) := by
      rw [hμ_eq]
      have h1 : ContinuousOn (fun z : E × ℝ ↦ max (v z.2 z.1 - k) 0 * ζ z.2)
          (ball 0 R ×ˢ Ioo t_a t_b) :=
        ((continuous_id.max continuous_const).comp_continuousOn
          (hv_cont_sw.sub continuousOn_const)).mul (hζ_cont.comp continuous_snd).continuousOn
      have h2 : ContinuousOn (fun z : E × ℝ ↦ ∇ η z.1) (ball 0 R ×ˢ Ioo t_a t_b) :=
        ((hη_cd1.continuous_gradient one_ne_zero).comp continuous_fst).continuousOn
      exact (h1.smul h2).aestronglyMeasurable (measurableSet_ball.prod measurableSet_Ioo)
    exact ht1_ind.add ht2_m
  have hU_exists : ∀ s : ℝ, ∃ U : W1p (volume : Measure E) Ω 2,
      s ∈ Ioo t_a t_b → U ∈ w1p0Submodule (volume : Measure E) Ω 2 ∧
        (fun x ↦ w (x, s)) =ᵐ[μ_B] W1p.value U ∧ (fun x ↦ Dw (x, s)) =ᵐ[μ_B] W1p.gradient U := by
    intro s
    by_cases hs : s ∈ Ioo t_a t_b
    · obtain ⟨U₀, hU₀_mem, hU₀_v, hU₀_g⟩ :=
        exists_w1p0_posPartAbove_mul_cutoff hv hk hr₁ hr₁₂ hr₂R (lt_trans ht_a hs.1)
      refine ⟨ζ s • U₀, fun _ ↦ ⟨Submodule.smul_mem _ (ζ s) hU₀_mem, ?_, ?_⟩⟩
      · filter_upwards [W1p.value_smul_ae (ζ s) U₀, hU₀_v] with x hx1 hx2
        rw [hx1, Pi.smul_apply, smul_eq_mul, hx2]; dsimp [w]; ring
      · filter_upwards [W1p.gradient_smul_ae (ζ s) U₀, hU₀_g] with x hx1 hx2
        rw [hx1, Pi.smul_apply, hx2, smul_add, smul_smul]; dsimp [Dw, η]
        congr 1
        · split_ifs <;> simp [smul_smul]
        · congr 1; ring
    · exact ⟨0, fun h ↦ (hs h).elim⟩
  have hslices : HasParabolicW1p0Slices w Dw volume Ω ν_I :=
    ⟨hw_meas, hDw_meas, fun s ↦ Classical.choose (hU_exists s),
      by filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
         exact Classical.choose_spec (hU_exists s) hs⟩
  have hw_slice_le : ∀ s ∈ Ioo t_a t_b,
      eLpNorm (fun x : E ↦ w (x, s)) 2 μ_B ≤ ENNReal.ofReal (Real.sqrt M_sup) := fun s hs ↦ by
    have hv_s : ContinuousOn (v s) (ball 0 R) := (hv.2.1 s (lt_trans ht_a hs.1)).continuousOn
    have hws_cont : ContinuousOn (fun x : E ↦ max (v s x - k) 0 * (ζ s * η x)) (ball 0 R) :=
      ((continuous_id.max continuous_const).comp_continuousOn (hv_s.sub continuousOn_const)).mul
        (continuousOn_const.mul hη_cd.continuous.continuousOn)
    have hws_sq_int : Integrable (fun x : E ↦ ‖max (v s x - k) 0 * (ζ s * η x)‖ ^ 2) μ_B := by
      have hc : ContinuousOn (fun x : E ↦ ‖max (v s x - k) 0 * (ζ s * η x)‖ ^ 2)
          (closedBall 0 r₂) :=
        (hws_cont.mono (closedBall_subset_ball hr₂R)).norm.pow 2
      have hcl : Integrable ((closedBall (0 : E) r₂).indicator
          fun x ↦ ‖max (v s x - k) 0 * (ζ s * η x)‖ ^ 2) volume :=
        (integrable_indicator_iff measurableSet_closedBall).mpr
          (hc.integrableOn_compact (μ := volume) (isCompact_closedBall 0 r₂))
      change IntegrableOn (fun x : E ↦ ‖max (v s x - k) 0 * (ζ s * η x)‖ ^ 2) (ball 0 R) volume
      rw [← integrable_indicator_iff measurableSet_ball]
      refine hcl.congr (Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ closedBall (0 : E) r₂
      · simp [indicator_of_mem hx, indicator_of_mem (closedBall_subset_ball hr₂R hx)]
      · by_cases hxB : x ∈ ball (0 : E) R
        · simp [indicator_of_notMem hx, indicator_of_mem hxB, hη0_out x hx]
        · simp [indicator_of_notMem hx, indicator_of_notMem hxB]
    have hbd_s : ∫ x, ‖max (v s x - k) 0 * (ζ s * η x)‖ ^ 2 ∂μ_B ≤ M_sup := by
      simpa only [μ_B, Ω, Opens.coe_mk, η, Real.norm_eq_abs, sq_abs] using hsup_bd s hs
    exact eLpNorm_two_le_ofReal_sqrt (hws_cont.aestronglyMeasurable measurableSet_ball)
      hws_sq_int hbd_s
  have hw_emix_le : eMixedLpNorm w 2 ∞ μ_B ν_I ≤ ENNReal.ofReal (Real.sqrt M_sup) := by
    rw [eMixedLpNorm_def, eLpNorm_exponent_top hw_meas.eLpNorm_prod_left]
    have hae : ∀ᵐ s ∂ν_I, eLpNorm (fun x : E ↦ w (x, s)) 2 μ_B ≤ ENNReal.ofReal (Real.sqrt M_sup) :=
      (ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ hw_slice_le s hs
    exact eLpNormEssSup_le_of_ae_eNorm_bound (by simpa only [eNorm_eq_self] using hae)
  have hK_cpt : IsCompact (closedBall (0 : E) r₂ ×ˢ Icc t_a t_b) :=
    (isCompact_closedBall 0 r₂).prod isCompact_Icc
  have hK_sw : MapsTo Prod.swap (closedBall (0 : E) r₂ ×ˢ Icc t_a t_b) (Ioi 0 ×ˢ ball 0 R) :=
    fun ⟨_, _⟩ ⟨hx, hs⟩ ↦ ⟨lt_of_lt_of_le ht_a hs.1, closedBall_subset_ball hr₂R hx⟩
  have hDw_sq_int : Integrable (fun z : E × ℝ ↦ ‖Dw z‖ ^ 2) (μ_B.prod ν_I) := by
    obtain ⟨Mv, hMv⟩ := hK_cpt.exists_bound_of_continuousOn
      (hv.1.comp continuous_swap.continuousOn hK_sw)
    obtain ⟨Mgv, hMgv⟩ := hK_cpt.exists_bound_of_continuousOn
      (hv.2.2.1.comp continuous_swap.continuousOn hK_sw)
    set C_g : ℝ := caccioppoliCutoffConst / (r₂ - r₁)
    refine (integrable_const ((max Mgv 0 + (max Mv 0 + k) * C_g) ^ 2)).mono'
      (hDw_meas.norm.pow 2) ?_
    rw [hμ_eq]
    filter_upwards [ae_restrict_mem (measurableSet_ball.prod measurableSet_Ioo)] with ⟨x, s⟩ ⟨_, hs⟩
    by_cases hx : x ∈ closedBall (0 : E) r₂
    · have hzxK : (x, s) ∈ closedBall (0 : E) r₂ ×ˢ Icc t_a t_b := ⟨hx, ⟨hs.1.le, hs.2.le⟩⟩
      have hv_bd : |v s x| ≤ max Mv 0 :=
        (show |v s x| ≤ Mv by simpa [Real.norm_eq_abs] using hMv (x, s) hzxK).trans
          (le_max_left _ _)
      have hgv_bd : ‖∇ (v s) x‖ ≤ max Mgv 0 := (hMgv (x, s) hzxK).trans (le_max_left _ _)
      have hη_le1 : |ζ s * η x| ≤ 1 := by
        rw [abs_of_nonneg (mul_nonneg (hζ_Icc s).1 (caccioppoliSpatialCutoff_mem_Icc r₁ r₂ x).1)]
        nlinarith [(hζ_Icc s).1, (hζ_Icc s).2, (caccioppoliSpatialCutoff_mem_Icc r₁ r₂ x).1,
          (caccioppoliSpatialCutoff_mem_Icc r₁ r₂ x).2]
      have h1 : ‖if k < v s x then (ζ s * η x) • ∇ (v s) x else 0‖ ≤ max Mgv 0 := by
        split_ifs
        · rw [norm_smul, Real.norm_eq_abs]
          exact (mul_le_mul hη_le1 hgv_bd (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
        · rw [norm_zero]; exact le_max_right _ _
      have h2 : ‖(max (v s x - k) 0 * ζ s) • ∇ η x‖ ≤ (max Mv 0 + k) * C_g := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (le_max_right _ _) (hζ_Icc s).1)]
        have hm0 : max (v s x - k) 0 ≤ max Mv 0 + k :=
          max_le (by linarith [le_abs_self (v s x)]) (by linarith [le_max_right Mv 0])
        have hm1 : max (v s x - k) 0 * ζ s ≤ max Mv 0 + k :=
          (mul_le_mul_of_nonneg_left (hζ_Icc s).2 (le_max_right _ _)).trans
            ((mul_one _).le.trans hm0)
        exact mul_le_mul hm1 (norm_gradient_caccioppoliSpatialCutoff_le hr₁ hr₁₂ x)
          (norm_nonneg _) (by linarith [le_max_right Mv 0])
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (add_le_add h1 h2)) 2
    · have h0 : Dw (x, s) = 0 := by dsimp [Dw]; simp [hη0_out x hx, hηg0_out x hx]
      rw [h0, norm_zero, zero_pow two_ne_zero, norm_zero]; exact sq_nonneg _
  have hDw_e2_le : eLpNorm Dw 2 (μ_B.prod ν_I) ≤ ENNReal.ofReal (Real.sqrt M_grad) := by
    refine eLpNorm_two_le_ofReal_sqrt hDw_meas hDw_sq_int ?_
    rw [integral_prod_symm _ hDw_sq_int]; exact hgrad_bd
  have hv2_le : parabolicV2Norm w Dw μ_B ν_I ≤ Real.sqrt M_sup + Real.sqrt M_grad := by
    rw [parabolicV2Norm_def, mixedLpNorm_def]
    refine add_le_add ?_ ?_
    · simpa [ENNReal.toReal_ofReal (Real.sqrt_nonneg M_sup)] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hw_emix_le
    · simpa [ENNReal.toReal_ofReal (Real.sqrt_nonneg M_grad)] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hDw_e2_le
  exact ⟨hslices, ⟨hw_meas, hw_emix_le.trans_lt ENNReal.ofReal_lt_top⟩,
    (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).mpr (hDw_e2_le.trans_lt ENNReal.ofReal_lt_top),
    hv2_le⟩

/-- **Anisotropic Hölder-Sobolev pairing bound for `∫∫ g * |w|^p`**. -/
lemma integral_mul_rpow_le_mixedLpNorm_parabolicV2Norm {N : ℕ} {R t_a t_b p : ℝ}
    {p_α p_β α₁ β₁ q r : ℝ≥0∞}
    [ENNReal.HolderConjugate p_α α₁] [ENNReal.HolderConjugate p_β β₁]
    {g : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    {w : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {Dw : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    (hp : 0 < p) (ht_ab : t_a ≤ t_b) (hβ₁0 : β₁ ≠ 0)
    (hα_eq : ENNReal.ofReal p * α₁ = q) (hβ_le : ENNReal.ofReal p * β₁ ≤ r)
    (hqr : IsParabolicSobolevPair (finrank ℝ (EuclideanSpace ℝ (Fin N))) q r)
    (hg_mem : MemMixedLp (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦ g z.2 z.1) p_α p_β
      ((volume : Measure (EuclideanSpace ℝ (Fin N))).restrict (ball 0 R))
      ((volume : Measure ℝ).restrict (Ioo t_a t_b)))
    (hg_nn : ∀ s ∈ Ioo t_a t_b, ∀ x ∈ ball 0 R, 0 ≤ g s x)
    (hw_nn : ∀ z, 0 ≤ w z)
    (hslices : HasParabolicW1p0Slices w Dw volume ⟨ball 0 R, isOpen_ball⟩
      ((volume : Measure ℝ).restrict (Ioo t_a t_b)))
    (hw_mem : MemMixedLp w 2 ∞
      ((volume : Measure (EuclideanSpace ℝ (Fin N))).restrict (ball 0 R))
      ((volume : Measure ℝ).restrict (Ioo t_a t_b)))
    (hDw_mem : MemLp Dw 2
      (((volume : Measure (EuclideanSpace ℝ (Fin N))).restrict (ball 0 R)).prod
        ((volume : Measure ℝ).restrict (Ioo t_a t_b)))) :
    let E := EuclideanSpace ℝ (Fin N)
    let μ_B := (volume : Measure E).restrict (ball 0 R)
    let ν_I := (volume : Measure ℝ).restrict (Ioo t_a t_b)
    let C_GN := parabolicSobolevConst (volume : Measure E) q hqr.isDirichletGNExponent.1
    Integrable (fun z : ℝ × E ↦ g z.1 z.2 * (w (z.2, z.1)) ^ p) (ν_I.prod μ_B) ∧
      ∫ s in Ioo t_a t_b, ∫ x in ball 0 R, g s x * (w (x, s)) ^ p ≤
        mixedLpNorm (fun z : E × ℝ ↦ g z.2 z.1) p_α p_β μ_B ν_I *
          (t_b - t_a) ^ (p * (((ENNReal.ofReal p * β₁)⁻¹).toReal - (r⁻¹).toReal)) *
          (C_GN * parabolicV2Norm w Dw μ_B ν_I) ^ p := by
  intro E μ_B ν_I C_GN
  have : IsFiniteMeasure μ_B := isFiniteMeasure_restrict.mpr Metric.isBounded_ball.measure_lt_top.ne
  have : IsFiniteMeasure ν_I :=
    isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have hν_univ : ν_I univ = ENNReal.ofReal (t_b - t_a) := by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioo]
  have hwp_meas : AEStronglyMeasurable (fun z : E × ℝ ↦ (w z) ^ p) (μ_B.prod ν_I) :=
    (hslices.1.aemeasurable.pow_const p).aestronglyMeasurable
  have hw_qr_mem := memMixedLp_of_hasParabolicW1p0Slices hslices hw_mem hDw_mem hqr
  have hw_qr_le := mixedLpNorm_le_parabolicV2Norm hslices hw_mem hDw_mem hqr
  have hq_exp_comp : eMixedLpNorm w q (ENNReal.ofReal p * β₁) μ_B ν_I ≤
      eMixedLpNorm w q r μ_B ν_I *
        (ENNReal.ofReal (t_b - t_a)) ^ (((ENNReal.ofReal p * β₁)⁻¹).toReal - (r⁻¹).toReal) := by
    rw [eMixedLpNorm_def, eMixedLpNorm_def]
    have hcomp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hβ_le
      (hslices.1.eLpNorm_prod_left (p := q))
    rw [hν_univ, one_div, one_div, ← ENNReal.toReal_inv, ← ENNReal.toReal_inv] at hcomp
    exact hcomp
  have hwp_emix : eMixedLpNorm (fun z : E × ℝ ↦ (w z) ^ p) α₁ β₁ μ_B ν_I ≤
      (eMixedLpNorm w q r μ_B ν_I *
        (ENNReal.ofReal (t_b - t_a)) ^
          (((ENNReal.ofReal p * β₁)⁻¹).toReal - (r⁻¹).toReal)) ^ p := by
    have hpow := eMixedLpNorm_norm_rpow (μ := μ_B) (ν := ν_I) hslices.1 hp α₁ β₁
    rw [show (fun z : E × ℝ ↦ (w z) ^ p) = fun z ↦ ‖w z‖ ^ p from
      funext fun z ↦ by rw [Real.norm_of_nonneg (hw_nn z)], hpow, hα_eq]
    exact ENNReal.rpow_le_rpow hq_exp_comp hp.le
  have hpβ₁_ne0 : ENNReal.ofReal p * β₁ ≠ 0 :=
    mul_ne_zero (ENNReal.ofReal_pos.mpr hp).ne' hβ₁0
  have hdiff_nn : 0 ≤ ((ENNReal.ofReal p * β₁)⁻¹).toReal - (r⁻¹).toReal :=
    sub_nonneg.mpr (ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr hpβ₁_ne0)
      (ENNReal.inv_le_inv.mpr hβ_le))
  have hwp_mem : MemMixedLp (fun z : E × ℝ ↦ (w z) ^ p) α₁ β₁ μ_B ν_I :=
    ⟨hwp_meas, hwp_emix.trans_lt (ENNReal.rpow_lt_top_of_nonneg hp.le
      (ENNReal.mul_ne_top hw_qr_mem.eMixedLpNorm_ne_top
        (ENNReal.rpow_ne_top_of_nonneg hdiff_nn ENNReal.ofReal_ne_top)))⟩
  have hint_sw : Integrable (fun z : E × ℝ ↦ g z.2 z.1 * (w z) ^ p) (μ_B.prod ν_I) :=
    hg_mem.integrable_mul hwp_mem
  have hint_prod : Integrable (fun z : ℝ × E ↦ g z.1 z.2 * (w (z.2, z.1)) ^ p) (ν_I.prod μ_B) :=
    Measure.measurePreserving_swap.integrable_comp_of_integrable hint_sw
  have hpair := integral_abs_mul_le_mixedLpNorm_mul hg_mem hwp_mem
  have habs_eq : ∫ z : E × ℝ, |g z.2 z.1 * (w z) ^ p| ∂(μ_B.prod ν_I) =
      ∫ s in Ioo t_a t_b, ∫ x in ball 0 R, g s x * (w (x, s)) ^ p := by
    have hae : (fun z : E × ℝ ↦ |g z.2 z.1 * (w z) ^ p|) =ᵐ[μ_B.prod ν_I]
        fun z : E × ℝ ↦ g z.2 z.1 * (w z) ^ p := by
      have hμ_eq : μ_B.prod ν_I =
          (volume : Measure (E × ℝ)).restrict (ball (0 : E) R ×ˢ Ioo t_a t_b) := by
        change (volume.restrict (ball 0 R)).prod (volume.restrict (Ioo t_a t_b)) =
          (volume.prod volume).restrict (ball 0 R ×ˢ Ioo t_a t_b)
        exact Measure.prod_restrict _ _
      rw [hμ_eq]
      filter_upwards [ae_restrict_mem (measurableSet_ball.prod measurableSet_Ioo)]
        with ⟨x, s⟩ ⟨hx, hs⟩
      exact abs_of_nonneg (mul_nonneg (hg_nn s hs x hx) (Real.rpow_nonneg (hw_nn _) p))
    rw [integral_congr_ae hae, integral_prod_symm _ hint_sw]
  have hwp_real : mixedLpNorm (fun z : E × ℝ ↦ (w z) ^ p) α₁ β₁ μ_B ν_I ≤
      (t_b - t_a) ^ (p * (((ENNReal.ofReal p * β₁)⁻¹).toReal - (r⁻¹).toReal)) *
        (C_GN * parabolicV2Norm w Dw μ_B ν_I) ^ p := by
    have hnt : (eMixedLpNorm w q r μ_B ν_I *
        (ENNReal.ofReal (t_b - t_a)) ^ (((ENNReal.ofReal p * β₁)⁻¹).toReal - (r⁻¹).toReal)) ^ p ≠
        (∞ : ℝ≥0∞) :=
      ENNReal.rpow_ne_top_of_nonneg hp.le (ENNReal.mul_ne_top hw_qr_mem.eMixedLpNorm_ne_top
        (ENNReal.rpow_ne_top_of_nonneg hdiff_nn ENNReal.ofReal_ne_top))
    have h1 := ENNReal.toReal_mono hnt hwp_emix
    rw [← mixedLpNorm_def, ← ENNReal.toReal_rpow, ENNReal.toReal_mul, ← mixedLpNorm_def,
      ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (sub_nonneg.mpr ht_ab),
      Real.mul_rpow (mixedLpNorm_nonneg _ _ _ _ _) (Real.rpow_nonneg (sub_nonneg.mpr ht_ab) _),
      ← Real.rpow_mul (sub_nonneg.mpr ht_ab), mul_comm _ p] at h1
    refine h1.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (mixedLpNorm_nonneg _ _ _ _ _) hw_qr_le hp.le)
      (Real.rpow_nonneg (sub_nonneg.mpr ht_ab) _)
  refine ⟨hint_prod, ?_⟩
  rw [← habs_eq]
  refine hpair.trans ?_
  calc mixedLpNorm (fun z : E × ℝ ↦ g z.2 z.1) p_α p_β μ_B ν_I *
        mixedLpNorm (fun z : E × ℝ ↦ (w z) ^ p) α₁ β₁ μ_B ν_I
      ≤ mixedLpNorm (fun z : E × ℝ ↦ g z.2 z.1) p_α p_β μ_B ν_I *
        ((t_b - t_a) ^ (p * (((ENNReal.ofReal p * β₁)⁻¹).toReal - (r⁻¹).toReal)) *
          (C_GN * parabolicV2Norm w Dw μ_B ν_I) ^ p) :=
        mul_le_mul_of_nonneg_left hwp_real (mixedLpNorm_nonneg _ _ _ _ _)
    _ = _ := by ring

/-- Special case of `integral_mul_rpow_le_mixedLpNorm_parabolicV2Norm` with `g ≡ 1` and diagonal
parabolic Sobolev exponent `q = r = 2(N+2)/N`. -/
lemma integral_rpow_diag_le_parabolicV2Norm {N : ℕ} {R t_a t_b : ℝ}
    {w : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {Dw : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    (hN : 1 ≤ N) (ht_ab : t_a ≤ t_b) (hw_nn : ∀ z, 0 ≤ w z)
    (hslices : HasParabolicW1p0Slices w Dw volume ⟨ball 0 R, isOpen_ball⟩
      ((volume : Measure ℝ).restrict (Ioo t_a t_b)))
    (hw_mem : MemMixedLp w 2 ∞
      ((volume : Measure (EuclideanSpace ℝ (Fin N))).restrict (ball 0 R))
      ((volume : Measure ℝ).restrict (Ioo t_a t_b)))
    (hDw_mem : MemLp Dw 2
      (((volume : Measure (EuclideanSpace ℝ (Fin N))).restrict (ball 0 R)).prod
        ((volume : Measure ℝ).restrict (Ioo t_a t_b)))) :
    let E := EuclideanSpace ℝ (Fin N)
    let μ_B := (volume : Measure E).restrict (ball 0 R)
    let ν_I := (volume : Measure ℝ).restrict (Ioo t_a t_b)
    let p_d : ℝ := 2 * ((N : ℝ) + 2) / (N : ℝ)
    let hpair : IsParabolicSobolevPair (finrank ℝ E) (ENNReal.ofReal p_d) (ENNReal.ofReal p_d) := by
      dsimp only [E]; rw [finrank_euclideanSpace_fin]; exact isParabolicSobolevPair_diag hN
    let C_d := parabolicSobolevConst (volume : Measure E) (ENNReal.ofReal p_d)
      hpair.isDirichletGNExponent.1
    Integrable (fun z : ℝ × E ↦ (w (z.2, z.1)) ^ p_d) (ν_I.prod μ_B) ∧
      ∫ s in Ioo t_a t_b, ∫ x in ball 0 R, (w (x, s)) ^ p_d ≤
        (C_d * parabolicV2Norm w Dw μ_B ν_I) ^ p_d := by
  intro E μ_B ν_I p_d hpair C_d
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hp_d : 0 < p_d := by dsimp [p_d]; positivity
  have hg_e : eMixedLpNorm (fun _ : E × ℝ ↦ (1 : ℝ)) ∞ ∞ μ_B ν_I ≤ 1 := by
    rw [eMixedLpNorm_def, eLpNorm_exponent_top aestronglyMeasurable_const.eLpNorm_prod_left]
    exact eLpNormEssSup_le_of_ae_eNorm_bound (Eventually.of_forall fun _ ↦ by
      rw [eNorm_eq_self, eLpNorm_exponent_top aestronglyMeasurable_const]
      exact eLpNormEssSup_le_of_ae_eNorm_bound (Eventually.of_forall fun _ ↦ by simp))
  have hg_mem : MemMixedLp (fun _ : E × ℝ ↦ (1 : ℝ)) ∞ ∞ μ_B ν_I :=
    ⟨aestronglyMeasurable_const, hg_e.trans_lt ENNReal.one_lt_top⟩
  have hg_norm : mixedLpNorm (fun _ : E × ℝ ↦ (1 : ℝ)) ∞ ∞ μ_B ν_I ≤ 1 := by
    rw [mixedLpNorm_def]; simpa using ENNReal.toReal_mono ENNReal.one_ne_top hg_e
  have : ENNReal.HolderConjugate ∞ (1 : ℝ≥0∞) := ⟨by simp⟩
  have hres := integral_mul_rpow_le_mixedLpNorm_parabolicV2Norm (p := p_d)
    (p_α := ∞) (p_β := ∞) (α₁ := 1) (β₁ := 1)
    (q := ENNReal.ofReal p_d) (r := ENNReal.ofReal p_d)
    (g := fun _ _ ↦ (1 : ℝ)) hp_d ht_ab one_ne_zero (mul_one _) (mul_one _).le hpair hg_mem
    (fun _ _ _ _ ↦ zero_le_one) hw_nn hslices hw_mem hDw_mem
  refine ⟨by simpa only [one_mul] using hres.1, ?_⟩
  have h1 := hres.2
  simp only [one_mul, mul_one, sub_self, mul_zero, Real.rpow_zero] at h1
  exact h1.trans ((mul_le_mul_of_nonneg_right hg_norm (Real.rpow_nonneg
    (mul_nonneg (parabolicSobolevConst_pos _).le (parabolicV2Norm_nonneg _ _ _ _)) _)).trans_eq
    (one_mul _))

/-- Helper: integrability and integral bound on `g` over `(t_a, t_b) × ball 0 R`. -/
lemma integrable_and_integral_g_le {N : ℕ} {R t_a t_b : ℝ} {p_α p_β α₁ β₁ : ℝ≥0∞}
    [ENNReal.HolderConjugate p_α α₁] [ENNReal.HolderConjugate p_β β₁]
    {g : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (ht_ab : t_a ≤ t_b)
    (hg_mem : MemMixedLp (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦ g z.2 z.1) p_α p_β
      ((volume : Measure (EuclideanSpace ℝ (Fin N))).restrict (ball 0 R))
      ((volume : Measure ℝ).restrict (Ioo t_a t_b)))
    (hg_nn : ∀ s ∈ Ioo t_a t_b, ∀ x ∈ ball 0 R, 0 ≤ g s x) :
    let E := EuclideanSpace ℝ (Fin N)
    let μ_B := (volume : Measure E).restrict (ball 0 R)
    let ν_I := (volume : Measure ℝ).restrict (Ioo t_a t_b)
    Integrable (fun z : ℝ × E ↦ g z.1 z.2) (ν_I.prod μ_B) ∧
      ∫ s in Ioo t_a t_b, ∫ x in ball 0 R, g s x ≤
        mixedLpNorm (fun z : E × ℝ ↦ g z.2 z.1) p_α p_β μ_B ν_I *
          ((volume (ball (0 : E) R)).toReal ^ (α₁⁻¹).toReal * (t_b - t_a) ^ (β₁⁻¹).toReal) := by
  intro E μ_B ν_I
  have : IsFiniteMeasure μ_B := isFiniteMeasure_restrict.mpr Metric.isBounded_ball.measure_lt_top.ne
  have : IsFiniteMeasure ν_I :=
    isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have hμ_univ : μ_B univ = volume (ball (0 : E) R) := by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
  have hν_univ : ν_I univ = ENNReal.ofReal (t_b - t_a) := by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioo]
  have h1_emix : eMixedLpNorm (fun _ : E × ℝ ↦ (1 : ℝ)) α₁ β₁ μ_B ν_I ≤
      (volume (ball (0 : E) R)) ^ (α₁⁻¹).toReal * (ENNReal.ofReal (t_b - t_a)) ^ (β₁⁻¹).toReal := by
    simpa only [univ_prod_univ, indicator_univ, hμ_univ, hν_univ] using
      eMixedLpNorm_indicator_prod_le (μ := μ_B) (ν := ν_I)
        MeasurableSet.univ MeasurableSet.univ α₁ β₁
  have hnt : (volume (ball (0 : E) R)) ^ (α₁⁻¹).toReal *
      (ENNReal.ofReal (t_b - t_a)) ^ (β₁⁻¹).toReal ≠ (∞ : ℝ≥0∞) :=
    ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg Metric.isBounded_ball.measure_lt_top.ne)
      (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top)
  have h1_mem : MemMixedLp (fun _ : E × ℝ ↦ (1 : ℝ)) α₁ β₁ μ_B ν_I :=
    ⟨aestronglyMeasurable_const, h1_emix.trans_lt hnt.lt_top⟩
  have hint_sw : Integrable (fun z : E × ℝ ↦ g z.2 z.1 * (1 : ℝ)) (μ_B.prod ν_I) :=
    hg_mem.integrable_mul h1_mem
  have hint_prod : Integrable (fun z : ℝ × E ↦ g z.1 z.2) (ν_I.prod μ_B) := by
    simpa only [Function.comp_def, Prod.fst_swap, Prod.snd_swap, mul_one] using
      Measure.measurePreserving_swap.integrable_comp_of_integrable hint_sw
  have hpair := integral_abs_mul_le_mixedLpNorm_mul hg_mem h1_mem
  have habs_eq : ∫ z : E × ℝ, |g z.2 z.1 * 1| ∂(μ_B.prod ν_I) =
      ∫ s in Ioo t_a t_b, ∫ x in ball 0 R, g s x := by
    have hμ_eq : μ_B.prod ν_I =
        (volume : Measure (E × ℝ)).restrict (ball (0 : E) R ×ˢ Ioo t_a t_b) := by
      change (volume.restrict (ball 0 R)).prod (volume.restrict (Ioo t_a t_b)) =
        (volume.prod volume).restrict (ball 0 R ×ˢ Ioo t_a t_b)
      exact Measure.prod_restrict _ _
    have hae : (fun z : E × ℝ ↦ |g z.2 z.1 * 1|) =ᵐ[μ_B.prod ν_I] fun z : E × ℝ ↦ g z.2 z.1 := by
      rw [hμ_eq]
      filter_upwards [ae_restrict_mem (measurableSet_ball.prod measurableSet_Ioo)]
        with ⟨x, s⟩ ⟨hx, hs⟩
      rw [mul_one, abs_of_nonneg (hg_nn s hs x hx)]
    rw [integral_congr_ae hae, integral_prod_symm _ (by simpa only [mul_one] using hint_sw)]
  have h1_real : mixedLpNorm (fun _ : E × ℝ ↦ (1 : ℝ)) α₁ β₁ μ_B ν_I ≤
      (volume (ball (0 : E) R)).toReal ^ (α₁⁻¹).toReal * (t_b - t_a) ^ (β₁⁻¹).toReal := by
    have h := ENNReal.toReal_mono hnt h1_emix
    rwa [← mixedLpNorm_def, ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
      ENNReal.toReal_ofReal (sub_nonneg.mpr ht_ab)] at h
  refine ⟨hint_prod, ?_⟩
  rw [← habs_eq]
  exact hpair.trans (mul_le_mul_of_nonneg_left h1_real (mixedLpNorm_nonneg _ _ _ _ _))

/-- Helper: integrability of `g * (|v| + 1) * (v - k)_+ * φ²` on `(t_a, t_b) × ball 0 R`. -/
lemma integrableOn_forcing_truncation {N : ℕ} {R k r₁ r₂ t_a t_a' t_b : ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {H g v : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hv : IsClassicalParabolicDriftSolOn R b H v)
    (hk : 0 ≤ k) (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr₂R : r₂ < R) (ht_a : 0 < t_a)
    (hg_l1 : Integrable (fun z : ℝ × EuclideanSpace ℝ (Fin N) ↦ g z.1 z.2)
      ((volume.restrict (Ioo t_a t_b)).prod (volume.restrict (ball 0 R)))) :
    IntegrableOn (fun z : ℝ × EuclideanSpace ℝ (Fin N) ↦
      g z.1 z.2 * (|v z.1 z.2| + 1) * max (v z.1 z.2 - k) 0 *
        (caccioppoliTimeCutoff t_a t_a' z.1 * caccioppoliSpatialCutoff r₁ r₂ z.2) ^ 2)
      (Ioo t_a t_b ×ˢ ball 0 R) volume := by
  let E := EuclideanSpace ℝ (Fin N)
  let η := caccioppoliSpatialCutoff (N := N) r₁ r₂
  let ζ := caccioppoliTimeCutoff t_a t_a'
  have hη_ts : tsupport η ⊆ closedBall 0 r₂ :=
    tsupport_caccioppoliSpatialCutoff_subset_closedBall hr₁ hr₁₂
  have hK_cpt : IsCompact (Icc t_a t_b ×ˢ closedBall (0 : E) r₂) :=
    isCompact_Icc.prod (isCompact_closedBall 0 r₂)
  have hK_sub : Icc t_a t_b ×ˢ closedBall (0 : E) r₂ ⊆ Ioi 0 ×ˢ ball 0 R :=
    Set.prod_mono (fun s hs ↦ lt_of_lt_of_le ht_a hs.1) (closedBall_subset_ball hr₂R)
  obtain ⟨Mv, hMv⟩ := hK_cpt.exists_bound_of_continuousOn (hv.1.mono hK_sub)
  have hsub : Ioo t_a t_b ×ˢ ball (0 : E) R ⊆ Ioi 0 ×ˢ ball 0 R :=
    Set.prod_mono (fun s hs ↦ lt_trans ht_a hs.1) subset_rfl
  have hmeas_v : AEStronglyMeasurable (fun z : ℝ × E ↦ v z.1 z.2)
      (volume.restrict (Ioo t_a t_b ×ˢ ball 0 R)) :=
    (hv.1.mono hsub).aestronglyMeasurable (measurableSet_Ioo.prod measurableSet_ball)
  have hmeas_w : AEStronglyMeasurable (fun z : ℝ × E ↦
      (|v z.1 z.2| + 1) * max (v z.1 z.2 - k) 0 * (ζ z.1 * η z.2) ^ 2)
      (volume.restrict (Ioo t_a t_b ×ˢ ball 0 R)) :=
    (((hmeas_v.norm.add aestronglyMeasurable_const).mul
      ((continuous_id.max continuous_const).comp_aestronglyMeasurable
        (hmeas_v.sub aestronglyMeasurable_const))).mul
      ((((contDiff_caccioppoliTimeCutoff t_a t_a').continuous.comp continuous_fst).mul
        ((contDiff_caccioppoliSpatialCutoff r₁ r₂).continuous.comp
          continuous_snd)).pow 2).aestronglyMeasurable)
  have hg_rest : Integrable (fun z : ℝ × E ↦ g z.1 z.2)
      (volume.restrict (Ioo t_a t_b ×ˢ ball 0 R)) := by
    have hprod_eq : (volume.restrict (Ioo t_a t_b)).prod (volume.restrict (ball (0 : E) R)) =
        (volume : Measure (ℝ × E)).restrict (Ioo t_a t_b ×ˢ ball 0 R) := by
      change (volume.restrict (Ioo t_a t_b)).prod (volume.restrict (ball 0 R)) =
        (volume.prod volume).restrict (Ioo t_a t_b ×ˢ ball 0 R)
      exact Measure.prod_restrict _ _
    rwa [hprod_eq] at hg_l1
  set B : ℝ := (max Mv 0 + 1) * (max Mv 0 + k)
  have hbdd : ∀ᵐ z ∂volume.restrict (Ioo t_a t_b ×ˢ ball 0 R),
      ‖(|v z.1 z.2| + 1) * max (v z.1 z.2 - k) 0 * (ζ z.1 * η z.2) ^ 2‖ ≤ B := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_ball)] with ⟨s, x⟩ ⟨hs, _⟩
    by_cases hx : x ∈ closedBall (0 : E) r₂
    · have hv_bd : |v s x| ≤ max Mv 0 :=
        (show |v s x| ≤ Mv by
          simpa [Real.norm_eq_abs] using hMv (s, x) ⟨⟨hs.1.le, hs.2.le⟩, hx⟩).trans
          (le_max_left _ _)
      have hmax_bd : max (v s x - k) 0 ≤ max Mv 0 + k :=
        max_le (by linarith [le_abs_self (v s x)]) (by linarith [le_max_right Mv 0])
      have hφ2 : (ζ s * η x) ^ 2 ≤ 1 := by
        have ha := caccioppoliTimeCutoff_mem_Icc t_a t_a' s
        have hb := caccioppoliSpatialCutoff_mem_Icc r₁ r₂ x
        have h1 : 0 ≤ ζ s * η x := mul_nonneg ha.1 hb.1
        have h2 : ζ s * η x ≤ 1 := by nlinarith [ha.1, ha.2, hb.1, hb.2]
        nlinarith
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (by positivity) (le_max_right _ _))
        (sq_nonneg _))]
      calc (|v s x| + 1) * max (v s x - k) 0 * (ζ s * η x) ^ 2
          ≤ (|v s x| + 1) * max (v s x - k) 0 * 1 :=
            mul_le_mul_of_nonneg_left hφ2 (mul_nonneg (by positivity) (le_max_right _ _))
        _ ≤ (max Mv 0 + 1) * (max Mv 0 + k) := by
            rw [mul_one]
            exact mul_le_mul (by linarith) hmax_bd (le_max_right _ _)
              (by linarith [le_max_right Mv 0])
    · have hη0 : η x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx (hη_ts h)
      rw [hη0, mul_zero, zero_pow two_ne_zero, mul_zero, norm_zero]
      have := le_max_right Mv 0; dsimp [B]; positivity
  refine (hg_rest.bdd_mul hmeas_w hbdd).congr (Eventually.of_forall fun z ↦ ?_)
  dsimp only [ζ, η]; ring

/-- Compactly supported integrable-on-ball helper for continuous-on-`closedBall` functions. -/
lemma integrableOn_ball_of_supp_closedBall {N : ℕ} {r₂ R : ℝ} (hr₂R : r₂ < R)
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf : ContinuousOn f (closedBall 0 r₂))
    (h0 : ∀ x ∉ closedBall (0 : EuclideanSpace ℝ (Fin N)) r₂, f x = 0) :
    IntegrableOn f (ball 0 R) volume := by
  have hcl : Integrable ((closedBall (0 : EuclideanSpace ℝ (Fin N)) r₂).indicator f) volume :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (hf.integrableOn_compact (μ := volume) (isCompact_closedBall _ r₂))
  rw [← integrable_indicator_iff measurableSet_ball]
  refine hcl.congr (Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) r₂
  · simp [indicator_of_mem hx, indicator_of_mem (closedBall_subset_ball hr₂R hx)]
  · by_cases hxB : x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) R
    · simp [indicator_of_notMem hx, indicator_of_mem hxB, h0 x hx]
    · simp [indicator_of_notMem hx, indicator_of_notMem hxB]

/-- `Integrable` of a bounded-support continuous-on-compact function on `(t_a, t_b) × B_R`. -/
lemma integrable_prod_of_supp_closedBall {N : ℕ} {r₂ R t_a t_b : ℝ}
    {f : ℝ × EuclideanSpace ℝ (Fin N) → ℝ}
    (hf_open : ContinuousOn f (Ioo t_a t_b ×ˢ ball 0 R))
    (hf_K : ContinuousOn f (Icc t_a t_b ×ˢ closedBall 0 r₂))
    (h0 : ∀ s x, x ∉ closedBall (0 : EuclideanSpace ℝ (Fin N)) r₂ → f (s, x) = 0) :
    Integrable f ((volume.restrict (Ioo t_a t_b)).prod (volume.restrict (ball 0 R))) := by
  have : IsFiniteMeasure (volume.restrict (Ioo t_a t_b)) :=
    isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have : IsFiniteMeasure (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) R)) :=
    isFiniteMeasure_restrict.mpr Metric.isBounded_ball.measure_lt_top.ne
  have hμ_eq : (volume.restrict (Ioo t_a t_b)).prod
      (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) R)) =
      volume.restrict (Ioo t_a t_b ×ˢ ball 0 R) := by
    change (volume.restrict (Ioo t_a t_b)).prod (volume.restrict (ball 0 R)) =
      (volume.prod volume).restrict (Ioo t_a t_b ×ˢ ball 0 R)
    exact Measure.prod_restrict _ _
  have hKcpt : IsCompact (Icc t_a t_b ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin N)) r₂) :=
    isCompact_Icc.prod (isCompact_closedBall 0 r₂)
  obtain ⟨Mf, hMf⟩ := hKcpt.exists_bound_of_continuousOn hf_K
  refine (integrable_const (max Mf 0)).mono' ?_ ?_
  · rw [hμ_eq]; exact hf_open.aestronglyMeasurable (measurableSet_Ioo.prod measurableSet_ball)
  · rw [hμ_eq]
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_ball)] with ⟨s, x⟩ ⟨hs, _⟩
    by_cases hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) r₂
    · exact (hMf (s, x) ⟨⟨hs.1.le, hs.2.le⟩, hx⟩).trans (le_max_left _ _)
    · rw [h0 s x hx, norm_zero]; exact le_max_right _ _

/-- Helper: `Integrable` of `(if k < v then ‖∇ v‖^2 else 0) * φ^2` on `Ioo t_a t_b ×ˢ ball 0 R`. -/
lemma integrable_grad_trunc_cutoff {N : ℕ} {R k r₁ r₂ t_a t_b : ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {H v : ℝ → EuclideanSpace ℝ (Fin N) → ℝ} {ζ : ℝ → ℝ}
    (hv : IsClassicalParabolicDriftSolOn R b H v)
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr₂R : r₂ < R) (ht_a : 0 < t_a)
    (hζ_cont : Continuous ζ) (hζ_Icc : ∀ s, ζ s ∈ Icc (0 : ℝ) 1) :
    Integrable (fun z : ℝ × EuclideanSpace ℝ (Fin N) ↦
      (if k < v z.1 z.2 then ‖∇ (v z.1) z.2‖ ^ 2 else 0) *
        (ζ z.1 * caccioppoliSpatialCutoff r₁ r₂ z.2) ^ 2)
      ((volume.restrict (Ioo t_a t_b)).prod (volume.restrict (ball 0 R))) := by
  let E := EuclideanSpace ℝ (Fin N)
  let η := caccioppoliSpatialCutoff (N := N) r₁ r₂
  let μ_Q : Measure (ℝ × E) := (volume.restrict (Ioo t_a t_b)).prod (volume.restrict (ball 0 R))
  have : IsFiniteMeasure (volume.restrict (Ioo t_a t_b)) :=
    isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have : IsFiniteMeasure (volume.restrict (ball (0 : E) R)) :=
    isFiniteMeasure_restrict.mpr Metric.isBounded_ball.measure_lt_top.ne
  have hμ_eq : μ_Q = (volume : Measure (ℝ × E)).restrict (Ioo t_a t_b ×ˢ ball 0 R) := by
    change (volume.restrict (Ioo t_a t_b)).prod (volume.restrict (ball 0 R)) =
      (volume.prod volume).restrict (Ioo t_a t_b ×ˢ ball 0 R)
    exact Measure.prod_restrict _ _
  have hsub_0 : Ioo t_a t_b ⊆ Ioi 0 := fun s hs ↦ lt_trans ht_a hs.1
  have hK_cpt : IsCompact (Icc t_a t_b ×ˢ closedBall (0 : E) r₂) :=
    isCompact_Icc.prod (isCompact_closedBall 0 r₂)
  have hK_sub : Icc t_a t_b ×ˢ closedBall (0 : E) r₂ ⊆ Ioi 0 ×ˢ ball 0 R :=
    Set.prod_mono (fun s hs ↦ lt_of_lt_of_le ht_a hs.1) (closedBall_subset_ball hr₂R)
  obtain ⟨Mgv, hMgv⟩ := hK_cpt.exists_bound_of_continuousOn (hv.2.2.1.mono hK_sub)
  have hmv : AEStronglyMeasurable (fun z : ℝ × E ↦ v z.1 z.2) μ_Q := by
    rw [hμ_eq]
    exact (hv.1.mono (Set.prod_mono hsub_0 subset_rfl)).aestronglyMeasurable
      (measurableSet_Ioo.prod measurableSet_ball)
  have hmg : AEStronglyMeasurable (fun z : ℝ × E ↦ ‖∇ (v z.1) z.2‖ ^ 2 * (ζ z.1 * η z.2) ^ 2)
      μ_Q := by
    rw [hμ_eq]
    have hc1 : ContinuousOn (fun z : ℝ × E ↦ ‖∇ (v z.1) z.2‖ ^ 2) (Ioo t_a t_b ×ˢ ball 0 R) :=
      (hv.2.2.1.mono (Set.prod_mono hsub_0 subset_rfl)).norm.pow 2
    have hc2 : ContinuousOn (fun z : ℝ × E ↦ (ζ z.1 * η z.2) ^ 2) (Ioo t_a t_b ×ˢ ball 0 R) :=
      (((hζ_cont.comp continuous_fst).mul
        ((contDiff_caccioppoliSpatialCutoff _ _).continuous.comp
          continuous_snd)).pow 2).continuousOn
    exact (hc1.mul hc2).aestronglyMeasurable (measurableSet_Ioo.prod measurableSet_ball)
  have hm_ind : AEStronglyMeasurable (fun z : ℝ × E ↦
      (if k < v z.1 z.2 then ‖∇ (v z.1) z.2‖ ^ 2 else 0) * (ζ z.1 * η z.2) ^ 2) μ_Q :=
    (hmg.indicator₀ (nullMeasurableSet_lt (aemeasurable_const (b := k)) hmv.aemeasurable)).congr
      (Eventually.of_forall fun z ↦ by by_cases h : k < v z.1 z.2 <;> simp [h])
  refine (integrable_const ((max Mgv 0) ^ 2)).mono' hm_ind ?_
  change ∀ᵐ z ∂μ_Q, _
  rw [hμ_eq]
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_ball)] with ⟨s, x⟩ ⟨hs, _⟩
  by_cases hx : x ∈ closedBall (0 : E) r₂
  · have hgv_bd : ‖∇ (v s) x‖ ≤ max Mgv 0 :=
      (hMgv (s, x) ⟨⟨hs.1.le, hs.2.le⟩, hx⟩).trans (le_max_left _ _)
    have hφ2 : (ζ s * η x) ^ 2 ≤ 1 := by
      have ha := hζ_Icc s; have hb := caccioppoliSpatialCutoff_mem_Icc r₁ r₂ x
      have h1 : 0 ≤ ζ s * η x := mul_nonneg ha.1 hb.1
      have h2 : ζ s * η x ≤ 1 := by nlinarith [ha.1, ha.2, hb.1, hb.2]
      nlinarith
    split_ifs
    · rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      have hsqle : ‖∇ (v s) x‖ ^ 2 ≤ (max Mgv 0) ^ 2 := by gcongr
      nlinarith [sq_nonneg ‖∇ (v s) x‖, sq_nonneg (ζ s * η x)]
    · simp
  · have hη0 : caccioppoliSpatialCutoff r₁ r₂ x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦
      hx (tsupport_caccioppoliSpatialCutoff_subset_closedBall hr₁ hr₁₂ h)
    simp [hη0]

/-- Restricting an integral with a cutoff equal to `1` on `ball 0 r₁` gives a lower bound on
`ball 0 r₁`. -/
lemma setIntegral_ball_le_cutoff {N : ℕ} {r₁ r₂ R : ℝ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr₂R : r₂ < R) {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf_nn : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) R, 0 ≤ f x)
    (hf_int : IntegrableOn
      (fun x ↦ f x * (caccioppoliSpatialCutoff r₁ r₂ x) ^ 2) (ball 0 R) volume) :
    ∫ x in ball 0 r₁, f x ≤ ∫ x in ball 0 R, f x * (caccioppoliSpatialCutoff r₁ r₂ x) ^ 2 := by
  have hsub : ball (0 : EuclideanSpace ℝ (Fin N)) r₁ ⊆ ball 0 R :=
    ball_subset_ball (hr₁₂.le.trans hr₂R.le)
  have heq : ∫ x in ball 0 r₁, f x =
      ∫ x in ball 0 r₁, f x * (caccioppoliSpatialCutoff r₁ r₂ x) ^ 2 :=
    setIntegral_congr_fun measurableSet_ball fun x hx ↦ by
      rw [caccioppoliSpatialCutoff_eq_one hr₁ hr₁₂ (mem_ball_zero_iff.mp hx).le, one_pow, mul_one]
  rw [heq]
  refine setIntegral_mono_set hf_int ?_ (Eventually.of_forall hsub)
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  exact mul_nonneg (hf_nn x hx) (sq_nonneg _)

end ParabolicHelpers

end PDE
