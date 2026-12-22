module

public import PaperLib.Analysis.Convolution.Titchmarsh.InitialZero

import PaperLib.Analysis.Convolution.Titchmarsh.Phragmen
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.ContinuousMap.Weierstrass
import TauCeti.Analysis.Convolution.Basic
import TauCeti.Analysis.Convolution.Holder

/-!
# Mikusiński's Multiplier Theorem, Titchmarsh's Convolution Theorems, and Volterra Uniqueness

This module proves Mikusiński's `t`-multiplier bootstrap, Titchmarsh's finite-interval and
half-line causal convolution theorems on Mathlib's `MeasureTheory.posConvolution`, and the
associated Volterra uniqueness corollaries:

1. **Mikusiński's `t`-multiplier theorem and continuous product vanishing**: invariance of causal
   convolution vanishing on `[0, T]` under `s ↦ s * f s`, yielding `f u * g v = 0` for all
   `u, v ≥ 0` with `u + v ≤ T`.
2. **Titchmarsh's convolution theorems**: the finite-interval `L¹(0, T)` equivalence
   `posConvolution f g (mul ℝ ℝ) volume =ᵐ[...] 0 ↔ T ≤ initialZeroLen T f + initialZeroLen T g`
   and the half-line domain-of-integrity theorem on `(0, ∞)` for `L¹_loc([0, ∞))`.
3. **Volterra uniqueness**: homogeneous Volterra second-kind uniqueness via Bielecki's weighted
   norm (in arbitrary real normed spaces and scalar specialization) and smooth-kernel Volterra
   first-kind uniqueness for kernels with a nonvanishing right-hand jet at `0`.

## Main declarations

* `MeasureTheory.posConvolution_mul_id_left_eq_zero`
* `MeasureTheory.mul_eq_zero_of_posConvolution_eq_zero_of_continuousOn`
* `MeasureTheory.posConvolution_ae_eq_zero_Ioo_iff`
* `MeasureTheory.ae_eq_zero_or_ae_eq_zero_of_posConvolution_ae_eq_zero_Ioi`
* `MeasureTheory.posConvolution_ae_eq_zero_Ioi_iff`
* `MeasureTheory.eqOn_zero_of_smul_add_posConvolution_eq_zero`
* `MeasureTheory.eqOn_zero_of_mul_add_posConvolution_eq_zero`
* `MeasureTheory.ae_eq_zero_of_posConvolution_ae_eq_zero_of_contDiffOn`

## References

* Domingos Djinja, Sergei Silvestrov, Alex Behakanira Tumwesigye, *Volterra integral operators
  and general linear integral operators representing polynomial covariance type commutation
  relations on $L_p$ spaces*, arXiv:2305.13603 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace MeasureTheory

open Set Filter ContinuousLinearMap
open scoped Topology Convolution

/-! ### Mikusiński's `t`-Multiplier Theorem and Titchmarsh's Convolution Theorems -/

section MikusinskiAndTitchmarsh

private lemma indicator_Ioo_eq_zero_of_nonpos (T : ℝ) (f : ℝ → ℝ) :
    ∀ x ≤ 0, (Ioo 0 T).indicator f x = 0 :=
  fun _ hx ↦ indicator_of_notMem (fun h : _ ∈ Ioo 0 T ↦ hx.not_gt h.1) f

private def quadUnitIter : ℕ → ℝ
  | 0 => 0
  | n + 1 => (1 + quadUnitIter n ^ 2) / 2

private lemma quadUnitIter_nonneg (n : ℕ) : 0 ≤ quadUnitIter n := by
  induction n with
  | zero => exact le_rfl
  | succ m _ => change 0 ≤ (1 + quadUnitIter m ^ 2) / 2; positivity

private lemma quadUnitIter_le_one (n : ℕ) : quadUnitIter n ≤ 1 := by
  induction n with
  | zero => exact zero_le_one
  | succ m ihm => change (1 + quadUnitIter m ^ 2) / 2 ≤ 1; nlinarith [quadUnitIter_nonneg m, ihm]

private lemma tendsto_quadUnitIter : Tendsto quadUnitIter atTop (𝓝 1) := by
  have h_mono : Monotone quadUnitIter := monotone_nat_of_le_succ fun n ↦ by
    change quadUnitIter n ≤ (1 + quadUnitIter n ^ 2) / 2; linarith [sq_nonneg (1 - quadUnitIter n)]
  have h_bdd : BddAbove (range quadUnitIter) := by
    refine ⟨1, ?_⟩; rintro _ ⟨n, rfl⟩; exact quadUnitIter_le_one n
  have h_lim := tendsto_atTop_ciSup h_mono h_bdd
  have hL_eq := tendsto_nhds_unique (h_lim.comp (tendsto_add_atTop_nat 1))
    (((tendsto_const_nhds (x := (1 : ℝ))).add (h_lim.pow 2)).div_const 2)
  rwa [show iSup quadUnitIter = 1 by nlinarith] at h_lim

private lemma conv_four_reassoc {F G F₁ G₁ : ℝ → ℝ} {MG MG₁ : ℝ}
    (hF : Integrable F volume) (hG : Integrable G volume)
    (hF₁ : Integrable F₁ volume) (hG₁ : Integrable G₁ volume)
    (hbG : ∀ x, ‖G x‖ ≤ MG) (hbG₁ : ∀ x, ‖G₁ x‖ ≤ MG₁) :
    (F₁ ⋆[mul ℝ ℝ, volume] G) ⋆[mul ℝ ℝ, volume] (F ⋆[mul ℝ ℝ, volume] G₁) =
      (F₁ ⋆[mul ℝ ℝ, volume] G₁) ⋆[mul ℝ ℝ, volume] (F ⋆[mul ℝ ℝ, volume] G) := by
  have hassoc : ∀ x y z : ℝ, (mul ℝ ℝ) ((mul ℝ ℝ) x y) z = (mul ℝ ℝ) x ((mul ℝ ℝ) y z) := mul_assoc
  rw [convolution_assoc_of_integrable_of_ae_norm_le (mul ℝ ℝ) (mul ℝ ℝ) (mul ℝ ℝ) (mul ℝ ℝ) hassoc
      hF₁ hG (hF.integrable_convolution (mul ℝ ℝ) hG₁).aestronglyMeasurable
      (.of_forall fun x ↦ TauCeti.norm_integral_kernel_smul_sub_le hF (.of_forall fun _ ↦ hbG₁ _)),
    convolution_assoc_of_integrable_of_ae_norm_le (mul ℝ ℝ) (mul ℝ ℝ) (mul ℝ ℝ) (mul ℝ ℝ) hassoc
      hF₁ hG₁ (hF.integrable_convolution (mul ℝ ℝ) hG).aestronglyMeasurable
      (.of_forall fun x ↦ TauCeti.norm_integral_kernel_smul_sub_le hF (.of_forall fun _ ↦ hbG _)),
    ← convolution_assoc_of_integrable_of_ae_norm_le (mul ℝ ℝ) (mul ℝ ℝ) (mul ℝ ℝ) (mul ℝ ℝ) hassoc
      hG hF hG₁.aestronglyMeasurable (.of_forall hbG₁),
    convolution_symm (mul ℝ ℝ) flip_mul (f := G) (f' := F),
    convolution_symm (mul ℝ ℝ) flip_mul (f := F ⋆[mul ℝ ℝ, volume] G) (f' := G₁)]

private lemma posConvolution_mul_id_left_eq_zero_quadUnitIter (n : ℕ) {T : ℝ} (hT : 0 < T)
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T))
    (hfg : ∀ t ∈ Icc 0 T, posConvolution f g (mul ℝ ℝ) volume t = 0) :
    ∀ t ∈ Icc 0 (quadUnitIter n * T),
      posConvolution (fun s ↦ s * f s) g (mul ℝ ℝ) volume t = 0 := by
  induction n generalizing T f g with
  | zero => intro t ht; simp [le_antisymm (by simpa [quadUnitIter] using ht.2) ht.1]
  | succ m ihm =>
    let θ := quadUnitIter m
    have hθ0 : 0 ≤ θ := quadUnitIter_nonneg m; have hθ1 : θ ≤ 1 := quadUnitIter_le_one m
    have hθ_sq_le : θ ^ 2 ≤ θ := by nlinarith
    let f₁ : ℝ → ℝ := fun s ↦ s * f s; let g₁ : ℝ → ℝ := fun s ↦ s * g s
    have hf1_cont : ContinuousOn f₁ (Icc 0 T) := continuousOn_id.mul hf
    have hg1_cont : ContinuousOn g₁ (Icc 0 T) := continuousOn_id.mul hg
    have hf1_g : ∀ t ∈ Icc 0 (θ ^ 2 * T), posConvolution f₁ g (mul ℝ ℝ) volume t = 0 :=
      fun t ht ↦ ihm hT hf hg hfg t ⟨ht.1, ht.2.trans (mul_le_mul_of_nonneg_right hθ_sq_le hT.le)⟩
    have hf1_g1 : ∀ t ∈ Icc 0 (θ ^ 2 * T), posConvolution f₁ g₁ (mul ℝ ℝ) volume t = 0 := by
      rcases eq_or_lt_of_le hθ0 with hθ_zero | hθ_pos
      · intro t ht; simp [le_antisymm (ht.2.trans (by rw [← hθ_zero]; ring_nf; rfl)) ht.1]
      · intro t ht
        have hsub : Icc 0 (θ * T) ⊆ Icc 0 T :=
          Icc_subset_Icc_right (mul_le_of_le_one_left hT.le hθ1)
        have h_res := ihm (mul_pos hθ_pos hT) (hg.mono hsub) (hf1_cont.mono hsub)
          (fun u hu ↦ by rw [posConvolution_mul_comm]; exact ihm hT hf hg hfg u hu) t
          ⟨ht.1, by simpa only [sq, mul_assoc] using ht.2⟩
        rwa [posConvolution_mul_comm] at h_res
    obtain ⟨hF_int, _, _, _⟩ := integrable_and_bdd_indicator_Ioo_of_continuousOn hf
    obtain ⟨hG_int, _, _, hG_bdd⟩ := integrable_and_bdd_indicator_Ioo_of_continuousOn hg
    obtain ⟨hF1_int, _, _, _⟩ := integrable_and_bdd_indicator_Ioo_of_continuousOn hf1_cont
    obtain ⟨hG1_int, _, _, hG1_bdd⟩ := integrable_and_bdd_indicator_Ioo_of_continuousOn hg1_cont
    let H := (Ioo 0 T).indicator f₁ ⋆[mul ℝ ℝ, volume] (Ioo 0 T).indicator g
    let K := (Ioo 0 T).indicator f ⋆[mul ℝ ℝ, volume] (Ioo 0 T).indicator g₁
    have hH_cont : Continuous H :=
      continuous_convolution_mul_of_integrable_of_bdd hF1_int hG_int.aestronglyMeasurable hG_bdd
    have hK_cont : Continuous K :=
      continuous_convolution_mul_of_integrable_of_bdd hF_int hG1_int.aestronglyMeasurable hG1_bdd
    have hHK_sum : ∀ s ∈ Icc 0 T, H s + K s = 0 := fun s hs ↦ by
      dsimp only [H, K]
      rw [← posConvolution_mul_eq_convolution_indicator_Ioo f₁ g hs.1 hs.2,
        ← posConvolution_mul_eq_convolution_indicator_Ioo f g₁ hs.1 hs.2,
        posConvolution_mul_eq_intervalIntegral_of_nonneg f₁ g hs.1,
        posConvolution_mul_eq_intervalIntegral_of_nonneg f g₁ hs.1]
      have hi1 : IntervalIntegrable (fun u ↦ f₁ u * g (s - u)) volume 0 s :=
        ((hf1_cont.mono (Icc_subset_Icc_right hs.2)).mul (hg.comp
          (continuousOn_const.sub continuousOn_id) fun u hu ↦
            ⟨sub_nonneg.mpr hu.2, (sub_le_self s hu.1).trans hs.2⟩)).intervalIntegrable_of_Icc hs.1
      have hi2 : IntervalIntegrable (fun u ↦ f u * g₁ (s - u)) volume 0 s :=
        ((hf.mono (Icc_subset_Icc_right hs.2)).mul (hg1_cont.comp
          (continuousOn_const.sub continuousOn_id) fun u hu ↦
            ⟨sub_nonneg.mpr hu.2, (sub_le_self s hu.1).trans hs.2⟩)).intervalIntegrable_of_Icc hs.1
      rw [← intervalIntegral.integral_add hi1 hi2]
      have h_leib : ∫ u in (0 : ℝ)..s, (f₁ u * g (s - u) + f u * g₁ (s - u)) =
          s * posConvolution f g (mul ℝ ℝ) volume s := by
        rw [posConvolution_mul_eq_intervalIntegral_of_nonneg f g hs.1,
          ← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun u _ ↦ by dsimp only [f₁, g₁]; ring
      rw [h_leib, hfg s hs, mul_zero]
    let A := (1 + θ ^ 2) / 2 * T
    have hHH_zero : ∀ t ∈ Icc 0 (2 * A), posConvolution H H (mul ℝ ℝ) volume t = 0 := fun t ht ↦ by
      have ht_le : t ≤ (1 + θ ^ 2) * T := ht.2.trans_eq (by dsimp only [A]; ring)
      have hiH : IntervalIntegrable (fun s ↦ H (t - s) * H s) volume 0 t :=
        ((hH_cont.comp (continuous_const.sub continuous_id)).mul hH_cont).intervalIntegrable 0 t
      have hiK : IntervalIntegrable (fun s ↦ H (t - s) * K s) volume 0 t :=
        ((hH_cont.comp (continuous_const.sub continuous_id)).mul hK_cont).intervalIntegrable 0 t
      have h_sum_conv :
          posConvolution H H (mul ℝ ℝ) volume t + posConvolution H K (mul ℝ ℝ) volume t = 0 := by
        rw [posConvolution_mul_eq_intervalIntegral_swap_of_nonneg H H ht.1,
          posConvolution_mul_eq_intervalIntegral_swap_of_nonneg H K ht.1,
          ← intervalIntegral.integral_add hiH hiK]
        refine (intervalIntegral.integral_congr fun s hs_u ↦ ?_).trans
          intervalIntegral.integral_zero
        rw [uIcc_of_le ht.1] at hs_u
        rcases le_or_gt s T with hsT | hsT
        · linarith [congr_arg (H (t - s) * ·) (hHK_sum s ⟨hs_u.1, hsT⟩)]
        · have hts_mem : t - s ∈ Icc 0 (θ ^ 2 * T) := ⟨by linarith [hs_u.2], by linarith⟩
          have hH0 : H (t - s) = 0 := by
            dsimp only [H]
            rw [← posConvolution_mul_eq_convolution_indicator_Ioo f₁ g hts_mem.1
              (hts_mem.2.trans (mul_le_of_le_one_left hT.le (hθ_sq_le.trans hθ1)))]
            exact hf1_g (t - s) hts_mem
          rw [hH0, zero_mul, zero_mul, add_zero]
      have hHK_zero : posConvolution H K (mul ℝ ℝ) volume t = 0 := by
        rw [posConvolution_mul_eq_convolution_of_nonpos
            (fun _ hx ↦ convolution_mul_eq_zero_of_nonpos (indicator_Ioo_eq_zero_of_nonpos T f₁)
              (indicator_Ioo_eq_zero_of_nonpos T g) hx)
            (fun _ hx ↦ convolution_mul_eq_zero_of_nonpos (indicator_Ioo_eq_zero_of_nonpos T f)
              (indicator_Ioo_eq_zero_of_nonpos T g₁) hx),
          conv_four_reassoc hF_int hG_int hF1_int hG1_int hG_bdd hG1_bdd,
          ← posConvolution_mul_eq_convolution_of_nonpos
            (fun _ hx ↦ convolution_mul_eq_zero_of_nonpos (indicator_Ioo_eq_zero_of_nonpos T f₁)
              (indicator_Ioo_eq_zero_of_nonpos T g₁) hx)
            (fun _ hx ↦ convolution_mul_eq_zero_of_nonpos (indicator_Ioo_eq_zero_of_nonpos T f)
              (indicator_Ioo_eq_zero_of_nonpos T g) hx),
          posConvolution_mul_eq_intervalIntegral_swap_of_nonneg _ _ ht.1]
        refine (intervalIntegral.integral_congr fun u hu_u ↦ ?_).trans
          intervalIntegral.integral_zero
        rw [uIcc_of_le ht.1] at hu_u
        rcases le_or_gt u T with huT | huT
        · rw [← posConvolution_mul_eq_convolution_indicator_Ioo f g hu_u.1 huT,
            hfg u ⟨hu_u.1, huT⟩, mul_zero]
        · have htu_mem : t - u ∈ Icc 0 (θ ^ 2 * T) := ⟨by linarith [hu_u.2], by linarith⟩
          rw [← posConvolution_mul_eq_convolution_indicator_Ioo f₁ g₁ htu_mem.1
            (htu_mem.2.trans (mul_le_of_le_one_left hT.le (hθ_sq_le.trans hθ1))),
            hf1_g1 (t - u) htu_mem, zero_mul]
      linarith
    have hH_zero_A :=
      eqOn_zero_of_posConvolution_self_eq_zero (by positivity : 0 < A) hH_cont.continuousOn hHH_zero
    intro t ht; change t ∈ Icc 0 A at ht
    have hAT : A ≤ T := mul_le_of_le_one_left hT.le (by nlinarith : (1 + θ ^ 2) / 2 ≤ 1)
    rw [posConvolution_mul_eq_convolution_indicator_Ioo f₁ g ht.1 (ht.2.trans hAT)]
    exact hH_zero_A ht

/-- Mikusiński's `t`-multiplier theorem: if `0 ≤ T`, `f` and `g` are continuous on `[0, T]`, and
`posConvolution f g (mul ℝ ℝ) volume` vanishes on `[0, T]`, then
`posConvolution (fun s ↦ s * f s) g (mul ℝ ℝ) volume` also vanishes on `[0, T]`. -/
theorem posConvolution_mul_id_left_eq_zero {T : ℝ} (hT : 0 ≤ T) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T))
    (hfg : ∀ t ∈ Icc 0 T, posConvolution f g (mul ℝ ℝ) volume t = 0) :
    ∀ t ∈ Icc 0 T, posConvolution (fun s ↦ s * f s) g (mul ℝ ℝ) volume t = 0 := by
  rcases eq_or_lt_of_le hT with rfl | hT_pos; · intro t ht; simp [le_antisymm ht.2 ht.1]
  have h_lim : Tendsto (fun n ↦ quadUnitIter n * T) atTop (𝓝 T) := by
    simpa only [one_mul] using tendsto_quadUnitIter.mul_const T
  refine EqOn.of_subset_closure (fun t ht ↦ ?_)
    (continuousOn_posConvolution_Icc (continuousOn_id.mul hf) hg)
    continuousOn_const Ico_subset_Icc_self (by rw [closure_Ico hT_pos.ne])
  obtain ⟨n, hn⟩ := (h_lim.eventually (Ioi_mem_nhds ht.2)).exists
  exact posConvolution_mul_id_left_eq_zero_quadUnitIter n hT_pos hf hg hfg t ⟨ht.1, hn.le⟩

private lemma eqOn_zero_of_forall_poly_intervalIntegral_eq_zero {t : ℝ} (ht : 0 < t)
    {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 t))
    (h_poly : ∀ P : Polynomial ℝ, ∫ s in (0 : ℝ)..t, P.eval s * φ s = 0) :
    EqOn φ 0 (Icc 0 t) := by
  have h_sq_zero : ∫ s in (0 : ℝ)..t, φ s ^ 2 = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
      (intervalIntegral.integral_nonneg ht.le fun s _ ↦ sq_nonneg (φ s))
    rw [zero_add]; set C := ∫ s in (0 : ℝ)..t, |φ s|; set δ := ε / (C + 1)
    have hC_nn : 0 ≤ C := intervalIntegral.integral_nonneg ht.le fun _ _ ↦ abs_nonneg _
    have hδ_pos : 0 < δ := div_pos hε (by linarith)
    obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn 0 t φ hφ δ hδ_pos
    have h_sub_eq : ∫ s in (0 : ℝ)..t, φ s ^ 2 = ∫ s in (0 : ℝ)..t, (φ s - P.eval s) * φ s := by
      have hdiff := intervalIntegral.integral_sub
        ((hφ.pow 2).intervalIntegrable_of_Icc (μ := volume) ht.le)
        ((P.continuousOn.mul hφ).intervalIntegrable_of_Icc (μ := volume) ht.le)
      simp only [Pi.pow_apply, Pi.mul_apply] at hdiff; rw [h_poly P, sub_zero] at hdiff
      exact hdiff.symm.trans (intervalIntegral.integral_congr fun _ _ ↦ by ring)
    rw [h_sub_eq, intervalIntegral.integral_of_le ht.le]
    refine (setIntegral_mono_on
      ((((hφ.sub P.continuousOn).mul hφ).integrableOn_Icc (μ := volume)).mono_set
        Ioc_subset_Icc_self)
      (((hφ.norm.const_mul δ).integrableOn_Icc (μ := volume)).mono_set Ioc_subset_Icc_self)
      measurableSet_Ioc fun s hs ↦ ?_).trans ?_
    · have h1 : (φ s - P.eval s) * φ s ≤ |P.eval s - φ s| * |φ s| := by
        simpa only [abs_mul, abs_sub_comm] using le_abs_self ((φ s - P.eval s) * φ s)
      exact h1.trans (mul_le_mul_of_nonneg_right (hP s ⟨hs.1.le, hs.2⟩).le (abs_nonneg _))
    · rw [integral_const_mul, ← intervalIntegral.integral_of_le ht.le]
      exact (mul_le_mul_of_nonneg_left (by linarith : C ≤ C + 1) hδ_pos.le).trans_eq
        (div_mul_cancel₀ ε (by linarith))
  rw [intervalIntegral.integral_of_le ht.le, ← integral_Icc_eq_integral_Ioc] at h_sq_zero
  have h_ae_sq := (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun s ↦ sq_nonneg (φ s))
    ((hφ.pow 2).integrableOn_Icc (μ := volume))).mp h_sq_zero
  exact fun s hs ↦ sq_eq_zero_iff.mp
    (Measure.eqOn_Icc_of_ae_eq volume ht.ne h_ae_sq (hφ.pow 2) continuousOn_const hs)

/-- Continuous finite-interval Titchmarsh product vanishing: if `0 < T`, `f` and `g` are
continuous on `[0, T]`, and `posConvolution f g (mul ℝ ℝ) volume` vanishes on `[0, T]`, then
`f u * g v = 0` for all `u, v ≥ 0` satisfying `u + v ≤ T`. -/
theorem mul_eq_zero_of_posConvolution_eq_zero_of_continuousOn {T : ℝ} (hT : 0 < T) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T))
    (hfg : ∀ t ∈ Icc 0 T, posConvolution f g (mul ℝ ℝ) volume t = 0)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v ≤ T) : f u * g v = 0 := by
  have h_pow : ∀ k : ℕ, ∀ t ∈ Icc 0 T,
      posConvolution (fun s ↦ s ^ k * f s) g (mul ℝ ℝ) volume t = 0 := fun k ↦ by
    induction k with
    | zero => intro t ht; simpa only [pow_zero, one_mul] using hfg t ht
    | succ m ihm =>
      have h_step := posConvolution_mul_id_left_eq_zero hT.le ((continuousOn_id.pow m).mul hf) hg
        ihm
      intro t ht
      have h_eq : (fun s ↦ s ^ (m + 1) * f s) = fun s ↦ s * (s ^ m * f s) := funext fun _ ↦ by ring
      rw [h_eq]; exact h_step t ht
  have h_pos_sum : ∀ t ∈ Ioo 0 T, ∀ s ∈ Icc 0 t, f s * g (t - s) = 0 := fun t ht ↦ by
    let φ : ℝ → ℝ := fun s ↦ f s * g (t - s)
    have hφ_cont : ContinuousOn φ (Icc 0 t) := (hf.mono (Icc_subset_Icc_right ht.2.le)).mul
      (hg.comp (continuousOn_const.sub continuousOn_id)
        fun s hs ↦ ⟨sub_nonneg.mpr hs.2, (sub_le_self t hs.1).trans ht.2.le⟩)
    refine eqOn_zero_of_forall_poly_intervalIntegral_eq_zero ht.1 hφ_cont fun P ↦ ?_
    simp_rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    have h_int : ∀ i ∈ Finset.range (P.natDegree + 1),
        IntervalIntegrable (fun s ↦ P.coeff i * s ^ i * φ s) volume 0 t := fun _ _ ↦
      (((Continuous.continuousOn (by fun_prop)).mul hφ_cont).intervalIntegrable_of_Icc ht.1.le)
    rw [intervalIntegral.integral_finsetSum h_int]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hk0 := h_pow i t ⟨ht.1.le, ht.2.le⟩
    rw [posConvolution_mul_eq_intervalIntegral_of_nonneg _ _ ht.1.le] at hk0
    have h_mom : ∫ s in (0 : ℝ)..t, s ^ i * φ s = 0 := by simpa only [φ, mul_assoc] using hk0
    simp_rw [mul_assoc (P.coeff i), intervalIntegral.integral_const_mul, h_mom, mul_zero]
  let r : ℕ → ℝ := fun n ↦ (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)
  have hr_lim : Tendsto r atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
  have hr_mem : ∀ n, r n ∈ Ioo 0 1 := fun n ↦
    ⟨by positivity, div_lt_self zero_lt_one (by push_cast; linarith)⟩
  let uSeq : ℕ → ℝ := fun n ↦ (1 - r n) * u
  let vSeq : ℕ → ℝ := fun n ↦ (1 - r n) * v + r n * (T / 2)
  have h_bounds : ∀ n, 0 ≤ uSeq n ∧ 0 ≤ vSeq n ∧ 0 < uSeq n + vSeq n ∧ uSeq n + vSeq n < T := by
    intro n; obtain ⟨hr0, hr1⟩ := hr_mem n
    have h1 : 0 ≤ (1 - r n) * u := mul_nonneg (by linarith) hu
    have h2 : 0 ≤ (1 - r n) * v := mul_nonneg (by linarith) hv
    have h3 : 0 < r n * (T / 2) := by positivity
    refine ⟨h1, by dsimp only [vSeq]; linarith, by dsimp only [uSeq, vSeq]; linarith, ?_⟩
    dsimp only [uSeq, vSeq]; nlinarith
  have h_seq : ∀ n : ℕ, f (uSeq n) * g (vSeq n) = 0 := fun n ↦ by
    obtain ⟨hu0, hv0, hpos, hlt⟩ := h_bounds n
    simpa only [add_sub_cancel_left] using
      h_pos_sum (uSeq n + vSeq n) ⟨hpos, hlt⟩ (uSeq n) ⟨hu0, by linarith⟩
  have h1_lim : Tendsto (fun n ↦ 1 - r n) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hr_lim
  have hu_arg : Tendsto uSeq atTop (𝓝[Icc 0 T] u) := tendsto_nhdsWithin_iff.mpr
    ⟨by simpa only [one_mul] using h1_lim.mul_const u,
      .of_forall fun n ↦ ⟨(h_bounds n).1, by linarith [(h_bounds n).2.1, (h_bounds n).2.2.2]⟩⟩
  have hv_arg : Tendsto vSeq atTop (𝓝[Icc 0 T] v) := tendsto_nhdsWithin_iff.mpr
    ⟨by simpa using (h1_lim.mul_const v).add (hr_lim.mul_const (T / 2)),
      .of_forall fun n ↦ ⟨(h_bounds n).2.1, by linarith [(h_bounds n).1, (h_bounds n).2.2.2]⟩⟩
  exact tendsto_nhds_unique (((hf u ⟨hu, by linarith⟩).tendsto.comp hu_arg).mul
    ((hg v ⟨hv, by linarith⟩).tendsto.comp hv_arg))
    (tendsto_const_nhds.congr fun n ↦ (h_seq n).symm)

private lemma primitive_eq_conv_indicator_one {T : ℝ} {A : ℝ → ℝ}
    (hA_supp : ∀ s ∉ Ioo 0 T, A s = 0) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∫ s in (0 : ℝ)..t, A s = ((Ioo 0 T).indicator (fun _ ↦ 1) ⋆[mul ℝ ℝ, volume] A) t := by
  rw [← convolution_symm (mul ℝ ℝ) flip_mul, convolution_def,
    intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo,
    ← integral_indicator measurableSet_Ioo]
  congr 1 with s; simp only [mul_apply']
  by_cases hs : s ∈ Ioo 0 t
  · have hts : t - s ∈ Ioo 0 T := ⟨sub_pos.mpr hs.2, (sub_lt_self t hs.1).trans_le ht.2⟩
    rw [indicator_of_mem hs, indicator_of_mem hts, mul_one]
  · rw [indicator_of_notMem hs]; by_cases hsT : s ∈ Ioo 0 T
    · rw [indicator_of_notMem (fun hts : t - s ∈ Ioo 0 T ↦ hs ⟨hsT.1, by linarith [hts.1]⟩),
        mul_zero]
    · rw [hA_supp s hsT, zero_mul]

private lemma ae_eq_zero_Ioo_of_primitive_eq_zero {T a : ℝ} {f : ℝ → ℝ}
    (ha : a ≤ T) (hf : IntegrableOn f (Ioo 0 T))
    (hF : ∀ t ∈ Ioo 0 a, ∫ s in (0 : ℝ)..t, (Ioo 0 T).indicator f s = 0) :
    f =ᵐ[volume.restrict (Ioo 0 a)] 0 := by
  have hA_loc := ((integrable_indicator_iff measurableSet_Ioo).mpr hf).locallyIntegrable
  filter_upwards [ae_restrict_of_ae (LocallyIntegrable.ae_hasDerivAt_integral hA_loc),
    ae_restrict_mem measurableSet_Ioo] with x hderiv hx
  have h_ev : (fun y ↦ ∫ s in (0 : ℝ)..y, (Ioo 0 T).indicator f s) =ᶠ[𝓝 x] 0 := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy; exact hF y hy
  have hAx : (Ioo 0 T).indicator f x = 0 :=
    (hderiv 0).unique ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq h_ev)
  have hxT : x ∈ Ioo 0 T := ⟨hx.1, hx.2.trans_le ha⟩
  rw [indicator_of_mem hxT] at hAx; exact hAx

private lemma continuousOn_and_posConv_primitives_eq_zero {T : ℝ} {f g : ℝ → ℝ}
    (hf : IntegrableOn f (Ioo 0 T)) (hg : IntegrableOn g (Ioo 0 T))
    (h_ae : posConvolution f g (mul ℝ ℝ) volume =ᵐ[volume.restrict (Ioo 0 T)] 0) :
    let F : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, (Ioo 0 T).indicator f s
    let G : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, (Ioo 0 T).indicator g s
    ContinuousOn F (Icc 0 T) ∧ ContinuousOn G (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, posConvolution F G (mul ℝ ℝ) volume t = 0 := by
  intro F G
  let A := (Ioo 0 T).indicator f
  let B := (Ioo 0 T).indicator g
  let J := (Ioo 0 T).indicator (fun _ ↦ (1 : ℝ))
  have hA_int : Integrable A volume := (integrable_indicator_iff measurableSet_Ioo).mpr hf
  have hB_int : Integrable B volume := (integrable_indicator_iff measurableSet_Ioo).mpr hg
  have hJ_int : Integrable J volume := (integrable_indicator_iff measurableSet_Ioo).mpr
    (integrableOn_const (hs := measure_Ioo_lt_top.ne))
  have hJ_bdd : ∀ x, ‖J x‖ ≤ 1 := fun x ↦ by by_cases hx : x ∈ Ioo 0 T <;> simp [J, hx]
  have hJA : ∀ t ∈ Icc 0 T, F t = (J ⋆[mul ℝ ℝ, volume] A) t := fun t ht ↦
    primitive_eq_conv_indicator_one (fun s hs ↦ indicator_of_notMem hs f) ht
  have hJB : ∀ t ∈ Icc 0 T, G t = (J ⋆[mul ℝ ℝ, volume] B) t := fun t ht ↦
    primitive_eq_conv_indicator_one (fun s hs ↦ indicator_of_notMem hs g) ht
  refine ⟨(continuous_convolution_mul_of_integrable_of_bdd hA_int hJ_int.aestronglyMeasurable
      hJ_bdd).continuousOn.congr fun t ht ↦ (hJA t ht).trans
        (by rw [convolution_symm (mul ℝ ℝ) flip_mul]),
    (continuous_convolution_mul_of_integrable_of_bdd hB_int hJ_int.aestronglyMeasurable
      hJ_bdd).continuousOn.congr fun t ht ↦ (hJB t ht).trans
        (by rw [convolution_symm (mul ℝ ℝ) flip_mul]), fun t ht ↦ ?_⟩
  have h_eq : posConvolution F G (mul ℝ ℝ) volume t =
      ((J ⋆[mul ℝ ℝ, volume] A) ⋆[mul ℝ ℝ, volume] (J ⋆[mul ℝ ℝ, volume] B)) t := by
    rw [← posConvolution_mul_eq_convolution_of_nonpos
        (fun _ hx ↦ convolution_mul_eq_zero_of_nonpos (indicator_Ioo_eq_zero_of_nonpos T _)
          (indicator_Ioo_eq_zero_of_nonpos T f) hx)
        (fun _ hx ↦ convolution_mul_eq_zero_of_nonpos (indicator_Ioo_eq_zero_of_nonpos T _)
          (indicator_Ioo_eq_zero_of_nonpos T g) hx)]
    rcases eq_or_lt_of_le ht.1 with rfl | hpos; · simp
    rw [posConvolution_mul_apply_of_pos _ _ hpos, posConvolution_mul_apply_of_pos _ _ hpos]
    refine intervalIntegral.integral_congr fun s hs_u ↦ ?_; rw [uIcc_of_le hpos.le] at hs_u
    rw [hJA s ⟨hs_u.1, hs_u.2.trans ht.2⟩,
      hJB (t - s) ⟨sub_nonneg.mpr hs_u.2, (sub_le_self t hs_u.1).trans ht.2⟩]
  have hJB_bdd : ∀ x, ‖(J ⋆[mul ℝ ℝ, volume] B) x‖ ≤ (∫ u, ‖B u‖) * 1 := fun x ↦ by
    rw [convolution_symm (mul ℝ ℝ) flip_mul]
    exact TauCeti.norm_integral_kernel_smul_sub_le hB_int (.of_forall fun _ ↦ hJ_bdd _)
  have h_assoc : (J ⋆[mul ℝ ℝ, volume] A) ⋆[mul ℝ ℝ, volume] (J ⋆[mul ℝ ℝ, volume] B) =
      J ⋆[mul ℝ ℝ, volume] (J ⋆[mul ℝ ℝ, volume] (A ⋆[mul ℝ ℝ, volume] B)) := by
    have hassoc : ∀ x y z : ℝ, (mul ℝ ℝ) ((mul ℝ ℝ) x y) z = (mul ℝ ℝ) x ((mul ℝ ℝ) y z) :=
      mul_assoc
    rw [convolution_assoc_of_integrable_of_ae_norm_le (mul ℝ ℝ) (mul ℝ ℝ) (mul ℝ ℝ) (mul ℝ ℝ)
      hassoc hJ_int hA_int (hJ_int.integrable_convolution (mul ℝ ℝ) hB_int).aestronglyMeasurable
      (.of_forall hJB_bdd)]; congr 1
    rw [convolution_symm (mul ℝ ℝ) flip_mul (f := J) (f' := B),
      ← convolution_assoc_of_integrable_of_ae_norm_le (mul ℝ ℝ) (mul ℝ ℝ) (mul ℝ ℝ) (mul ℝ ℝ)
        hassoc hA_int hB_int hJ_int.aestronglyMeasurable (.of_forall hJ_bdd),
      convolution_symm (mul ℝ ℝ) flip_mul (f := A ⋆[mul ℝ ℝ, volume] B) (f' := J)]
  have h_AB_ioo : ∀ᵐ u ∂volume, u ∈ Ioo 0 T → (A ⋆[mul ℝ ℝ, volume] B) u = 0 := by
    rw [← ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [h_ae, ae_restrict_mem measurableSet_Ioo] with u hu hu_mem
    rwa [← posConvolution_mul_eq_convolution_indicator_Ioo f g hu_mem.1.le hu_mem.2.le]
  have h_inner : ∀ s ≤ T, (J ⋆[mul ℝ ℝ, volume] (A ⋆[mul ℝ ℝ, volume] B)) s = 0 := fun s hsT ↦ by
    rw [← convolution_symm (mul ℝ ℝ) flip_mul, convolution_def]; refine integral_eq_zero_of_ae ?_
    filter_upwards [h_AB_ioo] with u hu; simp only [mul_apply', J, Pi.zero_apply]
    rcases le_or_gt u 0 with hu0 | hu0
    · rw [convolution_mul_eq_zero_of_nonpos (indicator_Ioo_eq_zero_of_nonpos T f)
        (indicator_Ioo_eq_zero_of_nonpos T g) hu0, zero_mul]
    · by_cases hsu : s - u ∈ Ioo 0 T
      · rw [hu ⟨hu0, by linarith [hsu.1]⟩, zero_mul]
      · rw [indicator_of_notMem hsu, mul_zero]
  rw [h_eq, h_assoc, ← convolution_symm (mul ℝ ℝ) flip_mul, convolution_def]
  refine integral_eq_zero_of_ae (.of_forall fun s ↦ ?_)
  simp only [mul_apply', J, Pi.zero_apply]
  by_cases hts : t - s ∈ Ioo 0 T
  · rw [h_inner s (by linarith [hts.1, ht.2]), zero_mul]
  · rw [indicator_of_notMem hts, mul_zero]

/-- **Titchmarsh's finite-interval convolution theorem**: for `0 < T` and `f, g ∈ L¹(0, T)`,
`posConvolution f g (mul ℝ ℝ) volume` vanishes almost everywhere on `(0, T)` if and only if
`T ≤ initialZeroLen T f + initialZeroLen T g`. -/
theorem posConvolution_ae_eq_zero_Ioo_iff {T : ℝ} (hT : 0 < T) {f g : ℝ → ℝ}
    (hf : IntegrableOn f (Ioo 0 T)) (hg : IntegrableOn g (Ioo 0 T)) :
    posConvolution f g (mul ℝ ℝ) volume =ᵐ[volume.restrict (Ioo 0 T)] 0 ↔
      T ≤ initialZeroLen T f + initialZeroLen T g := by
  refine ⟨fun h_ae ↦ ?_, fun h_sum ↦ ?_⟩
  · let F : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, (Ioo 0 T).indicator f s
    let G : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, (Ioo 0 T).indicator g s
    obtain ⟨hF_cont, hG_cont, hFG_zero⟩ := continuousOn_and_posConv_primitives_eq_zero hf hg h_ae
    set S := {u : ℝ | u ∈ Icc 0 T ∧ F u ≠ 0}
    by_cases hS : S.Nonempty
    · set a := sInf S
      have hS_bdd : BddBelow S := ⟨0, fun _ hu ↦ hu.1.1⟩
      have ha0 : 0 ≤ a := le_csInf hS fun _ hu ↦ hu.1.1
      have ha_le : a ≤ T := (csInf_le hS_bdd hS.some_mem).trans hS.some_mem.1.2
      have ha_len : a ≤ initialZeroLen T f := (le_initialZeroLen_iff ha_le).mpr
        (ae_eq_zero_Ioo_of_primitive_eq_zero ha_le hf fun u hu ↦ by
          by_contra hne; exact hu.2.not_ge (csInf_le hS_bdd ⟨⟨hu.1.le, hu.2.le.trans ha_le⟩, hne⟩))
      have hb_le : T - a ≤ T := sub_le_self T ha0
      have hb_len : T - a ≤ initialZeroLen T g := (le_initialZeroLen_iff hb_le).mpr
        (ae_eq_zero_Ioo_of_primitive_eq_zero hb_le hg fun v hv ↦ by
          obtain ⟨u, huS, _⟩ := exists_lt_of_csInf_lt hS (by linarith [hv.2] : sInf S < T - v)
          exact (mul_eq_zero.mp (mul_eq_zero_of_posConvolution_eq_zero_of_continuousOn hT
            hF_cont hG_cont hFG_zero huS.1.1 hv.1.le (by linarith))).resolve_left huS.2)
      linarith
    · have hf_len : T ≤ initialZeroLen T f := (le_initialZeroLen_iff le_rfl).mpr
        (ae_eq_zero_Ioo_of_primitive_eq_zero le_rfl hf fun u hu ↦ by
          by_contra hne; exact hS ⟨u, ⟨hu.1.le, hu.2.le⟩, hne⟩)
      linarith [initialZeroLen_nonneg T g]
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    exact posConvolution_mul_eq_zero_of_le_add_initialZeroLen (hτ.2.le.trans h_sum)

/-- **Half-line Titchmarsh domain-of-integrity theorem**: if `f` and `g` are locally integrable on
`[0, ∞)` and `posConvolution f g (mul ℝ ℝ) volume` vanishes almost everywhere on `(0, ∞)`, then
`f` or `g` vanishes almost everywhere on `(0, ∞)`. -/
theorem ae_eq_zero_or_ae_eq_zero_of_posConvolution_ae_eq_zero_Ioi {f g : ℝ → ℝ}
    (hf : LocallyIntegrableOn f (Ici 0) volume) (hg : LocallyIntegrableOn g (Ici 0) volume)
    (hconv : posConvolution f g (mul ℝ ℝ) volume =ᵐ[volume.restrict (Ioi 0)] 0) :
    f =ᵐ[volume.restrict (Ioi 0)] 0 ∨ g =ᵐ[volume.restrict (Ioi 0)] 0 := by
  by_contra! hnot; obtain ⟨hf_ne, hg_ne⟩ := hnot
  have h_union : (Ioi (0 : ℝ)) = ⋃ n : ℕ, Ioo 0 ((n : ℝ) + 1) := by
    ext x; simp only [mem_Ioi, mem_iUnion, mem_Ioo]
    refine ⟨fun hx ↦ ?_, fun ⟨_, hx, _⟩ ↦ hx⟩
    obtain ⟨n, hn⟩ := exists_nat_gt x; exact ⟨n, hx, hn.trans (by linarith)⟩
  have h_ex : ∀ {u : ℝ → ℝ}, ¬ u =ᵐ[volume.restrict (Ioi 0)] 0 →
      ∃ N : ℕ, ¬ u =ᵐ[volume.restrict (Ioo 0 ((N : ℝ) + 1))] 0 := fun hu ↦ by
    by_contra! hall; exact hu (by rw [EventuallyEq, h_union, ae_restrict_iUnion_iff]; exact hall)
  obtain ⟨N₁, hN₁⟩ := h_ex hf_ne; obtain ⟨N₂, hN₂⟩ := h_ex hg_ne
  let T₁ := (N₁ : ℝ) + 1; let T₂ := (N₂ : ℝ) + 1; let T := T₁ + T₂
  have h_titch := (posConvolution_ae_eq_zero_Ioo_iff (by positivity : 0 < T)
    ((hf.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc).mono_set
      Ioo_subset_Icc_self)
    ((hg.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc).mono_set
      Ioo_subset_Icc_self)).mp (ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self hconv)
  have h_lt₁ : initialZeroLen T f < T₁ := by
    by_contra! hge
    exact hN₁ ((le_initialZeroLen_iff (le_add_of_nonneg_right (by positivity) : T₁ ≤ T)).mp hge)
  have h_lt₂ : initialZeroLen T g < T₂ := by
    by_contra! hge
    exact hN₂ ((le_initialZeroLen_iff (le_add_of_nonneg_left (by positivity) : T₂ ≤ T)).mp hge)
  dsimp only [T] at h_titch; linarith

/-- Equivalence form of the half-line Titchmarsh theorem for `f, g ∈ L¹_loc([0, ∞))`. -/
theorem posConvolution_ae_eq_zero_Ioi_iff {f g : ℝ → ℝ}
    (hf : LocallyIntegrableOn f (Ici 0) volume) (hg : LocallyIntegrableOn g (Ici 0) volume) :
    posConvolution f g (mul ℝ ℝ) volume =ᵐ[volume.restrict (Ioi 0)] 0 ↔
      f =ᵐ[volume.restrict (Ioi 0)] 0 ∨ g =ᵐ[volume.restrict (Ioi 0)] 0 := by
  refine ⟨ae_eq_zero_or_ae_eq_zero_of_posConvolution_ae_eq_zero_Ioi hf hg, ?_⟩
  have h_left : ∀ u v : ℝ → ℝ, u =ᵐ[volume.restrict (Ioi 0)] 0 →
      posConvolution u v (mul ℝ ℝ) volume =ᵐ[volume.restrict (Ioi 0)] 0 := fun u v hu ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hT := (initialZeroLen_eq_self_iff hx.le u).mpr
      (ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self hu)
    exact posConvolution_mul_eq_zero_of_le_add_initialZeroLen (T := x)
      (by linarith [initialZeroLen_nonneg x v])
  rintro (hf0 | hg0); · exact h_left f g hf0
  rw [posConvolution_mul_comm]; exact h_left g f hg0

end MikusinskiAndTitchmarsh

/-! ### Volterra Second-Kind and Smooth-Kernel Uniqueness -/

section VolterraUniqueness

/-- Homogeneous Volterra second-kind uniqueness via Bielecki's exponentially weighted norm: for a
real normed space `E`, `0 ≤ T`, `c ≠ 0`, scalar kernel `K` continuous on `[0, T]`, and `u : ℝ → E`
continuous on `[0, T]`, if `c • u t + posConvolution K u (lsmul ℝ ℝ) volume t = 0` on `[0, T]`,
then `u` vanishes on `[0, T]`. -/
theorem eqOn_zero_of_smul_add_posConvolution_eq_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {T c : ℝ} {K : ℝ → ℝ} {u : ℝ → E}
    (hT : 0 ≤ T) (hc : c ≠ 0) (hK : ContinuousOn K (Icc 0 T)) (hu : ContinuousOn u (Icc 0 T))
    (heq : ∀ t ∈ Icc 0 T, c • u t + posConvolution K u (lsmul ℝ ℝ) volume t = 0) :
    EqOn u 0 (Icc 0 T) := by
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hK
  set M := max M₀ 0 / |c|
  have hM_nn : 0 ≤ M := div_nonneg (le_max_right M₀ 0) (abs_nonneg c)
  have h_gronwall : ∀ t ∈ Icc 0 T, ‖u t‖ ≤ M * ∫ s in (0 : ℝ)..t, ‖u s‖ := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · have h0 := heq 0 ⟨le_rfl, hT⟩
      rw [posConvolution_zero, add_zero, smul_eq_zero] at h0; simp [h0.resolve_left hc]
    · have h_norm : |c| * ‖u t‖ = ‖posConvolution K u (lsmul ℝ ℝ) volume t‖ := by
        rw [← Real.norm_eq_abs, ← norm_smul, eq_neg_of_add_eq_zero_left (heq t ht), norm_neg]
      suffices h_mul : |c| * ‖u t‖ ≤ max M₀ 0 * ∫ s in (0 : ℝ)..t, ‖u s‖ by
        simp only [M, div_mul_eq_mul_div]; exact (le_div_iff₀ (abs_pos.mpr hc)).mpr (by linarith)
      have h_swap : posConvolution K u (lsmul ℝ ℝ) volume t =
          ∫ s in (0 : ℝ)..t, K (t - s) • u s := by
        rw [posConvolution_apply_of_pos _ _ _ _ ht_pos]
        simpa only [lsmul_apply, sub_self, sub_zero, sub_sub_cancel] using
          (intervalIntegral.integral_comp_sub_left
            (fun s ↦ K s • u (t - s)) t (a := 0) (b := t)).symm
      rw [h_norm, h_swap, intervalIntegral.integral_of_le ht.1,
        intervalIntegral.integral_of_le ht.1, ← integral_const_mul]
      have hKu_cont : ContinuousOn (fun s ↦ K (t - s) • u s) (Icc 0 t) :=
        (hK.comp (continuousOn_const.sub continuousOn_id)
          fun s (hs : s ∈ Icc 0 t) ↦ ⟨sub_nonneg.mpr hs.2, (sub_le_self t hs.1).trans ht.2⟩).smul
          (hu.mono (Icc_subset_Icc_right ht.2))
      refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on
        ((hKu_cont.norm.integrableOn_Icc (μ := volume)).mono_set Ioc_subset_Icc_self)
        ((((hu.mono (Icc_subset_Icc_right ht.2)).norm.const_mul (max M₀ 0))
          |>.integrableOn_Icc (μ := volume)).mono_set Ioc_subset_Icc_self)
        measurableSet_Ioc fun s hs ↦ ?_)
      rw [norm_smul]; exact mul_le_mul_of_nonneg_right
        ((hM₀ (t - s) ⟨sub_nonneg.mpr hs.2, (sub_le_self t hs.1.le).trans ht.2⟩).trans
          (le_max_left M₀ 0)) (norm_nonneg _)
  set γ := M + 1; have hγ_pos : 0 < γ := by linarith
  let w : ℝ → ℝ := fun t ↦ Real.exp (-(γ * t)) * ‖u t‖
  have hw_cont : ContinuousOn w (Icc 0 T) := (Continuous.continuousOn (by fun_prop)).mul hu.norm
  obtain ⟨t₀, ht₀_mem, ht₀_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hT⟩ hw_cont
  have hw_t₀_le : w t₀ ≤ M / γ * w t₀ := by
    have h1 := mul_le_mul_of_nonneg_left (h_gronwall t₀ ht₀_mem) (Real.exp_pos (-(γ * t₀))).le
    have h2 : ∫ s in (0 : ℝ)..t₀, ‖u s‖ ≤ w t₀ * ∫ s in (0 : ℝ)..t₀, Real.exp (γ * s) := by
      rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le ht₀_mem.1,
        intervalIntegral.integral_of_le ht₀_mem.1]
      refine setIntegral_mono_on
        (((hu.mono (Icc_subset_Icc_right ht₀_mem.2)).norm.integrableOn_Icc (μ := volume)).mono_set
          Ioc_subset_Icc_self)
        (((Continuous.continuousOn (by fun_prop)).integrableOn_Icc (μ := volume)).mono_set
          Ioc_subset_Icc_self) measurableSet_Ioc fun s hs ↦ ?_
      have h_id : ‖u s‖ = Real.exp (γ * s) * w s := by
        simp only [w, ← mul_assoc, ← Real.exp_add]; ring_nf; simp
      have hs_le : w s ≤ w t₀ := ht₀_max ⟨hs.1.le, hs.2.trans ht₀_mem.2⟩
      rw [h_id, mul_comm (w t₀)]; exact mul_le_mul_of_nonneg_left hs_le (Real.exp_pos _).le
    have h3 : ∫ s in (0 : ℝ)..t₀, Real.exp (γ * s) ≤ Real.exp (γ * t₀) / γ := by
      have h_ad : ∀ s ∈ uIcc 0 t₀,
          HasDerivAt (fun x ↦ Real.exp (γ * x) / γ) (Real.exp (γ * s)) s := fun s _ ↦ by
        simpa only [id_eq, mul_one, mul_div_cancel_right₀ _ hγ_pos.ne'] using
          (((hasDerivAt_id s).const_mul γ).exp).div_const γ
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h_ad
        ((Continuous.continuousOn (by fun_prop)).intervalIntegrable_of_Icc ht₀_mem.1)]
      simp only [mul_zero, Real.exp_zero]; linarith [div_nonneg zero_le_one hγ_pos.le]
    have hwt₀_nn : 0 ≤ w t₀ := mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
    exact (h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (h2.trans (mul_le_mul_of_nonneg_left h3 hwt₀_nn)) hM_nn) (Real.exp_pos _).le)).trans_eq
      (by rw [show Real.exp (-(γ * t₀)) * (M * (w t₀ * (Real.exp (γ * t₀) / γ))) =
        M / γ * w t₀ * (Real.exp (-(γ * t₀)) * Real.exp (γ * t₀)) by ring,
        ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one])
  have hw_t₀_zero : w t₀ = 0 := by
    have : 0 ≤ w t₀ := mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
    have : M / γ < 1 := (div_lt_one hγ_pos).mpr (by linarith)
    nlinarith
  intro t ht
  have hwt_le : w t ≤ w t₀ := ht₀_max ht
  have hwt_eq : w t = 0 := le_antisymm (hw_t₀_zero ▸ hwt_le)
    (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
  exact norm_eq_zero.mp ((mul_eq_zero.mp hwt_eq).resolve_left (Real.exp_ne_zero _))

/-- Real scalar specialization of Volterra second-kind uniqueness on `[0, T]`. -/
theorem eqOn_zero_of_mul_add_posConvolution_eq_zero {T c : ℝ} {K u : ℝ → ℝ}
    (hT : 0 ≤ T) (hc : c ≠ 0) (hK : ContinuousOn K (Icc 0 T)) (hu : ContinuousOn u (Icc 0 T))
    (heq : ∀ t ∈ Icc 0 T, c * u t + posConvolution K u (mul ℝ ℝ) volume t = 0) :
    EqOn u 0 (Icc 0 T) :=
  eqOn_zero_of_smul_add_posConvolution_eq_zero hT hc hK hu heq

/-- Smooth-kernel Volterra uniqueness: if `0 < T`, `K ∈ C^k([0, T])` satisfies
`iteratedDerivWithin k K (Icc 0 T) 0 ≠ 0`, `u ∈ L¹(0, T)`, and
`posConvolution K u (mul ℝ ℝ) volume` vanishes almost everywhere on `(0, T)`, then `u` vanishes
almost everywhere on `(0, T)`. -/
theorem ae_eq_zero_of_posConvolution_ae_eq_zero_of_contDiffOn {T : ℝ} {k : ℕ} {K u : ℝ → ℝ}
    (hT : 0 < T) (hK : ContDiffOn ℝ k K (Icc 0 T))
    (hK0 : iteratedDerivWithin k K (Icc 0 T) 0 ≠ 0) (hu : IntegrableOn u (Ioo 0 T))
    (hconv : posConvolution K u (mul ℝ ℝ) volume =ᵐ[volume.restrict (Ioo 0 T)] 0) :
    u =ᵐ[volume.restrict (Ioo 0 T)] 0 := by
  have h_sum := (posConvolution_ae_eq_zero_Ioo_iff hT
    ((hK.continuousOn.integrableOn_Icc (μ := volume)).mono_set Ioo_subset_Icc_self) hu).mp hconv
  rw [initialZeroLen_eq_zero_of_iteratedDerivWithin_ne_zero hT Icc_subset_Ici_self
    (hK.continuousOn.mono Ico_subset_Icc_self) hK0, zero_add] at h_sum
  exact (le_initialZeroLen_iff le_rfl).mp h_sum

end VolterraUniqueness

end MeasureTheory

end
