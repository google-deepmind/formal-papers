module

public import PaperLib.Analysis.Fourier.SpectralMeasure.FejerWeakTiling

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.Decay
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Basic
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Bilinear

/-!
# Lev–Matolcsi Weak Tiling Theorem

Formalizes the Lev–Matolcsi weak tiling theorem showing that every bounded spectral set
$\Omega \subseteq \mathbb{R}^d$ (and every bounded spectral set $E \subseteq \mathbb{R}$)
weakly tiles its complement.

## Main declarations

* `MeasureTheory.IsSpectralSet.weaklyTilesComplement`
* `MeasureTheory.IsSpectralSet.weaklyTilesComplementReal`

## References

* Aditya Ramabadran, Johannes van Vliet, *Spectrality of Product Sets with a Perturbed Interval
  Factor*, arXiv:2508.15159 (2025) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter Metric Set Topology
open scoped ENNReal Pointwise FourierTransform ContDiff
  InnerProductSpace RealInnerProductSpace ComplexConjugate

namespace MeasureTheory

section WeakTilingTheorem

private abbrev finOne (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ t)

private lemma finOne_norm (t : ℝ) : ‖finOne t‖ = |t| := by
  rw [EuclideanSpace.norm_eq]
  simp [Real.sqrt_sq_eq_abs]

private lemma lm22_choose_radii {d : ℕ}
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (hne : Λ.Nonempty)
    {δ C₀ : ℝ} (hδ : 0 < δ) (hC₀ : 0 ≤ C₀)
    (hpack : ∀ (y : EuclideanSpace ℝ (Fin d)) (R : ℝ), 0 ≤ R →
      (Λ ∩ closedBall y R).Finite ∧ ((Λ ∩ closedBall y R).ncard : ℝ) ≤ C₀ * (R + δ / 3) ^ d)
    (k : ℕ) :
    ∃ R : ℝ, (k + 1 : ℝ) ≤ R ∧ 0 ≤ R - (k + 1 : ℝ) ∧
      (Λ ∩ closedBall (0 : EuclideanSpace ℝ (Fin d)) (R - (k + 1 : ℝ))).Nonempty ∧
      ((Λ ∩ closedBall (0 : EuclideanSpace ℝ (Fin d)) R).ncard : ℝ) ≤
        (1 + (k + 1 : ℝ)⁻¹) *
          ((Λ ∩ closedBall (0 : EuclideanSpace ℝ (Fin d)) (R - (k + 1 : ℝ))).ncard : ℝ) := by
  obtain ⟨l₀, hl₀⟩ := hne
  let s : ℝ := k + 1
  have hs : 1 ≤ s := by dsimp only [s]; linarith
  have hs_pos : 0 < s := zero_lt_one.trans_le hs
  let r : ℕ → ℝ := fun m ↦ ‖l₀‖ + m * s
  let a : ℕ → ℕ := fun m ↦ (Λ ∩ closedBall (0 : EuclideanSpace ℝ (Fin d)) (r m)).ncard
  have hr_nonneg : ∀ m : ℕ, 0 ≤ r m := fun m ↦ by dsimp only [r]; positivity
  have ha0 : 1 ≤ a 0 := by
    have hfin := (hpack 0 (r 0) (hr_nonneg 0)).1
    have hmem : l₀ ∈ Λ ∩ closedBall (0 : EuclideanSpace ℝ (Fin d)) (r 0) := by
      refine ⟨hl₀, mem_closedBall.mpr ?_⟩
      simp [r, dist_zero_right]
    exact Nat.succ_le_of_lt ((Set.ncard_pos hfin).mpr ⟨l₀, hmem⟩)
  have hex : ∃ m : ℕ, (a (m + 1) : ℝ) ≤ (1 + s⁻¹) * (a m : ℝ) := by
    by_contra hno
    push Not at hno
    have hgrow : ∀ m : ℕ, (1 + s⁻¹) ^ m ≤ (a m : ℝ) := by
      intro m; induction m with
      | zero => rw [pow_zero]; exact Nat.one_le_cast.mpr ha0
      | succ m ih =>
          have hstep : (1 + s⁻¹) * (a m : ℝ) < (a (m + 1) : ℝ) := hno m
          have h1s : 0 ≤ 1 + s⁻¹ := by positivity
          calc (1 + s⁻¹) ^ (m + 1) = (1 + s⁻¹) * (1 + s⁻¹) ^ m := by ring
            _ ≤ (1 + s⁻¹) * (a m : ℝ) := by gcongr
            _ ≤ (a (m + 1) : ℝ) := hstep.le
    let C₂ : ℝ := C₀ * (‖l₀‖ + s + δ / 3) ^ d
    have hpoly : ∀ m : ℕ, 1 ≤ m → (a m : ℝ) ≤ C₂ * (m : ℝ) ^ d := by
      intro m hm
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have hle_rad : r m + δ / 3 ≤ (‖l₀‖ + s + δ / 3) * m := by
        dsimp only [r]
        nlinarith [show 0 ≤ ‖l₀‖ + δ / 3 by positivity]
      calc (a m : ℝ) ≤ C₀ * (r m + δ / 3) ^ d := (hpack 0 (r m) (hr_nonneg m)).2
        _ ≤ C₀ * ((‖l₀‖ + s + δ / 3) * m) ^ d := by gcongr
        _ = C₂ * (m : ℝ) ^ d := by dsimp only [C₂]; rw [mul_pow]; ring
    have htend := tendsto_pow_const_div_const_pow_of_one_lt d (show (1 : ℝ) < 1 + s⁻¹ by
      linarith [inv_pos.mpr hs_pos])
    have hmul : Tendsto (fun m : ℕ ↦ C₂ * ((m : ℝ) ^ d / (1 + s⁻¹) ^ m)) atTop (𝓝 0) := by
      simpa using htend.const_mul C₂
    have hmul_ev := hmul.eventually (gt_mem_nhds zero_lt_one)
    rw [eventually_atTop] at hmul_ev
    obtain ⟨M, hM⟩ := hmul_ev
    let m := max M 1
    have hmM : M ≤ m := le_max_left _ _
    have hm1 : 1 ≤ m := le_max_right _ _
    have h1s_pos : 0 < (1 + s⁻¹) ^ m := by positivity
    have hlt : C₂ * ((m : ℝ) ^ d / (1 + s⁻¹) ^ m) < 1 := hM m hmM
    have hcomb := (hgrow m).trans (hpoly m hm1)
    have hdiv : (1 : ℝ) ≤ C₂ * ((m : ℝ) ^ d / (1 + s⁻¹) ^ m) := by
      rw [mul_div_assoc', le_div_iff₀ h1s_pos]; linarith
    linarith
  obtain ⟨m, hm⟩ := hex
  refine ⟨r (m + 1), ?_, ?_, ?_, ?_⟩
  · dsimp only [r, s]; push_cast
    nlinarith [norm_nonneg l₀, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  · have hsub : r (m + 1) - (k + 1 : ℝ) = r m := by
      dsimp only [r, s]; push_cast; ring
    rw [hsub]; exact hr_nonneg m
  · have hsub : r (m + 1) - (k + 1 : ℝ) = r m := by
      dsimp only [r, s]; push_cast; ring
    rw [hsub]
    refine ⟨l₀, hl₀, mem_closedBall.mpr ?_⟩
    rw [dist_zero_right]; dsimp only [r]
    nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  · have hsub : r (m + 1) - (k + 1 : ℝ) = r m := by
      dsimp only [r, s]; push_cast; ring
    rw [hsub]; exact hm

private lemma fejerMeasure_closedBall_ge_integrable_prod {d : ℕ}
    {gℂ v : EuclideanSpace ℝ (Fin d) → ℂ}
    (hgℂ_int : Integrable gℂ volume) {C_g : ℝ} (hFg_bdd : ∀ t, ‖𝓕 gℂ t‖ ≤ C_g)
    (hv_int : Integrable v volume) (hv_mem : MemLp v 2 volume)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun t ↦ ‖𝓕 v (t + ξ)‖ ^ 2 * ‖𝓕 gℂ t‖ ^ 2) volume := by
  obtain ⟨_, hFv2, _⟩ := integral_norm_sq_fourier_eq hv_int hv_mem
  refine (hFv2.comp_add_right ξ |>.const_mul (C_g ^ 2)).mono'
    ((hv_int.continuous_fourier.comp (continuous_id.add continuous_const)).norm.pow 2 |>.mul
      (hgℂ_int.continuous_fourier.norm.pow 2) |>.aestronglyMeasurable)
    (ae_of_all _ fun t ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity), mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hFg_bdd t) 2) (sq_nonneg _)

private lemma fejerMeasure_closedBall_ge_un_bound {d : ℕ}
    {Λ : Set (EuclideanSpace ℝ (Fin d))}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_cd : ContDiff ℝ ∞ g) (hg_supp : HasCompactSupport g)
    (hg_nn : ∀ x, 0 ≤ g x) (hg_neg : ∀ x, g (-x) = g x)
    (hg_norm : ∫ x, g x ^ 2 ∂volume = 1)
    {R₀' C_u : ℝ}
    (h_u_tsum : ∀ v : EuclideanSpace ℝ (Fin d) → ℂ,
      Integrable v volume → MemLp v 2 volume →
      (∀ x, x ∉ closedBall (0 : EuclideanSpace ℝ (Fin d)) (R₀' + 1) → v x = 0) →
      ∀ η : EuclideanSpace ℝ (Fin d),
        Summable (fun l : Λ ↦ ‖𝓕 v (l.val + η)‖ ^ 2) ∧
        ∑' l : Λ, ‖𝓕 v (l.val + η)‖ ^ 2 ≤ C_u * ∫ x, ‖v x‖ ^ 2 ∂volume)
    {un_fun : EuclideanSpace ℝ (Fin d) → ℂ}
    (h_un_int : Integrable un_fun volume) (h_un_mem : MemLp un_fun 2 volume)
    (h_un_supp : ∀ x, x ∉ closedBall (0 : EuclideanSpace ℝ (Fin d)) (R₀' + 1) → un_fun x = 0)
    (l₁ : Λ) :
    Summable (fun l₂ : Λ ↦
      ∫ z, ‖𝓕 (fun x ↦ un_fun x * (g (x - z) : ℂ)) (l₂.val - l₁.val)‖ ^ 2 ∂volume) ∧
    ∑' l₂ : Λ,
      ∫ z, ‖𝓕 (fun x ↦ un_fun x * (g (x - z) : ℂ)) (l₂.val - l₁.val)‖ ^ 2 ∂volume ≤
      C_u * ∫ x, ‖un_fun x‖ ^ 2 ∂volume := by
  let gℂ : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ (g x : ℂ)
  have hgℂ_cd : ContDiff ℝ ∞ gℂ := Complex.ofRealCLM.contDiff.comp hg_cd
  have hgℂ_supp : HasCompactSupport gℂ := hg_supp.comp_left Complex.ofReal_zero
  have hgℂ_int : Integrable gℂ volume :=
    hgℂ_cd.continuous.integrable_of_hasCompactSupport hgℂ_supp
  have hgℂ_mem : MemLp gℂ 2 volume :=
    hgℂ_cd.continuous.memLp_of_hasCompactSupport hgℂ_supp
  obtain ⟨_, hFg2_int, hplanch_g⟩ := integral_norm_sq_fourier_eq hgℂ_int hgℂ_mem
  have hFg_norm1 : ∫ t, ‖𝓕 gℂ t‖ ^ 2 ∂volume = 1 := by
    rw [hplanch_g]; simpa [gℂ, Complex.norm_real, Real.norm_of_nonneg (hg_nn _)] using hg_norm
  obtain ⟨C_g0, hC_g0⟩ :=
    TauCeti.exists_one_add_norm_pow_mul_norm_fourier_le hgℂ_cd hgℂ_supp (d + 2)
  let C_g : ℝ := max C_g0 0
  have hFg_bdd : ∀ t, ‖𝓕 gℂ t‖ ≤ C_g := fun t ↦ by
    have hdec : ‖𝓕 gℂ t‖ ≤ C_g * (1 + ‖t‖)⁻¹ ^ (d + 2) := by
      rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
      exact (hC_g0 t).trans (le_max_left _ _)
    have h1 : (1 + ‖t‖)⁻¹ ^ (d + 2) ≤ 1 :=
      pow_le_one₀ (by positivity) ((inv_le_one_iff₀).mpr (Or.inr (by linarith [norm_nonneg t])))
    exact hdec.trans (mul_le_of_le_one_right (le_max_right _ _) h1)
  have hterm_eq : ∀ l₂ : Λ,
      ∫ z, ‖𝓕 (fun x ↦ un_fun x * (g (x - z) : ℂ)) (l₂.val - l₁.val)‖ ^ 2 ∂volume =
        ∫ t, ‖𝓕 un_fun (t + (l₂.val - l₁.val))‖ ^ 2 * ‖𝓕 gℂ t‖ ^ 2 ∂volume := fun l₂ ↦
    (fourier_mul_shift_planch_z hg_cd hg_supp hg_neg h_un_int h_un_mem (l₂.val - l₁.val)).2
  simp_rw [hterm_eq]
  have hfin_u : ∀ F : Finset Λ,
      ∑ l₂ ∈ F, ∫ t, ‖𝓕 un_fun (t + (l₂.val - l₁.val))‖ ^ 2 * ‖𝓕 gℂ t‖ ^ 2 ∂volume ≤
        C_u * ∫ x, ‖un_fun x‖ ^ 2 ∂volume := fun F ↦ by
    have hint_l : ∀ l₂ ∈ F,
        Integrable (fun t ↦ ‖𝓕 un_fun (t + (l₂.val - l₁.val))‖ ^ 2 * ‖𝓕 gℂ t‖ ^ 2) volume :=
      fun l₂ _ ↦ fejerMeasure_closedBall_ge_integrable_prod hgℂ_int hFg_bdd h_un_int h_un_mem
        (l₂.val - l₁.val)
    calc ∑ l₂ ∈ F, ∫ t, ‖𝓕 un_fun (t + (l₂.val - l₁.val))‖ ^ 2 * ‖𝓕 gℂ t‖ ^ 2 ∂volume
        = ∫ t, ∑ l₂ ∈ F, ‖𝓕 un_fun (t + (l₂.val - l₁.val))‖ ^ 2 * ‖𝓕 gℂ t‖ ^ 2 ∂volume :=
          (integral_finsetSum F hint_l).symm
      _ ≤ ∫ t, (C_u * ∫ x, ‖un_fun x‖ ^ 2 ∂volume) * ‖𝓕 gℂ t‖ ^ 2 ∂volume := by
          refine integral_mono (integrable_finsetSum F hint_l)
            (hFg2_int.const_mul _) fun t ↦ ?_
          rw [← Finset.sum_mul]
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          have hshift : ∑ l₂ ∈ F, ‖𝓕 un_fun (t + (l₂.val - l₁.val))‖ ^ 2 =
              ∑ l₂ ∈ F, ‖𝓕 un_fun (l₂.val + (t - l₁.val))‖ ^ 2 :=
            Finset.sum_congr rfl fun l₂ _ ↦ by congr 2; abel_nf
          rw [hshift]
          have hts := h_u_tsum un_fun h_un_int h_un_mem h_un_supp (t - l₁.val)
          exact (hts.1.sum_le_tsum F fun _ _ ↦ sq_nonneg _).trans hts.2
      _ = (C_u * ∫ x, ‖un_fun x‖ ^ 2 ∂volume) * ∫ t, ‖𝓕 gℂ t‖ ^ 2 ∂volume :=
          integral_const_mul _ _
      _ = C_u * ∫ x, ‖un_fun x‖ ^ 2 ∂volume := by rw [hFg_norm1, mul_one]
  have hsumm : Summable fun l₂ : Λ ↦
      ∫ t, ‖𝓕 un_fun (t + (l₂.val - l₁.val))‖ ^ 2 * ‖𝓕 gℂ t‖ ^ 2 ∂volume :=
    summable_of_sum_le (fun _ ↦ integral_nonneg fun _ ↦ by positivity) hfin_u
  exact ⟨hsumm, hsumm.tsum_le_of_sum_le hfin_u⟩

private lemma fejerMeasure_closedBall_ge_hn_decay {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_cd : ContDiff ℝ ∞ g) (hg_supp : HasCompactSupport g) (hg_neg : ∀ x, g (-x) = g x)
    {hn_fun : EuclideanSpace ℝ (Fin d) → ℂ}
    (h_hn_cd : ContDiff ℝ ∞ hn_fun) (h_hn_supp : HasCompactSupport hn_fun) :
    ∃ C_hg : ℝ, 0 ≤ C_hg ∧ ∀ ξ : EuclideanSpace ℝ (Fin d),
      ∫ z, ‖𝓕 (fun x ↦ hn_fun x * (g (x - z) : ℂ)) ξ‖ ^ 2 ∂volume ≤
        C_hg * (1 + ‖ξ‖)⁻¹ ^ (d + 2) := by
  let gℂ : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ (g x : ℂ)
  have hgℂ_cd : ContDiff ℝ ∞ gℂ := Complex.ofRealCLM.contDiff.comp hg_cd
  have hgℂ_supp : HasCompactSupport gℂ := hg_supp.comp_left Complex.ofReal_zero
  have hgℂ_int : Integrable gℂ volume :=
    hgℂ_cd.continuous.integrable_of_hasCompactSupport hgℂ_supp
  obtain ⟨C_g0, hC_g0⟩ :=
    TauCeti.exists_one_add_norm_pow_mul_norm_fourier_le hgℂ_cd hgℂ_supp (d + 2)
  let C_g : ℝ := max C_g0 0
  have hFg_decay : ∀ t, ‖𝓕 gℂ t‖ ≤ C_g * (1 + ‖t‖)⁻¹ ^ (d + 2) := fun t ↦ by
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
    exact (hC_g0 t).trans (le_max_left _ _)
  have hFg_bdd : ∀ t, ‖𝓕 gℂ t‖ ≤ C_g := fun t ↦ by
    have h1 : (1 + ‖t‖)⁻¹ ^ (d + 2) ≤ 1 :=
      pow_le_one₀ (by positivity) ((inv_le_one_iff₀).mpr (Or.inr (by linarith [norm_nonneg t])))
    exact (hFg_decay t).trans (mul_le_of_le_one_right (le_max_right _ _) h1)
  have h_hn_int : Integrable hn_fun volume :=
    h_hn_cd.continuous.integrable_of_hasCompactSupport h_hn_supp
  have h_hn_mem : MemLp hn_fun 2 volume :=
    h_hn_cd.continuous.memLp_of_hasCompactSupport h_hn_supp
  obtain ⟨C_h0, hC_h0⟩ :=
    TauCeti.exists_one_add_norm_pow_mul_norm_fourier_le h_hn_cd h_hn_supp (d + 2)
  let C_h : ℝ := max C_h0 0
  have hFh_decay : ∀ t, ‖𝓕 hn_fun t‖ ≤ C_h * (1 + ‖t‖)⁻¹ ^ (d + 2) := fun t ↦ by
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
    exact (hC_h0 t).trans (le_max_left _ _)
  let I_d : ℝ := ∫ t : EuclideanSpace ℝ (Fin d), (1 + ‖t‖)⁻¹ ^ (d + 2) ∂volume
  let C_hg : ℝ := C_h ^ 2 * C_g ^ 2 * I_d
  have hI_d : 0 ≤ I_d := integral_nonneg fun _ ↦ by positivity
  refine ⟨C_hg, by positivity, fun ξ ↦ ?_⟩
  rw [(fourier_mul_shift_planch_z hg_cd hg_supp hg_neg h_hn_int h_hn_mem ξ).2]
  calc ∫ t, ‖𝓕 hn_fun (t + ξ)‖ ^ 2 * ‖𝓕 gℂ t‖ ^ 2 ∂volume
      ≤ ∫ t, (C_h ^ 2 * C_g ^ 2 * (1 + ‖ξ‖)⁻¹ ^ (d + 2)) *
          (1 + ‖t‖)⁻¹ ^ (d + 2) ∂volume := by
        refine integral_mono
          (fejerMeasure_closedBall_ge_integrable_prod hgℂ_int hFg_bdd h_hn_int h_hn_mem ξ)
          ((integrable_inv_one_add_norm_pow d).const_mul _) fun t ↦ ?_
        have h1 : ‖𝓕 hn_fun (t + ξ)‖ ^ 2 ≤ C_h ^ 2 * (1 + ‖t + ξ‖)⁻¹ ^ (d + 2) := by
          have hle1 : (1 + ‖t + ξ‖)⁻¹ ^ (d + 2) ≤ 1 := pow_le_one₀ (by positivity)
            ((inv_le_one_iff₀).mpr (Or.inr (by linarith [norm_nonneg (t + ξ)])))
          calc ‖𝓕 hn_fun (t + ξ)‖ ^ 2
              ≤ (C_h * (1 + ‖t + ξ‖)⁻¹ ^ (d + 2)) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) (hFh_decay (t + ξ)) 2
            _ = C_h ^ 2 * ((1 + ‖t + ξ‖)⁻¹ ^ (d + 2) * (1 + ‖t + ξ‖)⁻¹ ^ (d + 2)) := by ring
            _ ≤ C_h ^ 2 * (1 + ‖t + ξ‖)⁻¹ ^ (d + 2) := by
                gcongr; exact mul_le_of_le_one_right (by positivity) hle1
        have h2 : ‖𝓕 gℂ t‖ ^ 2 ≤ C_g ^ 2 * ((1 + ‖t‖)⁻¹ ^ (d + 2) * (1 + ‖t‖)⁻¹ ^ (d + 2)) := by
          calc ‖𝓕 gℂ t‖ ^ 2 ≤ (C_g * (1 + ‖t‖)⁻¹ ^ (d + 2)) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) (hFg_decay t) 2
            _ = C_g ^ 2 * ((1 + ‖t‖)⁻¹ ^ (d + 2) * (1 + ‖t‖)⁻¹ ^ (d + 2)) := by ring
        calc ‖𝓕 hn_fun (t + ξ)‖ ^ 2 * ‖𝓕 gℂ t‖ ^ 2
            ≤ (C_h ^ 2 * (1 + ‖t + ξ‖)⁻¹ ^ (d + 2)) *
                (C_g ^ 2 * ((1 + ‖t‖)⁻¹ ^ (d + 2) * (1 + ‖t‖)⁻¹ ^ (d + 2))) := by gcongr
          _ = C_h ^ 2 * C_g ^ 2 *
                ((1 + ‖t + ξ‖)⁻¹ ^ (d + 2) * (1 + ‖t‖)⁻¹ ^ (d + 2)) *
                (1 + ‖t‖)⁻¹ ^ (d + 2) := by ring
          _ ≤ C_h ^ 2 * C_g ^ 2 * (1 + ‖ξ‖)⁻¹ ^ (d + 2) * (1 + ‖t‖)⁻¹ ^ (d + 2) := by
                gcongr; exact inv_one_add_norm_pow_le t ξ (d + 2)
    _ = C_hg * (1 + ‖ξ‖)⁻¹ ^ (d + 2) := by
        rw [integral_const_mul]; dsimp only [C_hg, I_d]; ring

private lemma fejerMeasure_closedBall_ge_approx {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hmeas : MeasurableSet Ω) (hfin : volume Ω < ⊤)
    {R₀' : ℝ} (hΩ_sub' : Ω ⊆ closedBall (0 : EuclideanSpace ℝ (Fin d)) R₀')
    {err_thresh : ℝ} (herr_pos : 0 < err_thresh) :
    ∃ (hn_fun un_fun : EuclideanSpace ℝ (Fin d) → ℂ),
      ContDiff ℝ ∞ hn_fun ∧ HasCompactSupport hn_fun ∧
      Integrable hn_fun volume ∧ MemLp hn_fun 2 volume ∧
      Integrable un_fun volume ∧ MemLp un_fun 2 volume ∧
      (∀ x, x ∉ closedBall (0 : EuclideanSpace ℝ (Fin d)) (R₀' + 1) → un_fun x = 0) ∧
      (∀ x, Ω.indicator (fun _ ↦ (1 : ℂ)) x = hn_fun x + un_fun x) ∧
      ∫ x, ‖un_fun x‖ ^ 2 ∂volume < err_thresh := by
  let u₀ : EuclideanSpace ℝ (Fin d) → ℝ := Ω.indicator fun _ ↦ 1
  have hu₀_int : Integrable u₀ volume := (integrableOn_const hfin.ne).integrable_indicator hmeas
  have hu₀_mem : MemLp u₀ 2 volume :=
    memLp_indicator_const 2 hmeas.nullMeasurableSet 1 (Or.inr hfin.ne)
  let ρ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := ContDiffBump.shrinking zero_lt_one
  have hρ_tend : Tendsto (fun n ↦ (ρ n).rOut) atTop (𝓝 0) := by
    simp_rw [ρ, ContDiffBump.rOut_shrinking]
    exact tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h_eLp_tend := TauCeti.tendsto_eLpNorm_normed_convolution_sub
    (E := EuclideanSpace ℝ (Fin d)) (F := ℝ) (mu := volume) (p := (2 : ℝ≥0∞))
    (by norm_num) hρ_tend hu₀_mem
  let h_n : ℕ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun n ↦ convolution ((ρ n).normed volume) u₀ (ContinuousLinearMap.lsmul ℝ ℝ) volume
  have hu₀_supp : HasCompactSupport u₀ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R₀') fun x hx ↦
      hΩ_sub' (by simpa [u₀] using hx)
  have h_err_tend : Tendsto (fun n ↦ ∫ x, (u₀ x - h_n n x) ^ 2 ∂volume) atTop (𝓝 0) := by
    have hpow2 : Tendsto (fun n ↦ (eLpNorm (h_n n - u₀) 2 volume).toReal ^ 2) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n ↦ (eLpNorm (h_n n - u₀) 2 volume).toReal) atTop (𝓝 0) := by
        simpa [h_n, Function.comp_def] using
          (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h_eLp_tend
      simpa using h0.pow 2
    refine hpow2.congr' (Filter.Eventually.of_forall fun n ↦ ?_)
    have hn_cd : ContDiff ℝ ∞ (h_n n) :=
      (ρ n).hasCompactSupport_normed.contDiff_convolution_left _ (ρ n).contDiff_normed
        hu₀_int.locallyIntegrable
    have hn_supp : HasCompactSupport (h_n n) :=
      (ρ n).hasCompactSupport_normed.convolution _ hu₀_supp
    have hn_mem : MemLp (h_n n) 2 volume :=
      hn_cd.continuous.memLp_of_hasCompactSupport hn_supp
    have hn_diff_mem := hn_mem.sub hu₀_mem
    have hlt := hn_diff_mem.eLpNorm_lt_top
    rw [eLpNorm_eq_eLpNorm' (by norm_num) ENNReal.ofNat_ne_top hn_diff_mem.aestronglyMeasurable,
      eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofNat] at hlt ⊢
    have h_enorm_eq : (∫⁻ x, ‖(h_n n - u₀) x‖ₑ ^ (2 : ℝ) ∂volume) =
        ENNReal.ofReal (∫ x, (u₀ x - h_n n x) ^ 2 ∂volume) := by
      have hsq_int : Integrable (fun x ↦ (u₀ x - h_n n x) ^ 2) volume := by
        refine ⟨((hn_diff_mem.aestronglyMeasurable.neg).pow 2).congr
          (ae_of_all _ fun x ↦ by simp [neg_sub]), ?_⟩
        have hlt2 := ENNReal.rpow_lt_top_of_nonneg (by positivity : (0 : ℝ) ≤ 2) hlt.ne
        rw [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num), ENNReal.rpow_one] at hlt2
        refine lt_of_le_of_lt (lintegral_mono fun x ↦ ?_) hlt2
        simp only [Pi.sub_apply]
        rw [Real.eNorm_of_nonneg (sq_nonneg _), ← sq_abs (u₀ x - h_n n x), abs_sub_comm,
          ENNReal.ofReal_pow (abs_nonneg _), ← Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two]
      rw [ofReal_integral_eq_lintegral_ofReal hsq_int (ae_of_all _ fun _ ↦ sq_nonneg _)]
      refine lintegral_congr fun x ↦ ?_
      simp only [Pi.sub_apply]
      rw [← sq_abs (u₀ x - h_n n x), abs_sub_comm, ENNReal.ofReal_pow (abs_nonneg _),
        ← Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two]
    rw [h_enorm_eq, ← ENNReal.toReal_rpow,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _),
      ← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun _ ↦ sq_nonneg _)]
    norm_num
  obtain ⟨N₀, hN₀⟩ := (h_err_tend.eventually (gt_mem_nhds herr_pos)).exists
  let hn_fun : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ (h_n N₀ x : ℂ)
  let un_fun : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ (u₀ x - h_n N₀ x : ℂ)
  have h_hn_cd : ContDiff ℝ ∞ hn_fun :=
    Complex.ofRealCLM.contDiff.comp ((ρ N₀).hasCompactSupport_normed.contDiff_convolution_left _
      (ρ N₀).contDiff_normed hu₀_int.locallyIntegrable)
  have h_hn_supp : HasCompactSupport hn_fun :=
    ((ρ N₀).hasCompactSupport_normed.convolution _ hu₀_supp).comp_left Complex.ofReal_zero
  have h_hn_int : Integrable hn_fun volume :=
    h_hn_cd.continuous.integrable_of_hasCompactSupport h_hn_supp
  have h_hn_mem : MemLp hn_fun 2 volume :=
    h_hn_cd.continuous.memLp_of_hasCompactSupport h_hn_supp
  have h_un_int : Integrable un_fun volume := (hu₀_int.ofReal).sub h_hn_int
  have h_un_mem : MemLp un_fun 2 volume := (hu₀_mem.ofReal).sub h_hn_mem
  have h_un_supp :
      ∀ x, x ∉ closedBall (0 : EuclideanSpace ℝ (Fin d)) (R₀' + 1) → un_fun x = 0 := by
    intro x hx
    have hx_not_Ω : x ∉ Ω := fun hxΩ ↦
      hx (hΩ_sub'.trans (closedBall_subset_closedBall (by linarith)) hxΩ)
    have h_tsub := ContDiffBump.tsupport_normed_convolution_subset (g := u₀) (μ := volume) (ρ N₀)
    have hx_not_hn : h_n N₀ x = 0 := by
      by_contra hnz
      rcases h_tsub (subset_tsupport _ hnz) with ⟨a, ha, b₀, hb₀, hab⟩
      have ha1 : ‖a‖ ≤ 1 := by
        have hρ1 : (ρ N₀).rOut ≤ 1 := by
          rw [ContDiffBump.rOut_shrinking]
          exact div_le_self zero_le_one (by linarith [show (0 : ℝ) ≤ N₀ from Nat.cast_nonneg N₀])
        have ha' : ‖a‖ ≤ (ρ N₀).rOut := by simpa [mem_closedBall, dist_zero_right] using ha
        exact ha'.trans hρ1
      have hbR : ‖b₀‖ ≤ R₀' := by
        have hts_u₀ : tsupport u₀ ⊆ closedBall (0 : EuclideanSpace ℝ (Fin d)) R₀' :=
          closure_minimal (fun y hy ↦ hΩ_sub' (by simpa [u₀] using hy)) isClosed_closedBall
        simpa [mem_closedBall, dist_zero_right] using hts_u₀ hb₀
      exact hx (by simpa [mem_closedBall, dist_zero_right, ← hab] using
        (norm_add_le a b₀).trans (by linarith))
    simp [un_fun, u₀, hx_not_Ω, hx_not_hn]
  have hun_norm : ∫ x, ‖un_fun x‖ ^ 2 ∂volume = ∫ x, (u₀ x - h_n N₀ x) ^ 2 ∂volume := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only [un_fun]
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  refine ⟨hn_fun, un_fun, h_hn_cd, h_hn_supp, h_hn_int, h_hn_mem, h_un_int, h_un_mem,
    h_un_supp, fun x ↦ ?_, ?_⟩
  · by_cases hx : x ∈ Ω <;> simp [hn_fun, un_fun, u₀, hx]
  · rw [hun_norm]; exact hN₀

private lemma fejerMeasure_closedBall_ge_row {d : ℕ}
    {Ω Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hmeas : MeasurableSet Ω) (hfin : volume Ω < ⊤)
    {δ : ℝ} (hδ : 0 < δ) (hsep : ∀ l₁ ∈ Λ, ∀ l₂ ∈ Λ, l₁ ≠ l₂ → δ ≤ dist l₁ l₂)
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_cd : ContDiff ℝ ∞ g) (hg_supp : HasCompactSupport g) (hg_neg : ∀ x, g (-x) = g x)
    {hn_fun un_fun : EuclideanSpace ℝ (Fin d) → ℂ}
    (h_hn_int : Integrable hn_fun volume) (h_hn_mem : MemLp hn_fun 2 volume)
    (h_un_int : Integrable un_fun volume) (h_un_mem : MemLp un_fun 2 volume)
    (hu_eq : ∀ x, Ω.indicator (fun _ ↦ (1 : ℂ)) x = hn_fun x + un_fun x)
    {C_u C_hg ε₁ : ℝ} (hC_u : 0 ≤ C_u) (hC_hg : 0 ≤ C_hg) (hε₁ : 0 < ε₁)
    (h_un_bound : ∀ l₁ : Λ,
      Summable (fun l₂ : Λ ↦
        ∫ z, ‖𝓕 (fun x ↦ un_fun x * (g (x - z) : ℂ)) (l₂.val - l₁.val)‖ ^ 2 ∂volume) ∧
      ∑' l₂ : Λ,
        ∫ z, ‖𝓕 (fun x ↦ un_fun x * (g (x - z) : ℂ)) (l₂.val - l₁.val)‖ ^ 2 ∂volume ≤
        C_u * ∫ x, ‖un_fun x‖ ^ 2 ∂volume)
    (h_hn_point : ∀ ξ : EuclideanSpace ℝ (Fin d),
      ∫ z, ‖𝓕 (fun x ↦ hn_fun x * (g (x - z) : ℂ)) ξ‖ ^ 2 ∂volume ≤
        C_hg * (1 + ‖ξ‖)⁻¹ ^ (d + 2))
    (hun_err : ∫ x, ‖un_fun x‖ ^ 2 ∂volume < ε₁ / (4 * C_u + 1))
    (hparseval_u : ∀ l₁ : Λ,
      Summable (fun l₂ : Λ ↦
        ∫ z, ‖𝓕 (fun x ↦ Ω.indicator (fun _ ↦ (1 : ℂ)) x * (g (x - z) : ℂ))
          (l₂.val - l₁.val)‖ ^ 2 ∂volume) ∧
      ∑' l₂ : Λ,
        ∫ z, ‖𝓕 (fun x ↦ Ω.indicator (fun _ ↦ (1 : ℂ)) x * (g (x - z) : ℂ))
          (l₂.val - l₁.val)‖ ^ 2 ∂volume = volume.real Ω ^ 2)
    {M_tail k : ℕ} (hk_M : M_tail ≤ k)
    (hM_tail : ∀ ξ : EuclideanSpace ℝ (Fin d),
      (∑' l : Λ, if (M_tail : ℝ) ≤ ‖ξ - l.val‖ then (1 + ‖ξ - l.val‖)⁻¹ ^ (d + 2) else 0) <
        ε₁ / (4 * C_hg + 1))
    {R_k : ℝ} {A_in A : Finset Λ}
    (hA_in_mem : ∀ l ∈ A_in, ‖l.val‖ ≤ R_k - (k + 1 : ℝ))
    (hA_not_mem : ∀ l ∉ A, R_k < ‖l.val‖)
    {l₁ : Λ} (hl₁ : l₁ ∈ A_in) :
    volume.real Ω ^ 2 - ε₁ ≤
      ∑ l₂ ∈ A,
        ∫ z, ‖𝓕 (fun x ↦ Ω.indicator (fun _ ↦ (1 : ℂ)) x * (g (x - z) : ℂ))
          (l₂.val - l₁.val)‖ ^ 2 ∂volume := by
  let u : EuclideanSpace ℝ (Fin d) → ℂ := Ω.indicator fun _ ↦ 1
  have hu_int : Integrable u volume := (integrableOn_const hfin.ne).integrable_indicator hmeas
  have hu_mem : MemLp u 2 volume :=
    memLp_indicator_const 2 hmeas.nullMeasurableSet 1 (Or.inr hfin.ne)
  let H := fun (v : EuclideanSpace ℝ (Fin d) → ℂ) (ξ z : EuclideanSpace ℝ (Fin d)) ↦
    𝓕 (fun x ↦ v x * (g (x - z) : ℂ)) ξ
  have hHg_int : ∀ (v : EuclideanSpace ℝ (Fin d) → ℂ), Integrable v volume →
      ∀ ξ z, Integrable (fun x ↦ Complex.exp (↑(-2 * Real.pi * ⟪x, ξ⟫) * Complex.I) •
        (v x * (g (x - z) : ℂ))) volume := fun v hv ξ z ↦ by
    obtain ⟨M_g, hM_g⟩ := hg_supp.exists_bound_of_continuous hg_cd.continuous
    refine (hv.norm.const_mul (max M_g 0)).mono' ?_ (ae_of_all _ fun x ↦ ?_)
    · refine (((Complex.continuous_ofReal.comp
          (continuous_const.mul (continuous_id.inner (𝕜 := ℝ) continuous_const))).mul
          continuous_const).cexp.aestronglyMeasurable).smul
        (hv.aestronglyMeasurable.mul
          (Complex.continuous_ofReal.comp
            (hg_cd.continuous.comp (continuous_id.sub continuous_const))).aestronglyMeasurable)
    · rw [smul_eq_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul,
        Complex.norm_real, mul_comm]
      exact mul_le_mul_of_nonneg_right ((hM_g (x - z)).trans (le_max_left _ _)) (norm_nonneg _)
  have hH_add : ∀ ξ z, H u ξ z = H hn_fun ξ z + H un_fun ξ z := fun ξ z ↦ by
    dsimp only [H, u]
    rw [Real.fourier_eq', Real.fourier_eq', Real.fourier_eq',
      ← integral_add (hHg_int hn_fun h_hn_int ξ z) (hHg_int un_fun h_un_int ξ z)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [hu_eq x, add_mul, smul_add]
  have hHu_split : ∀ ξ, ∫ z, ‖H u ξ z‖ ^ 2 ∂volume ≤
      2 * ∫ z, ‖H hn_fun ξ z‖ ^ 2 ∂volume + 2 * ∫ z, ‖H un_fun ξ z‖ ^ 2 ∂volume := fun ξ ↦ by
    have h1 := (fourier_mul_shift_planch_z hg_cd hg_supp hg_neg hu_int hu_mem ξ).1
    have h2 := (fourier_mul_shift_planch_z hg_cd hg_supp hg_neg h_hn_int h_hn_mem ξ).1
    have h3 := (fourier_mul_shift_planch_z hg_cd hg_supp hg_neg h_un_int h_un_mem ξ).1
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (h2.const_mul 2) (h3.const_mul 2)]
    refine integral_mono h1 ((h2.const_mul 2).add (h3.const_mul 2)) fun z ↦ ?_
    rw [hH_add]
    have htri := norm_add_le (H hn_fun ξ z) (H un_fun ξ z)
    have htri_sq : ‖H hn_fun ξ z + H un_fun ξ z‖ ^ 2 ≤
        (‖H hn_fun ξ z‖ + ‖H un_fun ξ z‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖H hn_fun ξ z‖ - ‖H un_fun ξ z‖)]
  obtain ⟨⟨C_a, _, h_a⟩, _⟩ := annulus_sum_inv_norm_pow_le_of_separated hδ hsep
  have hsumm_u : Summable fun l₂ : Λ ↦ ∫ z, ‖H u (l₂.val - l₁.val) z‖ ^ 2 ∂volume :=
    (hparseval_u l₁).1
  have hsumm_un : Summable fun l₂ : Λ ↦ ∫ z, ‖H un_fun (l₂.val - l₁.val) z‖ ^ 2 ∂volume :=
    (h_un_bound l₁).1
  have hsumm_hn_tail : Summable fun l₂ : Λ ↦
      if l₂ ∈ A then 0 else ∫ z, ‖H hn_fun (l₂.val - l₁.val) z‖ ^ 2 ∂volume := by
    refine ((h_a l₁.val).1.mul_left C_hg).of_nonneg_of_le (fun _ ↦ by
      split_ifs <;> [exact le_rfl; exact integral_nonneg fun _ ↦ sq_nonneg _]) (fun l₂ ↦ ?_)
    split_ifs
    · positivity
    · rw [← norm_sub_rev l₂.val l₁.val] at *
      simpa [norm_sub_rev] using h_hn_point (l₂.val - l₁.val)
  have hsumm_un_tail : Summable fun l₂ : Λ ↦
      if l₂ ∈ A then 0 else ∫ z, ‖H un_fun (l₂.val - l₁.val) z‖ ^ 2 ∂volume :=
    hsumm_un.of_nonneg_of_le (fun _ ↦ by
      split_ifs <;> [exact le_rfl; exact integral_nonneg fun _ ↦ sq_nonneg _])
      (fun _ ↦ by split_ifs <;> [exact integral_nonneg fun _ ↦ sq_nonneg _; exact le_rfl])
  have hsumm_u_tail : Summable fun l₂ : Λ ↦
      if l₂ ∈ A then 0 else ∫ z, ‖H u (l₂.val - l₁.val) z‖ ^ 2 ∂volume :=
    hsumm_u.of_nonneg_of_le (fun _ ↦ by
      split_ifs <;> [exact le_rfl; exact integral_nonneg fun _ ↦ sq_nonneg _])
      (fun _ ↦ by split_ifs <;> [exact integral_nonneg fun _ ↦ sq_nonneg _; exact le_rfl])
  have htail_hn : (∑' l₂ : Λ, if l₂ ∈ A then 0 else
      ∫ z, ‖H hn_fun (l₂.val - l₁.val) z‖ ^ 2 ∂volume) ≤ ε₁ / 4 := by
    have hsumm_ind : Summable fun l₂ : Λ ↦
        if (M_tail : ℝ) ≤ ‖l₁.val - l₂.val‖ then (1 + ‖l₁.val - l₂.val‖)⁻¹ ^ (d + 2) else 0 :=
      (h_a l₁.val).1.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
        (fun l₂ ↦ by split_ifs <;> [exact le_rfl; positivity])
    have hterm_le : ∀ l₂ : Λ, (if l₂ ∈ A then (0 : ℝ) else
        ∫ z, ‖H hn_fun (l₂.val - l₁.val) z‖ ^ 2 ∂volume) ≤ C_hg *
        (if (M_tail : ℝ) ≤ ‖l₁.val - l₂.val‖ then (1 + ‖l₁.val - l₂.val‖)⁻¹ ^ (d + 2) else 0) := by
      intro l₂
      by_cases hA : l₂ ∈ A <;> by_cases hM : (M_tail : ℝ) ≤ ‖l₁.val - l₂.val‖ <;>
        simp only [hA, hM, ↓reduceIte]
      · positivity
      · positivity
      · exact (h_hn_point _).trans_eq (by rw [norm_sub_rev])
      · exfalso; apply hM
        have h1 : ‖l₁.val‖ ≤ R_k - (k + 1 : ℝ) := hA_in_mem l₁ hl₁
        have h2 : R_k < ‖l₂.val‖ := hA_not_mem l₂ hA
        have htri : ‖l₂.val‖ ≤ ‖l₁.val‖ + ‖l₁.val - l₂.val‖ := by
          simpa using norm_sub_le l₁.val (l₁.val - l₂.val)
        have hk1 : (M_tail : ℝ) ≤ (k + 1 : ℝ) := by exact_mod_cast hk_M.trans (Nat.le_succ k)
        linarith
    calc (∑' l₂ : Λ, if l₂ ∈ A then 0 else ∫ z, ‖H hn_fun (l₂.val - l₁.val) z‖ ^ 2 ∂volume)
        ≤ ∑' l₂ : Λ, C_hg * (if (M_tail : ℝ) ≤ ‖l₁.val - l₂.val‖ then
            (1 + ‖l₁.val - l₂.val‖)⁻¹ ^ (d + 2) else 0) :=
          hsumm_hn_tail.tsum_le_tsum hterm_le (hsumm_ind.mul_left C_hg)
      _ = C_hg * ∑' l₂ : Λ, (if (M_tail : ℝ) ≤ ‖l₁.val - l₂.val‖ then
            (1 + ‖l₁.val - l₂.val‖)⁻¹ ^ (d + 2) else 0) := tsum_mul_left
      _ ≤ C_hg * (ε₁ / (4 * C_hg + 1)) := by gcongr; exact (hM_tail l₁.val).le
      _ ≤ ε₁ / 4 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
          linarith
  have htail_un : (∑' l₂ : Λ, if l₂ ∈ A then 0 else
      ∫ z, ‖H un_fun (l₂.val - l₁.val) z‖ ^ 2 ∂volume) ≤ ε₁ / 4 := by
    have hle_full : (∑' l₂ : Λ, if l₂ ∈ A then 0 else
        ∫ z, ‖H un_fun (l₂.val - l₁.val) z‖ ^ 2 ∂volume) ≤
        ∑' l₂ : Λ, ∫ z, ‖H un_fun (l₂.val - l₁.val) z‖ ^ 2 ∂volume :=
      hsumm_un_tail.tsum_le_tsum (fun l₂ ↦ by
        by_cases hA : l₂ ∈ A <;> simp only [hA, ↓reduceIte]
        · exact integral_nonneg fun _ ↦ sq_nonneg _
        · exact le_rfl) hsumm_un
    calc (∑' l₂ : Λ, if l₂ ∈ A then 0 else ∫ z, ‖H un_fun (l₂.val - l₁.val) z‖ ^ 2 ∂volume)
        ≤ ∑' l₂ : Λ, ∫ z, ‖H un_fun (l₂.val - l₁.val) z‖ ^ 2 ∂volume := hle_full
      _ ≤ C_u * ∫ x, ‖un_fun x‖ ^ 2 ∂volume := (h_un_bound l₁).2
      _ ≤ C_u * (ε₁ / (4 * C_u + 1)) := mul_le_mul_of_nonneg_left hun_err.le hC_u
      _ ≤ ε₁ / 4 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
          linarith
  have htail_u : (∑' l₂ : Λ, if l₂ ∈ A then 0 else
      ∫ z, ‖H u (l₂.val - l₁.val) z‖ ^ 2 ∂volume) ≤ ε₁ := by
    have hle_sum : (∑' l₂ : Λ, if l₂ ∈ A then 0 else
          ∫ z, ‖H u (l₂.val - l₁.val) z‖ ^ 2 ∂volume) ≤
        2 * (∑' l₂ : Λ, if l₂ ∈ A then 0 else ∫ z, ‖H hn_fun (l₂.val - l₁.val) z‖ ^ 2 ∂volume) +
          2 * (∑' l₂ : Λ, if l₂ ∈ A then 0 else
            ∫ z, ‖H un_fun (l₂.val - l₁.val) z‖ ^ 2 ∂volume) := by
      rw [← tsum_mul_left, ← tsum_mul_left,
        ← Summable.tsum_add (hsumm_hn_tail.mul_left 2) (hsumm_un_tail.mul_left 2)]
      refine hsumm_u_tail.tsum_le_tsum (fun l₂ ↦ ?_)
        ((hsumm_hn_tail.mul_left 2).add (hsumm_un_tail.mul_left 2))
      split_ifs <;> [norm_num; exact hHu_split _]
    linarith
  have hsplit_u : ∑' l₂ : Λ, ∫ z, ‖H u (l₂.val - l₁.val) z‖ ^ 2 ∂volume =
      (∑ l₂ ∈ A, ∫ z, ‖H u (l₂.val - l₁.val) z‖ ^ 2 ∂volume) +
        ∑' l₂ : Λ, if l₂ ∈ A then 0 else ∫ z, ‖H u (l₂.val - l₁.val) z‖ ^ 2 ∂volume := by
    have hsumm_in : Summable fun l₂ : Λ ↦
        if l₂ ∈ A then ∫ z, ‖H u (l₂.val - l₁.val) z‖ ^ 2 ∂volume else 0 :=
      summable_of_ne_finset_zero (s := A) fun l₂ hl₂ ↦ by simp [hl₂]
    calc ∑' l₂ : Λ, ∫ z, ‖H u (l₂.val - l₁.val) z‖ ^ 2 ∂volume
        = ∑' l₂ : Λ, ((if l₂ ∈ A then ∫ z, ‖H u (l₂.val - l₁.val) z‖ ^ 2 ∂volume else 0) +
            (if l₂ ∈ A then 0 else ∫ z, ‖H u (l₂.val - l₁.val) z‖ ^ 2 ∂volume)) :=
          tsum_congr fun l₂ ↦ by by_cases hl₂ : l₂ ∈ A <;> simp [hl₂]
      _ = (∑' l₂ : Λ, if l₂ ∈ A then ∫ z, ‖H u (l₂.val - l₁.val) z‖ ^ 2 ∂volume else 0) +
            ∑' l₂ : Λ, if l₂ ∈ A then 0 else ∫ z, ‖H u (l₂.val - l₁.val) z‖ ^ 2 ∂volume :=
          Summable.tsum_add hsumm_in hsumm_u_tail
      _ = (∑ l₂ ∈ A, ∫ z, ‖H u (l₂.val - l₁.val) z‖ ^ 2 ∂volume) +
            ∑' l₂ : Λ, if l₂ ∈ A then 0 else ∫ z, ‖H u (l₂.val - l₁.val) z‖ ^ 2 ∂volume := by
          rw [tsum_eq_sum (s := A) fun l₂ hl₂ ↦ by simp [hl₂]]
          congr 1; exact Finset.sum_congr rfl fun l₂ hl₂ ↦ by simp [hl₂]
  linarith [(hparseval_u l₁).2]

private lemma fejerMeasure_closedBall_ge {d : ℕ}
    {Ω Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hmeas : MeasurableSet Ω) (hpos : 0 < volume Ω) (hfin : volume Ω < ⊤)
    (hpair : IsSpectralPair ((volume Ω)⁻¹ • volume.restrict Ω) Λ)
    {δ : ℝ} (hδ : 0 < δ) (hsep : ∀ l₁ ∈ Λ, ∀ l₂ ∈ Λ, l₁ ≠ l₂ → δ ≤ dist l₁ l₂)
    {R₀ : ℝ} (hΩ_sub : Ω ⊆ closedBall (0 : EuclideanSpace ℝ (Fin d)) R₀)
    {R_k : ℕ → ℝ}
    (A_in A : ℕ → Finset Λ)
    (hA_in_sub : ∀ k, A_in k ⊆ A k)
    (hA_in_mem : ∀ k l, l ∈ A_in k → ‖l.val‖ ≤ R_k k - (k + 1 : ℝ))
    (hA_not_mem : ∀ k l, l ∉ A k → R_k k < ‖l.val‖)
    (hA_card_pos : ∀ k, 0 < (A k).card)
    (hA_ratio : ∀ k : ℕ, ((A k).card : ℝ) ≤ (1 + (k + 1 : ℝ)⁻¹) * ((A_in k).card : ℝ))
    {r : ℝ} (hr : 0 < r) :
    ∃ ψ : CompactlySupportedContinuousMap (EuclideanSpace ℝ (Fin d)) ℝ,
      (∀ x, 0 ≤ ψ x) ∧ (∀ x, ψ x ≤ 1) ∧ (∀ x, ψ x ≠ 0 → x ∈ closedBall 0 r) ∧
      ∀ ε > 0, ∃ K₀ : ℕ, ∀ k ≥ K₀,
        1 - ε ≤ ∫ x, ψ x ∂(fejerMeasure (A k) (volume.real Ω)) := by
  classical
  have hvol_pos : 0 < volume.real Ω := ENNReal.toReal_pos hpos.ne' hfin.ne
  let r' : ℝ := min r (2 * (max R₀ 0 + 1))
  have hr' : 0 < r' := by positivity
  obtain ⟨g, ψ, hg_cd, hg_supp, hg_nn, hg_neg, hg_ball_r', hg_norm,
    hψ_nn, hψ_le1, hψ_supp_r', hψ_sub⟩ := smooth_bump_conv_pair d hr'
  have hg_ball : ∀ x, g x ≠ 0 → ‖x‖ ≤ max R₀ 0 + 1 := fun x hx ↦
    (hg_ball_r' x hx).trans
      ((div_le_iff₀ (by positivity)).mpr ((min_le_right _ _).trans_eq (mul_comm _ _)))
  have hψ_supp_ball : ∀ x, ψ x ≠ 0 → x ∈ closedBall 0 r := fun x hx ↦
    closedBall_subset_closedBall (min_le_left _ _) (hψ_supp_r' x hx)
  refine ⟨ψ, hψ_nn, hψ_le1, hψ_supp_ball, fun ε hε ↦ ?_⟩
  let R₀' : ℝ := max R₀ 0
  have hΩ_sub' : Ω ⊆ closedBall (0 : EuclideanSpace ℝ (Fin d)) R₀' :=
    hΩ_sub.trans (closedBall_subset_closedBall (le_max_left _ _))
  obtain ⟨C_u, hC_u, h_u_tsum⟩ :=
    exists_const_tsum_norm_sq_fourier_shift_le hδ hsep (R₀' + 1) (by positivity)
  let ε₁ : ℝ := volume.real Ω ^ 2 * min (ε / 4) (1 / 4)
  have hε₁_pos : 0 < ε₁ := by positivity
  obtain ⟨hn_fun, un_fun, h_hn_cd, h_hn_supp, h_hn_int, h_hn_mem, h_un_int, h_un_mem,
    h_un_supp, hu_eq, hun_err⟩ :=
    fejerMeasure_closedBall_ge_approx hmeas hfin hΩ_sub' (by positivity : 0 < ε₁ / (4 * C_u + 1))
  have h_un_bound := fun l₁ ↦
    fejerMeasure_closedBall_ge_un_bound hg_cd hg_supp hg_nn hg_neg hg_norm h_u_tsum
      h_un_int h_un_mem h_un_supp l₁
  obtain ⟨C_hg, hC_hg, h_hn_point⟩ :=
    fejerMeasure_closedBall_ge_hn_decay hg_cd hg_supp hg_neg h_hn_cd h_hn_supp
  obtain ⟨M_tail, hM_tail⟩ :=
    (annulus_sum_inv_norm_pow_le_of_separated hδ hsep).2 (ε₁ / (4 * C_hg + 1)) (by positivity)
  obtain ⟨hparseval_u, hdouble_sum⟩ := spectral_parseval_mollified_sum hmeas hpos hfin hpair
    hΩ_sub' hg_cd hg_supp hg_nn hg_neg hg_ball hg_norm hψ_nn hψ_le1 hψ_sub
  let K₀ : ℕ := max M_tail (Nat.ceil (2 / min ε 1))
  refine ⟨K₀, fun k hk ↦ ?_⟩
  have hk_M : M_tail ≤ k := (le_max_left _ _).trans hk
  have hrow_ge : ∀ l₁ ∈ A_in k, volume.real Ω ^ 2 - ε₁ ≤
      ∑ l₂ ∈ A k, ∫ z, ‖𝓕 (fun x ↦ Ω.indicator (fun _ ↦ (1 : ℂ)) x * (g (x - z) : ℂ))
        (l₂.val - l₁.val)‖ ^ 2 ∂volume := fun l₁ hl₁ ↦
    fejerMeasure_closedBall_ge_row hmeas hfin hδ hsep hg_cd hg_supp hg_neg h_hn_int h_hn_mem
      h_un_int h_un_mem hu_eq hC_u hC_hg hε₁_pos h_un_bound h_hn_point hun_err hparseval_u
      hk_M hM_tail (hA_in_mem k) (hA_not_mem k) hl₁
  have hsum_lower : ((A_in k).card : ℝ) * (volume.real Ω ^ 2 - ε₁) ≤
      ((A k).card : ℝ) * volume.real Ω ^ 2 *
        ∫ w, ψ w ∂(fejerMeasure (A k) (volume.real Ω)) := by
    calc ((A_in k).card : ℝ) * (volume.real Ω ^ 2 - ε₁)
        = ∑ _ ∈ A_in k, (volume.real Ω ^ 2 - ε₁) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ l₁ ∈ A_in k, ∑ l₂ ∈ A k,
            ∫ z, ‖𝓕 (fun x ↦ Ω.indicator (fun _ ↦ (1 : ℂ)) x * (g (x - z) : ℂ))
              (l₂.val - l₁.val)‖ ^ 2 ∂volume := Finset.sum_le_sum hrow_ge
      _ ≤ ∑ l₁ ∈ A k, ∑ l₂ ∈ A k,
            ∫ z, ‖𝓕 (fun x ↦ Ω.indicator (fun _ ↦ (1 : ℂ)) x * (g (x - z) : ℂ))
              (l₂.val - l₁.val)‖ ^ 2 ∂volume :=
          Finset.sum_le_sum_of_subset_of_nonneg (hA_in_sub k) fun _ _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
      _ ≤ ((A k).card : ℝ) * volume.real Ω ^ 2 *
            ∫ w, ψ w ∂(fejerMeasure (A k) (volume.real Ω)) :=
          hdouble_sum (A k) (hA_card_pos k)
  have hAk_pos : (0 : ℝ) < (A k).card := Nat.cast_pos.mpr (hA_card_pos k)
  have hratio_inv : (1 + (k + 1 : ℝ)⁻¹)⁻¹ ≤ ((A_in k).card : ℝ) / ((A k).card : ℝ) := by
    rw [← one_div, div_le_div_iff₀ (by positivity) hAk_pos, one_mul, mul_comm]
    exact hA_ratio k
  have h1_sub : 1 - (k + 1 : ℝ)⁻¹ ≤ (1 + (k + 1 : ℝ)⁻¹)⁻¹ := by
    rw [inv_eq_one_div (1 + _), le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg ((k + 1 : ℝ)⁻¹)]
  have hI_ge : (1 - (k + 1 : ℝ)⁻¹) * (1 - min (ε / 4) (1 / 4)) ≤
      ∫ w, ψ w ∂(fejerMeasure (A k) (volume.real Ω)) := by
    have hdiff_eq : volume.real Ω ^ 2 - ε₁ = volume.real Ω ^ 2 * (1 - min (ε / 4) (1 / 4)) := by
      dsimp only [ε₁]; ring
    have hdiv : (((A_in k).card : ℝ) / ((A k).card : ℝ)) * (1 - min (ε / 4) (1 / 4)) ≤
        ∫ w, ψ w ∂(fejerMeasure (A k) (volume.real Ω)) := by
      rw [hdiff_eq] at hsum_lower
      have hden : 0 < ((A k).card : ℝ) * volume.real Ω ^ 2 := by positivity
      calc (((A_in k).card : ℝ) / ((A k).card : ℝ)) * (1 - min (ε / 4) (1 / 4))
          = ((A_in k).card : ℝ) * (volume.real Ω ^ 2 * (1 - min (ε / 4) (1 / 4))) /
              (((A k).card : ℝ) * volume.real Ω ^ 2) := by
            field_simp [hAk_pos.ne', hvol_pos.ne']
        _ ≤ ∫ w, ψ w ∂(fejerMeasure (A k) (volume.real Ω)) := (div_le_iff₀ hden).mpr (by linarith)
    have hpos_m : 0 ≤ 1 - min (ε / 4) (1 / 4) := by linarith [min_le_right (ε / 4) (1 / 4)]
    exact (mul_le_mul_of_nonneg_right (h1_sub.trans hratio_inv) hpos_m).trans hdiv
  have hk_inv : (k + 1 : ℝ)⁻¹ ≤ ε / 2 := by
    have hceil : 2 / min ε 1 ≤ (k + 1 : ℝ) := by
      have h1 : (Nat.ceil (2 / min ε 1) : ℝ) ≤ k := by exact_mod_cast (le_max_right _ _).trans hk
      exact (Nat.le_ceil _).trans (by linarith)
    have hm_pos : 0 < min ε 1 := lt_min hε zero_lt_one
    have hk_pos : (0 : ℝ) < k + 1 := by positivity
    rw [← one_div, div_le_iff₀ hk_pos]
    have hmin_le : min ε 1 ≤ ε := min_le_left _ _
    have h2 : 2 ≤ (k + 1 : ℝ) * min ε 1 := (div_le_iff₀ hm_pos).mp hceil
    nlinarith
  have hprod_ge : 1 - ε ≤ (1 - (k + 1 : ℝ)⁻¹) * (1 - min (ε / 4) (1 / 4)) := by
    have hmin_le : min (ε / 4) (1 / 4) ≤ ε / 4 := min_le_left _ _
    have hmin_nn : 0 ≤ min (ε / 4) (1 / 4) := by positivity
    have hk_nn : 0 ≤ (k + 1 : ℝ)⁻¹ := by positivity
    nlinarith [mul_nonneg hk_nn hmin_nn]
  exact hprod_ge.trans hI_ge

private lemma vague_subseq_limit {d : ℕ}
    (ν : ℕ → Measure (EuclideanSpace ℝ (Fin d)))
    (hfin_comp : ∀ k, IsFiniteMeasureOnCompacts (ν k))
    (hbound : ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ,
      (ν k (closedBall (0 : EuclideanSpace ℝ (Fin d)) (N + 2 : ℝ))).toReal ≤ C) :
    ∃ (τ : Measure (EuclideanSpace ℝ (Fin d))) (φ : ℕ → ℕ),
      IsFiniteMeasureOnCompacts τ ∧ StrictMono φ ∧
      ∀ f : CompactlySupportedContinuousMap (EuclideanSpace ℝ (Fin d)) ℝ,
        Tendsto (fun j ↦ ∫ x, f x ∂(ν (φ j))) atTop (𝓝 (∫ x, f x ∂τ)) := by
  classical
  choose C hC_nn hC_bd using hbound
  let B : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun N ↦ closedBall 0 (N + 2 : ℝ)
  have hD : ∀ N : ℕ, ∃ D : Set C(B N, ℝ), D.Countable ∧ Dense D :=
    fun N ↦ TopologicalSpace.exists_countable_dense C(B N, ℝ)
  choose D hD_cnt hD_dense using hD
  have : ∀ N : ℕ, Countable (D N) := fun N ↦ (hD_cnt N).to_subtype
  let χ_cut : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
    fun N ↦ ⟨N + 1, N + 2, by positivity, by linarith⟩
  let extFun : (Σ N : ℕ, D N) → CompactlySupportedContinuousMap (EuclideanSpace ℝ (Fin d)) ℝ :=
    fun ⟨N, g⟩ ↦
      let fn : EuclideanSpace ℝ (Fin d) → ℝ :=
        fun x ↦ χ_cut N x * (if hx : x ∈ B N then g.val ⟨x, hx⟩ else 0)
      have hcont_B : ContinuousOn fn (B N) := by
        rw [continuousOn_iff_continuous_domRestrict]
        refine ((χ_cut N).continuous.comp continuous_subtypeVal).mul ?_
        have heq :
            (B N).domRestrict (fun x ↦ if hx : x ∈ B N then g.val ⟨x, hx⟩ else 0) = g.val := by
          ext p; simp [p.property]
        simpa [heq] using g.val.continuous
      have hcont_compl : ContinuousOn fn (ball (0 : EuclideanSpace ℝ (Fin d)) (N + 2 : ℝ))ᶜ := by
        refine (continuousOn_const (c := (0 : ℝ))).congr fun x hx ↦ ?_
        have hdist : (χ_cut N).rOut ≤ dist x 0 := by
          simpa [χ_cut, mem_ball] using hx
        have hzero : χ_cut N x = 0 := (χ_cut N).zero_of_le_dist hdist
        simp [fn, hzero]
      have huniv : B N ∪ (ball (0 : EuclideanSpace ℝ (Fin d)) (N + 2 : ℝ))ᶜ = Set.univ := by
        ext x; simp only [Set.mem_union, B, mem_closedBall, Set.mem_compl_iff, mem_ball,
          dist_zero_right, Set.mem_univ, iff_true]
        exact (le_or_gt ‖x‖ (N + 2 : ℝ)).imp_right not_lt_of_gt
      have hcont : Continuous fn := by
        rw [← continuousOn_univ, ← huniv]
        exact hcont_B.union_of_isClosed hcont_compl isClosed_closedBall isOpen_ball.isClosed_compl
      have hsupp : HasCompactSupport fn := by
        refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (N + 2 : ℝ))
          fun x hx ↦ ?_
        by_contra hnx
        have hxB : x ∉ B N := hnx
        have : fn x = 0 := by simp [fn, hxB]
        exact hx this
      ⟨⟨fn, hcont⟩, hsupp⟩
  have hext_bd : ∀ (p : Σ N : ℕ, D N) (x : EuclideanSpace ℝ (Fin d)),
      ‖extFun p x‖ ≤ ‖p.2.val‖ := fun ⟨N, g⟩ x ↦ by
    change |χ_cut N x * (if hx : x ∈ B N then g.val ⟨x, hx⟩ else 0)| ≤ ‖g.val‖
    rw [abs_mul, abs_of_nonneg ((χ_cut N).nonneg' x)]
    by_cases hx : x ∈ B N
    · simp only [hx, ↓reduceDIte]
      calc χ_cut N x * |g.val ⟨x, hx⟩|
          ≤ 1 * ‖g.val‖ := mul_le_mul (χ_cut N).le_one
            ((ContinuousMap.norm_le g.val (norm_nonneg g.val)).mp le_rfl ⟨x, hx⟩)
            (abs_nonneg _) zero_le_one
        _ = ‖g.val‖ := one_mul _
    · simp [hx, norm_nonneg]
  have hext_zero : ∀ (p : Σ N : ℕ, D N) (x : EuclideanSpace ℝ (Fin d)),
      x ∉ B p.1 → extFun p x = 0 := fun ⟨N, g⟩ x hx ↦ by
    change χ_cut N x * (if h : x ∈ B N then g.val ⟨x, h⟩ else 0) = 0
    simp [hx]
  let I_seq : ℕ → (p : Σ N : ℕ, D N) → closedBall (0 : ℝ) (C p.1 * ‖p.2.val‖) := fun k p ↦
    ⟨∫ x, extFun p x ∂(ν k), by
      rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs]
      have hset : ∫ x, extFun p x ∂(ν k) = ∫ x in B p.1, extFun p x ∂(ν k) :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero (hext_zero p)).symm
      rw [hset]
      have hmeas_B : (ν k (B p.1)).toReal ≤ C p.1 := hC_bd p.1 k
      have hint_B : IntegrableOn (fun x ↦ extFun p x) (B p.1) (ν k) :=
        (extFun p).continuous.continuousOn.integrableOn_compact (isCompact_closedBall 0 _)
      calc ‖∫ x in B p.1, extFun p x ∂(ν k)‖
          ≤ ∫ x in B p.1, ‖extFun p x‖ ∂(ν k) := norm_integral_le_integral_norm _
        _ ≤ ∫ _ in B p.1, ‖p.2.val‖ ∂(ν k) :=
            integral_mono hint_B.norm
              (integrableOn_const (isCompact_closedBall 0 _).measure_lt_top.ne) (hext_bd p)
        _ = (ν k (B p.1)).toReal * ‖p.2.val‖ := by
            rw [setIntegral_const, smul_eq_mul, measureReal_def]
        _ ≤ C p.1 * ‖p.2.val‖ := mul_le_mul_of_nonneg_right hmeas_B (norm_nonneg _)⟩
  obtain ⟨a_lim, φ, hφ_mono, hφ_tend⟩ := SeqCompactSpace.tendsto_subseq I_seq
  have hconv_p : ∀ p : Σ N : ℕ, D N,
      Tendsto (fun j ↦ ∫ x, extFun p x ∂(ν (φ j))) atTop (𝓝 (a_lim p).val) := fun p ↦
    (continuous_subtypeVal.tendsto (a_lim p)).comp
      ((continuous_apply p).tendsto a_lim |>.comp hφ_tend)
  have hcauchy_all : ∀ f : CompactlySupportedContinuousMap (EuclideanSpace ℝ (Fin d)) ℝ,
      CauchySeq (fun j ↦ ∫ x, f x ∂(ν (φ j))) := by
    intro f
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨R_f, hR_f⟩ := (f.hasCompactSupport.isCompact.isBounded).subset_closedBall 0
    let N : ℕ := Nat.ceil (max R_f 0)
    have hf_supp : ∀ x ∉ closedBall (0 : EuclideanSpace ℝ (Fin d)) (N + 1 : ℝ), f x = 0 := by
      intro x hx; by_contra hfx
      have hx_ts : x ∈ tsupport f := subset_tsupport _ hfx
      have hx_R : ‖x‖ ≤ R_f := by simpa [mem_closedBall, dist_zero_right] using hR_f hx_ts
      have hx_N : (N + 1 : ℝ) < ‖x‖ := by
        simpa [mem_closedBall, dist_zero_right, not_le] using hx
      have hceil : max R_f 0 ≤ N := Nat.le_ceil _
      linarith [le_max_left R_f 0]
    let f_res : C(B N, ℝ) := f.toContinuousMap.restrict (B N)
    let δ₀ : ℝ := ε / (3 * (C N + 1))
    have hδ₀ : 0 < δ₀ := div_pos hε (by linarith [hC_nn N])
    obtain ⟨g₀, hg₀_mem, hg₀_dist⟩ :=
      Metric.mem_closure_iff.mp ((hD_dense N).closure_eq ▸ Set.mem_univ f_res) δ₀ hδ₀
    have hdiff_bd : ∀ k, ‖∫ x, extFun ⟨N, ⟨g₀, hg₀_mem⟩⟩ x ∂(ν k) - ∫ x, f x ∂(ν k)‖ ≤
        C N * δ₀ := by
      intro k
      have hg_int : Integrable (fun x ↦ extFun ⟨N, ⟨g₀, hg₀_mem⟩⟩ x) (ν k) :=
        (extFun ⟨N, ⟨g₀, hg₀_mem⟩⟩).continuous.integrable_of_hasCompactSupport
          (extFun ⟨N, ⟨g₀, hg₀_mem⟩⟩).hasCompactSupport
      have hf_int : Integrable (fun x ↦ f x) (ν k) :=
        f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
      rw [← integral_sub hg_int hf_int]
      have hsub_zero : ∀ x ∉ B N, extFun ⟨N, ⟨g₀, hg₀_mem⟩⟩ x - f x = 0 := fun x hx ↦ by
        have h1 := hext_zero ⟨N, ⟨g₀, hg₀_mem⟩⟩ x hx
        have h2 := hf_supp x fun hx1 ↦ hx (closedBall_subset_closedBall (by linarith) hx1)
        simp [h1, h2]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsub_zero]
      have hint_sub : IntegrableOn (fun x ↦ extFun ⟨N, ⟨g₀, hg₀_mem⟩⟩ x - f x) (B N) (ν k) :=
        (hg_int.sub hf_int).integrableOn
      have hpt_bd : ∀ x ∈ B N, ‖extFun ⟨N, ⟨g₀, hg₀_mem⟩⟩ x - f x‖ ≤ δ₀ := fun x hx ↦ by
        have hχ1 : (x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) (N + 1 : ℝ)) →
            χ_cut N x = 1 := fun hx1 ↦
          (χ_cut N).one_of_mem_closedBall (by simpa [χ_cut] using hx1)
        have hf_eq : f x = χ_cut N x * f x := by
          by_cases hx1 : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) (N + 1 : ℝ)
          · rw [hχ1 hx1, one_mul]
          · rw [hf_supp x hx1, mul_zero]
        have hext_eq : extFun ⟨N, ⟨g₀, hg₀_mem⟩⟩ x = χ_cut N x * g₀ ⟨x, hx⟩ := by
          change χ_cut N x * (if h : x ∈ B N then g₀ ⟨x, h⟩ else 0) = _
          simp [hx]
        rw [hext_eq, hf_eq, ← mul_sub, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg ((χ_cut N).nonneg' x)]
        have hdist_x : |g₀ ⟨x, hx⟩ - f x| ≤ dist f_res g₀ := by
          rw [← Real.dist_eq, dist_comm]
          exact ContinuousMap.dist_apply_le_dist (f := f_res) (g := g₀) ⟨x, hx⟩
        calc χ_cut N x * |g₀ ⟨x, hx⟩ - f x|
            ≤ 1 * dist f_res g₀ := mul_le_mul (χ_cut N).le_one hdist_x (abs_nonneg _) zero_le_one
          _ ≤ δ₀ := by rw [one_mul]; exact hg₀_dist.le
      calc ‖∫ x in B N, (extFun ⟨N, ⟨g₀, hg₀_mem⟩⟩ x - f x) ∂(ν k)‖
          ≤ ∫ x in B N, ‖extFun ⟨N, ⟨g₀, hg₀_mem⟩⟩ x - f x‖ ∂(ν k) :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _ in B N, δ₀ ∂(ν k) :=
            integral_mono_ae hint_sub.norm
              (integrableOn_const (isCompact_closedBall 0 _).measure_lt_top.ne)
              ((ae_restrict_mem measurableSet_closedBall).mono hpt_bd)
        _ = (ν k (B N)).toReal * δ₀ := by rw [setIntegral_const, smul_eq_mul, measureReal_def]
        _ ≤ C N * δ₀ := mul_le_mul_of_nonneg_right (hC_bd N k) hδ₀.le
    have hC_p := (hconv_p ⟨N, ⟨g₀, hg₀_mem⟩⟩).cauchySeq
    rw [Metric.cauchySeq_iff] at hC_p
    obtain ⟨J, hJ⟩ := hC_p (ε / 3) (by positivity)
    refine ⟨J, fun i hi j hj ↦ ?_⟩
    have h1 := hdiff_bd (φ i)
    have h2 := hdiff_bd (φ j)
    have h3 : dist (∫ x, extFun ⟨N, ⟨g₀, hg₀_mem⟩⟩ x ∂(ν (φ i)))
        (∫ x, extFun ⟨N, ⟨g₀, hg₀_mem⟩⟩ x ∂(ν (φ j))) < ε / 3 := hJ i hi j hj
    have hC_lt : C N * δ₀ < ε / 3 := by
      dsimp only [δ₀]
      rw [mul_div_assoc']
      exact (div_lt_div_iff₀ (by linarith [hC_nn N]) zero_lt_three).mpr (by nlinarith [hC_nn N])
    rw [Real.norm_eq_abs] at h1 h2
    rw [Real.dist_eq] at h3 ⊢
    rw [abs_lt]
    constructor <;> linarith [abs_le.mp h1, abs_le.mp h2, abs_lt.mp h3]
  have htend_all : ∀ f : CompactlySupportedContinuousMap (EuclideanSpace ℝ (Fin d)) ℝ,
      Tendsto (fun j ↦ ∫ x, f x ∂(ν (φ j))) atTop
        (𝓝 (limUnder atTop (fun j ↦ ∫ x, f x ∂(ν (φ j))))) := fun f ↦
    tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (hcauchy_all f))
  let L_lin : (CompactlySupportedContinuousMap (EuclideanSpace ℝ (Fin d)) ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f ↦ limUnder atTop (fun j ↦ ∫ x, f x ∂(ν (φ j)))
      map_add' := fun f g ↦ by
        have hf_int : ∀ j, Integrable (fun x ↦ f x) (ν (φ j)) := fun j ↦
          f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
        have hg_int : ∀ j, Integrable (fun x ↦ g x) (ν (φ j)) := fun j ↦
          g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport
        have hsum : Tendsto (fun j ↦ ∫ x, (f + g) x ∂(ν (φ j))) atTop
            (𝓝 (limUnder atTop (fun j ↦ ∫ x, f x ∂(ν (φ j))) +
              limUnder atTop (fun j ↦ ∫ x, g x ∂(ν (φ j))))) := by
          have heq : (fun j ↦ ∫ x, (f + g) x ∂(ν (φ j))) =
              fun j ↦ ∫ x, f x ∂(ν (φ j)) + ∫ x, g x ∂(ν (φ j)) := funext fun j ↦
            integral_add (hf_int j) (hg_int j)
          rw [heq]; exact (htend_all f).add (htend_all g)
        exact hsum.limUnder_eq
      map_smul' := fun c f ↦ by
        have hsm : Tendsto (fun j ↦ ∫ x, (c • f) x ∂(ν (φ j))) atTop
            (𝓝 (c * limUnder atTop (fun j ↦ ∫ x, f x ∂(ν (φ j))))) := by
          have heq : (fun j ↦ ∫ x, (c • f) x ∂(ν (φ j))) =
              fun j ↦ c * ∫ x, f x ∂(ν (φ j)) := funext fun j ↦ integral_smul c (f : _ → ℝ)
          rw [heq]; exact (htend_all f).const_mul c
        exact hsm.limUnder_eq }
  let L : CompactlySupportedContinuousMap (EuclideanSpace ℝ (Fin d)) ℝ →ₚ[ℝ] ℝ :=
    PositiveLinearMap.mk₀ L_lin fun f hf ↦ by
      have hnn : ∀ j, 0 ≤ ∫ x, f x ∂(ν (φ j)) := fun j ↦ integral_nonneg fun x ↦ hf x
      exact ge_of_tendsto (htend_all f) (Eventually.of_forall hnn)
  let τ : Measure (EuclideanSpace ℝ (Fin d)) := RealRMK.rieszMeasure L
  have hτ_fin : IsFiniteMeasureOnCompacts τ :=
    (RealRMK.regular_rieszMeasure L).toIsFiniteMeasureOnCompacts
  refine ⟨τ, φ, hτ_fin, hφ_mono, fun f ↦ ?_⟩
  rw [RealRMK.integral_rieszMeasure L f]
  exact htend_all f

/-- **Lev–Matolcsi theorem**: every bounded spectral set $\Omega \subseteq \mathbb{R}^d$ weakly
tiles its complement. -/
theorem IsSpectralSet.weaklyTilesComplement {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hbdd : Bornology.IsBounded Ω)
    (hspec : IsSpectralSet Ω) : WeaklyTilesComplement Ω := by
  classical
  obtain ⟨hmeas, hpos, hfin, hspec_meas⟩ := isSpectralSet_iff.mp hspec
  obtain ⟨Λ, hpair⟩ := (isSpectralMeasure_iff _).mp hspec_meas
  have hprob : IsProbabilityMeasure ((volume Ω)⁻¹ • volume.restrict Ω) :=
    isProbabilityMeasure_normalized_restrict hpos hfin
  have hΛ_ne : Λ.Nonempty := by
    by_contra h_empty
    rw [Set.not_nonempty_iff_eq_empty] at h_empty
    have hsum1 := (isSpectralPair_iff_spectralSum_eq_one _ Λ).mp hpair 0
    rw [h_empty, spectralSum_def] at hsum1
    simp at hsum1
  obtain ⟨R₀, hΩ_sub0⟩ := hbdd.subset_closedBall 0
  let R₀' : ℝ := max R₀ 0
  have hΩ_sub : Ω ⊆ closedBall (0 : EuclideanSpace ℝ (Fin d)) R₀' :=
    hΩ_sub0.trans (closedBall_subset_closedBall (le_max_left _ _))
  obtain ⟨δ, hδ_pos, C₀, hC₀, hsep, hpack⟩ := exists_ball_packing_of_isSpectralPair hpair
  choose R_k hR_k_ge hR_sub_nn hR_in_ne hR_ratio using
    fun k : ℕ ↦ lm22_choose_radii hΛ_ne hδ_pos hC₀ hpack k
  let A_in : ℕ → Finset Λ := fun k ↦
    ((hpack 0 (R_k k - (k + 1 : ℝ)) (hR_sub_nn k)).1.toFinset).subtype (· ∈ Λ)
  let A : ℕ → Finset Λ := fun k ↦
    ((hpack 0 (R_k k) (by linarith [hR_sub_nn k])).1.toFinset).subtype (· ∈ Λ)
  have hA_in_sub : ∀ k, A_in k ⊆ A k := fun k l hl ↦ by
    simp only [A_in, A, Finset.mem_subtype, Set.Finite.mem_toFinset, Set.mem_inter_iff,
      mem_closedBall, dist_zero_right] at hl ⊢
    exact ⟨hl.1, hl.2.trans (by linarith)⟩
  have hA_in_mem : ∀ k l, l ∈ A_in k → ‖l.val‖ ≤ R_k k - (k + 1 : ℝ) := fun k l hl ↦ by
    simp only [A_in, Finset.mem_subtype, Set.Finite.mem_toFinset, Set.mem_inter_iff,
      mem_closedBall, dist_zero_right] at hl
    exact hl.2
  have hA_not_mem : ∀ k l, l ∉ A k → R_k k < ‖l.val‖ := fun k l hl ↦ by
    simp only [A, Finset.mem_subtype, Set.Finite.mem_toFinset, Set.mem_inter_iff,
      mem_closedBall, dist_zero_right, l.property, true_and, not_le] at hl
    exact hl
  have h_card_eq : ∀ (r : ℝ) (hr : 0 ≤ r),
      (((hpack 0 r hr).1.toFinset).subtype (· ∈ Λ)).card = (Λ ∩ closedBall 0 r).ncard := by
    intro r hr
    let S : Finset Λ := ((hpack 0 r hr).1.toFinset).subtype (· ∈ Λ)
    have himg : S.image Subtype.val = (hpack 0 r hr).1.toFinset := by
      ext x; simp only [Finset.mem_image, S, Finset.mem_subtype, Set.Finite.mem_toFinset,
        Set.mem_inter_iff]
      exact ⟨fun ⟨l, hl, h⟩ ↦ h ▸ ⟨l.property, hl.2⟩, fun hx ↦ ⟨⟨x, hx.1⟩, hx, rfl⟩⟩
    rw [← Finset.card_image_of_injective S Subtype.coe_injective, himg, ← Set.ncard_coe_finset,
      Set.Finite.coe_toFinset]
  have hA_card_pos : ∀ k, 0 < (A k).card := fun k ↦ by
    obtain ⟨l, hlΛ, hlb⟩ := hR_in_ne k
    refine Finset.card_pos.mpr ⟨⟨l, hlΛ⟩, hA_in_sub k ?_⟩
    simp only [A_in, Finset.mem_subtype, Set.Finite.mem_toFinset]
    exact ⟨hlΛ, hlb⟩
  have hA_ratio : ∀ k : ℕ, ((A k).card : ℝ) ≤ (1 + (k + 1 : ℝ)⁻¹) * ((A_in k).card : ℝ) := by
    intro k
    change ((((hpack 0 (R_k k)
        (by linarith [hR_sub_nn k])).1.toFinset).subtype (· ∈ Λ)).card : ℝ) ≤
      (1 + (k + 1 : ℝ)⁻¹) * ((((hpack 0 (R_k k - (k + 1 : ℝ))
        (hR_sub_nn k)).1.toFinset).subtype (· ∈ Λ)).card : ℝ)
    rw [h_card_eq _ (by linarith [hR_sub_nn k]), h_card_eq _ (hR_sub_nn k)]
    exact hR_ratio k
  let ν : ℕ → Measure (EuclideanSpace ℝ (Fin d)) := fun k ↦ fejerMeasure (A k) (volume.real Ω)
  have hvol_pos : 0 < volume.real Ω := ENNReal.toReal_pos hpos.ne' hfin.ne
  have hν_fin : ∀ k, IsFiniteMeasureOnCompacts (ν k) :=
    fun k ↦ fejerMeasure_isFiniteMeasureOnCompacts (A k) hvol_pos
  have hν_bd : ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ,
      (ν k (closedBall (0 : EuclideanSpace ℝ (Fin d)) (N + 2 : ℝ))).toReal ≤ C := by
    intro N
    refine ⟨((volume Ω)⁻¹ * volume (closedBall (0 : EuclideanSpace ℝ (Fin d))
        ((N + 2 : ℝ) + R₀'))).toReal, ENNReal.toReal_nonneg, fun k ↦ ?_⟩
    have hA_ne : (A k).Nonempty := Finset.card_pos.mp (hA_card_pos k)
    have hle := fejerMeasure_closedBall_le hmeas hpos hfin hpair hΩ_sub (A k) hA_ne (N + 2 : ℝ)
    have hfin_rhs : (volume Ω)⁻¹ * volume (closedBall (0 : EuclideanSpace ℝ (Fin d))
        ((N + 2 : ℝ) + R₀')) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hpos.ne')
        (isCompact_closedBall _ _).measure_lt_top.ne
    exact ENNReal.toReal_mono hfin_rhs hle
  obtain ⟨τ, φ, hτ_fin, hφ_mono, hφ_tend⟩ := vague_subseq_limit ν hν_fin hν_bd
  have hτ_ball_ge :
      ∀ m : ℕ, 1 ≤ τ (closedBall (0 : EuclideanSpace ℝ (Fin d)) ((m + 1 : ℝ)⁻¹)) := by
    intro m
    obtain ⟨ψ, _, hψ_le1, hψ_supp, hψ_ge⟩ :=
      fejerMeasure_closedBall_ge hmeas hpos hfin hpair hδ_pos hsep hΩ_sub
        A_in A hA_in_sub hA_in_mem hA_not_mem hA_card_pos hA_ratio
        (by positivity : (0 : ℝ) < (m + 1 : ℝ)⁻¹)
    have h1_le_int : 1 ≤ ∫ x, ψ x ∂τ := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨K₀, hK₀⟩ := hψ_ge ε hε
      have hev : ∀ᶠ j in atTop, 1 - ε ≤ ∫ x, ψ x ∂(ν (φ j)) := by
        rw [eventually_atTop]
        exact ⟨K₀, fun j hj ↦ hK₀ (φ j) (hj.trans (hφ_mono.id_le j))⟩
      have hle : 1 - ε ≤ ∫ x, ψ x ∂τ := ge_of_tendsto (hφ_tend ψ) hev
      linarith
    have hτ_ball_fin : τ (closedBall (0 : EuclideanSpace ℝ (Fin d)) ((m + 1 : ℝ)⁻¹)) ≠ ⊤ :=
      (isCompact_closedBall _ _).measure_lt_top.ne
    have hint_le_meas : ∫ x, ψ x ∂τ ≤
        (τ (closedBall (0 : EuclideanSpace ℝ (Fin d)) ((m + 1 : ℝ)⁻¹))).toReal := by
      have hψ_compl : ∀ x ∉ closedBall (0 : EuclideanSpace ℝ (Fin d)) ((m + 1 : ℝ)⁻¹), ψ x = 0 :=
        fun x hx ↦ by_contra fun h0 ↦ hx (hψ_supp x h0)
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hψ_compl]
      calc ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin d)) ((m + 1 : ℝ)⁻¹), ψ x ∂τ
          ≤ ∫ _ in closedBall (0 : EuclideanSpace ℝ (Fin d)) ((m + 1 : ℝ)⁻¹), (1 : ℝ) ∂τ :=
            integral_mono (ψ.continuous.continuousOn.integrableOn_compact
              (isCompact_closedBall _ _)) (integrableOn_const hτ_ball_fin) hψ_le1
        _ = (τ (closedBall (0 : EuclideanSpace ℝ (Fin d)) ((m + 1 : ℝ)⁻¹))).toReal := by
            rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def]
    have hreal_ge : 1 ≤ (τ (closedBall (0 : EuclideanSpace ℝ (Fin d)) ((m + 1 : ℝ)⁻¹))).toReal :=
      h1_le_int.trans hint_le_meas
    simpa [ENNReal.ofReal_toReal hτ_ball_fin] using ENNReal.ofReal_le_ofReal hreal_ge
  have hτ_zero_ge : 1 ≤ τ ({0} : Set (EuclideanSpace ℝ (Fin d))) := by
    have hinter : (⋂ m : ℕ, closedBall (0 : EuclideanSpace ℝ (Fin d)) ((m + 1 : ℝ)⁻¹)) = {0} := by
      ext x; simp only [Set.mem_iInter, mem_closedBall, dist_zero_right, Set.mem_singleton_iff]
      refine ⟨fun hx ↦ norm_eq_zero.mp (le_antisymm ?_ (norm_nonneg x)), fun hx m ↦ by
        rw [hx, norm_zero]; positivity⟩
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
      have hxm := hx m
      rw [one_div] at hm; linarith
    have htend := tendsto_measure_iInter_atTop
      (s := fun m : ℕ ↦ closedBall (0 : EuclideanSpace ℝ (Fin d)) ((m + 1 : ℝ)⁻¹))
      (fun _ ↦ measurableSet_closedBall.nullMeasurableSet)
      (fun m n hmn ↦ closedBall_subset_closedBall
        (inv_anti₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ hmn)))
      ⟨0, (IsCompact.measure_lt_top (μ := τ) (isCompact_closedBall _ _)).ne⟩
    rw [hinter] at htend; exact ge_of_tendsto htend (Eventually.of_forall hτ_ball_ge)
  let μ : Measure (EuclideanSpace ℝ (Fin d)) :=
    τ.restrict ({0}ᶜ) + (τ {0} - 1) • Measure.dirac 0
  have hτ_zero_fin : τ {0} ≠ ⊤ := (isCompact_singleton (x := 0)).measure_lt_top.ne
  have hμ_fin : IsFiniteMeasureOnCompacts μ := ⟨fun K hK ↦ by
    rw [add_apply, smul_apply, smul_eq_mul]
    exact ENNReal.add_lt_top.mpr
      ⟨(Measure.restrict_le_self K).trans_lt hK.measure_lt_top,
        ENNReal.mul_lt_top (lt_of_le_of_lt tsub_le_self hτ_zero_fin.lt_top)
          (Measure.dirac_apply' 0 hK.measurableSet ▸
            by by_cases h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ K <;> simp [h0])⟩⟩
  have hτ_split : τ = μ + Measure.dirac 0 := by
    ext S hS
    rw [← Measure.restrict_add_restrict_compl (measurableSet_singleton 0) (μ := τ)]
    simp only [add_apply, smul_apply, smul_eq_mul, Measure.restrict_apply hS, μ]
    by_cases h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ S
    · have hS0 : S ∩ {0} = {0} := Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr h0)
      rw [hS0, Measure.dirac_apply' 0 hS, Set.indicator_of_mem h0, Pi.one_apply, mul_one,
        add_assoc (τ (S ∩ {0}ᶜ)), tsub_add_cancel_of_le hτ_zero_ge, add_comm]
    · have hS0 : S ∩ {0} = ∅ := Set.inter_singleton_eq_empty.mpr h0
      rw [hS0, measure_empty, zero_add, Measure.dirac_apply' 0 hS,
        Set.indicator_of_notMem h0, mul_zero, add_zero, add_zero]
  have h_conv_eq : ∀ (η : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasureOnCompacts η]
      (g : EuclideanSpace ℝ (Fin d) → ℝ), ContDiff ℝ ∞ g → HasCompactSupport g →
      ∃ G : CompactlySupportedContinuousMap (EuclideanSpace ℝ (Fin d)) ℝ,
        (∀ y, G y = ∫ x in Ω, g (x + y) ∂volume) ∧
        ∫ y, G y ∂η = ∫ u, g u * (η {y | u - y ∈ Ω}).toReal ∂volume := by
    intro η hη g hg_cd hg_supp
    obtain ⟨M_g, hM_g⟩ := hg_supp.exists_bound_of_continuous hg_cd.continuous
    obtain ⟨R_g, hR_g⟩ := (hg_supp.isCompact.isBounded).subset_closedBall 0
    let R_g' : ℝ := max R_g 0
    have hg_out : ∀ u ∉ closedBall (0 : EuclideanSpace ℝ (Fin d)) R_g', g u = 0 := fun u hu ↦ by
      by_contra hg0
      have huR : ‖u‖ ≤ R_g := by
        simpa [mem_closedBall, dist_zero_right] using hR_g (subset_tsupport _ hg0)
      have huN : R_g' < ‖u‖ := by simpa [mem_closedBall, dist_zero_right, not_le] using hu
      linarith [le_max_left R_g 0]
    let G_fun : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ∫ x in Ω, g (x + y) ∂volume
    have hG_cont : Continuous G_fun := by
      refine continuous_of_dominated (fun y ↦
        (hg_cd.continuous.comp
          (continuous_id.add continuous_const)).aestronglyMeasurable.restrict)
        (fun y ↦ ae_of_all _ fun x ↦ hM_g (x + y)) (integrableOn_const hfin.ne)
        (ae_of_all _ fun x ↦ hg_cd.continuous.comp (continuous_const.add continuous_id))
    have hG_supp_ball : ∀ y ∉ closedBall (0 : EuclideanSpace ℝ (Fin d)) (R_g' + R₀'),
        G_fun y = 0 := fun y hy ↦ by
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ hg_out (x + y) fun hxy ↦ ?_
      have hxR : ‖x‖ ≤ R₀' := by simpa [mem_closedBall, dist_zero_right] using hΩ_sub hx
      have hxyR : ‖x + y‖ ≤ R_g' := by simpa [mem_closedBall, dist_zero_right] using hxy
      have hyR : R_g' + R₀' < ‖y‖ := by simpa [mem_closedBall, dist_zero_right, not_le] using hy
      have htri : ‖y‖ ≤ ‖x + y‖ + ‖x‖ := by
        simpa [add_sub_cancel_left] using norm_sub_le (x + y) x
      linarith
    have hG_supp : HasCompactSupport G_fun :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (R_g' + R₀'))
        fun y hy ↦ by_contra fun hny ↦ hy (hG_supp_ball y hny)
    let G : CompactlySupportedContinuousMap (EuclideanSpace ℝ (Fin d)) ℝ :=
      ⟨⟨G_fun, hG_cont⟩, hG_supp⟩
    refine ⟨G, fun _ ↦ rfl, ?_⟩
    let B_g : Set (EuclideanSpace ℝ (Fin d)) := closedBall 0 R_g'
    let B_G : Set (EuclideanSpace ℝ (Fin d)) := closedBall 0 (R_g' + R₀')
    let μ_g : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict B_g
    let η_G : Measure (EuclideanSpace ℝ (Fin d)) := η.restrict B_G
    have hμ_g_fin : IsFiniteMeasure μ_g :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall _ _).measure_lt_top⟩
    have hη_G_fin : IsFiniteMeasure η_G :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall _ _).measure_lt_top⟩
    have hF_int : Integrable (Function.uncurry fun u y ↦
        if u - y ∈ Ω then g u else 0) (μ_g.prod η_G) := by
      refine (integrable_const M_g).mono' ?_ (ae_of_all _ fun ⟨u, y⟩ ↦ ?_)
      · exact (Measurable.ite (hmeas.preimage (measurable_fst.sub measurable_snd))
          (hg_cd.continuous.measurable.comp measurable_fst) measurable_const).aestronglyMeasurable
      · dsimp only [Function.uncurry]; split_ifs
        · exact hM_g u
        · rw [norm_zero]; exact (norm_nonneg (g 0)).trans (hM_g 0)
    have hG_inner : ∀ y, G y = ∫ u in B_g, (if u - y ∈ Ω then g u else 0) ∂volume := fun y ↦ by
      change (∫ x in Ω, g (x + y) ∂volume) = _
      rw [← integral_indicator hmeas, ← integral_add_right_eq_self _ (-y)]
      have heq_in : (fun x ↦ Ω.indicator (fun t ↦ g (t + y)) (x + -y)) =
          fun x ↦ if x - y ∈ Ω then g x else 0 := by
        ext x; rw [← sub_eq_add_neg]; by_cases hx : x - y ∈ Ω <;> simp [hx]
      rw [heq_in]
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu ↦ by
        split_ifs <;> [exact hg_out u hu; rfl]).symm
    have hset_sub : ∀ u ∈ B_g, {y : EuclideanSpace ℝ (Fin d) | u - y ∈ Ω} ⊆ B_G :=
      fun u hu y hy ↦ by
        have huR : ‖u‖ ≤ R_g' := by simpa [B_g, mem_closedBall, dist_zero_right] using hu
        have huyR : ‖u - y‖ ≤ R₀' := by simpa [mem_closedBall, dist_zero_right] using hΩ_sub hy
        have htri : ‖y‖ ≤ ‖u‖ + ‖u - y‖ := by simpa [norm_sub_rev] using norm_sub_le u (u - y)
        simpa [B_G, mem_closedBall, dist_zero_right] using htri.trans (add_le_add huR huyR)
    have hrhs_inner : ∀ u ∈ B_g,
        ∫ y in B_G, (if u - y ∈ Ω then g u else 0) ∂η = g u * (η {y | u - y ∈ Ω}).toReal :=
      fun u hu ↦ by
        have hm : MeasurableSet {y : EuclideanSpace ℝ (Fin d) | u - y ∈ Ω} :=
          hmeas.preimage (measurable_const.sub measurable_id)
        have h_eq : (fun y ↦ if u - y ∈ Ω then g u else 0) =
            {y | u - y ∈ Ω}.indicator (fun _ ↦ g u) := by
          ext y; by_cases hy : u - y ∈ Ω <;> simp [hy]
        rw [h_eq, setIntegral_indicator hm, setIntegral_const, smul_eq_mul, measureReal_def,
          Set.inter_eq_right.mpr (hset_sub u hu), mul_comm]
    have hG_out : ∀ y ∉ B_G, G y = 0 := hG_supp_ball
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hG_out]
    calc ∫ y in B_G, G y ∂η
        = ∫ y in B_G, ∫ u in B_g, (if u - y ∈ Ω then g u else 0) ∂volume ∂η :=
          integral_congr_ae (ae_of_all _ fun y ↦ hG_inner y)
      _ = ∫ u in B_g, ∫ y in B_G, (if u - y ∈ Ω then g u else 0) ∂η ∂volume :=
          (integral_integral_swap hF_int).symm
      _ = ∫ u in B_g, g u * (η {y | u - y ∈ Ω}).toReal ∂volume :=
          setIntegral_congr_fun measurableSet_closedBall hrhs_inner
      _ = ∫ u, g u * (η {y | u - y ∈ Ω}).toReal ∂volume :=
          setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu ↦ by simp [hg_out u hu]
  have hτ_ae_one : ∀ᵐ x ∂volume, τ {y | x - y ∈ Ω} = 1 := by
    have hτ_fin_set : ∀ x, τ {y | x - y ∈ Ω} ≠ ⊤ := fun x ↦ by
      have hsub : {y : EuclideanSpace ℝ (Fin d) | x - y ∈ Ω} ⊆ closedBall 0 (‖x‖ + R₀') :=
        fun y hy ↦ by
          have hxyR : ‖x - y‖ ≤ R₀' := by simpa [mem_closedBall, dist_zero_right] using hΩ_sub hy
          have htri : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by
            simpa [norm_sub_rev] using norm_sub_le x (x - y)
          simpa [mem_closedBall, dist_zero_right] using htri.trans (add_le_add le_rfl hxyR)
      exact ((measure_mono hsub).trans_lt (isCompact_closedBall _ _).measure_lt_top).ne
    have hτ_meas :
        Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ (τ {y | x - y ∈ Ω}).toReal) := by
      have hmeas_prod : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          if p.1 - p.2 ∈ Ω then (1 : ℝ≥0∞) else 0) :=
        Measurable.ite (hmeas.preimage (measurable_fst.sub measurable_snd))
          measurable_const measurable_const
      have hm_enn : Measurable fun x ↦ τ {y | x - y ∈ Ω} := by
        have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦ τ {y | x - y ∈ Ω}) =
            fun x ↦ ∫⁻ y, (if x - y ∈ Ω then (1 : ℝ≥0∞) else 0) ∂τ := funext fun x ↦ by
          have hm : MeasurableSet {y | x - y ∈ Ω} :=
            hmeas.preimage (measurable_const.sub measurable_id)
          rw [show (fun y ↦ if x - y ∈ Ω then (1 : ℝ≥0∞) else 0) =
              {y | x - y ∈ Ω}.indicator (fun _ ↦ 1) from by ext y; by_cases hy : x - y ∈ Ω <;>
                simp [hy],
            lintegral_indicator hm, setLIntegral_one]
        rw [heq]; exact hmeas_prod.lintegral_prod_right'
      exact hm_enn.ennreal_toReal
    have hloc_int : LocallyIntegrable
        (fun x : EuclideanSpace ℝ (Fin d) ↦ (τ {y | x - y ∈ Ω}).toReal) volume := by
      rw [locallyIntegrable_iff]
      intro K hK
      obtain ⟨R_K, hK_sub⟩ := hK.isBounded.subset_closedBall 0
      let M_K : ℝ := (τ (closedBall (0 : EuclideanSpace ℝ (Fin d)) (R_K + R₀'))).toReal
      refine (integrableOn_const hK.measure_lt_top.ne (C := M_K)).mono'
        hτ_meas.aestronglyMeasurable.restrict
        ((ae_restrict_mem hK.measurableSet).mono fun x hx ↦ ?_)
      have hsub : {y : EuclideanSpace ℝ (Fin d) | x - y ∈ Ω} ⊆ closedBall 0 (R_K + R₀') :=
        fun y hy ↦ by
          have hxR : ‖x‖ ≤ R_K := by simpa [mem_closedBall, dist_zero_right] using hK_sub hx
          have hxyR : ‖x - y‖ ≤ R₀' := by simpa [mem_closedBall, dist_zero_right] using hΩ_sub hy
          have htri : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by
            simpa [norm_sub_rev] using norm_sub_le x (x - y)
          simpa [mem_closedBall, dist_zero_right] using htri.trans (add_le_add hxR hxyR)
      rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.toReal_mono (isCompact_closedBall _ _).measure_lt_top.ne (measure_mono hsub)
    have hae_real : ∀ᵐ x ∂volume, (τ {y | x - y ∈ Ω}).toReal = 1 := by
      refine ae_eq_of_integral_contDiff_smul_eq hloc_int (locallyIntegrable_const 1)
        fun g hg_cd hg_supp ↦ ?_
      obtain ⟨G, hG_eq, hG_τ⟩ := h_conv_eq τ g hg_cd hg_supp
      have hG_ν : ∀ j : ℕ, ∫ y, G y ∂(ν (φ j)) = ∫ u, g u ∂volume := fun j ↦ by
        obtain ⟨G', hG'_eq, hG'_ν⟩ := h_conv_eq (ν (φ j)) g hg_cd hg_supp
        have hGG' : G = G' := by ext y; rw [hG_eq y, hG'_eq y]
        rw [hGG', hG'_ν]
        refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
        have hA_ne : (A (φ j)).Nonempty := Finset.card_pos.mp (hA_card_pos (φ j))
        dsimp only [ν]
        rw [fejerMeasure_sub_mem_eq_one hmeas hpos hfin hpair (A (φ j)) hA_ne u,
          ENNReal.toReal_one, mul_one]
      have htend_const : Tendsto (fun j ↦ ∫ y, G y ∂(ν (φ j))) atTop (𝓝 (∫ u, g u ∂volume)) := by
        simp_rw [hG_ν]; exact tendsto_const_nhds
      have heq_int : ∫ y, G y ∂τ = ∫ u, g u ∂volume :=
        tendsto_nhds_unique (hφ_tend G) htend_const
      rw [hG_τ] at heq_int
      simpa [smul_eq_mul, mul_one] using heq_int
    filter_upwards [hae_real] with x hx
    rw [← ENNReal.ofReal_toReal (hτ_fin_set x), hx, ENNReal.ofReal_one]
  refine weaklyTilesComplement_iff.mpr ⟨μ, weaklyTilesComplementWith_iff.mpr ⟨hmeas, hμ_fin, ?_⟩⟩
  filter_upwards [hτ_ae_one] with x hx
  have hm_set : MeasurableSet {y : EuclideanSpace ℝ (Fin d) | x - y ∈ Ω} :=
    hmeas.preimage (measurable_const.sub measurable_id)
  have hτ_eval : τ {y | x - y ∈ Ω} =
      μ {y | x - y ∈ Ω} + Measure.dirac 0 {y | x - y ∈ Ω} := by
    rw [hτ_split, add_apply]
  rw [hτ_eval, Measure.dirac_apply' 0 hm_set] at hx
  by_cases hxΩ : x ∈ Ω
  · have hmem : (0 : EuclideanSpace ℝ (Fin d)) ∈ {y | x - y ∈ Ω} := by simp [hxΩ]
    rw [Set.indicator_of_mem hmem, Pi.one_apply] at hx
    have hμ0 : μ {y | x - y ∈ Ω} = 0 := by
      have h_le : μ {y | x - y ∈ Ω} + 1 ≤ 0 + 1 := by rw [hx, zero_add]
      exact le_antisymm (ENNReal.add_le_add_iff_right ENNReal.one_ne_top |>.mp h_le) bot_le
    simp [hxΩ, hμ0]
  · have hnmem : (0 : EuclideanSpace ℝ (Fin d)) ∉ {y | x - y ∈ Ω} := by simp [hxΩ]
    rw [Set.indicator_of_notMem hnmem, add_zero] at hx
    simp [hxΩ, hx]

/-- One-dimensional specialization of the **Lev–Matolcsi theorem**: every bounded spectral set
$E \subseteq \mathbb{R}$ weakly tiles its complement. -/
theorem IsSpectralSet.weaklyTilesComplementReal {E : Set ℝ}
    (hbdd : Bornology.IsBounded E)
    (hspec : IsSpectralSet ((fun t : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ t)) '' E)) :
    WeaklyTilesComplementReal E := by
  have hbdd' : Bornology.IsBounded ((fun t : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ t)) '' E) := by
    obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp hbdd
    rw [Metric.isBounded_image_iff]
    refine ⟨C, fun x hx y hy ↦ ?_⟩
    rw [dist_eq_norm, show WithLp.toLp 2 (fun _ : Fin 1 ↦ x) - WithLp.toLp 2 (fun _ : Fin 1 ↦ y) =
      finOne (x - y) from rfl, finOne_norm, ← Real.dist_eq]
    exact hC hx hy
  exact (weaklyTilesComplementReal_iff_finOne E).mpr (hspec.weaklyTilesComplement hbdd')

end WeakTilingTheorem

end MeasureTheory
