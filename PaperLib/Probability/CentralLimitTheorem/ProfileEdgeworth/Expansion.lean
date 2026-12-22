module

public import PaperLib.Probability.CentralLimitTheorem.ProfileEdgeworth.SaddleBound

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Kabluchko--Marynych--Sulzbach Lattice Edgeworth Expansions

This module proves Theorem 2.1 of Kabluchko, Marynych, and Sulzbach (2017), establishing uniform
arbitrary-order saddle-point Edgeworth expansions on `ℤ` for sequences of lattice profiles whose
cumulant-modulated bilateral Laplace transforms converge locally uniformly with polynomial rate on
horizontal complex strips:

1. **Uniform lattice Edgeworth expansion (`kms_lattice_edgeworth_expansion`)**: complete saddle
   point proof of Kabluchko--Marynych--Sulzbach Theorem 2.1 uniformly over `k ∈ ℤ` and compact
   saddle intervals `K ⊆ (β₁, β₂)` (both pointwise-uniform and `⨆`-supremum formulations).
2. **Exponential cumulant specialization (`kms_exp_lattice_edgeworth_expansion`)**: specialization
   to `φ = Complex.exp`, matching logarithmic and local depth-profile expansions for random trees.
3. **Non-vacuity benchmark (`poissonLatticeProfile`)**: verification that the unnormalized Poisson
   lattice profile `k ↦ w^k / k!` satisfies all hypotheses of the exponential KMS expansion at
   every order `r ∈ ℕ` on arbitrary bounded saddle intervals.

## Main declarations

* `ProbabilityTheory.kms_lattice_edgeworth_expansion`,
  `ProbabilityTheory.kms_lattice_edgeworth_expansion_iSup`: general KMS uniform lattice Edgeworth
  expansion on `ℤ`.
* `ProbabilityTheory.kms_exp_lattice_edgeworth_expansion`,
  `ProbabilityTheory.kms_exp_lattice_edgeworth_expansion_iSup`: exponential cumulant specialization
  (`φ = Complex.exp`).
* `ProbabilityTheory.poissonLatticeProfile`,
  `ProbabilityTheory.bilateralLatticeLaplace_poissonLatticeProfile`,
  `ProbabilityTheory.kms_exp_poissonLatticeProfile_expansion`: non-vacuity benchmark on the
  unnormalized Poisson lattice profile.

## References

* Emmanuel Kammerer, *Depth profile of depth-weighted trees with bounded weights*,
  arXiv:2607.05366 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Topology ENNReal BigOperators
open Filter MeasureTheory Set

namespace ProbabilityTheory

/-! ### Kabluchko--Marynych--Sulzbach Lattice Edgeworth Expansion -/

private lemma analyticAt_iteratedDeriv_exp_aux {f : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (k : ℕ) : AnalyticAt ℂ (iteratedDeriv k f) z := by
  induction k generalizing f with
  | zero => simpa [iteratedDeriv_zero] using hf
  | succ k ih => simpa only [iteratedDeriv_succ'] using ih hf.deriv

private lemma tendsto_rpow_mul_exp_neg_rpow_atTop {w : ℕ → ℝ}
    (hw : Filter.Tendsto w Filter.atTop Filter.atTop) (a c α : ℝ) (hc : 0 < c) (hα : 0 < α) :
    Filter.Tendsto (fun n ↦ (w n) ^ a * Real.exp (-c * (w n) ^ α)) Filter.atTop (𝓝 0) := by
  have hy : Filter.Tendsto (fun n ↦ (w n) ^ α) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hα).comp hw
  have hbase := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (a / α) c hc).comp hy
  refine hbase.congr' ?_
  filter_upwards [hw.eventually_gt_atTop 0] with n hwn
  dsimp only [Function.comp_def]
  rw [← Real.rpow_mul hwn.le, mul_div_cancel₀ _ hα.ne']

private lemma exists_kms_saddle_params {φ W_inf : ℂ → ℂ} {β₁ β₂ η : ℝ} (r : ℕ) (hη : 0 < η)
    (hφ_diff : DifferentiableOn ℂ φ (complexStrip β₁ β₂ η))
    (hW_diff : DifferentiableOn ℂ W_inf (complexStrip β₁ β₂ η))
    (hφ2_pos : ∀ x ∈ Set.Ioo β₁ β₂, 0 < (iteratedDeriv 2 φ (x : ℂ)).re)
    (hW_ne : ∀ β ∈ Set.Ioo β₁ β₂, W_inf (β : ℂ) ≠ 0)
    {K : Set ℝ} (hK : IsCompact K) (hK_sub : K ⊆ Set.Ioo β₁ β₂) (hKne : K.Nonempty) :
    ∃ (b₁ b₂ δ_s M₃ MW σ_min δ CP : ℝ),
      β₁ < b₁ ∧ b₂ < β₂ ∧ K ⊆ Set.Icc b₁ b₂ ∧ Set.Icc b₁ b₂ ⊆ Set.Ioo β₁ β₂ ∧
      0 < δ_s ∧ 0 < M₃ ∧ 0 < MW ∧ 0 < σ_min ∧ 0 < δ ∧ δ < Real.pi ∧ δ ≤ δ_s / 2 ∧
      M₃ * δ ≤ σ_min ^ 2 / 4 ∧ 0 < CP ∧
      IsCompact (Set.Icc b₁ b₂ ×ℂ Set.Icc (-δ) δ) ∧
      (Set.Icc b₁ b₂ ×ℂ Set.Icc (-δ) δ) ⊆ complexStrip β₁ β₂ η ∧
      (∀ β ∈ Set.Icc b₁ b₂, ∀ v : ℂ, ‖v‖ ≤ δ_s → (β : ℂ) + v ∈ complexStrip β₁ β₂ η) ∧
      (∀ β ∈ Set.Icc b₁ b₂, ∀ v : ℂ, ‖v‖ ≤ δ_s → ‖cubicTaylorRemainder φ β v‖ ≤ M₃) ∧
      (∀ β ∈ Set.Icc b₁ b₂, ∀ v : ℂ, ‖v‖ ≤ δ_s → ‖W_inf ((β : ℂ) + v)‖ ≤ MW) ∧
      (∀ β ∈ Set.Icc b₁ b₂, σ_min ≤ Real.sqrt (iteratedDeriv 2 φ (β : ℂ)).re) ∧
      (∀ j ∈ Finset.range (r + 1), ∀ m ∈ Finset.range (3 * j + 1), ∀ β ∈ Set.Icc b₁ b₂,
        |(W_inf (β : ℂ)).re * (kmsJetPoly φ W_inf β j).coeff m| ≤ CP) := by
  have hinf_mem : sInf K ∈ Set.Ioo β₁ β₂ := hK_sub (hK.sInf_mem hKne)
  have hsup_mem : sSup K ∈ Set.Ioo β₁ β₂ := hK_sub (hK.sSup_mem hKne)
  let b₁ : ℝ := (β₁ + sInf K) / 2
  let b₂ : ℝ := (sSup K + β₂) / 2
  have hb₁ : β₁ < b₁ := by dsimp only [b₁]; linarith [hinf_mem.1]
  have hb₂ : b₂ < β₂ := by dsimp only [b₂]; linarith [hsup_mem.2]
  have hb_K : K ⊆ Set.Icc b₁ b₂ := fun β hβ ↦ by
    dsimp only [b₁, b₂]
    exact ⟨by linarith [csInf_le hK.bddBelow hβ, hinf_mem.1],
      by linarith [le_csSup hK.bddAbove hβ, hsup_mem.2]⟩
  have hb₁₂ : b₁ ≤ b₂ := by
    obtain ⟨β₀, hβ₀⟩ := hKne
    exact (hb_K hβ₀).1.trans (hb_K hβ₀).2
  have hIcc_sub : Set.Icc b₁ b₂ ⊆ Set.Ioo β₁ β₂ := fun x hx ↦
    ⟨hb₁.trans_le hx.1, hx.2.trans_lt hb₂⟩
  let δ_s : ℝ := min ((b₁ - β₁) / 2) (min ((β₂ - b₂) / 2) (η / 2))
  have hδs_pos : 0 < δ_s := lt_min (by linarith) (lt_min (by linarith) (half_pos hη))
  have hδs_1 : δ_s ≤ (b₁ - β₁) / 2 := min_le_left _ _
  have hδs_2 : δ_s ≤ (β₂ - b₂) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδs_3 : δ_s ≤ η / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hR_strip := compact_reProdIm_subset_complexStrip (β₁ := β₁) (β₂ := β₂) (η := η)
    (b₁ := b₁ - δ_s) (b₂ := b₂ + δ_s) (d := δ_s)
    (by linarith) (by linarith) (by linarith)
  let R_strip : Set ℂ := Set.Icc (b₁ - δ_s) (b₂ + δ_s) ×ℂ Set.Icc (-δ_s) δ_s
  have hmem_Rstrip : ∀ β ∈ Set.Icc b₁ b₂, ∀ v : ℂ, ‖v‖ ≤ δ_s → (β : ℂ) + v ∈ R_strip := by
    intro β hβ v hv
    have hvre : |v.re| ≤ δ_s := (Complex.abs_re_le_norm v).trans hv
    have hvim : |v.im| ≤ δ_s := (Complex.abs_im_le_norm v).trans hv
    simp only [R_strip, Complex.mem_reProdIm, Set.mem_Icc, Complex.add_re,
      Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, zero_add]
    exact ⟨⟨by linarith [(abs_le.mp hvre).1, hβ.1], by linarith [(abs_le.mp hvre).2, hβ.2]⟩,
      abs_le.mp hvim⟩
  have hS_open : IsOpen (complexStrip β₁ β₂ η) := isOpen_complexStrip β₁ β₂ η
  have hφ_an : AnalyticOnNhd ℂ φ (complexStrip β₁ β₂ η) := hφ_diff.analyticOnNhd hS_open
  have hφ3_strip : ContinuousOn (iteratedDeriv 3 φ) (complexStrip β₁ β₂ η) :=
    fun z hz ↦ (analyticAt_iteratedDeriv_exp_aux (hφ_an z hz) 3).continuousAt.continuousWithinAt
  have hφ3_cont : ContinuousOn (fun z ↦ ‖iteratedDeriv 3 φ z‖) R_strip :=
    continuous_norm.comp_continuousOn (hφ3_strip.mono hR_strip.2)
  obtain ⟨M₃_raw, hM₃_raw⟩ := hR_strip.1.exists_bound_of_continuousOn hφ3_cont
  let M₃ : ℝ := max M₃_raw 1
  have hM₃_pos : 0 < M₃ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM₃_bd : ∀ z ∈ R_strip, ‖iteratedDeriv 3 φ z‖ ≤ M₃ := fun z hz ↦
    (Real.le_norm_self _).trans ((hM₃_raw z hz).trans (le_max_left _ _))
  have hh_bd : ∀ β ∈ Set.Icc b₁ b₂, ∀ v : ℂ, ‖v‖ ≤ δ_s →
      ‖cubicTaylorRemainder φ β v‖ ≤ M₃ := fun β hβ v hv ↦ by
    rw [cubicTaylorRemainder_def]
    have hpt : ∀ θ ∈ Set.uIoc (0 : ℝ) 1,
        ‖(((1 - θ) ^ 2 / 2 : ℝ) : ℂ) * iteratedDeriv 3 φ ((β : ℂ) + (θ : ℂ) * v)‖ ≤ M₃ := by
      intro θ hθ
      rw [Set.uIoc_of_le zero_le_one] at hθ
      have hθv : ‖(θ : ℂ) * v‖ ≤ δ_s := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hθ.1]
        exact (mul_le_of_le_one_left (norm_nonneg v) hθ.2).trans hv
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : 0 ≤ (1 - θ) ^ 2 / 2)]
      have hsq : (1 - θ) ^ 2 / 2 ≤ 1 := by nlinarith [hθ.1, hθ.2]
      exact (mul_le_of_le_one_left (norm_nonneg _) hsq).trans
        (hM₃_bd _ (hmem_Rstrip β hβ _ hθv))
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const hpt
  have hW_cont_R : ContinuousOn (fun z ↦ ‖W_inf z‖) R_strip :=
    continuous_norm.comp_continuousOn (hW_diff.continuousOn.mono hR_strip.2)
  obtain ⟨MW_raw, hMW_raw⟩ := hR_strip.1.exists_bound_of_continuousOn hW_cont_R
  let MW : ℝ := max MW_raw 1
  have hMW_pos : 0 < MW := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hMW_bd : ∀ z ∈ R_strip, ‖W_inf z‖ ≤ MW := fun z hz ↦
    (Real.le_norm_self _).trans ((hMW_raw z hz).trans (le_max_left _ _))
  let σ : ℝ → ℝ := fun β ↦ Real.sqrt (iteratedDeriv 2 φ (β : ℂ)).re
  have hφ2_strip : ContinuousOn (iteratedDeriv 2 φ) (complexStrip β₁ β₂ η) :=
    fun z hz ↦ (analyticAt_iteratedDeriv_exp_aux (hφ_an z hz) 2).continuousAt.continuousWithinAt
  have hσ_cont : ContinuousOn σ (Set.Icc b₁ b₂) :=
    Real.continuous_sqrt.comp_continuousOn (Complex.continuous_re.comp_continuousOn
      ((hφ2_strip.mono hR_strip.2).comp
        Complex.continuous_ofReal.continuousOn fun β hβ ↦ by
          simpa using hmem_Rstrip β hβ 0 (by simp [hδs_pos.le])))
  obtain ⟨β_min, hβ_min_mem, hβ_min_le⟩ :=
    isCompact_Icc.exists_isMinOn ⟨b₁, le_rfl, hb₁₂⟩ hσ_cont
  let σ_min : ℝ := σ β_min
  have hσ_min_pos : 0 < σ_min := Real.sqrt_pos.mpr (hφ2_pos β_min (hIcc_sub hβ_min_mem))
  have hσ_ge : ∀ β ∈ Set.Icc b₁ b₂, σ_min ≤ σ β := fun β hβ ↦ hβ_min_le hβ
  let δ : ℝ := min (min (δ_s / 2) (Real.pi / 2)) (σ_min ^ 2 / (4 * M₃))
  have hδ_pos : 0 < δ :=
    lt_min (lt_min (half_pos hδs_pos) (half_pos Real.pi_pos)) (by positivity)
  have hδ_lt_pi : δ < Real.pi :=
    (min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self Real.pi_pos))
  have hδ_le_δs : δ ≤ δ_s / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_M3 : M₃ * δ ≤ σ_min ^ 2 / 4 := by
    have h := min_le_right (min (δ_s / 2) (Real.pi / 2)) (σ_min ^ 2 / (4 * M₃))
    have hmul := mul_le_mul_of_nonneg_left h hM₃_pos.le
    calc M₃ * δ ≤ M₃ * (σ_min ^ 2 / (4 * M₃)) := hmul
      _ = σ_min ^ 2 / 4 := by field_simp [hM₃_pos.ne']
  have hKδ : IsCompact (Set.Icc b₁ b₂ ×ℂ Set.Icc (-δ) δ) ∧
      (Set.Icc b₁ b₂ ×ℂ Set.Icc (-δ) δ) ⊆ complexStrip β₁ β₂ η :=
    compact_reProdIm_subset_complexStrip hb₁ hb₂ (by linarith)
  have hcoeff_bd_ex : ∃ CP > 0, ∀ j ∈ Finset.range (r + 1), ∀ m ∈ Finset.range (3 * j + 1),
      ∀ β ∈ Set.Icc b₁ b₂, |(W_inf (β : ℂ)).re * (kmsJetPoly φ W_inf β j).coeff m| ≤ CP := by
    have hcont_jm : ∀ (j m : ℕ), ContinuousOn
        (fun β : ℝ ↦ |(W_inf (β : ℂ)).re * (kmsJetPoly φ W_inf β j).coeff m|)
        (Set.Icc b₁ b₂) := fun j m ↦ by
      refine continuous_abs.comp_continuousOn (ContinuousOn.mul ?_ ?_)
      · exact Complex.continuous_re.comp_continuousOn
          ((hW_diff.continuousOn.comp Complex.continuous_ofReal.continuousOn fun β hβ ↦
            ofReal_mem_complexStrip (hIcc_sub hβ) hη))
      · exact (continuousOn_kmsJetPoly_coeff hη hφ_diff hW_diff hφ2_pos hW_ne j m).mono hIcc_sub
    choose B_jm hB_jm using fun p : ℕ × ℕ ↦
      isCompact_Icc.exists_bound_of_continuousOn (hcont_jm p.1 p.2)
    let S_idx : Finset (ℕ × ℕ) := (Finset.range (r + 1)).biUnion fun j ↦
      (Finset.range (3 * j + 1)).map ⟨fun m ↦ (j, m), fun _ _ h ↦ (Prod.mk.inj h).2⟩
    refine ⟨1 + ∑ p ∈ S_idx, |B_jm p|, by positivity, fun j hj m hm β hβ ↦ ?_⟩
    have hp : (j, m) ∈ S_idx := Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_map.mpr ⟨m, hm, rfl⟩⟩
    have h1 := (Real.le_norm_self _).trans (hB_jm (j, m) β hβ)
    dsimp only at h1
    have hle_sum : |B_jm (j, m)| ≤ ∑ p ∈ S_idx, |B_jm p| :=
      Finset.single_le_sum (f := fun p ↦ |B_jm p|) (fun p _ ↦ abs_nonneg _) hp
    linarith [le_abs_self (B_jm (j, m))]
  obtain ⟨CP, hCP_pos, hCP_bd⟩ := hcoeff_bd_ex
  exact ⟨b₁, b₂, δ_s, M₃, MW, σ_min, δ, CP, hb₁, hb₂, hb_K, hIcc_sub, hδs_pos, hM₃_pos,
    hMW_pos, hσ_min_pos, hδ_pos, hδ_lt_pi, hδ_le_δs, hδ_M3, hCP_pos, hKδ.1, hKδ.2,
    fun β hβ v hv ↦ hR_strip.2 (hmem_Rstrip β hβ v hv), hh_bd,
    fun β hβ v hv ↦ hMW_bd _ (hmem_Rstrip β hβ v hv), hσ_ge, hCP_bd⟩

/-- **Kabluchko--Marynych--Sulzbach Lattice Edgeworth Expansion** (KMS 2017, Theorem 2.1):
uniform arbitrary-order saddle-point Edgeworth expansion over `k ∈ ℤ` and compact saddle intervals
`K ⊆ (β₁, β₂)` for lattice profiles `μ n : ℤ → ℝ`.

The hypotheses match KMS Theorem 2.1: `hA1` is bilateral exponential summability `(A1)`, `hA23`
combines `(A2)`–`(A3)` as locally uniform `o(w_n^(-r / 2))` convergence of the cumulant-modulated
bilateral Laplace transforms on `complexStrip β₁ β₂ η`, and `hA4` is `o(w_n^(-(r + 1) / 2))`
vertical Fourier tail decay. -/
theorem kms_lattice_edgeworth_expansion {μ : ℕ → ℤ → ℝ} {w : ℕ → ℝ} {φ W_inf : ℂ → ℂ}
    {β₁ β₂ η : ℝ} (r : ℕ) (hη : 0 < η)
    (hφ_diff : DifferentiableOn ℂ φ (complexStrip β₁ β₂ η))
    (hφ_real : ∀ x ∈ Set.Ioo β₁ β₂, (φ (x : ℂ)).im = 0)
    (hφ2_pos : ∀ x ∈ Set.Ioo β₁ β₂, 0 < (iteratedDeriv 2 φ (x : ℂ)).re)
    (hw : Filter.Tendsto w Filter.atTop Filter.atTop)
    (hA1 : ∀ᶠ n in Filter.atTop, ∀ β ∈ Set.Ioo β₁ β₂,
      Summable fun k : ℤ ↦ |μ n k| * Real.exp (β * k))
    (hW_ne : ∀ β ∈ Set.Ioo β₁ β₂, W_inf (β : ℂ) ≠ 0)
    (hA23 : ∀ L ⊆ complexStrip β₁ β₂ η, IsCompact L → ∀ ε > 0, ∀ᶠ n in Filter.atTop,
      ∀ z ∈ L, (w n) ^ ((r : ℝ) / 2) *
        ‖Complex.exp (-(w n : ℂ) * φ z) * bilateralLatticeLaplace (μ n) z - W_inf z‖ ≤ ε)
    (hA4 : ∀ K' ⊆ Set.Ioo β₁ β₂, IsCompact K' → ∀ a ∈ Set.Ioo (0 : ℝ) Real.pi, ∀ ε > 0,
      ∀ᶠ n in Filter.atTop, ∀ β ∈ K', (w n) ^ (((r : ℝ) + 1) / 2) *
        (Real.exp (-w n * (φ (β : ℂ)).re) *
          ∫ u in a..Real.pi, ‖bilateralLatticeLaplace (μ n) ((β : ℂ) + Complex.I * (u : ℂ))‖) ≤ ε)
    {K : Set ℝ} (hK : IsCompact K) (hK_sub : K ⊆ Set.Ioo β₁ β₂) :
    ∀ ε > 0, ∀ᶠ n in Filter.atTop, ∀ (k : ℤ), ∀ β ∈ K,
      (w n) ^ (((r : ℝ) + 1) / 2) *
        |Real.exp (β * k - w n * (φ (β : ℂ)).re) * μ n k -
          kmsEdgeworthTerm φ W_inf (w n) β r k| ≤ ε := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · intro ε _; exact Filter.Eventually.of_forall fun _ _ _ hβ ↦ (Set.notMem_empty _ hβ).elim
  obtain ⟨hW_diff, hW_real⟩ :=
    differentiableOn_and_im_eq_zero_of_laplace_tendsto hη hφ_diff hφ_real hw hA1 hA23
  obtain ⟨b₁, b₂, δ_s, M₃, MW, σ_min, δ, CP, hb₁, hb₂, hb_K, hIcc_sub, hδs_pos, hM₃_pos,
      hMW_pos, hσ_min_pos, hδ_pos, hδ_lt_pi, hδ_le_δs, hδ_M3, hCP_pos, hKδ_c, hKδ_sub,
      hmem_S_ball, hh_bd, hMW_bd, hσ_ge, hCP_bd⟩ :=
    exists_kms_saddle_params r hη hφ_diff hW_diff hφ2_pos hW_ne hK hK_sub hKne
  let K_δ : Set ℂ := Set.Icc b₁ b₂ ×ℂ Set.Icc (-δ) δ
  have hKδ : IsCompact K_δ ∧ K_δ ⊆ complexStrip β₁ β₂ η := ⟨hKδ_c, hKδ_sub⟩
  let σ : ℝ → ℝ := fun β ↦ Real.sqrt (iteratedDeriv 2 φ (β : ℂ)).re
  let ρ₀ : ℝ := σ_min * (δ_s / 2)
  have hρ₀_pos : 0 < ρ₀ := by positivity
  let CF : ℝ := MW * Real.exp (ρ₀ * M₃ / σ_min ^ 3)
  have hCF_pos : 0 < CF := by positivity
  intro ε hε
  have h1_tail := hA4 K hK_sub hK δ ⟨hδ_pos, hδ_lt_pi⟩ (Real.pi * ε / 6) (by positivity)
  let c_gauss : ℝ := σ_min ^ 2 / 4
  have hc_gauss : 0 < c_gauss := by positivity
  let C_gint : ℝ := Real.sqrt (Real.pi / c_gauss)
  have hC_gint_pos : 0 < C_gint := by positivity
  have h2_A23 := hA23 K_δ hKδ.2 hKδ.1 (2 * Real.pi * ε / (6 * C_gint)) (by positivity)
  generalize hI_rem : (∫ t : ℝ, (1 + |t| ^ 3) ^ (r + 1) * Real.exp (-t ^ 2 / 2)) = I_rem
  have hI_nonneg : 0 ≤ I_rem := by
    rw [← hI_rem]; exact integral_nonneg fun t ↦ by positivity
  have h4_cauchy : ∀ᶠ n in Filter.atTop,
      ((2 * Real.pi * σ_min)⁻¹ * 2 * CF * ρ₀⁻¹ ^ (r + 1) * I_rem) *
        (w n) ^ (-(1 / 2 : ℝ)) ≤ ε / 6 := by
    have ht : Filter.Tendsto (fun n ↦
        ((2 * Real.pi * σ_min)⁻¹ * 2 * CF * ρ₀⁻¹ ^ (r + 1) * I_rem) * (w n) ^ (-(1 / 2 : ℝ)))
        Filter.atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hw).const_mul
        ((2 * Real.pi * σ_min)⁻¹ * 2 * CF * ρ₀⁻¹ ^ (r + 1) * I_rem)
    filter_upwards [hw.eventually_gt_atTop 0,
      Metric.tendsto_nhds.mp ht (ε / 6) (by positivity)] with n hwn hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hn
    exact hn.le
  generalize hC_gtail : (∑ j ∈ Finset.range (r + 1), ∑ m ∈ Finset.range (3 * j + 1),
    CP * ∫ t : ℝ, |t| ^ m * Real.exp (-(1 / 4) * t ^ 2)) = C_gtail
  have hCg_nonneg : 0 ≤ C_gtail := by
    rw [← hC_gtail]
    exact Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun m _ ↦ mul_nonneg hCP_pos.le
      (integral_nonneg fun t ↦ by positivity)
  have h5_gtail : ∀ᶠ n in Filter.atTop,
      ((2 * Real.pi * σ_min)⁻¹ * C_gtail) *
        ((w n) ^ ((r : ℝ) / 2) * Real.exp (-(1 / 4) * (w n) ^ (1 / 6 : ℝ))) ≤ ε / 6 := by
    have ht : Filter.Tendsto (fun n ↦
        ((2 * Real.pi * σ_min)⁻¹ * C_gtail) *
          ((w n) ^ ((r : ℝ) / 2) * Real.exp (-(1 / 4) * (w n) ^ (1 / 6 : ℝ))))
        Filter.atTop (𝓝 0) := by
      simpa using (tendsto_rpow_mul_exp_neg_rpow_atTop hw ((r : ℝ) / 2) (1 / 4) (1 / 6)
        (by norm_num) (by norm_num)).const_mul ((2 * Real.pi * σ_min)⁻¹ * C_gtail)
    filter_upwards [hw.eventually_gt_atTop 0,
      Metric.tendsto_nhds.mp ht (ε / 6) (by positivity)] with n hwn hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hn
    exact hn.le
  have h6_large : ∀ᶠ n in Filter.atTop,
      1 ≤ w n ∧ (w n) ^ (-(5 / 12 : ℝ)) / σ_min ≤ δ ∧
        (w n) ^ (-(1 / 2 : ℝ)) ≤ ρ₀ / (4 * (w n) ^ (1 / 4 : ℝ)) := by
    have ht1 : Filter.Tendsto (fun n ↦ (w n) ^ (-(5 / 12 : ℝ)) / σ_min) Filter.atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 5 / 12)).comp hw).div_const
        σ_min
    have ht2 : Filter.Tendsto (fun n ↦ (w n) ^ (-(1 / 4 : ℝ))) Filter.atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hw
    filter_upwards [hw.eventually_ge_atTop 1,
      (tendsto_order.mp ht1).2 δ hδ_pos,
      (tendsto_order.mp ht2).2 (ρ₀ / 4) (by positivity)] with n hwn h1 h2
    have hwn_pos : 0 < w n := lt_of_lt_of_le zero_lt_one hwn
    refine ⟨hwn, h1.le, ?_⟩
    have hrew : (w n) ^ (-(1 / 2 : ℝ)) = (w n) ^ (-(1 / 4 : ℝ)) * ((w n) ^ (1 / 4 : ℝ))⁻¹ := by
      rw [← Real.rpow_neg hwn_pos.le, ← Real.rpow_add hwn_pos]
      norm_num
    have hrhs : ρ₀ / (4 * (w n) ^ (1 / 4 : ℝ)) = (ρ₀ / 4) * ((w n) ^ (1 / 4 : ℝ))⁻¹ := by
      field_simp [(Real.rpow_pos_of_pos hwn_pos (1 / 4 : ℝ)).ne']
    rw [hrew, hrhs]
    exact mul_le_mul_of_nonneg_right h2.le (by positivity)
  filter_upwards [hA1, h1_tail, h2_A23,
    tendsto_rpow_mul_exp_neg_rpow_atTop hw (((r : ℝ) + 1) / 2) (1 / 4) (1 / 6)
      (by norm_num) (by norm_num) |> fun ht ↦
      (tendsto_order.mp (by simpa using ht.const_mul ((Real.pi)⁻¹ * δ * MW))).2 (ε / 6)
        (by positivity),
    h4_cauchy, h5_gtail, h6_large] with n hsum_n htail_n hA23_n hmid_n hcauchy_n hgtail_n hlarge_n
  obtain ⟨hwn_ge1, hu_le_δ, hs_le_R⟩ := hlarge_n
  have hwn_pos : 0 < w n := lt_of_lt_of_le zero_lt_one hwn_ge1
  intro k β hβK
  have hβ_Icc : β ∈ Set.Icc b₁ b₂ := hb_K hβK
  have hβ_Ioo : β ∈ Set.Ioo β₁ β₂ := hK_sub hβK
  have hσ_pos : 0 < σ β := (hσ_ge β hβ_Icc).trans_lt' hσ_min_pos
  have hφβ_real : φ (β : ℂ) = ((φ (β : ℂ)).re : ℂ) :=
    Complex.ext rfl (by simp [hφ_real β hβ_Ioo])
  have hinv := bilateralLatticeLaplace_fourier_inversion (hsum_n β hβ_Ioo) k
  have hlhs_eq : Real.exp (β * k - w n * (φ (β : ℂ)).re) * μ n k =
      (2 * Real.pi)⁻¹ * (∫ u in (-Real.pi)..Real.pi,
        Complex.exp (-(w n : ℂ) * φ (β : ℂ)) *
          bilateralLatticeLaplace (μ n) ((β : ℂ) + Complex.I * (u : ℂ)) *
            Complex.exp (-Complex.I * (k : ℂ) * (u : ℂ))).re := by
    have hexp_φβ : Complex.exp (-(w n : ℂ) * φ (β : ℂ)) =
        ((Real.exp (-w n * (φ (β : ℂ)).re) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]
      conv_lhs => rw [hφβ_real]
      congr 1; push_cast; ring
    have hpull : (∫ u in (-Real.pi)..Real.pi,
        Complex.exp (-(w n : ℂ) * φ (β : ℂ)) *
          bilateralLatticeLaplace (μ n) ((β : ℂ) + Complex.I * (u : ℂ)) *
            Complex.exp (-Complex.I * (k : ℂ) * (u : ℂ))) =
        ((Real.exp (-w n * (φ (β : ℂ)).re) : ℝ) : ℂ) *
          ∫ u in (-Real.pi)..Real.pi,
            bilateralLatticeLaplace (μ n) ((β : ℂ) + Complex.I * (u : ℂ)) *
              Complex.exp (-Complex.I * (k : ℂ) * (u : ℂ)) := by
      simp_rw [hexp_φβ, mul_assoc]
      exact intervalIntegral.integral_const_mul _ _
    rw [hpull, Complex.re_ofReal_mul, sub_eq_add_neg, Real.exp_add, mul_right_comm, hinv,
      show -(w n * (φ (β : ℂ)).re) = -w n * (φ (β : ℂ)).re by ring]
    ring
  let Ig : ℝ → ℂ := fun u ↦ Complex.exp (-(w n : ℂ) * φ (β : ℂ)) *
    bilateralLatticeLaplace (μ n) ((β : ℂ) + Complex.I * (u : ℂ)) *
      Complex.exp (-Complex.I * (k : ℂ) * (u : ℂ))
  have hIg_cont : Continuous Ig :=
    (continuous_const.mul (continuous_bilateralLatticeLaplace_vertical (hsum_n β hβ_Ioo))).mul
      (show Continuous fun u : ℝ ↦ Complex.exp (-Complex.I * (k : ℂ) * (u : ℂ)) by fun_prop)
  let W_seq_n : ℂ → ℂ := fun z ↦
    Complex.exp (-(w n : ℂ) * φ z) * bilateralLatticeLaplace (μ n) z
  let E_ker : ℝ → ℂ := fun u ↦
    Complex.exp ((w n : ℂ) * (φ ((β : ℂ) + Complex.I * (u : ℂ)) - φ (β : ℂ)) -
      Complex.I * (k : ℂ) * (u : ℂ))
  have hIg_central : ∀ u : ℝ, Ig u = W_seq_n ((β : ℂ) + Complex.I * (u : ℂ)) * E_ker u :=
    fun u ↦ by
      dsimp only [Ig, W_seq_n, E_ker]
      have hexp_eq : Complex.exp (-(w n : ℂ) * φ (β : ℂ)) *
          Complex.exp (-Complex.I * (k : ℂ) * (u : ℂ)) =
          Complex.exp (-(w n : ℂ) * φ ((β : ℂ) + Complex.I * (u : ℂ))) *
            Complex.exp ((w n : ℂ) * (φ ((β : ℂ) + Complex.I * (u : ℂ)) - φ (β : ℂ)) -
              Complex.I * (k : ℂ) * (u : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
      linear_combination bilateralLatticeLaplace (μ n) ((β : ℂ) + Complex.I * (u : ℂ)) * hexp_eq
  have hE_ker_norm : ∀ u : ℝ, |u| ≤ δ →
      ‖E_ker u‖ ≤ Real.exp (-(1 / 4) * σ β ^ 2 * w n * u ^ 2) := fun u hu ↦ by
    have hu_δs : ‖Complex.I * (u : ℂ)‖ ≤ δ_s := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      linarith only [hu, hδ_le_δs, hδs_pos]
    have hmem_S : (β : ℂ) + Complex.I * (u : ℂ) ∈ complexStrip β₁ β₂ η :=
      hmem_S_ball β hβ_Icc _ hu_δs
    have htay := sub_taylor2_eq_cube_mul_cubicTaylorRemainder hη hβ_Ioo hφ_diff hmem_S
    have hd1_im : (deriv φ (β : ℂ)).im = 0 := by
      simpa only [iteratedDeriv_one] using
        iteratedDeriv_im_eq_zero_of_real_on hη hφ_diff hφ_real 1 β hβ_Ioo
    have hd2_im : (iteratedDeriv 2 φ (β : ℂ)).im = 0 :=
      iteratedDeriv_im_eq_zero_of_real_on hη hφ_diff hφ_real 2 β hβ_Ioo
    have hd2_re : (iteratedDeriv 2 φ (β : ℂ)).re = σ β ^ 2 :=
      (Real.sq_sqrt (hφ2_pos β hβ_Ioo).le).symm
    have hre_tay : (φ ((β : ℂ) + Complex.I * (u : ℂ)) - φ (β : ℂ)).re =
        -(1 / 2) * σ β ^ 2 * u ^ 2 +
          ((Complex.I * (u : ℂ)) ^ 3 * cubicTaylorRemainder φ β (Complex.I * (u : ℂ))).re := by
      have hlin : φ ((β : ℂ) + Complex.I * (u : ℂ)) - φ (β : ℂ) =
          deriv φ (β : ℂ) * (Complex.I * (u : ℂ)) +
            (iteratedDeriv 2 φ (β : ℂ) / 2) * (Complex.I * (u : ℂ)) ^ 2 +
            (Complex.I * (u : ℂ)) ^ 3 * cubicTaylorRemainder φ β (Complex.I * (u : ℂ)) := by
        linear_combination htay
      rw [hlin, Complex.add_re, Complex.add_re]
      have h1 : (deriv φ (β : ℂ) * (Complex.I * (u : ℂ))).re = 0 := by
        simp [Complex.mul_re, hd1_im]
      have h2 : ((iteratedDeriv 2 φ (β : ℂ) / 2) * (Complex.I * (u : ℂ)) ^ 2).re =
          -(1 / 2) * σ β ^ 2 * u ^ 2 := by
        have hI2 : (Complex.I * (u : ℂ)) ^ 2 = (-(u ^ 2) : ℝ) := by
          push_cast; ring_nf; rw [Complex.I_sq]; ring
        rw [hI2, show iteratedDeriv 2 φ (β : ℂ) = ((σ β ^ 2 : ℝ) : ℂ) from
          Complex.ext (by rw [hd2_re, Complex.ofReal_re]) (by rw [hd2_im, Complex.ofReal_im])]
        have hc : (((σ β ^ 2 : ℝ) : ℂ) / 2) * ((-(u ^ 2) : ℝ) : ℂ) =
            ((-(1 / 2) * σ β ^ 2 * u ^ 2 : ℝ) : ℂ) := by push_cast; ring
        rw [hc, Complex.ofReal_re]
      rw [h1, h2, zero_add]
    have hcub_le : ((Complex.I * (u : ℂ)) ^ 3 *
        cubicTaylorRemainder φ β (Complex.I * (u : ℂ))).re ≤ (1 / 4) * σ β ^ 2 * u ^ 2 := by
      calc ((Complex.I * (u : ℂ)) ^ 3 * cubicTaylorRemainder φ β (Complex.I * (u : ℂ))).re
          ≤ ‖(Complex.I * (u : ℂ)) ^ 3 * cubicTaylorRemainder φ β (Complex.I * (u : ℂ))‖ :=
            Complex.re_le_norm _
        _ = |u| ^ 3 * ‖cubicTaylorRemainder φ β (Complex.I * (u : ℂ))‖ := by
            rw [norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
              Real.norm_eq_abs]
        _ ≤ |u| ^ 3 * M₃ :=
            mul_le_mul_of_nonneg_left (hh_bd β hβ_Icc _ hu_δs) (by positivity)
        _ = (M₃ * |u|) * u ^ 2 := by rw [pow_succ', sq_abs]; ring
        _ ≤ (σ_min ^ 2 / 4) * u ^ 2 := by
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg u)
            exact (mul_le_mul_of_nonneg_left hu hM₃_pos.le).trans hδ_M3
        _ ≤ (1 / 4) * σ β ^ 2 * u ^ 2 := by
            have hsq := pow_le_pow_left₀ hσ_min_pos.le (hσ_ge β hβ_Icc) 2
            have hp := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 1 / 4)) (sq_nonneg u)
            linarith only [hp]
    dsimp only [E_ker]
    rw [Complex.norm_exp, Complex.sub_re,
      show ((w n : ℂ) * (φ ((β : ℂ) + Complex.I * (u : ℂ)) - φ (β : ℂ))).re =
        w n * (φ ((β : ℂ) + Complex.I * (u : ℂ)) - φ (β : ℂ)).re by simp [Complex.mul_re],
      show (Complex.I * (k : ℂ) * (u : ℂ)).re = 0 by simp [Complex.mul_re], sub_zero, hre_tay]
    refine Real.exp_le_exp.mpr ?_
    have hmul_w := mul_le_mul_of_nonneg_left hcub_le hwn_pos.le
    linarith only [hmul_w]
  let T_n : ℝ := (w n) ^ (1 / 12 : ℝ)
  have hTn_pos : 0 < T_n := Real.rpow_pos_of_pos hwn_pos _
  let u_n : ℝ := T_n / (σ β * Real.sqrt (w n))
  have hun_pos : 0 < u_n := by positivity
  have hun_le_δ : u_n ≤ δ := by
    have hun_eq : T_n / Real.sqrt (w n) = (w n) ^ (-(5 / 12 : ℝ)) := by
      dsimp only [T_n]
      rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg hwn_pos.le, ← Real.rpow_add hwn_pos]
      ring_nf
    calc u_n = (T_n / Real.sqrt (w n)) / σ β := by dsimp only [u_n]; ring
      _ = (w n) ^ (-(5 / 12 : ℝ)) / σ β := by rw [hun_eq]
      _ ≤ (w n) ^ (-(5 / 12 : ℝ)) / σ_min :=
          div_le_div_of_nonneg_left (by positivity) hσ_min_pos (hσ_ge β hβ_Icc)
      _ ≤ δ := hu_le_δ
  have hsplit_pi : ∫ u in (-Real.pi)..Real.pi, Ig u =
      (∫ u in (-Real.pi)..(-δ), Ig u) + (∫ u in (-δ)..δ, Ig u) + (∫ u in δ..Real.pi, Ig u) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hIg_cont.intervalIntegrable (μ := volume) (-Real.pi) (-δ))
      (hIg_cont.intervalIntegrable (μ := volume) (-δ) δ)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hIg_cont.intervalIntegrable (μ := volume) (-Real.pi) δ)
      (hIg_cont.intervalIntegrable (μ := volume) δ Real.pi)
    rw [← h1] at h2
    exact h2.symm
  have hre_wφ : (-(w n : ℂ) * φ (β : ℂ)).re = -w n * (φ (β : ℂ)).re := by
    conv_lhs => rw [hφβ_real]
    simp
  have houter_right : ‖∫ u in δ..Real.pi, Ig u‖ ≤
      Real.exp (-w n * (φ (β : ℂ)).re) *
        ∫ u in δ..Real.pi, ‖bilateralLatticeLaplace (μ n) ((β : ℂ) + Complex.I * (u : ℂ))‖ := by
    have hnorm_Ig : ∀ u : ℝ, ‖Ig u‖ = Real.exp (-w n * (φ (β : ℂ)).re) *
        ‖bilateralLatticeLaplace (μ n) ((β : ℂ) + Complex.I * (u : ℂ))‖ := fun u ↦ by
      dsimp only [Ig]
      rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp, hre_wφ,
        show (-Complex.I * (k : ℂ) * (u : ℂ)).re = 0 by simp [Complex.mul_re],
        Real.exp_zero, mul_one]
    calc ‖∫ u in δ..Real.pi, Ig u‖
        ≤ ∫ u in δ..Real.pi, ‖Ig u‖ :=
          intervalIntegral.norm_integral_le_integral_norm hδ_lt_pi.le
      _ = Real.exp (-w n * (φ (β : ℂ)).re) *
          ∫ u in δ..Real.pi, ‖bilateralLatticeLaplace (μ n) ((β : ℂ) + Complex.I * (u : ℂ))‖ := by
          simp_rw [hnorm_Ig, intervalIntegral.integral_const_mul]
  have houter_left : ‖∫ u in (-Real.pi)..(-δ), Ig u‖ ≤
      Real.exp (-w n * (φ (β : ℂ)).re) *
        ∫ u in δ..Real.pi, ‖bilateralLatticeLaplace (μ n) ((β : ℂ) + Complex.I * (u : ℂ))‖ := by
    have hnorm_Ig_neg : ∀ u : ℝ, ‖Ig (-u)‖ = Real.exp (-w n * (φ (β : ℂ)).re) *
        ‖bilateralLatticeLaplace (μ n) ((β : ℂ) + Complex.I * (u : ℂ))‖ := fun u ↦ by
      dsimp only [Ig]
      have hsym := norm_bilateralLatticeLaplace_sub_I_mul (μ n) β u
      have harg : (β : ℂ) + Complex.I * ((-u : ℝ) : ℂ) = (β : ℂ) - Complex.I * (u : ℂ) := by
        push_cast; ring
      rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp, hre_wφ, harg, hsym,
        show (-Complex.I * (k : ℂ) * ((-u : ℝ) : ℂ)).re = 0 by simp [Complex.mul_re],
        Real.exp_zero, mul_one]
    calc ‖∫ u in (-Real.pi)..(-δ), Ig u‖
        ≤ ∫ u in (-Real.pi)..(-δ), ‖Ig u‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by linarith only [hδ_lt_pi])
      _ = ∫ u in δ..Real.pi, ‖Ig (-u)‖ := by
          simpa using (intervalIntegral.integral_comp_neg (a := δ) (b := Real.pi)
            (f := fun u ↦ ‖Ig u‖)).symm
      _ = Real.exp (-w n * (φ (β : ℂ)).re) *
          ∫ u in δ..Real.pi, ‖bilateralLatticeLaplace (μ n) ((β : ℂ) + Complex.I * (u : ℂ))‖ := by
          simp_rw [hnorm_Ig_neg, intervalIntegral.integral_const_mul]
  let Ig_inf : ℝ → ℂ := fun u ↦ W_inf ((β : ℂ) + Complex.I * (u : ℂ)) * E_ker u
  have hmap_Kδ : ∀ u ∈ Set.Icc (-δ) δ, (β : ℂ) + Complex.I * (u : ℂ) ∈ K_δ := fun u hu ↦ by
    simp [K_δ, Complex.mem_reProdIm, hβ_Icc.1, hβ_Icc.2, hu.1, hu.2]
  have hE_ker_cont : ContinuousOn E_ker (Set.Icc (-δ) δ) := by
    dsimp only [E_ker]
    have hlin : Continuous fun u : ℝ ↦ (β : ℂ) + Complex.I * (u : ℂ) := by fun_prop
    have hφ_c : ContinuousOn (fun u : ℝ ↦ φ ((β : ℂ) + Complex.I * (u : ℂ))) (Set.Icc (-δ) δ) :=
      (hφ_diff.continuousOn.mono hKδ.2).comp hlin.continuousOn hmap_Kδ
    exact Complex.continuous_exp.comp_continuousOn
      ((continuousOn_const.mul (hφ_c.sub continuousOn_const)).sub
        (Continuous.continuousOn (by fun_prop)))
  have hIg_inf_cont : ContinuousOn Ig_inf (Set.Icc (-δ) δ) := by
    refine ContinuousOn.mul ?_ hE_ker_cont
    have hlin : Continuous fun u : ℝ ↦ (β : ℂ) + Complex.I * (u : ℂ) := by fun_prop
    exact (hW_diff.continuousOn.mono hKδ.2).comp hlin.continuousOn hmap_Kδ
  have hrep_diff : ‖(∫ u in (-δ)..δ, Ig u) - ∫ u in (-δ)..δ, Ig_inf u‖ ≤
      (2 * Real.pi * ε / (6 * C_gint) / (w n) ^ ((r : ℝ) / 2)) *
        (C_gint / Real.sqrt (w n)) := by
    have hsub_int : (∫ u in (-δ)..δ, Ig u) - ∫ u in (-δ)..δ, Ig_inf u =
        ∫ u in (-δ)..δ, (Ig u - Ig_inf u) :=
      (intervalIntegral.integral_sub (hIg_cont.intervalIntegrable (μ := volume) (-δ) δ)
        ((hIg_inf_cont.mono
          (by rw [Set.uIcc_of_le (by linarith only [hδ_pos])])).intervalIntegrable)).symm
    rw [hsub_int]
    let B_n : ℝ := 2 * Real.pi * ε / (6 * C_gint) / (w n) ^ ((r : ℝ) / 2)
    have hpt_bd : ∀ u ∈ Set.Icc (-δ) δ,
        ‖Ig u - Ig_inf u‖ ≤ B_n * Real.exp (-(c_gauss * w n) * u ^ 2) := fun u hu ↦ by
      rw [hIg_central u]
      dsimp only [Ig_inf]
      rw [← sub_mul, norm_mul]
      have hW_err : ‖W_seq_n ((β : ℂ) + Complex.I * (u : ℂ)) -
          W_inf ((β : ℂ) + Complex.I * (u : ℂ))‖ ≤ B_n := by
        have h := hA23_n _ (hmap_Kδ u hu)
        dsimp only [B_n]
        rwa [le_div_iff₀' (Real.rpow_pos_of_pos hwn_pos _)]
      have hE_bd : ‖E_ker u‖ ≤ Real.exp (-(c_gauss * w n) * u ^ 2) := by
        refine (hE_ker_norm u (abs_le.mpr hu)).trans (Real.exp_le_exp.mpr ?_)
        have hsq := pow_le_pow_left₀ hσ_min_pos.le (hσ_ge β hβ_Icc) 2
        have hp := mul_le_mul_of_nonneg_right hsq (show 0 ≤ (1 / 4) * w n * u ^ 2 by positivity)
        dsimp only [c_gauss]
        linarith only [hp]
      exact mul_le_mul hW_err hE_bd (norm_nonneg _) (by positivity)
    calc ‖∫ u in (-δ)..δ, (Ig u - Ig_inf u)‖
        ≤ ∫ u in (-δ)..δ, ‖Ig u - Ig_inf u‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by linarith only [hδ_pos])
      _ ≤ ∫ u in (-δ)..δ, B_n * Real.exp (-(c_gauss * w n) * u ^ 2) := by
          refine intervalIntegral.integral_mono_on (by linarith only [hδ_pos]) ?_ ?_ hpt_bd
          · exact ((hIg_cont.continuousOn.sub hIg_inf_cont).norm.mono
              (by rw [Set.uIcc_of_le (by linarith only [hδ_pos])])).intervalIntegrable
          · exact Continuous.intervalIntegrable (μ := volume) (by fun_prop) (-δ) δ
      _ = B_n * ∫ u in (-δ)..δ, Real.exp (-(c_gauss * w n) * u ^ 2) :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ B_n * Real.sqrt (Real.pi / (c_gauss * w n)) := by
          refine mul_le_mul_of_nonneg_left
            (intervalIntegral_exp_neg_mul_sq_le (by positivity) hδ_pos.le) (by positivity)
      _ = B_n * (C_gint / Real.sqrt (w n)) := by
          congr 1
          dsimp only [C_gint]
          rw [div_mul_eq_div_div, Real.sqrt_div (by positivity)]
  have hsplit_δ : ∫ u in (-δ)..δ, Ig_inf u =
      (∫ u in (-δ)..(-u_n), Ig_inf u) + (∫ u in (-u_n)..u_n, Ig_inf u) +
        (∫ u in u_n..δ, Ig_inf u) := by
    have hi : ∀ a b : ℝ, -δ ≤ a → a ≤ b → b ≤ δ → IntervalIntegrable Ig_inf volume a b :=
      fun a b ha hab hb ↦
        (hIg_inf_cont.mono (by
          rw [Set.uIcc_of_le hab]
          exact fun x hx ↦ ⟨ha.trans hx.1, hx.2.trans hb⟩)).intervalIntegrable
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hi (-δ) (-u_n) le_rfl (by linarith only [hun_le_δ]) (by linarith only [hun_pos, hun_le_δ]))
      (hi (-u_n) u_n (by linarith only [hun_le_δ]) (by linarith only [hun_pos]) hun_le_δ)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hi (-δ) u_n le_rfl (by linarith only [hun_pos, hun_le_δ]) hun_le_δ)
      (hi u_n δ (by linarith only [hun_pos, hun_le_δ]) hun_le_δ le_rfl)
    rw [← h1] at h2
    exact h2.symm
  have hmid_bound : ∀ u : ℝ, u_n ≤ |u| → |u| ≤ δ →
      ‖Ig_inf u‖ ≤ MW * Real.exp (-(1 / 4) * (w n) ^ (1 / 6 : ℝ)) := fun u hu_lo hu_hi ↦ by
    dsimp only [Ig_inf]
    rw [norm_mul]
    have hu_δs : ‖Complex.I * (u : ℂ)‖ ≤ δ_s := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      linarith only [hu_hi, hδ_le_δs, hδs_pos]
    have hW_le : ‖W_inf ((β : ℂ) + Complex.I * (u : ℂ))‖ ≤ MW :=
      hMW_bd β hβ_Icc _ hu_δs
    have hE_le : ‖E_ker u‖ ≤ Real.exp (-(1 / 4) * (w n) ^ (1 / 6 : ℝ)) := by
      refine (hE_ker_norm u hu_hi).trans (Real.exp_le_exp.mpr ?_)
      have husq : u_n ^ 2 ≤ u ^ 2 := by
        have h := pow_le_pow_left₀ hun_pos.le hu_lo 2
        rwa [sq_abs] at h
      have hun_sq : σ β ^ 2 * w n * u_n ^ 2 = (w n) ^ (1 / 6 : ℝ) := by
        dsimp only [u_n, T_n]
        have hsw : Real.sqrt (w n) ^ 2 = w n := Real.sq_sqrt hwn_pos.le
        rw [div_pow, mul_pow, hsw]
        have hne : σ β ^ 2 * w n ≠ 0 := by positivity
        field_simp [hne]
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hwn_pos.le]
        congr 1; norm_num
      have hp := mul_le_mul_of_nonneg_left husq (show 0 ≤ (1 / 4) * σ β ^ 2 * w n by positivity)
      linarith only [hp, hun_sq]
    exact mul_le_mul hW_le hE_le (norm_nonneg _) hMW_pos.le
  have hmid_right : ‖∫ u in u_n..δ, Ig_inf u‖ ≤
      δ * MW * Real.exp (-(1 / 4) * (w n) ^ (1 / 6 : ℝ)) := by
    have hpt : ∀ u ∈ Set.uIoc u_n δ,
        ‖Ig_inf u‖ ≤ MW * Real.exp (-(1 / 4) * (w n) ^ (1 / 6 : ℝ)) := fun u hu ↦ by
      rw [Set.uIoc_of_le hun_le_δ] at hu
      exact hmid_bound u (by rw [abs_of_pos (lt_trans hun_pos hu.1)]; exact hu.1.le)
        (by rw [abs_of_pos (lt_trans hun_pos hu.1)]; exact hu.2)
    calc ‖∫ u in u_n..δ, Ig_inf u‖
        ≤ (MW * Real.exp (-(1 / 4) * (w n) ^ (1 / 6 : ℝ))) * |δ - u_n| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hpt
      _ ≤ (MW * Real.exp (-(1 / 4) * (w n) ^ (1 / 6 : ℝ))) * δ := by
          rw [abs_of_nonneg (by linarith only [hun_le_δ])]
          exact mul_le_mul_of_nonneg_left (by linarith only [hun_pos]) (by positivity)
      _ = δ * MW * Real.exp (-(1 / 4) * (w n) ^ (1 / 6 : ℝ)) := by ring
  have hmid_left : ‖∫ u in (-δ)..(-u_n), Ig_inf u‖ ≤
      δ * MW * Real.exp (-(1 / 4) * (w n) ^ (1 / 6 : ℝ)) := by
    have hpt : ∀ u ∈ Set.uIoc (-δ) (-u_n),
        ‖Ig_inf u‖ ≤ MW * Real.exp (-(1 / 4) * (w n) ^ (1 / 6 : ℝ)) := fun u hu ↦ by
      rw [Set.uIoc_of_le (by linarith only [hun_le_δ])] at hu
      have habs : |u| = -u := abs_of_neg (by linarith only [hu.2, hun_pos])
      exact hmid_bound u (by linarith only [habs, hu.2]) (by linarith only [habs, hu.1])
    calc ‖∫ u in (-δ)..(-u_n), Ig_inf u‖
        ≤ (MW * Real.exp (-(1 / 4) * (w n) ^ (1 / 6 : ℝ))) * |-u_n - (-δ)| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hpt
      _ ≤ (MW * Real.exp (-(1 / 4) * (w n) ^ (1 / 6 : ℝ))) * δ := by
          rw [abs_of_nonneg (by linarith only [hun_le_δ])]
          exact mul_le_mul_of_nonneg_left (by linarith only [hun_pos]) (by positivity)
      _ = δ * MW * Real.exp (-(1 / 4) * (w n) ^ (1 / 6 : ℝ)) := by ring
  let J_approx_c : ℂ := (2 * (Real.pi : ℂ)) * ((kmsEdgeworthTerm φ W_inf (w n) β r k : ℝ) : ℂ)
  have hinner_err : ‖(∫ u in (-u_n)..u_n, Ig_inf u) - J_approx_c‖ ≤
      (σ_min * Real.sqrt (w n))⁻¹ *
        (2 * CF * ρ₀⁻¹ ^ (r + 1) * ((w n) ^ (-(1 / 2 : ℝ))) ^ (r + 1) * I_rem) +
      (σ_min * Real.sqrt (w n))⁻¹ * C_gtail *
        Real.exp (-(1 / 4) * (w n) ^ (1 / 6 : ℝ)) := by
    rw [← hI_rem, ← hC_gtail]
    exact kms_inner_saddle_integral_bound r k hη hβ_Ioo hφ_diff hW_diff hφ_real hW_real
      (hφ2_pos β hβ_Ioo) (hW_ne β hβ_Ioo) hδs_pos hσ_min_pos hMW_pos hCP_pos (hσ_ge β hβ_Icc)
      (hmem_S_ball β hβ_Icc) (hh_bd β hβ_Icc) (hMW_bd β hβ_Icc)
      (fun j hj m hm ↦ hCP_bd j hj m hm β hβ_Icc) hwn_ge1 rfl rfl rfl hs_le_R
  have htotal_c : |Real.exp (β * k - w n * (φ (β : ℂ)).re) * μ n k -
      kmsEdgeworthTerm φ W_inf (w n) β r k| ≤
      (2 * Real.pi)⁻¹ * (‖∫ u in (-Real.pi)..(-δ), Ig u‖ +
        ‖∫ u in δ..Real.pi, Ig u‖ +
        ‖(∫ u in (-δ)..δ, Ig u) - ∫ u in (-δ)..δ, Ig_inf u‖ +
        ‖∫ u in (-δ)..(-u_n), Ig_inf u‖ +
        ‖∫ u in u_n..δ, Ig_inf u‖ +
        ‖(∫ u in (-u_n)..u_n, Ig_inf u) - J_approx_c‖) := by
    rw [hlhs_eq]
    have h2pi_ne : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
    have hre_sub : (2 * Real.pi)⁻¹ * (∫ u in (-Real.pi)..Real.pi, Ig u).re -
        kmsEdgeworthTerm φ W_inf (w n) β r k =
        (((2 * (Real.pi : ℂ))⁻¹ * ∫ u in (-Real.pi)..Real.pi, Ig u) -
          (2 * (Real.pi : ℂ))⁻¹ * J_approx_c).re := by
      dsimp only [J_approx_c]
      rw [← mul_assoc, inv_mul_cancel₀ h2pi_ne, one_mul, Complex.sub_re, Complex.ofReal_re,
        show (2 * (Real.pi : ℂ))⁻¹ = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
        Complex.re_ofReal_mul]
    rw [hre_sub]
    calc |(((2 * (Real.pi : ℂ))⁻¹ * ∫ u in (-Real.pi)..Real.pi, Ig u) -
            (2 * (Real.pi : ℂ))⁻¹ * J_approx_c).re|
        ≤ ‖((2 * (Real.pi : ℂ))⁻¹ * ∫ u in (-Real.pi)..Real.pi, Ig u) -
            (2 * (Real.pi : ℂ))⁻¹ * J_approx_c‖ := Complex.abs_re_le_norm _
      _ = (2 * Real.pi)⁻¹ * ‖(∫ u in (-Real.pi)..Real.pi, Ig u) - J_approx_c‖ := by
          rw [← mul_sub, norm_mul, norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hdecomp : (∫ u in (-Real.pi)..Real.pi, Ig u) - J_approx_c =
              (∫ u in (-Real.pi)..(-δ), Ig u) + (∫ u in δ..Real.pi, Ig u) +
              ((∫ u in (-δ)..δ, Ig u) - ∫ u in (-δ)..δ, Ig_inf u) +
              (∫ u in (-δ)..(-u_n), Ig_inf u) + (∫ u in u_n..δ, Ig_inf u) +
              ((∫ u in (-u_n)..u_n, Ig_inf u) - J_approx_c) := by
            rw [hsplit_pi, hsplit_δ]; ring
          rw [hdecomp]
          refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
          refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
          refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
          refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
          exact norm_add_le _ _
  have hrpow_pos : 0 < (w n) ^ (((r : ℝ) + 1) / 2) := Real.rpow_pos_of_pos hwn_pos _
  have hrpow_split : (w n) ^ (((r : ℝ) + 1) / 2) = (w n) ^ ((r : ℝ) / 2) * Real.sqrt (w n) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hwn_pos]; congr 1; ring
  have hb1 : (w n) ^ (((r : ℝ) + 1) / 2) * ((2 * Real.pi)⁻¹ *
      (‖∫ u in (-Real.pi)..(-δ), Ig u‖ + ‖∫ u in δ..Real.pi, Ig u‖)) ≤ ε / 6 := by
    have hsum_out : ‖∫ u in (-Real.pi)..(-δ), Ig u‖ + ‖∫ u in δ..Real.pi, Ig u‖ ≤
        2 * (Real.exp (-w n * (φ (β : ℂ)).re) *
          ∫ u in δ..Real.pi, ‖bilateralLatticeLaplace (μ n) ((β : ℂ) + Complex.I * (u : ℂ))‖) :=
      by linarith only [houter_left, houter_right]
    calc (w n) ^ (((r : ℝ) + 1) / 2) * ((2 * Real.pi)⁻¹ * _)
        ≤ (w n) ^ (((r : ℝ) + 1) / 2) * ((2 * Real.pi)⁻¹ * (2 *
            (Real.exp (-w n * (φ (β : ℂ)).re) *
              ∫ u in δ..Real.pi,
                ‖bilateralLatticeLaplace (μ n) ((β : ℂ) + Complex.I * (u : ℂ))‖))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_out (by positivity))
            hrpow_pos.le
      _ = (Real.pi)⁻¹ * ((w n) ^ (((r : ℝ) + 1) / 2) *
            (Real.exp (-w n * (φ (β : ℂ)).re) *
              ∫ u in δ..Real.pi,
                ‖bilateralLatticeLaplace (μ n) ((β : ℂ) + Complex.I * (u : ℂ))‖)) := by
          field_simp [Real.pi_pos.ne']
      _ ≤ (Real.pi)⁻¹ * (Real.pi * ε / 6) :=
          mul_le_mul_of_nonneg_left (htail_n β hβK) (by positivity)
      _ = ε / 6 := by field_simp [Real.pi_pos.ne']
  have hb2 : (w n) ^ (((r : ℝ) + 1) / 2) * ((2 * Real.pi)⁻¹ *
      ‖(∫ u in (-δ)..δ, Ig u) - ∫ u in (-δ)..δ, Ig_inf u‖) ≤ ε / 6 := by
    calc (w n) ^ (((r : ℝ) + 1) / 2) * ((2 * Real.pi)⁻¹ * _)
        ≤ (w n) ^ (((r : ℝ) + 1) / 2) * ((2 * Real.pi)⁻¹ *
            ((2 * Real.pi * ε / (6 * C_gint) / (w n) ^ ((r : ℝ) / 2)) *
              (C_gint / Real.sqrt (w n)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrep_diff (by positivity))
            hrpow_pos.le
      _ = ε / 6 := by
          rw [hrpow_split]
          have h1 : (w n) ^ ((r : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hwn_pos _).ne'
          have h2 : Real.sqrt (w n) ≠ 0 := (Real.sqrt_pos.mpr hwn_pos).ne'
          field_simp [Real.pi_pos.ne', hC_gint_pos.ne', h1, h2]
  have hb3 : (w n) ^ (((r : ℝ) + 1) / 2) * ((2 * Real.pi)⁻¹ *
      (‖∫ u in (-δ)..(-u_n), Ig_inf u‖ + ‖∫ u in u_n..δ, Ig_inf u‖)) ≤ ε / 6 := by
    have hsum_m : ‖∫ u in (-δ)..(-u_n), Ig_inf u‖ + ‖∫ u in u_n..δ, Ig_inf u‖ ≤
        2 * (δ * MW * Real.exp (-(1 / 4) * (w n) ^ (1 / 6 : ℝ))) :=
      by linarith only [hmid_left, hmid_right]
    calc (w n) ^ (((r : ℝ) + 1) / 2) * ((2 * Real.pi)⁻¹ * _)
        ≤ (w n) ^ (((r : ℝ) + 1) / 2) * ((2 * Real.pi)⁻¹ *
            (2 * (δ * MW * Real.exp (-(1 / 4) * (w n) ^ (1 / 6 : ℝ))))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_m (by positivity))
            hrpow_pos.le
      _ = ((Real.pi)⁻¹ * δ * MW) *
            ((w n) ^ (((r : ℝ) + 1) / 2) * Real.exp (-(1 / 4) * (w n) ^ (1 / 6 : ℝ))) := by
          field_simp [Real.pi_pos.ne']
      _ ≤ ε / 6 := by
          refine (le_of_eq ?_).trans hmid_n.le
          congr 2; congr 1; rw [neg_mul]; norm_num
  have hb45 : (w n) ^ (((r : ℝ) + 1) / 2) * ((2 * Real.pi)⁻¹ *
      ‖(∫ u in (-u_n)..u_n, Ig_inf u) - J_approx_c‖) ≤ ε / 6 + ε / 6 := by
    have hsn_r1 : ((w n) ^ (-(1 / 2 : ℝ))) ^ (r + 1) = ((w n) ^ (((r : ℝ) + 1) / 2))⁻¹ := by
      rw [← Real.rpow_natCast _ (r + 1), ← Real.rpow_mul hwn_pos.le, ← Real.rpow_neg hwn_pos.le]
      congr 1; push_cast; ring
    have hsw_inv : (Real.sqrt (w n))⁻¹ = (w n) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_neg hwn_pos.le]
    have hsw : Real.sqrt (w n) ≠ 0 := (Real.sqrt_pos.mpr hwn_pos).ne'
    have heq4 : (w n) ^ (((r : ℝ) + 1) / 2) * ((2 * Real.pi)⁻¹ *
        ((σ_min * Real.sqrt (w n))⁻¹ *
          (2 * CF * ρ₀⁻¹ ^ (r + 1) * ((w n) ^ (-(1 / 2 : ℝ))) ^ (r + 1) * I_rem))) =
        ((2 * Real.pi * σ_min)⁻¹ * 2 * CF * ρ₀⁻¹ ^ (r + 1) * I_rem) *
          (w n) ^ (-(1 / 2 : ℝ)) := by
      rw [hsn_r1, mul_inv, ← hsw_inv]
      field_simp [Real.pi_pos.ne', hσ_min_pos.ne', hrpow_pos.ne']
    have heq5 : (w n) ^ (((r : ℝ) + 1) / 2) * ((2 * Real.pi)⁻¹ *
        ((σ_min * Real.sqrt (w n))⁻¹ * C_gtail *
          Real.exp (-(1 / 4) * (w n) ^ (1 / 6 : ℝ)))) =
        ((2 * Real.pi * σ_min)⁻¹ * C_gtail) *
          ((w n) ^ ((r : ℝ) / 2) * Real.exp (-(1 / 4) * (w n) ^ (1 / 6 : ℝ))) := by
      rw [hrpow_split, mul_inv]
      field_simp [Real.pi_pos.ne', hσ_min_pos.ne', hsw]
    have hmul := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hinner_err (by positivity : (0 : ℝ) ≤ (2 * Real.pi)⁻¹))
      hrpow_pos.le
    rw [mul_add, mul_add, heq4, heq5] at hmul
    linarith only [hmul, hcauchy_n, hgtail_n]
  have htot_w : (w n) ^ (((r : ℝ) + 1) / 2) *
      |Real.exp (β * k - w n * (φ (β : ℂ)).re) * μ n k -
        kmsEdgeworthTerm φ W_inf (w n) β r k| ≤
      (w n) ^ (((r : ℝ) + 1) / 2) * ((2 * Real.pi)⁻¹ *
        (‖∫ u in (-Real.pi)..(-δ), Ig u‖ + ‖∫ u in δ..Real.pi, Ig u‖)) +
      (w n) ^ (((r : ℝ) + 1) / 2) * ((2 * Real.pi)⁻¹ *
        ‖(∫ u in (-δ)..δ, Ig u) - ∫ u in (-δ)..δ, Ig_inf u‖) +
      (w n) ^ (((r : ℝ) + 1) / 2) * ((2 * Real.pi)⁻¹ *
        (‖∫ u in (-δ)..(-u_n), Ig_inf u‖ + ‖∫ u in u_n..δ, Ig_inf u‖)) +
      (w n) ^ (((r : ℝ) + 1) / 2) * ((2 * Real.pi)⁻¹ *
        ‖(∫ u in (-u_n)..u_n, Ig_inf u) - J_approx_c‖) :=
    (mul_le_mul_of_nonneg_left htotal_c hrpow_pos.le).trans_eq (by ring)
  linarith only [htot_w, hb1, hb2, hb3, hb45, hε]

/-- Supremum (`⨆`) formulation of `kms_lattice_edgeworth_expansion` over `k ∈ ℤ` and `β ∈ K`. -/
theorem kms_lattice_edgeworth_expansion_iSup {μ : ℕ → ℤ → ℝ} {w : ℕ → ℝ} {φ W_inf : ℂ → ℂ}
    {β₁ β₂ η : ℝ} (r : ℕ) (hη : 0 < η)
    (hφ_diff : DifferentiableOn ℂ φ (complexStrip β₁ β₂ η))
    (hφ_real : ∀ x ∈ Set.Ioo β₁ β₂, (φ (x : ℂ)).im = 0)
    (hφ2_pos : ∀ x ∈ Set.Ioo β₁ β₂, 0 < (iteratedDeriv 2 φ (x : ℂ)).re)
    (hw : Filter.Tendsto w Filter.atTop Filter.atTop)
    (hA1 : ∀ᶠ n in Filter.atTop, ∀ β ∈ Set.Ioo β₁ β₂,
      Summable fun k : ℤ ↦ |μ n k| * Real.exp (β * k))
    (hW_ne : ∀ β ∈ Set.Ioo β₁ β₂, W_inf (β : ℂ) ≠ 0)
    (hA23 : ∀ L ⊆ complexStrip β₁ β₂ η, IsCompact L → ∀ ε > 0, ∀ᶠ n in Filter.atTop,
      ∀ z ∈ L, (w n) ^ ((r : ℝ) / 2) *
        ‖Complex.exp (-(w n : ℂ) * φ z) * bilateralLatticeLaplace (μ n) z - W_inf z‖ ≤ ε)
    (hA4 : ∀ K' ⊆ Set.Ioo β₁ β₂, IsCompact K' → ∀ a ∈ Set.Ioo (0 : ℝ) Real.pi, ∀ ε > 0,
      ∀ᶠ n in Filter.atTop, ∀ β ∈ K', (w n) ^ (((r : ℝ) + 1) / 2) *
        (Real.exp (-w n * (φ (β : ℂ)).re) *
          ∫ u in a..Real.pi, ‖bilateralLatticeLaplace (μ n) ((β : ℂ) + Complex.I * (u : ℂ))‖) ≤ ε)
    {K : Set ℝ} (hK : IsCompact K) (hK_sub : K ⊆ Set.Ioo β₁ β₂) :
    Filter.Tendsto (fun n ↦ (w n) ^ (((r : ℝ) + 1) / 2) *
      ⨆ (k : ℤ) (β : K),
        |Real.exp ((β : ℝ) * k - w n * (φ (β : ℂ)).re) * μ n k -
          kmsEdgeworthTerm φ W_inf (w n) (β : ℝ) r k|) Filter.atTop (𝓝 0) := by
  have hmain := kms_lattice_edgeworth_expansion r hη hφ_diff hφ_real hφ2_pos hw hA1 hW_ne hA23 hA4
    hK hK_sub
  rw [Metric.tendsto_nhds]
  intro ε hε
  rcases isEmpty_or_nonempty K with hK_emp | hK_ne
  · filter_upwards [hw.eventually_gt_atTop 0] with n _
    have hsup0 : (⨆ (k : ℤ) (β : K),
        |Real.exp ((β : ℝ) * k - w n * (φ (β : ℂ)).re) * μ n k -
          kmsEdgeworthTerm φ W_inf (w n) (β : ℝ) r k|) = 0 := by
      simp
    simpa [hsup0] using hε
  · have : Nonempty K := hK_ne
    filter_upwards [hw.eventually_gt_atTop 0, hmain (ε / 2) (half_pos hε)] with n hwn hbd
    have hrpow_pos : 0 < (w n) ^ (((r : ℝ) + 1) / 2) := Real.rpow_pos_of_pos hwn _
    let B : ℝ := (ε / 2) / (w n) ^ (((r : ℝ) + 1) / 2)
    have hle_B : ∀ (k : ℤ) (β : K),
        |Real.exp ((β : ℝ) * k - w n * (φ (β : ℂ)).re) * μ n k -
          kmsEdgeworthTerm φ W_inf (w n) (β : ℝ) r k| ≤ B := fun k β ↦ by
      dsimp only [B]
      rw [le_div_iff₀' hrpow_pos]
      exact hbd k β.val β.property
    have hsup_le : (⨆ (k : ℤ) (β : K),
        |Real.exp ((β : ℝ) * k - w n * (φ (β : ℂ)).re) * μ n k -
          kmsEdgeworthTerm φ W_inf (w n) (β : ℝ) r k|) ≤ B :=
      ciSup_le fun k ↦ ciSup_le fun β ↦ hle_B k β
    have hsup_nn : 0 ≤ ⨆ (k : ℤ) (β : K),
        |Real.exp ((β : ℝ) * k - w n * (φ (β : ℂ)).re) * μ n k -
          kmsEdgeworthTerm φ W_inf (w n) (β : ℝ) r k| := by
      obtain ⟨β₀⟩ := hK_ne
      exact (abs_nonneg _).trans
        ((le_ciSup (f := fun β : K ↦ |Real.exp ((β : ℝ) * (0 : ℤ) - w n * (φ (β : ℂ)).re) *
            μ n 0 - kmsEdgeworthTerm φ W_inf (w n) (β : ℝ) r 0|)
          ⟨B, Set.forall_mem_range.mpr (hle_B 0)⟩ β₀).trans
          (le_ciSup ⟨B, Set.forall_mem_range.mpr fun k ↦
            ciSup_le fun β ↦ hle_B k β⟩ (0 : ℤ)))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hrpow_pos.le hsup_nn)]
    have hmul := mul_le_mul_of_nonneg_left hsup_le hrpow_pos.le
    have hB : (w n) ^ (((r : ℝ) + 1) / 2) * B = ε / 2 := mul_div_cancel₀ _ hrpow_pos.ne'
    linarith

/-- Specialization of `kms_lattice_edgeworth_expansion` to the exponential cumulant generator
`φ = Complex.exp`. -/
theorem kms_exp_lattice_edgeworth_expansion {μ : ℕ → ℤ → ℝ} {w : ℕ → ℝ} {W_inf : ℂ → ℂ}
    {β₁ β₂ η : ℝ} (r : ℕ) (hη : 0 < η)
    (hw : Filter.Tendsto w Filter.atTop Filter.atTop)
    (hA1 : ∀ᶠ n in Filter.atTop, ∀ β ∈ Set.Ioo β₁ β₂,
      Summable fun k : ℤ ↦ |μ n k| * Real.exp (β * k))
    (hW_ne : ∀ β ∈ Set.Ioo β₁ β₂, W_inf (β : ℂ) ≠ 0)
    (hA23 : ∀ L ⊆ complexStrip β₁ β₂ η, IsCompact L → ∀ ε > 0, ∀ᶠ n in Filter.atTop,
      ∀ z ∈ L, (w n) ^ ((r : ℝ) / 2) *
        ‖Complex.exp (-(w n : ℂ) * Complex.exp z) * bilateralLatticeLaplace (μ n) z - W_inf z‖ ≤ ε)
    (hA4 : ∀ K' ⊆ Set.Ioo β₁ β₂, IsCompact K' → ∀ a ∈ Set.Ioo (0 : ℝ) Real.pi, ∀ ε > 0,
      ∀ᶠ n in Filter.atTop, ∀ β ∈ K', (w n) ^ (((r : ℝ) + 1) / 2) *
        (Real.exp (-w n * Real.exp β) *
          ∫ u in a..Real.pi, ‖bilateralLatticeLaplace (μ n) ((β : ℂ) + Complex.I * (u : ℂ))‖) ≤ ε)
    {K : Set ℝ} (hK : IsCompact K) (hK_sub : K ⊆ Set.Ioo β₁ β₂) :
    ∀ ε > 0, ∀ᶠ n in Filter.atTop, ∀ (k : ℤ), ∀ β ∈ K,
      (w n) ^ (((r : ℝ) + 1) / 2) *
        |Real.exp (β * k - w n * Real.exp β) * μ n k -
          kmsEdgeworthTerm Complex.exp W_inf (w n) β r k| ≤ ε := by
  have h2 : iteratedDeriv 2 Complex.exp = Complex.exp := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, Complex.deriv_exp,
      Complex.deriv_exp]
  have hmain := kms_lattice_edgeworth_expansion (φ := Complex.exp) r hη
    Complex.differentiable_exp.differentiableOn
    (fun x _ ↦ by rw [← Complex.ofReal_exp, Complex.ofReal_im])
    (fun x _ ↦ by rw [h2, ← Complex.ofReal_exp, Complex.ofReal_re]; exact Real.exp_pos x)
    hw hA1 hW_ne hA23
    (fun K' hK' hK'_c a ha ε hε ↦ by
      filter_upwards [hA4 K' hK' hK'_c a ha ε hε] with n hn β hβ
      simpa only [← Complex.ofReal_exp, Complex.ofReal_re] using hn β hβ)
    hK hK_sub
  intro ε hε
  filter_upwards [hmain ε hε] with n hn k β hβ
  simpa only [← Complex.ofReal_exp, Complex.ofReal_re] using hn k β hβ

/-- Supremum (`⨆`) formulation of `kms_exp_lattice_edgeworth_expansion` for `φ = Complex.exp`. -/
theorem kms_exp_lattice_edgeworth_expansion_iSup {μ : ℕ → ℤ → ℝ} {w : ℕ → ℝ} {W_inf : ℂ → ℂ}
    {β₁ β₂ η : ℝ} (r : ℕ) (hη : 0 < η)
    (hw : Filter.Tendsto w Filter.atTop Filter.atTop)
    (hA1 : ∀ᶠ n in Filter.atTop, ∀ β ∈ Set.Ioo β₁ β₂,
      Summable fun k : ℤ ↦ |μ n k| * Real.exp (β * k))
    (hW_ne : ∀ β ∈ Set.Ioo β₁ β₂, W_inf (β : ℂ) ≠ 0)
    (hA23 : ∀ L ⊆ complexStrip β₁ β₂ η, IsCompact L → ∀ ε > 0, ∀ᶠ n in Filter.atTop,
      ∀ z ∈ L, (w n) ^ ((r : ℝ) / 2) *
        ‖Complex.exp (-(w n : ℂ) * Complex.exp z) * bilateralLatticeLaplace (μ n) z - W_inf z‖ ≤ ε)
    (hA4 : ∀ K' ⊆ Set.Ioo β₁ β₂, IsCompact K' → ∀ a ∈ Set.Ioo (0 : ℝ) Real.pi, ∀ ε > 0,
      ∀ᶠ n in Filter.atTop, ∀ β ∈ K', (w n) ^ (((r : ℝ) + 1) / 2) *
        (Real.exp (-w n * Real.exp β) *
          ∫ u in a..Real.pi, ‖bilateralLatticeLaplace (μ n) ((β : ℂ) + Complex.I * (u : ℂ))‖) ≤ ε)
    {K : Set ℝ} (hK : IsCompact K) (hK_sub : K ⊆ Set.Ioo β₁ β₂) :
    Filter.Tendsto (fun n ↦ (w n) ^ (((r : ℝ) + 1) / 2) *
      ⨆ (k : ℤ) (β : K),
        |Real.exp ((β : ℝ) * k - w n * Real.exp (β : ℝ)) * μ n k -
          kmsEdgeworthTerm Complex.exp W_inf (w n) (β : ℝ) r k|) Filter.atTop (𝓝 0) := by
  have h2 : iteratedDeriv 2 Complex.exp = Complex.exp := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, Complex.deriv_exp,
      Complex.deriv_exp]
  have hmain := kms_lattice_edgeworth_expansion_iSup (φ := Complex.exp) r hη
    Complex.differentiable_exp.differentiableOn
    (fun x _ ↦ by rw [← Complex.ofReal_exp, Complex.ofReal_im])
    (fun x _ ↦ by rw [h2, ← Complex.ofReal_exp, Complex.ofReal_re]; exact Real.exp_pos x)
    hw hA1 hW_ne hA23
    (fun K' hK' hK'_c a ha ε hε ↦ by
      filter_upwards [hA4 K' hK' hK'_c a ha ε hε] with n hn β hβ
      simpa only [← Complex.ofReal_exp, Complex.ofReal_re] using hn β hβ)
    hK hK_sub
  refine hmain.congr fun n ↦ ?_
  simp only [← Complex.ofReal_exp, Complex.ofReal_re]

/-! ### Non-Vacuity Benchmark: Unnormalized Poisson Lattice Profile -/

/-- Unnormalized Poisson lattice profile $\mu_w(k) = w^k / k!$ on `k ≥ 0` and `0` on `k < 0`. -/
noncomputable def poissonLatticeProfile (w : ℝ) (k : ℤ) : ℝ :=
  if 0 ≤ k then w ^ k.toNat / (k.toNat.factorial : ℝ) else 0

theorem poissonLatticeProfile_def (w : ℝ) (k : ℤ) :
    poissonLatticeProfile w k = if 0 ≤ k then w ^ k.toNat / (k.toNat.factorial : ℝ) else 0 :=
  poissonLatticeProfile.eq_1 w k

@[simp]
theorem poissonLatticeProfile_of_neg (w : ℝ) {k : ℤ} (hk : k < 0) :
    poissonLatticeProfile w k = 0 := by
  rw [poissonLatticeProfile_def, ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hk h).elim]

@[simp]
theorem poissonLatticeProfile_natCast (w : ℝ) (m : ℕ) :
    poissonLatticeProfile w (m : ℤ) = w ^ m / (m.factorial : ℝ) := by
  rw [poissonLatticeProfile_def, ite_eq_left_iff.mpr fun h ↦ (h (Int.natCast_nonneg m)).elim,
    Int.toNat_natCast]

/-- Exact bilateral Laplace transform of `poissonLatticeProfile w`:
$\mathcal{L}_{\mu_w}(z) = \exp(w e^z)$. -/
theorem bilateralLatticeLaplace_poissonLatticeProfile (w : ℝ) (z : ℂ) :
    bilateralLatticeLaplace (poissonLatticeProfile w) z =
      Complex.exp ((w : ℂ) * Complex.exp z) := by
  rw [bilateralLatticeLaplace_def]
  have htsum : (∑' k : ℤ, (poissonLatticeProfile w k : ℂ) * Complex.exp (z * (k : ℂ))) =
      ∑' m : ℕ, (poissonLatticeProfile w (m : ℤ) : ℂ) * Complex.exp (z * ((m : ℤ) : ℂ)) := by
    refine (Nat.cast_injective.tsum_eq fun k hk ↦ ?_).symm
    rcases lt_or_ge k 0 with hneg | hnn
    · exact absurd (by simp [poissonLatticeProfile_of_neg w hneg]) hk
    · exact ⟨k.toNat, Int.toNat_of_nonneg hnn⟩
  rw [htsum]
  have hterm : ∀ m : ℕ,
      (poissonLatticeProfile w (m : ℤ) : ℂ) * Complex.exp (z * ((m : ℤ) : ℂ)) =
        ((w : ℂ) * Complex.exp z) ^ m / (m.factorial : ℂ) := fun m ↦ by
    rw [poissonLatticeProfile_natCast, Int.cast_natCast, mul_comm z, Complex.exp_natCast_mul]
    push_cast
    rw [mul_pow, div_mul_eq_mul_div]
  simp_rw [hterm]
  rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]

/-- Non-vacuity benchmark verifying all hypotheses and the arbitrary-order Edgeworth expansion
`kms_exp_lattice_edgeworth_expansion` for `poissonLatticeProfile (n + 1)` on any bounded interval
`(-B, B)`. -/
theorem kms_exp_poissonLatticeProfile_expansion (r : ℕ) {B : ℝ}
    {K : Set ℝ} (hK : IsCompact K) (hK_sub : K ⊆ Set.Ioo (-B) B) :
    ∀ ε > 0, ∀ᶠ (n : ℕ) in Filter.atTop, ∀ (k : ℤ), ∀ β ∈ K,
      ((n : ℝ) + 1) ^ (((r : ℝ) + 1) / 2) *
        |Real.exp (β * k - ((n : ℝ) + 1) * Real.exp β) *
            poissonLatticeProfile ((n : ℝ) + 1) k -
          kmsEdgeworthTerm Complex.exp (fun _ ↦ 1) ((n : ℝ) + 1) β r k| ≤ ε := by
  have hw : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right Filter.atTop 1 tendsto_natCast_atTop_atTop
  refine kms_exp_lattice_edgeworth_expansion (W_inf := fun _ ↦ 1) (η := 1) r zero_lt_one hw ?_
    (fun _ _ ↦ one_ne_zero) ?_ ?_ hK hK_sub
  · refine Filter.Eventually.of_forall fun n β _ ↦ ?_
    refine (Nat.cast_injective.summable_iff fun k hk ↦ ?_).mp ?_
    · rcases lt_or_ge k 0 with hneg | hnn
      · rw [poissonLatticeProfile_of_neg _ hneg, abs_zero, zero_mul]
      · exact False.elim (hk ⟨k.toNat, Int.toNat_of_nonneg hnn⟩)
    · refine (Real.summable_pow_div_factorial (((n : ℝ) + 1) * Real.exp β)).congr fun m ↦ ?_
      rw [Function.comp_apply, poissonLatticeProfile_natCast,
        abs_of_nonneg (by positivity : 0 ≤ ((n : ℝ) + 1) ^ m / (m.factorial : ℝ)),
        Int.cast_natCast, mul_comm β, Real.exp_natCast_mul, mul_pow, div_mul_eq_mul_div]
  · intro L _ _ ε hε
    refine Filter.Eventually.of_forall fun n z _ ↦ ?_
    rw [bilateralLatticeLaplace_poissonLatticeProfile, ← Complex.exp_add,
      show -(((n : ℝ) + 1 : ℝ) : ℂ) * Complex.exp z + (((n : ℝ) + 1 : ℝ) : ℂ) * Complex.exp z = 0
        by ring,
      Complex.exp_zero, sub_self, norm_zero, mul_zero]
    exact hε.le
  · intro K' _ hK'_c a ha ε hε
    rcases K'.eq_empty_or_nonempty with rfl | hK'_ne
    · exact Filter.Eventually.of_forall fun _ _ hβ ↦ (Set.notMem_empty _ hβ).elim
    obtain ⟨β₀, _, hβ₀_min⟩ := hK'_c.exists_isMinOn hK'_ne continuousOn_id
    let c₀ : ℝ := Real.exp β₀ * (1 - Real.cos a)
    have hcos_lt1 : Real.cos a < 1 := by
      rw [← Real.cos_zero]
      exact Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le) ⟨ha.1.le, ha.2.le⟩ ha.1
    have hc₀_pos : 0 < c₀ := mul_pos (Real.exp_pos β₀) (sub_pos.mpr hcos_lt1)
    have ht := (tendsto_rpow_mul_exp_neg_rpow_atTop hw (((r : ℝ) + 1) / 2) c₀ 1 hc₀_pos
      zero_lt_one).const_mul Real.pi
    filter_upwards [(tendsto_order.mp (by simpa using ht)).2 ε hε] with n hn β hβ
    have hβ_ge : β₀ ≤ β := hβ₀_min hβ
    have hpt : ∀ u ∈ Set.uIoc a Real.pi,
        ‖bilateralLatticeLaplace (poissonLatticeProfile ((n : ℝ) + 1))
          ((β : ℂ) + Complex.I * (u : ℂ))‖ ≤
          Real.exp (((n : ℝ) + 1) * Real.exp β * Real.cos a) := fun u hu ↦ by
      rw [Set.uIoc_of_le ha.2.le] at hu
      rw [bilateralLatticeLaplace_poissonLatticeProfile, Complex.norm_exp]
      have hre : ((((n : ℝ) + 1 : ℝ) : ℂ) * Complex.exp ((β : ℂ) + Complex.I * (u : ℂ))).re =
          ((n : ℝ) + 1) * Real.exp β * Real.cos u := by
        rw [Complex.exp_add, ← Complex.ofReal_exp, mul_comm Complex.I, Complex.exp_mul_I,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        ring
      rw [hre]
      have hcos_u : Real.cos u ≤ Real.cos a :=
        Real.strictAntiOn_cos.antitoneOn ⟨ha.1.le, ha.2.le⟩ ⟨(ha.1.trans hu.1).le, hu.2⟩ hu.1.le
      exact Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left hcos_u (by positivity))
    have hint_le : ∫ u in a..Real.pi,
        ‖bilateralLatticeLaplace (poissonLatticeProfile ((n : ℝ) + 1))
          ((β : ℂ) + Complex.I * (u : ℂ))‖ ≤
        Real.pi * Real.exp (((n : ℝ) + 1) * Real.exp β * Real.cos a) := by
      have h1 : ∫ u in a..Real.pi,
          ‖bilateralLatticeLaplace (poissonLatticeProfile ((n : ℝ) + 1))
            ((β : ℂ) + Complex.I * (u : ℂ))‖ ≤
          Real.exp (((n : ℝ) + 1) * Real.exp β * Real.cos a) * |Real.pi - a| := by
        have hpos_int : 0 ≤ ∫ u in a..Real.pi,
            ‖bilateralLatticeLaplace (poissonLatticeProfile ((n : ℝ) + 1))
              ((β : ℂ) + Complex.I * (u : ℂ))‖ :=
          intervalIntegral.integral_nonneg ha.2.le fun u _ ↦ norm_nonneg _
        have hpt_norm : ∀ u ∈ Set.uIoc a Real.pi,
            ‖‖bilateralLatticeLaplace (poissonLatticeProfile ((n : ℝ) + 1))
              ((β : ℂ) + Complex.I * (u : ℂ))‖‖ ≤
              Real.exp (((n : ℝ) + 1) * Real.exp β * Real.cos a) :=
          fun u hu ↦ by simpa only [Real.norm_eq_abs, abs_norm] using hpt u hu
        simpa [Real.norm_eq_abs, abs_of_nonneg hpos_int] using
          intervalIntegral.norm_integral_le_of_norm_le_const hpt_norm
      rw [abs_of_nonneg (by linarith [ha.2])] at h1
      calc ∫ u in a..Real.pi, _
          ≤ Real.exp (((n : ℝ) + 1) * Real.exp β * Real.cos a) * (Real.pi - a) := h1
        _ ≤ Real.pi * Real.exp (((n : ℝ) + 1) * Real.exp β * Real.cos a) := by
            nlinarith [ha.1, Real.exp_pos (((n : ℝ) + 1) * Real.exp β * Real.cos a)]
    have hexp_c₀ : Real.exp (-((n : ℝ) + 1) * Real.exp β) *
        (Real.pi * Real.exp (((n : ℝ) + 1) * Real.exp β * Real.cos a)) ≤
        Real.pi * Real.exp (-(c₀ * ((n : ℝ) + 1))) := by
      rw [← mul_left_comm, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) Real.pi_pos.le
      have hexp_ge : Real.exp β₀ ≤ Real.exp β := Real.exp_le_exp.mpr hβ_ge
      have hsub_pos : 0 ≤ 1 - Real.cos a := sub_nonneg.mpr hcos_lt1.le
      have hprod : c₀ ≤ Real.exp β * (1 - Real.cos a) :=
        mul_le_mul_of_nonneg_right hexp_ge hsub_pos
      nlinarith
    calc ((n : ℝ) + 1) ^ (((r : ℝ) + 1) / 2) * _
        ≤ ((n : ℝ) + 1) ^ (((r : ℝ) + 1) / 2) *
            (Real.exp (-((n : ℝ) + 1) * Real.exp β) *
              (Real.pi * Real.exp (((n : ℝ) + 1) * Real.exp β * Real.cos a))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hint_le (Real.exp_pos _).le)
            (by positivity)
      _ ≤ ((n : ℝ) + 1) ^ (((r : ℝ) + 1) / 2) *
            (Real.pi * Real.exp (-(c₀ * ((n : ℝ) + 1)))) :=
          mul_le_mul_of_nonneg_left hexp_c₀ (by positivity)
      _ = Real.pi * (((n : ℝ) + 1) ^ (((r : ℝ) + 1) / 2) *
            Real.exp (-(c₀ * ((n : ℝ) + 1)))) := by ring
      _ ≤ ε := hn.le

end ProbabilityTheory
