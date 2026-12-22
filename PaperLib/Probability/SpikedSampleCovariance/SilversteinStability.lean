module

public import PaperLib.Probability.SpikedSampleCovariance.SecularReduction
public import PaperLib.Probability.SpikedSampleCovariance.ResolventConcentration
public import PaperLib.Probability.SpikedSampleCovariance.QuadraticMoment
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import TauCeti.Analysis.Matrix.Resolvent.RankOne
import TauCeti.Analysis.Matrix.SpectralMeasure.WeakConvergence
import TauCeti.MeasureTheory.Measure.ResolventTransform.Basic
import TauCeti.MeasureTheory.Measure.ResolventTransform.WeakConvergence

/-!
# Silverstein Perturbation Stability and Population Bulk Decomposition

This module provides the deterministic analytic engine underlying both bulk Marchenko–Pastur
convergence and the Bai–Silverstein no-eigenvalues-outside-support bootstrap:

1. **Finite-matrix population bulk decomposition**: `IsCompactNonnegProbMeasure` and upper support
   edge of `A.spectralMeasure` for positive-semidefinite `A`, plus sequential orthogonal spiked
   decomposition `(U₁ k, B k)` with `B k * U₁ k = 0`, `CFC.sqrt (B k) * U₁ k = 0`, `‖B k‖ → u_H`,
   and weak convergence of the empirical spectral measures of `B k` to `H`.
2. **Quantitative Silverstein stability and finite-`k` deterministic equivalents**: perturbation
   bounds for approximate solutions of `-m⁻¹ = z - c ∫ t / (1 + t m) dH` (both stability-factor
   and constant-free `4 / z.im ^ 2` forms), weak-convergence continuity of
   `generalizedCompanionMPStieltjes (c k) (H k) z` to `generalizedCompanionMPStieltjes c H z`,
   the upper-half-plane sign `(-(z * m(z))).im ≤ 0`, and uniform outside-support stability bounds
   on `[b + ε / 2, K] × (0, v_max]`.

All results are proved under standard Lean axioms.
-/

public section

open Filter MeasureTheory Set Topology Complex
open scoped ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator BigOperators

/-! ### Section 1: Finite-matrix population spectral measures and spiked bulk decomposition -/

namespace ProbabilityTheory

section PopulationBulk

/-- The empirical spectral measure of any positive-semidefinite real matrix on `Fin p` (`p > 0`)
is a compactly supported nonnegative probability measure. -/
theorem isCompactNonnegProbMeasure_spectralMeasure_posSemidef {p : ℕ} [Nonempty (Fin p)]
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef) :
    IsCompactNonnegProbMeasure (A.spectralMeasure hA.isHermitian : Measure ℝ) := by
  have hprob : IsProbabilityMeasure (A.spectralMeasure hA.isHermitian : Measure ℝ) := inferInstance
  have hsub : (A.spectralMeasure hA.isHermitian : Measure ℝ).support ⊆ Icc 0 ‖A‖ := by
    intro x hx
    by_contra hnot
    have h0 : (A.spectralMeasure hA.isHermitian : Measure ℝ) (Icc 0 ‖A‖)ᶜ = 0 := by
      rw [Matrix.spectralMeasure_apply A hA.isHermitian isClosed_Icc.isOpen_compl.measurableSet]
      have hsum : ∑ i : Fin p,
          (Icc (0 : ℝ) ‖A‖)ᶜ.indicator (1 : ℝ → ℝ≥0∞) (hA.isHermitian.eigenvalues i) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hmem : hA.isHermitian.eigenvalues i ∈ Icc (0 : ℝ) ‖A‖ := by
          refine ⟨hA.eigenvalues_nonneg i, ?_⟩
          rw [hA.l2_opNorm_eq_nthEigenvalue_zero]
          have h0lt : 0 < Fintype.card (Fin p) := Fintype.card_pos
          rw [hA.isHermitian.nthEigenvalue_of_lt h0lt]
          let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin p)))
          have heq : hA.isHermitian.eigenvalues i = hA.isHermitian.eigenvalues₀ (e.symm i) := by
            simpa [e] using hA.isHermitian.eigenvalues_apply_equivOfCardEq (e.symm i)
          rw [heq]
          exact hA.isHermitian.eigenvalues₀_antitone (Fin.zero_le _)
        simp [hmem]
      rw [hsum, mul_zero]
    exact absurd h0 (ne_of_gt ((Measure.mem_support_iff_forall x).mp hx _
      (isClosed_Icc.isOpen_compl.mem_nhds hnot)))
  exact isCompactNonnegProbMeasure_iff.mpr
    ⟨hprob, isCompact_Icc.of_isClosed_subset Measure.isClosed_support hsub,
      hsub.trans Icc_subset_Ici_self⟩

/-- The empirical spectral measure of a PSD real matrix on `Fin p` (`p > 0`) is a compactly
supported nonnegative probability measure. -/
theorem isCompactNonnegProbMeasure_spectralMeasure {p : ℕ} [Nonempty (Fin p)]
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef) :
    IsCompactNonnegProbMeasure (A.spectralMeasure hA.isHermitian : Measure ℝ) :=
  isCompactNonnegProbMeasure_spectralMeasure_posSemidef hA

/-- The upper support edge of the empirical spectral measure of a positive-semidefinite real
matrix equals its `ℓ²` operator norm (and top eigenvalue `nthEigenvalue 0`). -/
theorem upperSupportEdge_spectralMeasure_posSemidef {p : ℕ} [Nonempty (Fin p)]
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef) :
    upperSupportEdge (A.spectralMeasure hA.isHermitian : Measure ℝ) = ‖A‖ := by
  have hcnp := isCompactNonnegProbMeasure_spectralMeasure_posSemidef hA
  have hle_norm : upperSupportEdge (A.spectralMeasure hA.isHermitian : Measure ℝ) ≤ ‖A‖ := by
    rw [upperSupportEdge_def]
    refine csSup_le hcnp.support_nonempty fun x hx ↦ ?_
    by_contra! hgt
    have h0 : (A.spectralMeasure hA.isHermitian : Measure ℝ) (Ioi ‖A‖) = 0 := by
      rw [Matrix.spectralMeasure_apply A hA.isHermitian measurableSet_Ioi]
      have hsum : ∑ i : Fin p,
          (Ioi ‖A‖).indicator (1 : ℝ → ℝ≥0∞) (hA.isHermitian.eigenvalues i) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hle : hA.isHermitian.eigenvalues i ≤ ‖A‖ := by
          rw [hA.l2_opNorm_eq_nthEigenvalue_zero]
          have h0lt : 0 < Fintype.card (Fin p) := Fintype.card_pos
          rw [hA.isHermitian.nthEigenvalue_of_lt h0lt]
          let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin p)))
          have heq : hA.isHermitian.eigenvalues i = hA.isHermitian.eigenvalues₀ (e.symm i) := by
            simpa [e] using hA.isHermitian.eigenvalues_apply_equivOfCardEq (e.symm i)
          rw [heq]
          exact hA.isHermitian.eigenvalues₀_antitone (Fin.zero_le _)
        simp [not_lt.mpr hle]
      rw [hsum, mul_zero]
    exact absurd h0 (ne_of_gt ((Measure.mem_support_iff_forall x).mp hx _
      (isOpen_Ioi.mem_nhds hgt)))
  have hge_norm :
      ‖A‖ ≤ upperSupportEdge (A.spectralMeasure hA.isHermitian : Measure ℝ) := by
    rw [upperSupportEdge_def]
    refine le_csSup hcnp.bddAbove_support ?_
    rw [Measure.mem_support_iff_forall]
    intro U hU
    obtain ⟨V, hV_sub, hV_open, hV_mem⟩ := mem_nhds_iff.mp hU
    have h0lt : 0 < Fintype.card (Fin p) := Fintype.card_pos
    have hnorm_eq : ‖A‖ = hA.isHermitian.eigenvalues₀ ⟨0, h0lt⟩ := by
      rw [hA.l2_opNorm_eq_nthEigenvalue_zero, hA.isHermitian.nthEigenvalue_of_lt h0lt]
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin p)))
    let i₀ : Fin p := e ⟨0, h0lt⟩
    have hi₀ : hA.isHermitian.eigenvalues i₀ = ‖A‖ := by
      rw [hnorm_eq]
      simp [i₀, e]
    have hpos : 0 < (A.spectralMeasure hA.isHermitian : Measure ℝ) V := by
      rw [Matrix.spectralMeasure_apply A hA.isHermitian hV_open.measurableSet]
      have hcard_ne : ((Fintype.card (Fin p) : ℕ) : ℝ≥0∞)⁻¹ ≠ 0 :=
        ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
      have h1 : (1 : ℝ≥0∞) ≤
          ∑ i : Fin p, V.indicator (1 : ℝ → ℝ≥0∞) (hA.isHermitian.eigenvalues i) := by
        calc (1 : ℝ≥0∞)
            = V.indicator (1 : ℝ → ℝ≥0∞) (hA.isHermitian.eigenvalues i₀) := by
              rw [hi₀, Set.indicator_of_mem hV_mem]; rfl
          _ ≤ ∑ i : Fin p,
                V.indicator (1 : ℝ → ℝ≥0∞) (hA.isHermitian.eigenvalues i) :=
              Finset.single_le_sum
                (f := fun i ↦ V.indicator (1 : ℝ → ℝ≥0∞) (hA.isHermitian.eigenvalues i))
                (fun _ _ ↦ bot_le) (Finset.mem_univ i₀)
      exact pos_iff_ne_zero.mpr
        (mul_ne_zero hcard_ne (pos_iff_ne_zero.mp (zero_lt_one.trans_le h1)))
    exact hpos.trans_le (measure_mono hV_sub)
  exact le_antisymm hle_norm hge_norm

/-- Sequential orthogonal spiked decomposition: given positive-semidefinite `A k` whose empirical
spectral measures converge weakly to `H`, whose top `r` eigenvalues eventually equal `α`, and whose
`r`-th eigenvalue converges to `upperSupportEdge H`, there exist orthonormal `U₁ k` and
positive-semidefinite bulk parts `B k` with `B k * U₁ k = 0`, `CFC.sqrt (B k) * U₁ k = 0`,
`A k = U₁ k * diagonal α * U₁ kᵀ + B k` eventually, `‖B k‖ → upperSupportEdge H`, and
`spectralMeasure (B k) → H` weakly. -/
theorem exists_spiked_decomp_seq {p : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))]
    (hp_top : Tendsto p atTop atTop) {r : ℕ} {α : Fin r → ℝ} {H : Measure ℝ}
    (hH : IsCompactNonnegProbMeasure H)
    {A : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ} (hA_psd : ∀ k, (A k).PosSemidef)
    (hspec : Tendsto (fun k ↦ (A k).spectralMeasure (hA_psd k).isHermitian)
      atTop (𝓝 (⟨H, hH.isProbabilityMeasure⟩ : ProbabilityMeasure ℝ)))
    (htop : ∀ᶠ k in atTop,
      r < p k ∧ ∀ i : Fin r, (hA_psd k).isHermitian.nthEigenvalue i.val = α i)
    (hbulk : Tendsto (fun k ↦ (hA_psd k).isHermitian.nthEigenvalue r)
      atTop (𝓝 (upperSupportEdge H))) :
    ∃ (U₁ : ∀ k, Matrix (Fin (p k)) (Fin r) ℝ)
      (B : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ)
      (hB_psd : ∀ k, (B k).PosSemidef),
      (∀ᶠ k in atTop, (U₁ k)ᵀ * U₁ k = 1) ∧
      (∀ᶠ k in atTop, B k * U₁ k = 0) ∧
      (∀ᶠ k in atTop, CFC.sqrt (B k) * U₁ k = 0) ∧
      (∀ᶠ k in atTop, A k = U₁ k * Matrix.diagonal α * (U₁ k)ᵀ + B k) ∧
      Tendsto (fun k ↦ (hB_psd k).isHermitian.nthEigenvalue 0)
        atTop (𝓝 (upperSupportEdge H)) ∧
      Tendsto (fun k ↦ ‖B k‖) atTop (𝓝 (upperSupportEdge H)) ∧
      Tendsto (fun k ↦ (B k).spectralMeasure (hB_psd k).isHermitian)
        atTop (𝓝 (⟨H, hH.isProbabilityMeasure⟩ : ProbabilityMeasure ℝ)) := by
  classical
  have hex (k : ℕ) : ∃ (U₁k : Matrix (Fin (p k)) (Fin r) ℝ)
      (Bk : Matrix (Fin (p k)) (Fin (p k)) ℝ),
      Bk.PosSemidef ∧
      ((r < p k ∧ ∀ i : Fin r, (hA_psd k).isHermitian.nthEigenvalue i.val = α i) →
        U₁kᵀ * U₁k = 1 ∧ Bk * U₁k = 0 ∧ CFC.sqrt Bk * U₁k = 0 ∧
        A k = U₁k * Matrix.diagonal α * U₁kᵀ + Bk ∧
        (∀ hBk : Bk.PosSemidef,
          hBk.isHermitian.nthEigenvalue 0 = (hA_psd k).isHermitian.nthEigenvalue r) ∧
        (A k - Bk).rank ≤ r) := by
    by_cases hk : r < p k ∧ ∀ i : Fin r, (hA_psd k).isHermitian.nthEigenvalue i.val = α i
    · obtain ⟨U₁k, Bk, hBk, h1, h2, h3, h4, h5, h6⟩ :=
        Matrix.PosSemidef.exists_spiked_decomp (hA_psd k) hk.1 hk.2
      exact ⟨U₁k, Bk, hBk, fun _ ↦ ⟨h1, h2, h3, h4, fun _ ↦ h5, h6⟩⟩
    · exact ⟨0, A k, hA_psd k, fun h ↦ absurd h hk⟩
  choose U₁ B hB_psd hprop using hex
  have hU₁ : ∀ᶠ k in atTop, (U₁ k)ᵀ * U₁ k = 1 := htop.mono fun k hk ↦ (hprop k hk).1
  have hBU₁ : ∀ᶠ k in atTop, B k * U₁ k = 0 := htop.mono fun k hk ↦ (hprop k hk).2.1
  have hsqrtU₁ : ∀ᶠ k in atTop, CFC.sqrt (B k) * U₁ k = 0 :=
    htop.mono fun k hk ↦ (hprop k hk).2.2.1
  have hdecomp : ∀ᶠ k in atTop, A k = U₁ k * Matrix.diagonal α * (U₁ k)ᵀ + B k :=
    htop.mono fun k hk ↦ (hprop k hk).2.2.2.1
  have hlam0_eq : ∀ᶠ k in atTop,
      (hB_psd k).isHermitian.nthEigenvalue 0 = (hA_psd k).isHermitian.nthEigenvalue r :=
    htop.mono fun k hk ↦ (hprop k hk).2.2.2.2.1 (hB_psd k)
  have hrank : ∀ᶠ k in atTop, (A k - B k).rank ≤ r :=
    htop.mono fun k hk ↦ (hprop k hk).2.2.2.2.2
  have hB_lam0 : Tendsto (fun k ↦ (hB_psd k).isHermitian.nthEigenvalue 0)
      atTop (𝓝 (upperSupportEdge H)) :=
    hbulk.congr' (hlam0_eq.mono fun _ h ↦ h.symm)
  have hB_norm : Tendsto (fun k ↦ ‖B k‖) atTop (𝓝 (upperSupportEdge H)) := by
    refine hB_lam0.congr fun k ↦ ((hB_psd k).l2_opNorm_eq_nthEigenvalue_zero).symm
  have hB_spec : Tendsto (fun k ↦ (B k).spectralMeasure (hB_psd k).isHermitian)
      atTop (𝓝 (⟨H, hH.isProbabilityMeasure⟩ : ProbabilityMeasure ℝ)) := by
    have hiff := Matrix.tendsto_spectralMeasure_iff_of_rank_sub_div_card_tendsto_zero
      (l := atTop) (μ := (⟨H, hH.isProbabilityMeasure⟩ : ProbabilityMeasure ℝ)) A B
      (fun k ↦ (hA_psd k).isHermitian) (fun k ↦ (hB_psd k).isHermitian) ?_
    · exact hiff.mp hspec
    · refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_
        ((tendsto_const_div_atTop_nhds_zero_nat (r : ℝ)).comp hp_top)
      filter_upwards [hrank] with k hk
      simp only [Fintype.card_fin]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hk) (Nat.cast_nonneg _)
  exact ⟨U₁, B, hB_psd, hU₁, hBU₁, hsqrtU₁, hdecomp, hB_lam0, hB_norm, hB_spec⟩

end PopulationBulk

/-! ### Section 2: Quantitative Silverstein stability and finite-`k` deterministic equivalents -/

section SilversteinPerturbation

/-- The Silverstein stability integral `c * ∫ t² / |s - t|² dH(t)` appearing in the contraction
modulus of the Silverstein fixed-point equation. -/
noncomputable def silversteinStabFactor (c : ℝ) (H : Measure ℝ) (s : ℂ) : ℝ :=
  c * ∫ t : ℝ, t ^ 2 / Complex.normSq (s - (t : ℂ)) ∂H

theorem silversteinStabFactor_def (c : ℝ) (H : Measure ℝ) (s : ℂ) :
    silversteinStabFactor c H s = c * ∫ t : ℝ, t ^ 2 / Complex.normSq (s - (t : ℂ)) ∂H := by
  rfl

@[simp] theorem silversteinStabFactor_zero_left (H : Measure ℝ) (s : ℂ) :
    silversteinStabFactor 0 H s = 0 := by
  rw [silversteinStabFactor_def, zero_mul]

theorem silversteinStabFactor_nonneg {c : ℝ} (hc : 0 ≤ c) (H : Measure ℝ) (s : ℂ) :
    0 ≤ silversteinStabFactor c H s := by
  rw [silversteinStabFactor_def]
  exact mul_nonneg hc (integral_nonneg fun t ↦ div_nonneg (sq_nonneg t) (Complex.normSq_nonneg _))

private lemma sub_ofReal_ne_zero_of_im_ne_zero {s : ℂ} (hs : s.im ≠ 0) (t : ℝ) :
    s - (t : ℂ) ≠ 0 :=
  fun h ↦ hs (by simpa using congrArg Complex.im h)

private lemma im_neg_inv_pos_of_im_pos {m : ℂ} (hm : 0 < m.im) : 0 < (-m⁻¹).im := by
  rw [neg_im, inv_im, neg_div, neg_neg]
  exact div_pos hm (Complex.normSq_pos.mpr fun h ↦ hm.ne' (by simp [h]))

private lemma one_add_mul_ne_zero_of_im_pos {m : ℂ} (hm : 0 < m.im) {t : ℝ} (ht : 0 ≤ t) :
    1 + (t : ℂ) * m ≠ 0 := by
  intro h
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp at h
  · have him := congrArg Complex.im h
    simp only [add_im, one_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, zero_im] at him
    linarith [mul_pos ht_pos hm]

private lemma silverstein_kernel_eq_s {m : ℂ} (hm : 0 < m.im) {t : ℝ} (ht : 0 ≤ t) :
    let s := -m⁻¹
    (t : ℂ) / (1 + (t : ℂ) * m) = (t : ℂ) * s / (s - (t : ℂ)) := by
  intro s
  have hm0 : m ≠ 0 := fun h ↦ hm.ne' (by simp [h])
  have hs_im : 0 < s.im := im_neg_inv_pos_of_im_pos hm
  have h1 : 1 + (t : ℂ) * m ≠ 0 := one_add_mul_ne_zero_of_im_pos hm ht
  have h2 : s - (t : ℂ) ≠ 0 := sub_ofReal_ne_zero_of_im_ne_zero hs_im.ne' t
  have hms : m * s = -1 := by dsimp only [s]; field_simp [hm0]
  rw [div_eq_div_iff h1 h2]
  linear_combination -(t : ℂ) ^ 2 * hms

private lemma integrable_silverstein_div_s {H : Measure ℝ} (hH : IsCompactNonnegProbMeasure H)
    {s : ℂ} (hs : s.im ≠ 0) :
    Integrable (fun t : ℝ ↦ (t : ℂ) * s / (s - (t : ℂ))) H := by
  refine hH.integrable_of_continuousOn ?_
  refine (Complex.continuous_ofReal.mul continuous_const).continuousOn.div
    (continuous_const.sub Complex.continuous_ofReal).continuousOn fun t _ ↦
      sub_ofReal_ne_zero_of_im_ne_zero hs t

private lemma integrable_silverstein_sq_div_normSq {H : Measure ℝ}
    (hH : IsCompactNonnegProbMeasure H) {s : ℂ} (hs : s.im ≠ 0) :
    Integrable (fun t : ℝ ↦ t ^ 2 / Complex.normSq (s - (t : ℂ))) H := by
  refine hH.integrable_of_continuousOn ?_
  refine (continuous_pow 2).continuousOn.div
    (Complex.continuous_normSq.comp (continuous_const.sub Complex.continuous_ofReal)).continuousOn
    fun t _ ↦ (Complex.normSq_pos.mpr (sub_ofReal_ne_zero_of_im_ne_zero hs t)).ne'

private lemma im_integral_silverstein_kernel {c : ℝ} {H : Measure ℝ}
    (hH : IsCompactNonnegProbMeasure H) {s : ℂ} (hs : s.im ≠ 0) :
    ((c : ℂ) * ∫ t : ℝ, (t : ℂ) * s / (s - (t : ℂ)) ∂H).im =
      -s.im * silversteinStabFactor c H s := by
  have hint := integrable_silverstein_div_s hH hs
  have hswap : (∫ t : ℝ, (t : ℂ) * s / (s - (t : ℂ)) ∂H).im =
      ∫ t : ℝ, ((t : ℂ) * s / (s - (t : ℂ))).im ∂H := by
    simpa using (Complex.imCLM.integral_comp_comm hint).symm
  rw [mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, hswap, silversteinStabFactor_def]
  have hpt (t : ℝ) : ((t : ℂ) * s / (s - (t : ℂ))).im =
      (-s.im) * (t ^ 2 / Complex.normSq (s - (t : ℂ))) := by
    have hns : Complex.normSq (s - (t : ℂ)) = (s.re - t) ^ 2 + s.im ^ 2 := by
      simp only [Complex.normSq_apply, sub_re, sub_im, ofReal_re, ofReal_im, sub_zero, ← sq]
    simp only [div_im, mul_re, mul_im, ofReal_re, ofReal_im, sub_re, sub_im, zero_mul, sub_zero,
      add_zero]
    ring
  simp_rw [hpt, integral_const_mul]
  ring

private lemma im_neg_inv_eq_of_fixedPoint {c : ℝ} {H : Measure ℝ}
    (hH : IsCompactNonnegProbMeasure H) {z m δ : ℂ} (hm : 0 < m.im)
    (heq : -m⁻¹ = z - (c : ℂ) * ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * m) ∂H + δ) :
    let s := -m⁻¹
    s.im * (1 - silversteinStabFactor c H s) = z.im + δ.im := by
  intro s
  have hs : 0 < s.im := im_neg_inv_pos_of_im_pos hm
  have hcongr : ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * m) ∂H =
      ∫ t : ℝ, (t : ℂ) * s / (s - (t : ℂ)) ∂H :=
    integral_congr_ae (hH.ae_mem_Icc_upperSupportEdge.mono fun t ht ↦
      silverstein_kernel_eq_s hm ht.1)
  have heq' : s = z - (c : ℂ) * ∫ t : ℝ, (t : ℂ) * s / (s - (t : ℂ)) ∂H + δ := by
    rw [← hcongr]; exact heq
  have him := congrArg Complex.im heq'
  rw [add_im, sub_im, im_integral_silverstein_kernel hH hs.ne'] at him
  linarith

/-- For the exact Silverstein solution `s₀ = -(generalizedCompanionMPStieltjes c H z)⁻¹`,
`1 - silversteinStabFactor c H s₀` is strictly positive and bounded below by
`z.im ^ 2 / (z.im ^ 2 + c * upperSupportEdge H ^ 2)`. -/
theorem one_sub_silversteinStabFactor_ge {c : ℝ} (hc : 0 ≤ c) {H : Measure ℝ}
    (hH : IsCompactNonnegProbMeasure H) {z : ℂ} (hz : 0 < z.im) :
    let s₀ := -(generalizedCompanionMPStieltjes c H z)⁻¹
    z.im ^ 2 / (z.im ^ 2 + c * upperSupportEdge H ^ 2) ≤ 1 - silversteinStabFactor c H s₀ ∧
      0 < 1 - silversteinStabFactor c H s₀ := by
  intro s₀
  have := hH.isProbabilityMeasure
  have hm₀ : 0 < (generalizedCompanionMPStieltjes c H z).im :=
    im_generalizedCompanionMPStieltjes_pos hc hH hz
  have hs₀ : 0 < s₀.im := im_neg_inv_pos_of_im_pos hm₀
  have him_eq : s₀.im * (1 - silversteinStabFactor c H s₀) = z.im := by
    have h := im_neg_inv_eq_of_fixedPoint hH hm₀ (δ := 0) (by
      simpa using neg_inv_generalizedCompanionMPStieltjes_eq hc hH hz)
    simpa only [zero_im, add_zero] using h
  have h1sub_pos : 0 < 1 - silversteinStabFactor c H s₀ := by nlinarith
  have hs₀_ge_z : z.im ≤ s₀.im := by
    have hA_nn := silversteinStabFactor_nonneg hc H s₀
    nlinarith
  have hA_le : silversteinStabFactor c H s₀ ≤ c * upperSupportEdge H ^ 2 / s₀.im ^ 2 := by
    rw [silversteinStabFactor_def, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hc
    have hle : ∫ t : ℝ, t ^ 2 / Complex.normSq (s₀ - (t : ℂ)) ∂H ≤
        ∫ _ : ℝ, upperSupportEdge H ^ 2 / s₀.im ^ 2 ∂H := by
      refine integral_mono_ae (integrable_silverstein_sq_div_normSq hH hs₀.ne')
        (integrable_const _) (hH.ae_mem_Icc_upperSupportEdge.mono fun t ht ↦ ?_)
      have hns_ge : s₀.im ^ 2 ≤ Complex.normSq (s₀ - (t : ℂ)) := by
        simp only [Complex.normSq_apply, sub_re, sub_im, ofReal_re, ofReal_im, sub_zero, ← sq]
        linarith [sq_nonneg (s₀.re - t)]
      exact div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ ht.1 ht.2 2)
        (sq_pos_of_pos hs₀) hns_ge
    simpa [probReal_univ] using hle
  have hs₀_le : s₀.im ≤ z.im + c * upperSupportEdge H ^ 2 / z.im := by
    have h1 :
        s₀.im * silversteinStabFactor c H s₀ ≤ c * upperSupportEdge H ^ 2 / s₀.im := by
      calc s₀.im * silversteinStabFactor c H s₀
          ≤ s₀.im * (c * upperSupportEdge H ^ 2 / s₀.im ^ 2) :=
            mul_le_mul_of_nonneg_left hA_le hs₀.le
        _ = c * upperSupportEdge H ^ 2 / s₀.im := by field_simp [hs₀.ne']
    have h2 : c * upperSupportEdge H ^ 2 / s₀.im ≤ c * upperSupportEdge H ^ 2 / z.im :=
      div_le_div_of_nonneg_left (by positivity) hz hs₀_ge_z
    linarith
  have hden_pos : 0 < z.im ^ 2 + c * upperSupportEdge H ^ 2 := by positivity
  refine ⟨?_, h1sub_pos⟩
  have h1 : 1 - silversteinStabFactor c H s₀ = z.im / s₀.im := eq_div_of_mul_eq hs₀.ne'
    (by linarith)
  rw [h1, div_le_div_iff₀ hden_pos hs₀]
  have hmul : z.im * s₀.im ≤ z.im ^ 2 + c * upperSupportEdge H ^ 2 := by
    calc z.im * s₀.im ≤ z.im * (z.im + c * upperSupportEdge H ^ 2 / z.im) :=
          mul_le_mul_of_nonneg_left hs₀_le hz.le
      _ = z.im ^ 2 + c * upperSupportEdge H ^ 2 := by field_simp [hz.ne']
  nlinarith

private lemma silverstein_perturbation_core {c : ℝ} (hc : 0 ≤ c) {H : Measure ℝ}
    (hH : IsCompactNonnegProbMeasure H) {z m δ : ℂ} (hz : 0 < z.im) (hm : 0 < m.im)
    (heq : -m⁻¹ = z - (c : ℂ) * ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * m) ∂H + δ)
    (hδ : ‖δ‖ ≤ z.im / 2) :
    let m₀ := generalizedCompanionMPStieltjes c H z
    let s := -m⁻¹
    let s₀ := -m₀⁻¹
    0 < s.im ∧ 0 < s₀.im ∧
      0 ≤ silversteinStabFactor c H s ∧ silversteinStabFactor c H s < 1 ∧
      0 ≤ silversteinStabFactor c H s₀ ∧ silversteinStabFactor c H s₀ < 1 ∧
      s.im * (1 - silversteinStabFactor c H s) = z.im + δ.im ∧
      s₀.im * (1 - silversteinStabFactor c H s₀) = z.im ∧
      (1 - Real.sqrt (silversteinStabFactor c H s * silversteinStabFactor c H s₀)) *
        ‖s - s₀‖ ≤ ‖δ‖ ∧
      m - m₀ = m * m₀ * (s - s₀) ∧
      ‖m - m₀‖ * (‖s‖ * ‖s₀‖) = ‖s - s₀‖ := by
  intro m₀ s s₀
  have hm₀ : 0 < m₀.im := im_generalizedCompanionMPStieltjes_pos hc hH hz
  have hm_ne : m ≠ 0 := fun h ↦ hm.ne' (by simp [h])
  have hm₀_ne : m₀ ≠ 0 := fun h ↦ hm₀.ne' (by simp [h])
  have hs : 0 < s.im := im_neg_inv_pos_of_im_pos hm
  have hs₀ : 0 < s₀.im := im_neg_inv_pos_of_im_pos hm₀
  have him_s : s.im * (1 - silversteinStabFactor c H s) = z.im + δ.im :=
    im_neg_inv_eq_of_fixedPoint hH hm heq
  have him_s₀ : s₀.im * (1 - silversteinStabFactor c H s₀) = z.im := by
    have h := im_neg_inv_eq_of_fixedPoint hH hm₀ (δ := 0) (by
      simpa using neg_inv_generalizedCompanionMPStieltjes_eq hc hH hz)
    simpa only [zero_im, add_zero] using h
  have hAs_lt : silversteinStabFactor c H s < 1 := by
    have hδim : -(z.im / 2) ≤ δ.im := by
      have := (abs_le.mp ((Complex.abs_im_le_norm δ).trans hδ)).1
      linarith
    have hpos : 0 < s.im * (1 - silversteinStabFactor c H s) := by linarith
    nlinarith
  have hAs₀_lt : silversteinStabFactor c H s₀ < 1 := by
    have hpos := (one_sub_silversteinStabFactor_ge hc hH hz).2
    linarith
  have hAs_nn := silversteinStabFactor_nonneg hc H s
  have hAs₀_nn := silversteinStabFactor_nonneg hc H s₀
  have heqs : s = z - (c : ℂ) * ∫ t : ℝ, (t : ℂ) * s / (s - (t : ℂ)) ∂H + δ := by
    rw [← integral_congr_ae (hH.ae_mem_Icc_upperSupportEdge.mono fun t ht ↦
      silverstein_kernel_eq_s hm ht.1)]
    exact heq
  have heqs₀ :
      s₀ = z - (c : ℂ) * ∫ t : ℝ, (t : ℂ) * s₀ / (s₀ - (t : ℂ)) ∂H := by
    rw [← integral_congr_ae (hH.ae_mem_Icc_upperSupportEdge.mono fun t ht ↦
      silverstein_kernel_eq_s hm₀ ht.1)]
    exact neg_inv_generalizedCompanionMPStieltjes_eq hc hH hz
  let J : ℂ :=
    (c : ℂ) * ∫ t : ℝ, (t : ℂ) ^ 2 / ((s - (t : ℂ)) * (s₀ - (t : ℂ))) ∂H
  have hdiff_s : (1 - J) * (s - s₀) = δ := by
    have hsub_int : ∫ t : ℝ, (t : ℂ) * s / (s - (t : ℂ)) ∂H -
        ∫ t : ℝ, (t : ℂ) * s₀ / (s₀ - (t : ℂ)) ∂H =
        -(s - s₀) * ∫ t : ℝ, (t : ℂ) ^ 2 / ((s - (t : ℂ)) * (s₀ - (t : ℂ))) ∂H := by
      rw [← integral_sub (integrable_silverstein_div_s hH hs.ne')
        (integrable_silverstein_div_s hH hs₀.ne'), ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      have h1 := sub_ofReal_ne_zero_of_im_ne_zero hs.ne' t
      have h2 := sub_ofReal_ne_zero_of_im_ne_zero hs₀.ne' t
      field_simp [h1, h2]
      ring
    dsimp only [J]
    linear_combination heqs - heqs₀ - (c : ℂ) * hsub_int
  have hJ_le : ‖J‖ ≤ Real.sqrt (silversteinStabFactor c H s * silversteinStabFactor c H s₀) := by
    let f (t : ℝ) : ℝ := |t| / ‖s - (t : ℂ)‖
    let g (t : ℝ) : ℝ := |t| / ‖s₀ - (t : ℂ)‖
    have hf_cont : Continuous f :=
      continuous_abs.div (continuous_norm.comp (continuous_const.sub Complex.continuous_ofReal))
        fun t ↦ norm_ne_zero_iff.mpr (sub_ofReal_ne_zero_of_im_ne_zero hs.ne' t)
    have hg_cont : Continuous g :=
      continuous_abs.div (continuous_norm.comp (continuous_const.sub Complex.continuous_ofReal))
        fun t ↦ norm_ne_zero_iff.mpr (sub_ofReal_ne_zero_of_im_ne_zero hs₀.ne' t)
    have hf_sq : (fun t : ℝ ↦ f t ^ 2) = fun t : ℝ ↦ t ^ 2 / Complex.normSq (s - (t : ℂ)) :=
      funext fun t ↦ by simp only [f, div_pow, sq_abs, Complex.normSq_eq_norm_sq]
    have hg_sq : (fun t : ℝ ↦ g t ^ 2) = fun t : ℝ ↦ t ^ 2 / Complex.normSq (s₀ - (t : ℂ)) :=
      funext fun t ↦ by simp only [g, div_pow, sq_abs, Complex.normSq_eq_norm_sq]
    have hf2 : Integrable (fun t ↦ f t ^ 2) H := by
      rw [hf_sq]; exact integrable_silverstein_sq_div_normSq hH hs.ne'
    have hg2 : Integrable (fun t ↦ g t ^ 2) H := by
      rw [hg_sq]; exact integrable_silverstein_sq_div_normSq hH hs₀.ne'
    have hfg : Integrable (fun t ↦ f t * g t) H :=
      hH.integrable_of_continuousOn (hf_cont.mul hg_cont).continuousOn
    have hnorm_le : ‖J‖ ≤ c * ∫ t : ℝ, f t * g t ∂H := by
      dsimp only [J]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc]
      refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans_eq ?_) hc
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      simp only [f, g, norm_div, norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs]; ring
    have hcs : (∫ t, f t * g t ∂H) ^ 2 ≤ (∫ t, f t ^ 2 ∂H) * (∫ t, g t ^ 2 ∂H) := by
      have hquad (a : ℝ) : 0 ≤ a ^ 2 * (∫ t, f t ^ 2 ∂H) +
          2 * a * (∫ t, f t * g t ∂H) + (∫ t, g t ^ 2 ∂H) := by
        have h1 : 0 ≤ ∫ t, (a * f t + g t) ^ 2 ∂H := integral_nonneg fun _ ↦ sq_nonneg _
        have h2 : ∫ t, (a * f t + g t) ^ 2 ∂H =
            a ^ 2 * (∫ t, f t ^ 2 ∂H) + 2 * a * (∫ t, f t * g t ∂H) +
              (∫ t, g t ^ 2 ∂H) := by
          have hpt : (fun t ↦ (a * f t + g t) ^ 2) =
              fun t ↦ a ^ 2 * f t ^ 2 + (2 * a * (f t * g t) + g t ^ 2) := by
            funext t; ring
          have hint1 : Integrable (fun t ↦ a ^ 2 * f t ^ 2) H := hf2.const_mul _
          have hint2 : Integrable (fun t ↦ 2 * a * (f t * g t)) H := hfg.const_mul _
          have hint23 : Integrable (fun t ↦ 2 * a * (f t * g t) + g t ^ 2) H := hint2.add hg2
          rw [hpt, integral_add hint1 hint23, integral_add hint2 hg2,
            integral_const_mul, integral_const_mul]
          ring
        linarith
      by_cases hA0 : ∫ t, f t ^ 2 ∂H = 0
      · have hfg0 : ∫ t, f t * g t ∂H = 0 := by
          by_contra hne
          have h := hquad (-((∫ t, g t ^ 2 ∂H) + 1) / (2 * ∫ t, f t * g t ∂H))
          rw [hA0, mul_zero, zero_add] at h
          have h2ne : 2 * ∫ t, f t * g t ∂H ≠ 0 := mul_ne_zero two_ne_zero hne
          field_simp [h2ne] at h; linarith
        rw [hfg0, zero_pow two_ne_zero, hA0, zero_mul]
      · have hApos : 0 < ∫ t, f t ^ 2 ∂H :=
          lt_of_le_of_ne (integral_nonneg fun _ ↦ sq_nonneg _) (Ne.symm hA0)
        have h := mul_nonneg hApos.le (hquad (-(∫ t, f t * g t ∂H) / (∫ t, f t ^ 2 ∂H)))
        have heq_cs : (∫ t, f t ^ 2 ∂H) * ((-(∫ t, f t * g t ∂H) / (∫ t, f t ^ 2 ∂H)) ^ 2 *
            (∫ t, f t ^ 2 ∂H) + 2 * (-(∫ t, f t * g t ∂H) / (∫ t, f t ^ 2 ∂H)) *
            (∫ t, f t * g t ∂H) + ∫ t, g t ^ 2 ∂H) =
            (∫ t, f t ^ 2 ∂H) * (∫ t, g t ^ 2 ∂H) - (∫ t, f t * g t ∂H) ^ 2 := by
          field_simp [hApos.ne']; ring
        linarith
    refine Real.le_sqrt_of_sq_le ?_
    have hsq : (c * ∫ t, f t * g t ∂H) ^ 2 ≤
        silversteinStabFactor c H s * silversteinStabFactor c H s₀ := by
      calc (c * ∫ t, f t * g t ∂H) ^ 2
          = c ^ 2 * (∫ t, f t * g t ∂H) ^ 2 := mul_pow ..
        _ ≤ c ^ 2 * ((∫ t, f t ^ 2 ∂H) * (∫ t, g t ^ 2 ∂H)) :=
            mul_le_mul_of_nonneg_left hcs (sq_nonneg c)
        _ = (c * ∫ t, f t ^ 2 ∂H) * (c * ∫ t, g t ^ 2 ∂H) := by ring
        _ = silversteinStabFactor c H s * silversteinStabFactor c H s₀ := by
            rw [hf_sq, hg_sq, silversteinStabFactor_def, silversteinStabFactor_def]
    exact (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans hsq
  have hs_diff_le :
      (1 - Real.sqrt (silversteinStabFactor c H s * silversteinStabFactor c H s₀)) *
        ‖s - s₀‖ ≤ ‖δ‖ := by
    have h1sub : 1 - Real.sqrt (silversteinStabFactor c H s * silversteinStabFactor c H s₀) ≤
        ‖1 - J‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) J
      rw [norm_one] at htri
      linarith
    have hmul := congrArg norm hdiff_s
    rw [norm_mul] at hmul
    exact (mul_le_mul_of_nonneg_right h1sub (norm_nonneg (s - s₀))).trans_eq hmul
  have hm_eq : m - m₀ = m * m₀ * (s - s₀) := by
    dsimp only [s, s₀]; field_simp [hm_ne, hm₀_ne]; ring
  have hm_norm_eq : ‖m - m₀‖ * (‖s‖ * ‖s₀‖) = ‖s - s₀‖ := by
    have hrel : (m - m₀) * (s * s₀) = s - s₀ := by
      dsimp only [s, s₀]; field_simp [hm_ne, hm₀_ne]; ring
    rw [← norm_mul, ← norm_mul, hrel]
  exact ⟨hs, hs₀, hAs_nn, hAs_lt, hAs₀_nn, hAs₀_lt, him_s, him_s₀, hs_diff_le, hm_eq, hm_norm_eq⟩

/-- **Quantitative Silverstein perturbation bound**: if `m ∈ ℂ⁺` solves the Silverstein
equation up to additive residual `δ` with `‖δ‖ ≤ z.im / 2`, then `‖m - m₀‖` is controlled
linearly by `‖δ‖` with constant `2 * ‖m‖ * ‖m₀‖ / (1 - silversteinStabFactor c H (-m₀⁻¹))`. -/
theorem norm_sub_generalizedCompanionMPStieltjes_le {c : ℝ} (hc : 0 ≤ c) {H : Measure ℝ}
    (hH : IsCompactNonnegProbMeasure H) {z m δ : ℂ} (hz : 0 < z.im) (hm : 0 < m.im)
    (heq : -m⁻¹ = z - (c : ℂ) * ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * m) ∂H + δ)
    (hδ : ‖δ‖ ≤ z.im / 2) :
    let m₀ := generalizedCompanionMPStieltjes c H z
    ‖m - m₀‖ ≤
      (2 * ‖m‖ * ‖m₀‖ / (1 - silversteinStabFactor c H (-m₀⁻¹))) * ‖δ‖ := by
  intro m₀
  set s := -m⁻¹
  set s₀ := -m₀⁻¹
  obtain ⟨_, _, _, hAs_lt, hAs₀_nn, hAs₀_lt, _, _, hs_diff_le, hm_eq, _⟩ :=
    silverstein_perturbation_core hc hH hz hm heq hδ
  have hAs₀_pos : 0 < 1 - silversteinStabFactor c H s₀ := sub_pos.mpr hAs₀_lt
  have hsqrt_le : Real.sqrt (silversteinStabFactor c H s * silversteinStabFactor c H s₀) ≤
      (1 + silversteinStabFactor c H s₀) / 2 := by
    have hprod : silversteinStabFactor c H s * silversteinStabFactor c H s₀ ≤
        silversteinStabFactor c H s₀ := by nlinarith
    have hmono := Real.sqrt_le_sqrt hprod
    nlinarith [sq_nonneg (Real.sqrt (silversteinStabFactor c H s₀) - 1), Real.sq_sqrt hAs₀_nn]
  have hs_norm : ‖s - s₀‖ ≤ (2 / (1 - silversteinStabFactor c H s₀)) * ‖δ‖ := by
    have hle : ((1 - silversteinStabFactor c H s₀) / 2) * ‖s - s₀‖ ≤ ‖δ‖ :=
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg (s - s₀))).trans hs_diff_le
    rw [div_mul_eq_mul_div, le_div_iff₀ hAs₀_pos]
    linarith
  rw [hm_eq, norm_mul, norm_mul]
  calc ‖m‖ * ‖m₀‖ * ‖s - s₀‖
      ≤ ‖m‖ * ‖m₀‖ * ((2 / (1 - silversteinStabFactor c H s₀)) * ‖δ‖) :=
        mul_le_mul_of_nonneg_left hs_norm (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = (2 * ‖m‖ * ‖m₀‖ / (1 - silversteinStabFactor c H s₀)) * ‖δ‖ := by ring

/-- Multiplicative form of the Silverstein perturbation bound (cancelling `‖m‖` when the
residual is given in the form `1 + z m - c m ∫ t / (1 + t m) dH = Δ`). -/
theorem norm_sub_generalizedCompanionMPStieltjes_le_of_mul_eq {c : ℝ} (hc : 0 ≤ c)
    {H : Measure ℝ} (hH : IsCompactNonnegProbMeasure H) {z m Δ : ℂ} (hz : 0 < z.im)
    (hm : 0 < m.im)
    (heq : 1 + z * m - (c : ℂ) * m * ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * m) ∂H = Δ)
    (hΔ : ‖Δ‖ ≤ (z.im / 2) * ‖m‖) :
    let m₀ := generalizedCompanionMPStieltjes c H z
    ‖m - m₀‖ ≤
      (2 * ‖m₀‖ / (1 - silversteinStabFactor c H (-m₀⁻¹))) * ‖Δ‖ := by
  intro m₀
  have hm_ne : m ≠ 0 := fun h ↦ hm.ne' (by simp [h])
  have hm_pos : 0 < ‖m‖ := norm_pos_iff.mpr hm_ne
  have heq' :
      -m⁻¹ = z - (c : ℂ) * ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * m) ∂H + (-Δ / m) := by
    have hdiff :
        -m⁻¹ - (z - (c : ℂ) * ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * m) ∂H + (-Δ / m)) =
          -(1 + z * m - (c : ℂ) * m * ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * m) ∂H - Δ) /
            m := by
      field_simp [hm_ne]; ring
    rw [heq, sub_self, neg_zero, zero_div] at hdiff
    exact sub_eq_zero.mp hdiff
  have hδ : ‖-Δ / m‖ ≤ z.im / 2 := by
    rw [norm_div, norm_neg, div_le_iff₀ hm_pos]
    exact hΔ
  have h := norm_sub_generalizedCompanionMPStieltjes_le hc hH hz hm heq' hδ
  rw [norm_div, norm_neg] at h
  calc ‖m - m₀‖
      ≤ (2 * ‖m‖ * ‖m₀‖ /
          (1 - silversteinStabFactor c H (-m₀⁻¹))) * (‖Δ‖ / ‖m‖) := h
    _ = (2 * ‖m₀‖ / (1 - silversteinStabFactor c H (-m₀⁻¹))) * ‖Δ‖ := by
        field_simp [hm_pos.ne']

/-- **Constant-free Silverstein stability bound**: if `m ∈ ℂ⁺` solves the Silverstein equation
up to additive residual `δ` with `‖δ‖ ≤ z.im / 2`, then
`‖m - generalizedCompanionMPStieltjes c H z‖ ≤ (4 / z.im ^ 2) * ‖δ‖`. -/
theorem norm_sub_genCompanionMPStieltjes_le {c : ℝ} (hc : 0 ≤ c) {H : Measure ℝ}
    (hH : IsCompactNonnegProbMeasure H) {z m δ : ℂ} (hz : 0 < z.im) (hm : 0 < m.im)
    (hδ : ‖δ‖ ≤ z.im / 2)
    (hfix : -m⁻¹ = z - (c : ℂ) * ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * m) ∂H + δ) :
    ‖m - generalizedCompanionMPStieltjes c H z‖ ≤ (4 / z.im ^ 2) * ‖δ‖ := by
  set m₀ := generalizedCompanionMPStieltjes c H z
  set s := -m⁻¹
  set s₀ := -m₀⁻¹
  obtain ⟨hs, hs₀, hAs_nn, hAs_lt, hAs₀_nn, hAs₀_lt, him_s, him_s₀, hs_diff_le, _, hm_norm_eq⟩ :=
    silverstein_perturbation_core hc hH hz hm hfix hδ
  have hzδ : z.im / 2 ≤ z.im + δ.im := by
    have h1 : -‖δ‖ ≤ δ.im := neg_le_of_abs_le (Complex.abs_im_le_norm δ)
    linarith
  have h1m_ge : (1 - silversteinStabFactor c H s) * (1 - silversteinStabFactor c H s₀) / 2 ≤
      1 - Real.sqrt (silversteinStabFactor c H s * silversteinStabFactor c H s₀) := by
    have hprod_nn : 0 ≤ silversteinStabFactor c H s * silversteinStabFactor c H s₀ :=
      mul_nonneg hAs_nn hAs₀_nn
    have hprod_le : silversteinStabFactor c H s * silversteinStabFactor c H s₀ ≤ 1 := by nlinarith
    have hsqrt_le : Real.sqrt (silversteinStabFactor c H s * silversteinStabFactor c H s₀) ≤ 1 :=
      Real.sqrt_le_one.mpr hprod_le
    have h1 : (1 - Real.sqrt (silversteinStabFactor c H s * silversteinStabFactor c H s₀)) *
        (1 + Real.sqrt (silversteinStabFactor c H s * silversteinStabFactor c H s₀)) =
        1 - silversteinStabFactor c H s * silversteinStabFactor c H s₀ := by
      nlinarith [Real.sq_sqrt hprod_nn]
    have h2 : (1 - silversteinStabFactor c H s) * (1 - silversteinStabFactor c H s₀) ≤
        1 - silversteinStabFactor c H s * silversteinStabFactor c H s₀ := by nlinarith
    nlinarith [Real.sqrt_nonneg (silversteinStabFactor c H s * silversteinStabFactor c H s₀)]
  have hsnorm : s.im * s₀.im ≤ ‖s‖ * ‖s₀‖ :=
    mul_le_mul ((le_abs_self _).trans (Complex.abs_im_le_norm s))
      ((le_abs_self _).trans (Complex.abs_im_le_norm s₀)) hs₀.le (norm_nonneg s)
  have hdenom_ge : z.im ^ 2 / 4 ≤
      ‖s‖ * ‖s₀‖ *
        (1 - Real.sqrt (silversteinStabFactor c H s * silversteinStabFactor c H s₀)) := by
    calc z.im ^ 2 / 4
        = (z.im / 2) * z.im / 2 := by ring
      _ ≤ (z.im + δ.im) * z.im / 2 := by gcongr
      _ = (s.im * (1 - silversteinStabFactor c H s)) *
            (s₀.im * (1 - silversteinStabFactor c H s₀)) / 2 := by rw [him_s, him_s₀]
      _ = (s.im * s₀.im) *
            ((1 - silversteinStabFactor c H s) * (1 - silversteinStabFactor c H s₀) / 2) := by ring
      _ ≤ (‖s‖ * ‖s₀‖) *
            (1 - Real.sqrt (silversteinStabFactor c H s * silversteinStabFactor c H s₀)) :=
          mul_le_mul hsnorm h1m_ge
            (div_nonneg (mul_nonneg (sub_nonneg.mpr hAs_lt.le) (sub_nonneg.mpr hAs₀_lt.le))
              (by norm_num))
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hfinal : (z.im ^ 2 / 4) * ‖m - m₀‖ ≤ ‖δ‖ := by
    calc (z.im ^ 2 / 4) * ‖m - m₀‖
        ≤ (‖s‖ * ‖s₀‖ *
            (1 - Real.sqrt (silversteinStabFactor c H s * silversteinStabFactor c H s₀))) *
            ‖m - m₀‖ :=
          mul_le_mul_of_nonneg_right hdenom_ge (norm_nonneg _)
      _ = (1 - Real.sqrt (silversteinStabFactor c H s * silversteinStabFactor c H s₀)) *
            (‖m - m₀‖ * (‖s‖ * ‖s₀‖)) := by ring
      _ = (1 - Real.sqrt (silversteinStabFactor c H s * silversteinStabFactor c H s₀)) *
            ‖s - s₀‖ := by rw [hm_norm_eq]
      _ ≤ ‖δ‖ := hs_diff_le
  calc ‖m - m₀‖ = (4 / z.im ^ 2) * ((z.im ^ 2 / 4) * ‖m - m₀‖) := by field_simp [hz.ne']
    _ ≤ (4 / z.im ^ 2) * ‖δ‖ := mul_le_mul_of_nonneg_left hfinal (by positivity)

private lemma tendsto_silverstein_residual_zero {c : ℕ → ℝ} {c₀ : ℝ}
    (hc₀ : 0 ≤ c₀) (hc_lim : Tendsto c atTop (𝓝 c₀))
    {H : ℕ → Measure ℝ} {H₀ : Measure ℝ}
    (hH : ∀ k, IsCompactNonnegProbMeasure (H k)) (hH₀ : IsCompactNonnegProbMeasure H₀)
    (hH_lim : Tendsto (β := ProbabilityMeasure ℝ)
      (fun k ↦ ⟨H k, (hH k).isProbabilityMeasure⟩)
      atTop (𝓝 ⟨H₀, hH₀.isProbabilityMeasure⟩))
    {z : ℂ} (hz : 0 < z.im) :
    let m₀ := generalizedCompanionMPStieltjes c₀ H₀ z
    Tendsto (fun k ↦
        (c k : ℂ) * ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * m₀) ∂(H k) -
          (c₀ : ℂ) * ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * m₀) ∂H₀)
      atTop (𝓝 0) := by
  intro m₀
  have hm₀ : 0 < m₀.im := im_generalizedCompanionMPStieltjes_pos hc₀ hH₀ hz
  let g : ℝ → ℂ := fun t ↦ ((max 0 t : ℝ) : ℂ) / (1 + ((max 0 t : ℝ) : ℂ) * m₀)
  have hg_cont : Continuous g :=
    (Complex.continuous_ofReal.comp (continuous_const.max continuous_id)).div
      (continuous_const.add
        ((Complex.continuous_ofReal.comp (continuous_const.max continuous_id)).mul
          continuous_const))
      fun t ↦ one_add_mul_ne_zero_of_im_pos hm₀ (le_max_left 0 t)
  have hg_bdd : ∀ t : ℝ, ‖g t‖ ≤ m₀.im⁻¹ := by
    intro t
    dsimp only [g]
    set u : ℝ := max 0 t
    have hu : 0 ≤ u := le_max_left 0 t
    rcases hu.eq_or_lt with hu0 | hu_pos
    · rw [← hu0]
      simp only [Complex.ofReal_zero, zero_mul, add_zero, div_one, norm_zero, inv_nonneg]
      exact hm₀.le
    · have him : u * m₀.im ≤ ‖1 + (u : ℂ) * m₀‖ := by
        have h1 : (1 + (u : ℂ) * m₀).im = u * m₀.im := by simp
        rw [← h1]
        exact (le_abs_self _).trans (Complex.abs_im_le_norm _)
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hu_pos.le]
      calc u / ‖1 + (u : ℂ) * m₀‖
          ≤ u / (u * m₀.im) :=
            div_le_div_of_nonneg_left hu_pos.le (mul_pos hu_pos hm₀) him
        _ = m₀.im⁻¹ := by field_simp [hu_pos.ne', hm₀.ne']
  let gBCF : BoundedContinuousFunction ℝ ℂ :=
    BoundedContinuousFunction.ofNormedAddCommGroup g hg_cont m₀.im⁻¹ hg_bdd
  have hg_eq : ∀ {μ : Measure ℝ}, IsCompactNonnegProbMeasure μ →
      ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * m₀) ∂μ = ∫ t : ℝ, gBCF t ∂μ := fun hμ ↦
    integral_congr_ae <| hμ.ae_mem_Icc_upperSupportEdge.mono fun t ht ↦ by
      simp only [gBCF, g, BoundedContinuousFunction.coe_ofNormedAddCommGroup, max_eq_right ht.1]
  have hint_lim : Tendsto (fun k ↦ ∫ t : ℝ, gBCF t ∂(H k)) atTop (𝓝 (∫ t : ℝ, gBCF t ∂H₀)) :=
    (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).1 hH_lim gBCF
  have h1 : Tendsto (fun k ↦ (c k : ℂ) * ∫ t : ℝ, gBCF t ∂(H k)) atTop
      (𝓝 ((c₀ : ℂ) * ∫ t : ℝ, gBCF t ∂H₀)) :=
    (Complex.continuous_ofReal.tendsto c₀ |>.comp hc_lim).mul hint_lim
  have hrew : (fun k ↦
        (c k : ℂ) * ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * m₀) ∂(H k) -
          (c₀ : ℂ) * ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * m₀) ∂H₀) =
      fun k ↦ (c k : ℂ) * ∫ t : ℝ, gBCF t ∂(H k) - (c₀ : ℂ) * ∫ t : ℝ, gBCF t ∂H₀ :=
    funext fun k ↦ by simp only [hg_eq (hH k), hg_eq hH₀]
  rw [hrew, ← sub_self ((c₀ : ℂ) * ∫ t : ℝ, gBCF t ∂H₀)]
  exact h1.sub tendsto_const_nhds

/-- **Weak-convergence continuity of the Silverstein solution**: if `c_k → c₀` and `H_k → H₀`
weakly among compactly supported nonnegative probability measures, then
`generalizedCompanionMPStieltjes (c k) (H k) z → generalizedCompanionMPStieltjes c₀ H₀ z`
for every `z ∈ ℂ⁺`. -/
theorem tendsto_genCompanionMPStieltjes_of_tendsto {c : ℕ → ℝ} {c₀ : ℝ}
    (hc_nn : ∀ k, 0 ≤ c k) (hc_lim : Tendsto c atTop (𝓝 c₀))
    {H : ℕ → Measure ℝ} {H₀ : Measure ℝ}
    (hH : ∀ k, IsCompactNonnegProbMeasure (H k)) (hH₀ : IsCompactNonnegProbMeasure H₀)
    (hH_lim : Tendsto (β := ProbabilityMeasure ℝ)
      (fun k ↦ ⟨H k, (hH k).isProbabilityMeasure⟩)
      atTop (𝓝 ⟨H₀, hH₀.isProbabilityMeasure⟩))
    {z : ℂ} (hz : 0 < z.im) :
    Tendsto (fun k ↦ generalizedCompanionMPStieltjes (c k) (H k) z)
      atTop (𝓝 (generalizedCompanionMPStieltjes c₀ H₀ z)) := by
  have hc₀ : 0 ≤ c₀ := ge_of_tendsto' hc_lim hc_nn
  set m₀ := generalizedCompanionMPStieltjes c₀ H₀ z
  have hm₀ : 0 < m₀.im := im_generalizedCompanionMPStieltjes_pos hc₀ hH₀ hz
  let δ : ℕ → ℂ := fun k ↦
    (c k : ℂ) * ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * m₀) ∂(H k) -
      (c₀ : ℂ) * ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * m₀) ∂H₀
  have hδ_lim : Tendsto δ atTop (𝓝 0) :=
    tendsto_silverstein_residual_zero hc₀ hc_lim hH hH₀ hH_lim hz
  have hδ_norm : Tendsto (fun k ↦ ‖δ k‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp hδ_lim
  have hδ_small : ∀ᶠ k in atTop, ‖δ k‖ ≤ z.im / 2 :=
    hδ_norm.eventually (Iic_mem_nhds (half_pos hz))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (by simpa using hδ_norm.const_mul (4 / z.im ^ 2))
  filter_upwards [hδ_small] with k hk
  rw [norm_sub_rev]
  have hfix_k : -m₀⁻¹ =
      z - (c k : ℂ) * ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * m₀) ∂(H k) + δ k := by
    have h0 := neg_inv_generalizedCompanionMPStieltjes_eq hc₀ hH₀ hz
    dsimp only [δ, m₀]; linear_combination h0
  exact norm_sub_genCompanionMPStieltjes_le (hc_nn k) (hH k) hz hm₀ hk hfix_k

/-- **Continuity of the companion MP Stieltjes transform**: if `c k → c` and `H k → H` weakly
with uniformly bounded supports on `[0, U]`, then `m_{c_k, H_k}(z) → m_{c, H}(z)`. -/
theorem tendsto_generalizedCompanionMPStieltjes_of_tendsto {c_seq : ℕ → ℝ} {c : ℝ}
    (hc_nn : ∀ k, 0 ≤ c_seq k) (hc : 0 ≤ c) (hc_lim : Tendsto c_seq atTop (𝓝 c))
    {H_seq : ℕ → Measure ℝ} {H : Measure ℝ}
    (hH_seq : ∀ k, IsCompactNonnegProbMeasure (H_seq k))
    (hH : IsCompactNonnegProbMeasure H)
    {U : ℝ} (hU : ∀ k, upperSupportEdge (H_seq k) ≤ U)
    (hH_lim : Tendsto (β := ProbabilityMeasure ℝ)
      (fun k ↦ ⟨H_seq k, (hH_seq k).isProbabilityMeasure⟩)
      atTop (𝓝 ⟨H, hH.isProbabilityMeasure⟩))
    {z : ℂ} (hz : 0 < z.im) :
    Tendsto (fun k ↦ generalizedCompanionMPStieltjes (c_seq k) (H_seq k) z)
      atTop (𝓝 (generalizedCompanionMPStieltjes c H z)) := by
  set m := generalizedCompanionMPStieltjes c H z
  have hm : 0 < m.im := im_generalizedCompanionMPStieltjes_pos hc hH hz
  have hU_nn : 0 ≤ U := (hH_seq 0).upperSupportEdge_nonneg.trans (hU 0)
  let δ : ℕ → ℂ := fun k ↦
    (c_seq k : ℂ) * ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * m) ∂H_seq k -
      (c : ℂ) * ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * m) ∂H
  have hδ_lim : Tendsto δ atTop (𝓝 0) :=
    tendsto_silverstein_residual_zero hc hc_lim hH_seq hH hH_lim hz
  have hδ_norm : Tendsto (fun k ↦ ‖δ k‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp hδ_lim
  have hev_c : ∀ᶠ k in atTop, c_seq k ≤ c + 1 :=
    hc_lim.eventually (Iic_mem_nhds (lt_add_one c))
  have hev_δ : ∀ᶠ k in atTop, ‖δ k‖ ≤ z.im / 2 :=
    hδ_norm.eventually (Iic_mem_nhds (half_pos hz))
  set C₀ : ℝ := 2 * ‖m‖ * (z.im)⁻¹ * ((z.im ^ 2 + (c + 1) * U ^ 2) / z.im ^ 2)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (g := fun k ↦ C₀ * ‖δ k‖) ?_ (by simpa using hδ_norm.const_mul C₀)
  filter_upwards [hev_c, hev_δ] with k hck hδk
  have heq_k :
      -m⁻¹ = z - (c_seq k : ℂ) * ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * m) ∂H_seq k
        + δ k := by
    have h0 := neg_inv_generalizedCompanionMPStieltjes_eq hc hH hz
    dsimp only [δ]; linear_combination h0
  have hstab := norm_sub_generalizedCompanionMPStieltjes_le (hc_nn k) (hH_seq k) hz hm heq_k hδk
  rw [norm_sub_rev]
  set mk := generalizedCompanionMPStieltjes (c_seq k) (H_seq k) z
  have hmk_norm : ‖mk‖ ≤ (z.im)⁻¹ := by
    have hprob := (isCompactNonnegProbMeasure_generalizedCompanionMPMeasure (hc_nn k)
      (hH_seq k)).isProbabilityMeasure
    rw [show mk = resolventTransform (generalizedCompanionMPMeasure (c_seq k) (H_seq k)) z from
      (resolventTransform_generalizedCompanionMPMeasure (hc_nn k) (hH_seq k) hz).symm]
    simpa [abs_of_pos hz, probReal_univ] using
      MeasureTheory.norm_resolventTransform_le
        (μ := generalizedCompanionMPMeasure (c_seq k) (H_seq k)) hz.ne'
  obtain ⟨hden_ge, hden_pos⟩ := one_sub_silversteinStabFactor_ge (hc_nn k) (hH_seq k) hz
  have hden_ge2 : z.im ^ 2 / (z.im ^ 2 + (c + 1) * U ^ 2) ≤
      1 - silversteinStabFactor (c_seq k) (H_seq k) (-mk⁻¹) := by
    refine le_trans ?_ hden_ge
    have hpos_den : 0 < z.im ^ 2 + c_seq k * upperSupportEdge (H_seq k) ^ 2 :=
      add_pos_of_pos_of_nonneg (sq_pos_of_pos hz) (mul_nonneg (hc_nn k) (sq_nonneg _))
    refine div_le_div_of_nonneg_left (sq_nonneg _) hpos_den ?_
    have hu2 : upperSupportEdge (H_seq k) ^ 2 ≤ U ^ 2 :=
      pow_le_pow_left₀ (hH_seq k).upperSupportEdge_nonneg (hU k) 2
    nlinarith [hc_nn k, sq_nonneg U]
  have hinv_le : (1 - silversteinStabFactor (c_seq k) (H_seq k) (-mk⁻¹))⁻¹ ≤
      (z.im ^ 2 + (c + 1) * U ^ 2) / z.im ^ 2 := by
    rw [inv_le_comm₀ hden_pos (by positivity), inv_div]
    exact hden_ge2
  refine hstab.trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [div_eq_mul_inv]
  calc 2 * ‖m‖ * ‖mk‖ * (1 - silversteinStabFactor (c_seq k) (H_seq k) (-mk⁻¹))⁻¹
      ≤ 2 * ‖m‖ * (z.im)⁻¹ * ((z.im ^ 2 + (c + 1) * U ^ 2) / z.im ^ 2) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hmk_norm (by positivity)) hinv_le
          (inv_nonneg.mpr hden_pos.le) (by positivity)
    _ = C₀ := rfl

/-- For `0 ≤ c`, `IsCompactNonnegProbMeasure H`, and `0 < z.im`,
`(-z * generalizedCompanionMPStieltjes c H z).im ≤ 0`. -/
theorem im_neg_mul_generalizedCompanionMPStieltjes_nonpos {c : ℝ} (hc : 0 ≤ c) {H : Measure ℝ}
    (hH : IsCompactNonnegProbMeasure H) {z : ℂ} (hz : 0 < z.im) :
    (-(z * generalizedCompanionMPStieltjes c H z)).im ≤ 0 := by
  set μ := generalizedCompanionMPMeasure c H
  have hμ := isCompactNonnegProbMeasure_generalizedCompanionMPMeasure hc hH
  have := hμ.isProbabilityMeasure
  rw [← resolventTransform_generalizedCompanionMPMeasure hc hH hz, resolventTransform_apply]
  have hint : Integrable (resolvent (R := ℝ) z) μ := integrable_resolvent_of_im_ne_zero hz.ne'
  rw [Complex.neg_im, neg_nonpos, ← integral_const_mul]
  rw [show (∫ t : ℝ, z * resolvent (R := ℝ) z t ∂μ).im =
      ∫ t : ℝ, (z * resolvent (R := ℝ) z t).im ∂μ from
    (Complex.imCLM.integral_comp_comm (hint.const_mul z)).symm]
  refine integral_nonneg_of_ae (hμ.ae_mem_Icc_upperSupportEdge.mono fun t ht ↦ ?_)
  dsimp only [Pi.zero_apply]
  have hres : resolvent (R := ℝ) z t = ((t : ℂ) - z)⁻¹ := by
    simp [resolvent, Ring.inverse_eq_inv']
  rw [hres, show z * ((t : ℂ) - z)⁻¹ = z / ((t : ℂ) - z) from by rw [div_eq_mul_inv],
    Complex.div_im]
  have hnum : z.im * ((t : ℂ) - z).re - z.re * ((t : ℂ) - z).im = t * z.im := by
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  rw [← sub_div, hnum]
  exact div_nonneg (mul_nonneg ht.1 hz.le) (Complex.normSq_nonneg _)

private lemma upperSupportEdge_companionMP_le_bulkEdge {c' : ℝ} (hc' : 0 < c')
    {H' : Measure ℝ} (hH' : IsCompactNonnegProbMeasure H') :
    upperSupportEdge (generalizedCompanionMPMeasure c' H') ≤ generalizedMPBulkEdge c' H' := by
  set μ := generalizedCompanionMPMeasure c' H'
  have hμ_cnp := isCompactNonnegProbMeasure_generalizedCompanionMPMeasure hc'.le hH'
  have hle := upperSupportEdge_le_generalizedMPBulkEdge hH' hc'
  rw [upperSupportEdge_def]
  refine csSup_le hμ_cnp.support_nonempty fun s hs ↦ ?_
  by_contra! hgt
  set bk := generalizedMPBulkEdge c' H'
  have h1 : (generalizedMarchenkoPasturMeasure c' H').support ⊆ Icc 0 bk :=
    (isCompactNonnegProbMeasure_generalizedMarchenkoPasturMeasure hc'
      hH').support_subset_Icc_upperSupportEdge.trans (Icc_subset_Icc_right hle)
  have hmp0 : generalizedMarchenkoPasturMeasure c' H' (Ioi bk) = 0 := by
    refine measure_mono_null (fun x (hx : bk < x) ↦ ?_) Measure.measure_compl_support
    exact fun hmem ↦ not_lt_of_ge (h1 hmem).2 hx
  have h0_not : (0 : ℝ) ∉ Ioi bk :=
    not_lt_of_ge (generalizedMPBulkEdge_nonneg hH' hc'.le)
  have hc_inv : ENNReal.ofReal c'⁻¹ ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (inv_pos.mpr hc')).ne'
  have hnull : μ (Ioi bk) = 0 := by
    rcases le_or_gt 1 c' with hc1 | hc1
    · have hm := congrArg (fun ν : Measure ℝ ↦ ν (Ioi bk))
        (generalizedMarchenkoPasturMeasure_of_one_le hc1 hH')
      simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Measure.dirac_apply' _ measurableSet_Ioi,
        Set.indicator_of_notMem h0_not, mul_zero, zero_add] at hm
      rw [hmp0] at hm
      exact (mul_eq_zero.mp hm.symm).resolve_left hc_inv
    · have hm := congrArg (fun ν : Measure ℝ ↦ ν (Ioi bk))
        (generalizedMarchenkoPasturMeasure_of_lt_one hc' hc1 hH')
      simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Measure.dirac_apply' _ measurableSet_Ioi,
        Set.indicator_of_notMem h0_not, mul_zero, add_zero] at hm
      rw [hmp0] at hm
      have hres := (mul_eq_zero.mp hm.symm).resolve_left hc_inv
      have hinter : Ioi bk ∩ ({0} : Set ℝ)ᶜ = Ioi bk :=
        Set.inter_eq_left.mpr fun x (hx : bk < x) (h0 : x ∈ ({0} : Set ℝ)) ↦
          h0_not (by rwa [Set.mem_singleton_iff.mp h0] at hx)
      rw [Measure.restrict_apply measurableSet_Ioi, hinter] at hres
      exact hres
  exact absurd hnull (ne_of_gt ((Measure.mem_support_iff_forall s).mp hs _
    (isOpen_Ioi.mem_nhds hgt)))

private lemma spikeThreshold_lt_of_thresholdIntegral_lt_one {c' : ℝ}
    {H' : Measure ℝ} (hH' : IsCompactNonnegProbMeasure H') {x₀ : ℝ}
    (hux₀ : upperSupportEdge H' < x₀)
    (hJ_lt1 : c' * ∫ t : ℝ, (t / (x₀ - t)) ^ 2 ∂H' < 1) :
    silversteinSpikeThreshold c' H' < x₀ := by
  have := hH'.isProbabilityMeasure
  by_contra! hle
  have hcont_J : ContinuousAt (fun x : ℝ ↦ c' * ∫ t : ℝ, (t / (x - t)) ^ 2 ∂H') x₀ := by
    have hmid : (upperSupportEdge H' + x₀) / 2 < x₀ := by linarith
    have hball : ∀ᶠ x in 𝓝 x₀, (upperSupportEdge H' + x₀) / 2 < x :=
      isOpen_Ioi.mem_nhds hmid
    refine (continuousAt_of_dominated
      (bound := fun _ : ℝ ↦ (upperSupportEdge H' / ((x₀ - upperSupportEdge H') / 2)) ^ 2)
      ?_ ?_ (integrable_const _) ?_).const_mul c'
    · filter_upwards [hball] with x hx
      exact (hH'.integrable_of_continuousOn <|
        (continuousOn_id.div (continuousOn_const.sub continuousOn_id) fun t ht ↦
          sub_ne_zero.mpr (by change x ≠ t; linarith [ht.2])).pow 2).aestronglyMeasurable
    · filter_upwards [hball] with x hx
      filter_upwards [hH'.ae_mem_Icc_upperSupportEdge] with t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (div_nonneg ht.1 (by linarith [ht.2]))
        (div_le_div₀ hH'.upperSupportEdge_nonneg ht.2 (by linarith) (by linarith [ht.2])) 2
    · filter_upwards [hH'.ae_mem_Icc_upperSupportEdge] with t ht
      exact (continuousAt_const.div (continuousAt_id.sub continuousAt_const)
        (sub_ne_zero.mpr (ht.2.trans_lt hux₀).ne')).pow 2
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.eventually_nhds_iff.mp
    ((hcont_J.eventually (Iio_mem_nhds hJ_lt1)).and (isOpen_Ioi.mem_nhds hux₀))
  set d₁ := min (r₁ / 2) ((x₀ - upperSupportEdge H') / 2)
  have hd₁_pos : 0 < d₁ := lt_min (half_pos hr₁_pos) (by linarith)
  set x₁ := x₀ - d₁
  have hx₁_gt : upperSupportEdge H' < x₁ := by
    have hd₁_le : d₁ ≤ (x₀ - upperSupportEdge H') / 2 := min_le_right _ _
    dsimp [x₁]; linarith
  have hx₁_J : c' * ∫ t : ℝ, (t / (x₁ - t)) ^ 2 ∂H' < 1 := by
    refine (hr₁ (y := x₁) ?_).1
    rw [Real.dist_eq]; dsimp [x₁]; rw [sub_sub_cancel_left, abs_neg, abs_of_pos hd₁_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hr₁_pos)
  have hJ₁ : silversteinThresholdIntegral c' H' x₁ ≤ 1 := by
    rw [silversteinThresholdIntegral_def]
    have heq_int :
        ∫ t : ℝ, (t / (t - x₁)) ^ 2 ∂H' = ∫ t : ℝ, (t / (x₁ - t)) ^ 2 ∂H' :=
      integral_congr_ae (ae_of_all _ fun t ↦ by
        dsimp only; rw [show t - x₁ = -(x₁ - t) by ring, div_neg, neg_sq])
    rw [heq_int]
    exact hx₁_J.le
  have hth_le : silversteinSpikeThreshold c' H' ≤ x₁ := by
    rw [silversteinSpikeThreshold_def]
    exact csInf_le ⟨upperSupportEdge H', fun y hy ↦ hy.1.le⟩ ⟨hx₁_gt, hJ₁⟩
  linarith

private lemma outside_support_re_neg_inv_ge {c' : ℝ} (hc' : 0 < c')
    {H' : Measure ℝ} (hH' : IsCompactNonnegProbMeasure H')
    {b ε K x₀ u v : ℝ} (hε : 0 < ε) (hb_nn : 0 ≤ b) (hK : b + ε ≤ K)
    (hx₀_pos : 0 < x₀) (hux₀ : upperSupportEdge H' < x₀)
    (hJk_lt1 : c' * ∫ t : ℝ, (t / (x₀ - t)) ^ 2 ∂H' < 1)
    (hpsik : x₀ * (1 + c' * ∫ t : ℝ, t / (x₀ - t) ∂H') ≤ b + ε / 4)
    (hsupp : (generalizedCompanionMPMeasure c' H').support ⊆ Icc 0 (b + ε / 4))
    (hu : u ∈ Icc (b + ε / 2) K)
    (hv : v ∈ Ioc (0 : ℝ) (min 1 ((ε ^ 2 / 16) * ((ε / 4) / (K ^ 2 + 1)))))
    (hmk_im_le : (generalizedCompanionMPStieltjes c' H' ((u : ℂ) + (v : ℂ) * I)).im ≤
      (16 / ε ^ 2) * v)
    (hmk_neg_re_ge : (ε / 4) / (K ^ 2 + 1) ≤
      -(generalizedCompanionMPStieltjes c' H' ((u : ℂ) + (v : ℂ) * I)).re) :
    x₀ ≤ (-(generalizedCompanionMPStieltjes c' H' ((u : ℂ) + (v : ℂ) * I))⁻¹).re := by
  set z : ℂ := (u : ℂ) + (v : ℂ) * I
  set mk : ℂ := generalizedCompanionMPStieltjes c' H' z
  set c_low : ℝ := (ε / 4) / (K ^ 2 + 1)
  set μk := generalizedCompanionMPMeasure c' H'
  have hμk_cnp := isCompactNonnegProbMeasure_generalizedCompanionMPMeasure hc'.le hH'
  have hμk_prob := hμk_cnp.isProbabilityMeasure
  have hae_μk : ∀ᵐ s ∂μk, s ∈ Icc (0 : ℝ) (b + ε / 4) :=
    ae_iff.mpr (measure_mono_null (compl_subset_compl.mpr hsupp) Measure.measure_compl_support)
  have hv_pos : 0 < v := hv.1
  have hz : 0 < z.im := by simpa [z] using hv_pos
  have hmk_res : mk = resolventTransform μk z :=
    (resolventTransform_generalizedCompanionMPMeasure hc'.le hH' hz).symm
  have hK_gt0 : 0 < K := by linarith
  set gap_inv : ℝ := (ε / 4) / K ^ 2
  have hx₀_gt_k := spikeThreshold_lt_of_thresholdIntegral_lt_one hH' hux₀ hJk_lt1
  have hx₀_inv := realCompanionNegStieltjes_silversteinPsi hH' hc' hx₀_gt_k
  rw [realCompanionNegStieltjes_def] at hx₀_inv
  set ψk := silversteinPsi c' H' x₀
  have hψk_le : ψk ≤ b + ε / 4 := by dsimp only [ψk]; rwa [silversteinPsi_def]
  have hμk_upper : upperSupportEdge μk < ψk :=
    (upperSupportEdge_companionMP_le_bulkEdge hc' hH').trans_lt
      (generalizedMPBulkEdge_lt_silversteinPsi hH' hc'.le hx₀_gt_k)
  have hint_ψ : Integrable (fun s : ℝ ↦ (ψk - s)⁻¹) μk :=
    hμk_cnp.integrable_of_continuousOn <|
      (continuousOn_const.sub continuousOn_id).inv₀ fun s hs ↦
        sub_ne_zero.mpr (hs.2.trans_lt hμk_upper).ne'
  have hint_u : Integrable (fun s : ℝ ↦ (u - s)⁻¹) μk :=
    hμk_cnp.integrable_of_continuousOn <|
      (continuousOn_const.sub continuousOn_id).inv₀ fun s hs ↦
        sub_ne_zero.mpr (hs.2.trans_lt (hμk_upper.trans (by linarith [hu.1]))).ne'
  have hR_le : ∫ s : ℝ, (u - s)⁻¹ ∂μk ≤ x₀⁻¹ - gap_inv := by
    have hdiff_ge : gap_inv ≤ ∫ s : ℝ, ((ψk - s)⁻¹ - (u - s)⁻¹) ∂μk := by
      have hle :
          ∫ _ : ℝ, gap_inv ∂μk ≤ ∫ s : ℝ, ((ψk - s)⁻¹ - (u - s)⁻¹) ∂μk := by
        refine integral_mono_ae (integrable_const _) (hint_ψ.sub hint_u)
          (hμk_cnp.ae_mem_Icc_upperSupportEdge.mono fun s hs ↦ ?_)
        dsimp only
        have hψs : 0 < ψk - s := sub_pos.mpr (hs.2.trans_lt hμk_upper)
        have hus : 0 < u - s := by linarith [hu.1, hψk_le]
        have hEq : (ψk - s)⁻¹ - (u - s)⁻¹ = (u - ψk) / ((ψk - s) * (u - s)) := by
          field_simp [hψs.ne', hus.ne']; ring
        rw [hEq]
        have hnum : ε / 4 ≤ u - ψk := by linarith [hu.1, hψk_le]
        have hden : (ψk - s) * (u - s) ≤ K ^ 2 := by
          have h1 : ψk - s ≤ K := by linarith [hs.1, hψk_le, hK]
          have h2 : u - s ≤ K := by linarith [hs.1, hu.2]
          nlinarith
        exact div_le_div₀ (by linarith) hnum (mul_pos hψs hus) hden
      simpa [probReal_univ] using hle
    rw [integral_sub hint_ψ hint_u, hx₀_inv] at hdiff_ge
    linarith
  have hre_le_R : -mk.re ≤ ∫ s : ℝ, (u - s)⁻¹ ∂μk := by
    rw [hmk_res, resolventTransform_apply]
    have hswap : (∫ s : ℝ, resolvent (R := ℝ) z s ∂μk).re =
        ∫ s : ℝ, (resolvent (R := ℝ) z s).re ∂μk := by
      simpa using (Complex.reCLM.integral_comp_comm
        (integrable_resolvent_of_im_ne_zero (μ := μk) hz.ne')).symm
    rw [hswap, ← integral_neg]
    refine integral_mono_ae (integrable_resolvent_of_im_ne_zero (μ := μk) hz.ne').re.neg
      hint_u (hae_μk.mono fun s hs ↦ ?_)
    dsimp only
    have hre_pt : -(resolvent (R := ℝ) z s).re = (u - s) / ((s - u) ^ 2 + v ^ 2) := by
      rw [resolvent, Ring.inverse_eq_inv', Complex.coe_algebraMap, inv_re]
      simp only [z, sub_re, ofReal_re, add_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_zero, add_zero, Complex.normSq_apply, sub_im, add_im, mul_im, zero_add,
        zero_sub, neg_sq, ← sq]
      ring
    rw [hre_pt, div_le_iff₀ (by positivity)]
    have hus : 0 < u - s := by linarith [hs.2, hu.1]
    calc u - s = (u - s)⁻¹ * (u - s) ^ 2 := by field_simp [hus.ne']
      _ ≤ (u - s)⁻¹ * ((s - u) ^ 2 + v ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hus.le)
          nlinarith [sq_nonneg v]
  have ha_le : -mk.re ≤ x₀⁻¹ - gap_inv := hre_le_R.trans hR_le
  have him_le_c : mk.im ≤ c_low := by
    have hv_bound : v ≤ (ε ^ 2 / 16) * c_low := hv.2.trans (min_le_right _ _)
    calc mk.im ≤ (16 / ε ^ 2) * v := hmk_im_le
      _ ≤ (16 / ε ^ 2) * ((ε ^ 2 / 16) * c_low) :=
          mul_le_mul_of_nonneg_left hv_bound (by positivity)
      _ = c_low := by field_simp [hε.ne']
  have hclow_pos : 0 < c_low := by positivity
  have hmk_norm_ge : c_low ≤ ‖mk‖ :=
    hmk_neg_re_ge.trans ((le_abs_self _).trans (by rw [abs_neg]; exact Complex.abs_re_le_norm mk))
  have hns_pos : 0 < Complex.normSq mk := Complex.normSq_pos.mpr fun h ↦ by
    have := hmk_norm_ge; rw [h, norm_zero] at this; linarith
  have hre_inv : (-mk⁻¹).re = (-mk.re) / Complex.normSq mk := by
    rw [neg_re, inv_re, neg_div]
  rw [hre_inv, le_div_iff₀ hns_pos, Complex.normSq_apply]
  have h1 : x₀ * (-mk.re) ≤ 1 - x₀ * gap_inv := by
    have := mul_le_mul_of_nonneg_left ha_le hx₀_pos.le
    rw [mul_sub, mul_inv_cancel₀ hx₀_pos.ne'] at this; linarith
  have him_nn : 0 ≤ mk.im := (im_generalizedCompanionMPStieltjes_pos hc'.le hH' hz).le
  have hc_le_gap : c_low ≤ gap_inv :=
    div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hK_gt0) (by linarith)
  have hbm_sq : mk.im * mk.im ≤ (-mk.re) * gap_inv := by nlinarith
  nlinarith only [h1, hbm_sq, hx₀_pos, hclow_pos, hmk_neg_re_ge, hc_le_gap, him_nn]

private lemma outside_support_silverstein_bounds_fixed {c' : ℝ} (hc' : 0 < c')
    {H' : Measure ℝ} (hH' : IsCompactNonnegProbMeasure H')
    {b ε K x₀ δx η u v : ℝ} (hε : 0 < ε) (hb_nn : 0 ≤ b) (hK : b + ε ≤ K)
    (hx₀_pos : 0 < x₀) (hδx_pos : 0 < δx) (hη_pos : 0 < η)
    (hux₀_gap : upperSupportEdge H' + δx ≤ x₀)
    (hJk : c' * ∫ t : ℝ, (t / (x₀ - t)) ^ 2 ∂H' ≤ 1 - η)
    (hpsik : x₀ * (1 + c' * ∫ t : ℝ, t / (x₀ - t) ∂H') ≤ b + ε / 4)
    (hsupp : (generalizedCompanionMPMeasure c' H').support ⊆ Icc 0 (b + ε / 4))
    (hu : u ∈ Icc (b + ε / 2) K)
    (hv : v ∈ Ioc (0 : ℝ) (min 1 ((ε ^ 2 / 16) * ((ε / 4) / (K ^ 2 + 1))))) :
    let z : ℂ := (u : ℂ) + (v : ℂ) * I
    let mk := generalizedCompanionMPStieltjes c' H' z
    let c_low : ℝ := (ε / 4) / (K ^ 2 + 1)
    η ≤ 1 - silversteinStabFactor c' H' (-mk⁻¹) ∧
    c_low ≤ ‖mk‖ ∧ ‖mk‖ ≤ 4 / ε ∧
    (∀ t ∈ Icc (0 : ℝ) (upperSupportEdge H'),
      c_low * (δx / 2) ≤ ‖1 + (t : ℂ) * mk‖) ∧
    mk.im ≤ (16 / ε ^ 2) * v := by
  intro z mk c_low
  set μk := generalizedCompanionMPMeasure c' H'
  have hμk_cnp := isCompactNonnegProbMeasure_generalizedCompanionMPMeasure hc'.le hH'
  have hμk_prob := hμk_cnp.isProbabilityMeasure
  have hae_μk : ∀ᵐ s ∂μk, s ∈ Icc (0 : ℝ) (b + ε / 4) :=
    ae_iff.mpr (measure_mono_null (compl_subset_compl.mpr hsupp) Measure.measure_compl_support)
  have hv_pos : 0 < v := hv.1
  have hz : 0 < z.im := by simpa [z] using hv_pos
  have hmk_res : mk = resolventTransform μk z :=
    (resolventTransform_generalizedCompanionMPMeasure hc'.le hH' hz).symm
  have hv1 : v ≤ 1 := hv.2.trans (min_le_left _ _)
  have hK_gt0 : 0 < K := by linarith
  have hux₀ : upperSupportEdge H' < x₀ := by linarith
  -- 1. Upper bound `‖mk‖ ≤ 4 / ε` and `mk.im ≤ (16 / ε^2) * v`
  have hmk_norm_le : ‖mk‖ ≤ 4 / ε := by
    rw [hmk_res, resolventTransform_apply]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hint := (integrable_resolvent_of_im_ne_zero (μ := μk) hz.ne').norm
    have hle :
        ∫ s : ℝ, ‖resolvent (R := ℝ) z s‖ ∂μk ≤ ∫ _ : ℝ, (4 / ε) ∂μk := by
      refine integral_mono_ae hint (integrable_const _) (hae_μk.mono fun s hs ↦ ?_)
      dsimp only
      rw [resolvent, Ring.inverse_eq_inv', Complex.coe_algebraMap, norm_inv]
      have hdist : ε / 4 ≤ ‖(s : ℂ) - z‖ := by
        have hre : ((s : ℂ) - z).re = s - u := by simp [z]
        calc ε / 4 ≤ |s - u| := by
              rw [abs_of_neg (by linarith [hs.2, hu.1])]; linarith [hs.2, hu.1]
          _ = |((s : ℂ) - z).re| := by rw [hre]
          _ ≤ ‖(s : ℂ) - z‖ := Complex.abs_re_le_norm _
      exact (inv_anti₀ (by positivity) hdist).trans_eq (by field_simp [hε.ne'])
    simpa [probReal_univ] using hle
  have hmk_im_le : mk.im ≤ (16 / ε ^ 2) * v := by
    rw [hmk_res, resolventTransform_apply]
    have hswap : (∫ s : ℝ, resolvent (R := ℝ) z s ∂μk).im =
        ∫ s : ℝ, (resolvent (R := ℝ) z s).im ∂μk := by
      simpa using (Complex.imCLM.integral_comp_comm
        (integrable_resolvent_of_im_ne_zero (μ := μk) hz.ne')).symm
    rw [hswap]
    have hle :
        ∫ s : ℝ, (resolvent (R := ℝ) z s).im ∂μk ≤ ∫ _ : ℝ, (16 / ε ^ 2) * v ∂μk := by
      refine integral_mono_ae (integrable_resolvent_of_im_ne_zero (μ := μk) hz.ne').im
        (integrable_const _) (hae_μk.mono fun s hs ↦ ?_)
      dsimp only
      have him_pt : (resolvent (R := ℝ) z s).im = v / ((s - u) ^ 2 + v ^ 2) := by
        rw [resolvent, Ring.inverse_eq_inv', Complex.coe_algebraMap, inv_im]
        simp [z, Complex.normSq_apply, ← sq]
      rw [him_pt]
      have hden : (ε / 4) ^ 2 ≤ (s - u) ^ 2 + v ^ 2 := by
        have : ε / 4 ≤ u - s := by linarith [hs.2, hu.1]
        nlinarith [sq_nonneg v]
      exact (div_le_div_of_nonneg_left hv_pos.le (by positivity) hden).trans_eq
        (by field_simp [hε.ne']; ring)
    simpa [probReal_univ] using hle
  -- 2. Lower bound `c_low ≤ ‖mk‖` via `-mk.re`
  have hmk_neg_re_ge : c_low ≤ -mk.re := by
    rw [hmk_res, resolventTransform_apply]
    have hswap : (∫ s : ℝ, resolvent (R := ℝ) z s ∂μk).re =
        ∫ s : ℝ, (resolvent (R := ℝ) z s).re ∂μk := by
      simpa using (Complex.reCLM.integral_comp_comm
        (integrable_resolvent_of_im_ne_zero (μ := μk) hz.ne')).symm
    rw [hswap, ← integral_neg]
    have hle :
        ∫ _ : ℝ, c_low ∂μk ≤ ∫ s : ℝ, -(resolvent (R := ℝ) z s).re ∂μk := by
      refine integral_mono_ae (integrable_const _)
        (integrable_resolvent_of_im_ne_zero (μ := μk) hz.ne').re.neg
        (hae_μk.mono fun s hs ↦ ?_)
      dsimp only
      have hre_pt : -(resolvent (R := ℝ) z s).re = (u - s) / ((s - u) ^ 2 + v ^ 2) := by
        rw [resolvent, Ring.inverse_eq_inv', Complex.coe_algebraMap, inv_re]
        simp only [z, sub_re, ofReal_re, add_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_zero, add_zero, Complex.normSq_apply, sub_im, add_im, mul_im, zero_add,
          zero_sub, neg_sq, ← sq]
        ring
      rw [hre_pt]
      have hnum : ε / 4 ≤ u - s := by linarith [hs.2, hu.1]
      have hden : (s - u) ^ 2 + v ^ 2 ≤ K ^ 2 + 1 := by
        have hsu : |s - u| ≤ K := by
          rw [abs_of_neg (by linarith [hs.2, hu.1])]; linarith [hs.1, hu.2]
        have hsq : (s - u) ^ 2 ≤ K ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hsu 2
        nlinarith [sq_nonneg (v - 1)]
      exact div_le_div₀ (by linarith) hnum (by positivity) hden
    simpa [probReal_univ] using hle
  have hmk_norm_ge : c_low ≤ ‖mk‖ :=
    hmk_neg_re_ge.trans ((le_abs_self _).trans (by rw [abs_neg]; exact Complex.abs_re_le_norm mk))
  -- 3. Real comparison `x₀ ≤ (-mk⁻¹).re`
  have hsre_ge : x₀ ≤ (-mk⁻¹).re :=
    outside_support_re_neg_inv_ge hc' hH' hε hb_nn hK hx₀_pos hux₀ (by linarith) hpsik hsupp hu hv
      hmk_im_le hmk_neg_re_ge
  -- 4. Contraction margin `η ≤ 1 - silversteinStabFactor c' H' (-mk⁻¹)`
  have hstab_ge : η ≤ 1 - silversteinStabFactor c' H' (-mk⁻¹) := by
    have hA_le : silversteinStabFactor c' H' (-mk⁻¹) ≤
        c' * ∫ t : ℝ, (t / (x₀ - t)) ^ 2 ∂H' := by
      rw [silversteinStabFactor_def]
      refine mul_le_mul_of_nonneg_left ?_ hc'.le
      have hs_im := im_neg_inv_pos_of_im_pos (im_generalizedCompanionMPStieltjes_pos hc'.le hH' hz)
      refine integral_mono_ae (integrable_silverstein_sq_div_normSq hH' hs_im.ne')
        (hH'.integrable_of_continuousOn <|
          (continuousOn_id.div (continuousOn_const.sub continuousOn_id) fun t ht ↦
            sub_ne_zero.mpr (by change x₀ ≠ t; linarith [ht.2])).pow 2)
        (hH'.ae_mem_Icc_upperSupportEdge.mono fun t ht ↦ ?_)
      dsimp only
      have hxt : 0 < x₀ - t := sub_pos.mpr (ht.2.trans_lt hux₀)
      have hns : (x₀ - t) ^ 2 ≤ Complex.normSq (-mk⁻¹ - (t : ℂ)) := by
        simp only [Complex.normSq_apply, sub_re, sub_im, ofReal_re, ofReal_im, sub_zero, ← sq]
        nlinarith [sq_nonneg (-mk⁻¹).im]
      rw [div_pow]
      exact div_le_div_of_nonneg_left (sq_nonneg t) (sq_pos_of_pos hxt) hns
    exact le_sub_comm.mp (hA_le.trans hJk)
  -- 5. Uniform denominator lower bound `c_low * (δx / 2) ≤ ‖1 + t * mk‖`
  have hden_ge : ∀ t ∈ Icc (0 : ℝ) (upperSupportEdge H'),
      c_low * (δx / 2) ≤ ‖1 + (t : ℂ) * mk‖ := by
    intro t ht
    have hclow_pos : 0 < c_low := by positivity
    have hmk_ne : mk ≠ 0 := fun h ↦ by
      have := hmk_norm_ge; rw [h, norm_zero] at this; linarith
    have heq : 1 + (t : ℂ) * mk = -mk * (-mk⁻¹ - (t : ℂ)) := by field_simp [hmk_ne]; ring
    rw [heq, norm_mul, norm_neg]
    have hre_gap : δx / 2 ≤ ‖-mk⁻¹ - (t : ℂ)‖ := by
      have h1 : δx / 2 ≤ (-mk⁻¹ - (t : ℂ)).re := by
        rw [sub_re, ofReal_re]; linarith [ht.2, hsre_ge]
      exact h1.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
    exact mul_le_mul hmk_norm_ge hre_gap (by positivity) (norm_nonneg _)
  exact ⟨hstab_ge, hmk_norm_ge, hmk_norm_le, hden_ge, hmk_im_le⟩

/-- **Uniform outside-support bounds for finite-`k` Silverstein deterministic equivalents**:
if `c k → c > 0`, `H k → H` weakly, and `upperSupportEdge (H k) → upperSupportEdge H`, then
for every `ε > 0` and `K ≥ generalizedMPBulkEdge c H + ε`, there exist uniform constants
`η, c_low, C_hi, v_max, gap > 0` such that eventually for all `u ∈ [b + ε/2, K]` and
`v ∈ (0, v_max]`, the finite-`k` companion MP measure is supported in `[0, b + ε/4]` and its
Stieltjes transform `m_k(u + i v)` has uniform contraction margin `η`, modulus in `[c_low, C_hi]`,
denominator margin `|1 + t m_k| ≥ gap`, and imaginary part `≤ (16 / ε^2) v`. -/
theorem eventually_outside_support_silverstein_bounds {c_seq : ℕ → ℝ} {c : ℝ}
    (hc_pos : ∀ k, 0 < c_seq k) (hc : 0 < c) (hc_lim : Tendsto c_seq atTop (𝓝 c))
    {H_seq : ℕ → Measure ℝ} {H : Measure ℝ}
    (hH_seq : ∀ k, IsCompactNonnegProbMeasure (H_seq k))
    (hH : IsCompactNonnegProbMeasure H)
    (hH_lim : Tendsto (β := ProbabilityMeasure ℝ)
      (fun k ↦ ⟨H_seq k, (hH_seq k).isProbabilityMeasure⟩)
      atTop (𝓝 ⟨H, hH.isProbabilityMeasure⟩))
    (hu_lim : Tendsto (fun k ↦ upperSupportEdge (H_seq k)) atTop (𝓝 (upperSupportEdge H)))
    {ε K : ℝ} (hε : 0 < ε) (hK : generalizedMPBulkEdge c H + ε ≤ K) :
    ∃ (η c_low C_hi v_max gap : ℝ),
      0 < η ∧ 0 < c_low ∧ 0 < C_hi ∧ 0 < v_max ∧ 0 < gap ∧
      ∀ᶠ k in atTop,
        (generalizedCompanionMPMeasure (c_seq k) (H_seq k)).support ⊆
          Icc 0 (generalizedMPBulkEdge c H + ε / 4) ∧
        ∀ u ∈ Icc (generalizedMPBulkEdge c H + ε / 2) K, ∀ v ∈ Ioc (0 : ℝ) v_max,
          let z : ℂ := (u : ℂ) + (v : ℂ) * I
          let mk := generalizedCompanionMPStieltjes (c_seq k) (H_seq k) z
          η ≤ 1 - silversteinStabFactor (c_seq k) (H_seq k) (-mk⁻¹) ∧
          c_low ≤ ‖mk‖ ∧ ‖mk‖ ≤ C_hi ∧
          (∀ t ∈ Icc (0 : ℝ) (upperSupportEdge (H_seq k)),
            gap ≤ ‖1 + (t : ℂ) * mk‖) ∧
          mk.im ≤ (16 / ε ^ 2) * v := by
  set b := generalizedMPBulkEdge c H
  have hb_nn : 0 ≤ b := generalizedMPBulkEdge_nonneg hH hc.le
  -- Choose `x₀ > silversteinSpikeThreshold c H` with `silversteinPsi c H x₀ < b + ε / 8`
  have hb_eq_inf : b = sInf (silversteinPsi c H '' Ioi (silversteinSpikeThreshold c H)) :=
    generalizedMPBulkEdge_def c H
  have hlt_inf :
      sInf (silversteinPsi c H '' Ioi (silversteinSpikeThreshold c H)) < b + ε / 8 := by
    rw [← hb_eq_inf]; linarith
  have hne_im : (silversteinPsi c H '' Ioi (silversteinSpikeThreshold c H)).Nonempty :=
    ⟨_, ⟨silversteinSpikeThreshold c H + 1, by simp, rfl⟩⟩
  obtain ⟨_, ⟨x₀, hx₀_gt, rfl⟩, hpsi_lt⟩ := exists_lt_of_csInf_lt hne_im hlt_inf
  have hu_lt_x₀ : upperSupportEdge H < x₀ :=
    (upperSupportEdge_le_silversteinSpikeThreshold hH c).trans_lt hx₀_gt
  have hx₀_pos : 0 < x₀ := hH.upperSupportEdge_nonneg.trans_lt hu_lt_x₀
  have hJ₀_lt : c * ∫ t : ℝ, (t / (x₀ - t)) ^ 2 ∂H < 1 := by
    have h := silversteinThresholdIntegral_lt_one_of_gt_spikeThreshold hH hc.le hx₀_gt
    rw [silversteinThresholdIntegral_def] at h
    convert h using 2
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    dsimp only; rw [show x₀ - t = -(t - x₀) by ring, div_neg, neg_sq]
  -- Weak convergence of the `x₀`-integrals against `H_seq k`
  set δx : ℝ := (x₀ - upperSupportEdge H) / 2
  have hδx_pos : 0 < δx := by dsimp [δx]; linarith
  have hev_u : ∀ᶠ k in atTop, upperSupportEdge (H_seq k) ≤ upperSupportEdge H + δx :=
    hu_lim.eventually (Iic_mem_nhds (by linarith))
  have hden_pos_clamp (t : ℝ) : δx ≤ x₀ - min (upperSupportEdge H + δx) (max 0 t) := by
    have : min (upperSupportEdge H + δx) (max 0 t) ≤ upperSupportEdge H + δx := min_le_left _ _
    dsimp [δx] at this ⊢; linarith
  let φ₁ : ℝ → ℝ := fun t ↦
    let u := min (upperSupportEdge H + δx) (max 0 t)
    u / (x₀ - u)
  let φ₂ : ℝ → ℝ := fun t ↦ (φ₁ t) ^ 2
  have hφ₁_cont : Continuous φ₁ := by
    refine (continuous_const.min (continuous_const.max continuous_id)).div
      (continuous_const.sub (continuous_const.min (continuous_const.max continuous_id))) fun t ↦
      (hδx_pos.trans_le (hden_pos_clamp t)).ne'
  have hφ₁_bdd : ∀ t : ℝ, ‖φ₁ t‖ ≤ (upperSupportEdge H + δx) / δx := by
    intro t
    have h0 : 0 ≤ min (upperSupportEdge H + δx) (max 0 t) :=
      le_min (by linarith [hH.upperSupportEdge_nonneg]) (le_max_left 0 t)
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg h0 (hδx_pos.trans_le (hden_pos_clamp t)).le)]
    exact div_le_div₀ (by linarith [hH.upperSupportEdge_nonneg]) (min_le_left _ _) hδx_pos
      (hden_pos_clamp t)
  let bcf₁ := BoundedContinuousFunction.ofNormedAddCommGroup φ₁ hφ₁_cont _ hφ₁_bdd
  let bcf₂ := BoundedContinuousFunction.ofNormedAddCommGroup φ₂ (hφ₁_cont.pow 2)
    (((upperSupportEdge H + δx) / δx) ^ 2) fun t ↦ by
      dsimp only [φ₂]
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (φ₁ t)]
      exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [Real.norm_eq_abs] using hφ₁_bdd t) 2
  have hI₁_lim : Tendsto (fun k ↦ ∫ t : ℝ, t / (x₀ - t) ∂H_seq k)
      atTop (𝓝 (∫ t : ℝ, t / (x₀ - t) ∂H)) := by
    have hw := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hH_lim) bcf₁
    change Tendsto (fun k ↦ ∫ t : ℝ, bcf₁ t ∂H_seq k) atTop
      (𝓝 (∫ t : ℝ, bcf₁ t ∂H)) at hw
    have hH_eq : ∫ t, bcf₁ t ∂H = ∫ t, t / (x₀ - t) ∂H :=
      integral_congr_ae (hH.ae_mem_Icc_upperSupportEdge.mono fun t ht ↦ by
        have ht_le : t ≤ upperSupportEdge H + δx := by linarith [ht.2, hδx_pos]
        simp [bcf₁, φ₁, max_eq_right ht.1, min_eq_right ht_le])
    rw [hH_eq] at hw
    refine hw.congr' (hev_u.mono fun k hk ↦ integral_congr_ae
      ((hH_seq k).ae_mem_Icc_upperSupportEdge.mono fun t ht ↦ by
        simp [bcf₁, φ₁, max_eq_right ht.1, min_eq_right (ht.2.trans hk)]))
  have hI₂_lim : Tendsto (fun k ↦ ∫ t : ℝ, (t / (x₀ - t)) ^ 2 ∂H_seq k)
      atTop (𝓝 (∫ t : ℝ, (t / (x₀ - t)) ^ 2 ∂H)) := by
    have hw := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hH_lim) bcf₂
    change Tendsto (fun k ↦ ∫ t : ℝ, bcf₂ t ∂H_seq k) atTop
      (𝓝 (∫ t : ℝ, bcf₂ t ∂H)) at hw
    have hH_eq : ∫ t, bcf₂ t ∂H = ∫ t, (t / (x₀ - t)) ^ 2 ∂H :=
      integral_congr_ae (hH.ae_mem_Icc_upperSupportEdge.mono fun t ht ↦ by
        have ht_le : t ≤ upperSupportEdge H + δx := by linarith [ht.2, hδx_pos]
        simp [bcf₂, φ₂, φ₁, max_eq_right ht.1, min_eq_right ht_le])
    rw [hH_eq] at hw
    refine hw.congr' (hev_u.mono fun k hk ↦ integral_congr_ae
      ((hH_seq k).ae_mem_Icc_upperSupportEdge.mono fun t ht ↦ by
        simp [bcf₂, φ₂, φ₁, max_eq_right ht.1, min_eq_right (ht.2.trans hk)]))
  have hJk_lim : Tendsto (fun k ↦ c_seq k * ∫ t : ℝ, (t / (x₀ - t)) ^ 2 ∂H_seq k)
      atTop (𝓝 (c * ∫ t : ℝ, (t / (x₀ - t)) ^ 2 ∂H)) := hc_lim.mul hI₂_lim
  have hpsik_lim : Tendsto (fun k ↦ x₀ * (1 + c_seq k * ∫ t : ℝ, t / (x₀ - t) ∂H_seq k))
      atTop (𝓝 (silversteinPsi c H x₀)) := by
    have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).add (hc_lim.mul hI₁_lim)).const_mul x₀
    rwa [← silversteinPsi_def c H x₀] at h1
  set η : ℝ := (1 - c * ∫ t : ℝ, (t / (x₀ - t)) ^ 2 ∂H) / 2
  have hη_pos : 0 < η := by dsimp [η]; linarith
  set C_hi : ℝ := 4 / ε
  have hChi_pos : 0 < C_hi := by positivity
  set c_low : ℝ := (ε / 4) / (K ^ 2 + 1)
  have hclow_pos : 0 < c_low := by positivity
  set v_max : ℝ := min 1 ((ε ^ 2 / 16) * c_low)
  have hvmax_pos : 0 < v_max := by positivity
  set gap : ℝ := c_low * (δx / 2)
  have hgap_pos : 0 < gap := by positivity
  refine ⟨η, c_low, C_hi, v_max, gap, hη_pos, hclow_pos, hChi_pos, hvmax_pos, hgap_pos, ?_⟩
  have hev_J : ∀ᶠ k in atTop,
      c_seq k * ∫ t : ℝ, (t / (x₀ - t)) ^ 2 ∂H_seq k ≤ 1 - η :=
    hJk_lim.eventually (Iic_mem_nhds (by dsimp [η]; linarith))
  have hev_psi : ∀ᶠ k in atTop,
      x₀ * (1 + c_seq k * ∫ t : ℝ, t / (x₀ - t) ∂H_seq k) ≤ b + ε / 4 :=
    hpsik_lim.eventually (Iic_mem_nhds (by linarith [hpsi_lt]))
  filter_upwards [hev_u, hev_J, hev_psi] with k huk hJk hpsik
  have hux₀_gap : upperSupportEdge (H_seq k) + δx ≤ x₀ := by dsimp [δx] at huk ⊢; linarith
  have hux₀ : upperSupportEdge (H_seq k) < x₀ := by linarith
  have hJk_lt1 : c_seq k * ∫ t : ℝ, (t / (x₀ - t)) ^ 2 ∂H_seq k < 1 := by linarith
  have hsupp : (generalizedCompanionMPMeasure (c_seq k) (H_seq k)).support ⊆
      Icc 0 (b + ε / 4) :=
    (support_generalizedCompanionMPMeasure_subset_of_threshold_lt_one (hc_pos k).le (hH_seq k)
      hux₀ hJk_lt1).trans (Icc_subset_Icc_right hpsik)
  exact ⟨hsupp, fun u hu v hv ↦
    outside_support_silverstein_bounds_fixed (hc_pos k) (hH_seq k) hε hb_nn hK hx₀_pos hδx_pos
      hη_pos hux₀_gap hJk hpsik hsupp hu hv⟩

end SilversteinPerturbation

end ProbabilityTheory
