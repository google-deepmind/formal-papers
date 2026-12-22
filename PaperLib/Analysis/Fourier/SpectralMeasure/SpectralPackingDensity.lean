module

public import PaperLib.Analysis.Fourier.SpectralMeasure.WeakTiling

import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Uniform Ball Packing, Annulus Decay, and Landau Lower Density Bound

Foundational packing, Fourier $L^2$ Plancherel identities, and lower density bounds for
uniformly separated sets and spectral pairs on `EuclideanSpace ℝ (Fin d)`:

1. **Uniform ball packing and annulus tail decay**: every $\delta$-separated set
   $\Lambda \subseteq \mathbb{R}^d$ (in particular, any spectrum of a probability spectral pair)
   meets every closed ball in a finite set with uniform $O((R + \delta/3)^d)$ cardinality growth
   (`MeasureTheory.finite_inter_closedBall_and_ncard_le_of_separated`,
   `MeasureTheory.exists_ball_packing_of_isSpectralPair`), yielding uniform summability and tail
   decay for $(1 + \|\xi - \lambda\|)^{-(d + 2)}$
   (`MeasureTheory.annulus_sum_inv_norm_pow_le_of_separated`).
2. **Fourier $L^2$ Plancherel identities**: identification of $\mathcal{F}(\mathbf{1}_\Omega)$
   with `fourierMeasure (volume.restrict Ω)`
   (`MeasureTheory.fourier_indicator_one_eq_fourierMeasure`),
   extended-nonnegative Plancherel identities for indicators and restricted Lebesgue measures
   (`MeasureTheory.lintegral_enorm_sq_fourier_indicator`,
   `MeasureTheory.lintegral_enorm_sq_fourierMeasure_restrict`), and the real Bochner-integral
   Plancherel identity (`MeasureTheory.integral_norm_sq_fourier_eq`).
3. **Landau lower density bound**: for every measurable set $\Omega \subseteq \mathbb{R}^d$ of
   positive finite Lebesgue measure with spectrum $\Lambda$, and every $\varepsilon > 0$, there
   exists $K \ge 0$ such that
   $\#(\Lambda \cap \overline{B}(0, R + K)) \ge (\mathrm{vol}(\Omega) - \varepsilon)\,
   \mathrm{vol}(\overline{B}(0, R))$ for all $R \ge 0$
   (`MeasureTheory.spectral_ncard_closedBall_ge`), together with its one-dimensional
   specialization on $\mathbb{R}$ (`MeasureTheory.spectral_ncard_closedBall_ge_real`).

## Main declarations

* `MeasureTheory.finite_inter_closedBall_and_ncard_le_of_separated`
* `MeasureTheory.exists_ball_packing_of_isSpectralPair`
* `MeasureTheory.annulus_sum_inv_norm_pow_le_of_separated`
* `MeasureTheory.fourier_indicator_one_eq_fourierMeasure`
* `MeasureTheory.lintegral_enorm_sq_fourier_indicator`
* `MeasureTheory.lintegral_enorm_sq_fourierMeasure_restrict`
* `MeasureTheory.integral_norm_sq_fourier_eq`
* `MeasureTheory.spectral_ncard_closedBall_ge`
* `MeasureTheory.spectral_ncard_closedBall_ge_real`

## References

* Aditya Ramabadran, Johannes van Vliet, *Spectrality of Product Sets with a Perturbed Interval
  Factor*, arXiv:2508.15159 (2025) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter Metric Set Topology
open scoped ENNReal FourierTransform

namespace MeasureTheory

/-! ### 1. Uniform Ball Packing and Annulus Tail Bounds -/

section BallPacking

private lemma volume_real_closedBall_zero_one_pos (d : ℕ) :
    0 < volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  have hball_pos : 0 < volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    Metric.isOpen_ball.measure_pos volume ⟨0, mem_ball_self zero_lt_one⟩
  have hclosed_pos : 0 < volume (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    hball_pos.trans_le (measure_mono ball_subset_closedBall)
  exact ENNReal.toReal_pos hclosed_pos.ne' (isCompact_closedBall _ _).measure_lt_top.ne

private lemma volume_real_closedBall_eq {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) {r : ℝ}
    (hr : 0 ≤ r) :
    volume.real (closedBall x r) =
      r ^ d * volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  rw [Measure.addHaar_real_closedBall' volume x hr, finrank_euclideanSpace_fin]

/-- Uniform ball-packing bound for a $\delta$-separated set in $\mathbb{R}^d$. -/
theorem finite_inter_closedBall_and_ncard_le_of_separated {d : ℕ}
    {Λ : Set (EuclideanSpace ℝ (Fin d))} {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ l₁ ∈ Λ, ∀ l₂ ∈ Λ, l₁ ≠ l₂ → δ ≤ dist l₁ l₂) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (y : EuclideanSpace ℝ (Fin d)) {R : ℝ}, 0 ≤ R →
      (Λ ∩ closedBall y R).Finite ∧
        ((Λ ∩ closedBall y R).ncard : ℝ) ≤ C₀ * (R + δ / 3) ^ d := by
  let r : ℝ := δ / 3
  have hr : 0 < r := by positivity
  let C₀ : ℝ := (r ^ d)⁻¹
  have hC₀ : 0 ≤ C₀ := by positivity
  refine ⟨C₀, hC₀, fun y R hR ↦ ?_⟩
  have hv₁ : 0 < volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    volume_real_closedBall_zero_one_pos d
  have hrR : 0 ≤ R + r := by linarith
  have hfinset_le : ∀ F : Finset (EuclideanSpace ℝ (Fin d)),
      (F : Set (EuclideanSpace ℝ (Fin d))) ⊆ Λ ∩ closedBall y R →
        (F.card : ℝ) ≤ C₀ * (R + r) ^ d := by
    intro F hF
    have hdisj :
        (F : Set (EuclideanSpace ℝ (Fin d))).PairwiseDisjoint fun l ↦ closedBall l r := by
      intro l₁ hl₁ l₂ hl₂ hne
      rw [Function.onFun, Set.disjoint_left]
      intro z hz₁ hz₂
      have hd : δ ≤ dist l₁ l₂ := hsep l₁ (hF hl₁).1 l₂ (hF hl₂).1 hne
      have htri : dist l₁ l₂ ≤ dist l₁ z + dist l₂ z := by
        simpa [dist_comm l₂ z] using dist_triangle l₁ z l₂
      have h1 : dist l₁ z ≤ r := by simpa [dist_comm] using mem_closedBall.mp hz₁
      have h2 : dist l₂ z ≤ r := by simpa [dist_comm] using mem_closedBall.mp hz₂
      linarith [show 2 * r < δ by simp only [r]; linarith]
    have hsub : (⋃ l ∈ F, closedBall l r) ⊆ closedBall y (R + r) := by
      simp only [Set.iUnion_subset_iff]
      intro l hl z hz
      have hly : dist l y ≤ R := mem_closedBall.mp (hF hl).2
      have hzl : dist z l ≤ r := mem_closedBall.mp hz
      exact mem_closedBall.mpr ((dist_triangle z l y).trans (by linarith))
    have hmeas_union :
        volume (⋃ l ∈ F, closedBall l r) = ∑ l ∈ F, volume (closedBall l r) :=
      measure_biUnion_finset hdisj fun _ _ ↦ measurableSet_closedBall
    have hle_vol : ∑ l ∈ F, volume (closedBall l r) ≤ volume (closedBall y (R + r)) :=
      hmeas_union ▸ measure_mono hsub
    have hle_real :
        ∑ l ∈ F, volume.real (closedBall l r) ≤ volume.real (closedBall y (R + r)) := by
      have hsum_eq : ∑ l ∈ F, volume.real (closedBall l r) =
          (∑ l ∈ F, volume (closedBall l r)).toReal := by
        symm
        exact ENNReal.toReal_sum fun l _ ↦ (isCompact_closedBall l r).measure_lt_top.ne
      rw [hsum_eq, measureReal_def]
      exact ENNReal.toReal_mono (isCompact_closedBall y (R + r)).measure_lt_top.ne hle_vol
    simp_rw [volume_real_closedBall_eq _ hr.le, Finset.sum_const, nsmul_eq_mul] at hle_real
    rw [volume_real_closedBall_eq y hrR, ← mul_assoc] at hle_real
    have hle_pow : (F.card : ℝ) * r ^ d ≤ (R + r) ^ d :=
      (mul_le_mul_iff_left₀ hv₁).mp hle_real
    have hrpow_pos : 0 < r ^ d := pow_pos hr d
    calc (F.card : ℝ) = ((F.card : ℝ) * r ^ d) * (r ^ d)⁻¹ := by
          field_simp [hrpow_pos.ne']
      _ ≤ (R + r) ^ d * C₀ := by gcongr
      _ = C₀ * (R + r) ^ d := mul_comm _ _
  have hfin : (Λ ∩ closedBall y R).Finite := by
    by_contra hinf
    obtain ⟨F, hF_sub, hF_card⟩ :=
      (Set.Infinite.exists_subset_card_eq hinf (Nat.floor (C₀ * (R + r) ^ d) + 1))
    have hle := hfinset_le F hF_sub
    rw [hF_card] at hle
    have hlt := Nat.lt_floor_add_one (C₀ * (R + r) ^ d)
    push_cast at hle
    linarith
  refine ⟨hfin, ?_⟩
  rw [← hfin.coe_toFinset, Set.ncard_coe_finset]
  exact hfinset_le hfin.toFinset (by simp)

/-- Every spectrum of a probability spectral pair is uniformly separated and satisfies a uniform
ball-packing bound. -/
theorem exists_ball_packing_of_isSpectralPair {d : ℕ}
    {σ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure σ]
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (hpair : IsSpectralPair σ Λ) :
    ∃ δ > 0, ∃ C₀ : ℝ, 0 ≤ C₀ ∧
      (∀ l₁ ∈ Λ, ∀ l₂ ∈ Λ, l₁ ≠ l₂ → δ ≤ dist l₁ l₂) ∧
      ∀ y : EuclideanSpace ℝ (Fin d), ∀ R : ℝ, 0 ≤ R →
        (Λ ∩ closedBall y R).Finite ∧
          ((Λ ∩ closedBall y R).ncard : ℝ) ≤ C₀ * (R + δ / 3) ^ d := by
  have hcont : ContinuousAt (fourierMeasure σ) 0 :=
    (continuous_fourierMeasure (μ := σ)).continuousAt
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := hcont (1 / 2) (by norm_num)
  have hsep : ∀ l₁ ∈ Λ, ∀ l₂ ∈ Λ, l₁ ≠ l₂ → δ ≤ dist l₁ l₂ := by
    intro l₁ hl₁ l₂ hl₂ hne
    by_contra hlt
    rw [dist_comm] at hlt
    have hdist : dist (l₂ - l₁) 0 < δ := by
      simpa [dist_eq_norm] using not_le.mp hlt
    have hval := hδ_ball hdist
    have hzero : fourierMeasure σ (l₂ - l₁) = 0 :=
      (orthonormal_expCharLp_iff (μ := σ) Λ).mp hpair.orthonormal l₁ hl₁ l₂ hl₂ hne
    rw [hzero, fourierMeasure_zero_eq_one, dist_zero_left, norm_one] at hval
    linarith
  obtain ⟨C₀, hC₀, hpack⟩ := finite_inter_closedBall_and_ncard_le_of_separated hδ_pos hsep
  exact ⟨δ, hδ_pos, C₀, hC₀, hsep, fun y R hR ↦ hpack y hR⟩

/-- Uniform summability and annulus tail decay for $(1 + \|\xi - \lambda\|)^{-(d + 2)}$ over a
uniformly separated set $\Lambda \subseteq \mathbb{R}^d$. -/
theorem annulus_sum_inv_norm_pow_le_of_separated {d : ℕ}
    {Λ : Set (EuclideanSpace ℝ (Fin d))} {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ l₁ ∈ Λ, ∀ l₂ ∈ Λ, l₁ ≠ l₂ → δ ≤ dist l₁ l₂) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : EuclideanSpace ℝ (Fin d),
      Summable (fun l : Λ ↦ (1 + ‖ξ - l.val‖)⁻¹ ^ (d + 2)) ∧
      (∑' l : Λ, (1 + ‖ξ - l.val‖)⁻¹ ^ (d + 2)) ≤ C) ∧
    (∀ ε > 0, ∃ M : ℕ, ∀ ξ : EuclideanSpace ℝ (Fin d),
      (∑' l : Λ, if (M : ℝ) ≤ ‖ξ - l.val‖ then
        (1 + ‖ξ - l.val‖)⁻¹ ^ (d + 2) else 0) < ε) := by
  classical
  obtain ⟨C₀, hC₀, hpack⟩ := finite_inter_closedBall_and_ncard_le_of_separated hδ hsep
  let C₁ : ℝ := max (C₀ * (1 + δ / 3) ^ d) 1
  have hC₁ : 0 < C₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hshell : ∀ (ξ : EuclideanSpace ℝ (Fin d)) (n : ℕ) (F : Finset Λ),
      (∀ l ∈ F, ⌊‖ξ - l.val‖⌋₊ = n) →
        ∑ l ∈ F, (1 + ‖ξ - l.val‖)⁻¹ ^ (d + 2) ≤ C₁ * ((n + 1 : ℝ) ^ 2)⁻¹ := by
    intro ξ n F hF
    have hterm : ∀ l ∈ F, (1 + ‖ξ - l.val‖)⁻¹ ^ (d + 2) ≤ ((n + 1 : ℝ) ^ (d + 2))⁻¹ := by
      intro l hl
      have hn : (n : ℝ) ≤ ‖ξ - l.val‖ := by
        rw [← hF l hl]; exact Nat.floor_le (norm_nonneg _)
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [inv_pow]
      exact inv_anti₀ (pow_pos hpos _) (pow_le_pow_left₀ hpos.le (by linarith) _)
    have hcard : (F.card : ℝ) ≤ C₁ * (n + 1 : ℝ) ^ d := by
      have hfin_ball := (hpack ξ (show (0 : ℝ) ≤ n + 1 by positivity)).1
      have hncard := (hpack ξ (show (0 : ℝ) ≤ n + 1 by positivity)).2
      have himg_sub : (F.image Subtype.val : Set (EuclideanSpace ℝ (Fin d))) ⊆
          Λ ∩ closedBall ξ (n + 1) := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨l, hl, rfl⟩
        refine ⟨l.property, mem_closedBall.mpr ?_⟩
        rw [dist_eq_norm, norm_sub_rev]
        have hlt : ‖ξ - l.val‖ < (n : ℝ) + 1 := by
          rw [← hF l hl]; exact Nat.lt_floor_add_one _
        exact hlt.le
      have hcard_le : F.card ≤ (Λ ∩ closedBall ξ (n + 1)).ncard := by
        have hinj : Function.Injective (Subtype.val : Λ → EuclideanSpace ℝ (Fin d)) :=
          Subtype.coe_injective
        rw [← Finset.card_image_of_injective F hinj, ← Set.ncard_coe_finset]
        exact Set.ncard_le_ncard himg_sub hfin_ball
      have h1 : (F.card : ℝ) ≤ C₀ * ((n + 1 : ℝ) + δ / 3) ^ d :=
        (Nat.cast_le.mpr hcard_le).trans hncard
      have h2 : (n + 1 : ℝ) + δ / 3 ≤ (1 + δ / 3) * (n + 1 : ℝ) := by
        have hn1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by
          linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
        nlinarith [show 0 ≤ δ / 3 by positivity]
      calc (F.card : ℝ) ≤ C₀ * ((n + 1 : ℝ) + δ / 3) ^ d := h1
        _ ≤ C₀ * ((1 + δ / 3) * (n + 1 : ℝ)) ^ d := by gcongr
        _ = (C₀ * (1 + δ / 3) ^ d) * (n + 1 : ℝ) ^ d := by rw [mul_pow]; ring
        _ ≤ C₁ * (n + 1 : ℝ) ^ d := by gcongr; exact le_max_left _ _
    have hsum1 : ∑ l ∈ F, (1 + ‖ξ - l.val‖)⁻¹ ^ (d + 2) ≤
        (F.card : ℝ) * ((n + 1 : ℝ) ^ (d + 2))⁻¹ :=
      (Finset.sum_le_sum hterm).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])
    calc ∑ l ∈ F, (1 + ‖ξ - l.val‖)⁻¹ ^ (d + 2)
        ≤ (F.card : ℝ) * ((n + 1 : ℝ) ^ (d + 2))⁻¹ := hsum1
      _ ≤ (C₁ * (n + 1 : ℝ) ^ d) * ((n + 1 : ℝ) ^ (d + 2))⁻¹ := by gcongr
      _ = C₁ * ((n + 1 : ℝ) ^ 2)⁻¹ := by
          have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
          field_simp [hn1]; ring
  have hsum_nat : Summable (fun n : ℕ ↦ ((n + 1 : ℝ) ^ 2)⁻¹) := by
    have h := Real.summable_nat_pow_inv.mpr (by norm_num : (1 : ℕ) < 2)
    rw [← summable_nat_add_iff 1] at h
    simpa [Nat.cast_add, Nat.cast_one, inv_pow] using h
  let S_nat : ℝ := ∑' n : ℕ, ((n + 1 : ℝ) ^ 2)⁻¹
  have hS_nonneg : 0 ≤ S_nat := tsum_nonneg fun _ ↦ by positivity
  refine ⟨⟨C₁ * S_nat, mul_nonneg hC₁.le hS_nonneg, fun ξ ↦ ?_⟩, ?_⟩
  · have hfin_le : ∀ F : Finset Λ, ∑ l ∈ F, (1 + ‖ξ - l.val‖)⁻¹ ^ (d + 2) ≤ C₁ * S_nat := by
      intro F
      let N : ℕ := F.sup fun l ↦ ⌊‖ξ - l.val‖⌋₊
      have hpart : ∑ l ∈ F, (1 + ‖ξ - l.val‖)⁻¹ ^ (d + 2) =
          ∑ n ∈ Finset.range (N + 1),
            ∑ l ∈ F with ⌊‖ξ - l.val‖⌋₊ = n, (1 + ‖ξ - l.val‖)⁻¹ ^ (d + 2) := by
        symm
        refine Finset.sum_fiberwise_of_maps_to (fun l hl ↦ ?_) _
        exact Finset.mem_range.mpr
          (Nat.lt_succ_of_le (Finset.le_sup (f := fun l : Λ ↦ ⌊‖ξ - l.val‖⌋₊) hl))
      rw [hpart]
      calc ∑ n ∈ Finset.range (N + 1),
            ∑ l ∈ F with ⌊‖ξ - l.val‖⌋₊ = n, (1 + ‖ξ - l.val‖)⁻¹ ^ (d + 2)
          ≤ ∑ n ∈ Finset.range (N + 1), C₁ * ((n + 1 : ℝ) ^ 2)⁻¹ :=
            Finset.sum_le_sum fun n _ ↦ hshell ξ n _ fun l hl ↦ (Finset.mem_filter.mp hl).2
        _ = C₁ * ∑ n ∈ Finset.range (N + 1), ((n + 1 : ℝ) ^ 2)⁻¹ := (Finset.mul_sum _ _ _).symm
        _ ≤ C₁ * S_nat := by
            gcongr
            exact hsum_nat.sum_le_tsum (Finset.range (N + 1)) fun _ _ ↦ by positivity
    have hsumm : Summable fun l : Λ ↦ (1 + ‖ξ - l.val‖)⁻¹ ^ (d + 2) :=
      summable_of_sum_le (fun _ ↦ by positivity) hfin_le
    exact ⟨hsumm, hsumm.tsum_le_of_sum_le hfin_le⟩
  · intro ε hε
    have htend : Tendsto (fun M : ℕ ↦ ∑' n : ℕ, ((n + M + 1 : ℝ) ^ 2)⁻¹) atTop (𝓝 0) := by
      have h := tendsto_sum_nat_add (fun n : ℕ ↦ ((n + 1 : ℝ) ^ 2)⁻¹)
      simpa [add_assoc, add_comm, add_left_comm] using h
    have hbound_lt : ∃ M : ℕ, C₁ * (∑' n : ℕ, ((n + M + 1 : ℝ) ^ 2)⁻¹) < ε := by
      have hmul :
          Tendsto (fun M : ℕ ↦ C₁ * ∑' n : ℕ, ((n + M + 1 : ℝ) ^ 2)⁻¹) atTop (𝓝 0) := by
        simpa using htend.const_mul C₁
      exact (hmul.eventually (gt_mem_nhds hε)).exists
    obtain ⟨M, hM⟩ := hbound_lt
    refine ⟨M, fun ξ ↦ ?_⟩
    have hfin_tail : ∀ F : Finset Λ,
        ∑ l ∈ F, (if (M : ℝ) ≤ ‖ξ - l.val‖ then (1 + ‖ξ - l.val‖)⁻¹ ^ (d + 2) else 0) ≤
          C₁ * ∑' n : ℕ, ((n + M + 1 : ℝ) ^ 2)⁻¹ := by
      intro F
      let F' := F.filter fun l ↦ (M : ℝ) ≤ ‖ξ - l.val‖
      have hF'_eq :
          ∑ l ∈ F, (if (M : ℝ) ≤ ‖ξ - l.val‖ then (1 + ‖ξ - l.val‖)⁻¹ ^ (d + 2) else 0) =
            ∑ l ∈ F', (1 + ‖ξ - l.val‖)⁻¹ ^ (d + 2) := by
        rw [Finset.sum_filter]
      rw [hF'_eq]
      let N : ℕ := F'.sup fun l ↦ ⌊‖ξ - l.val‖⌋₊
      have hpart : ∑ l ∈ F', (1 + ‖ξ - l.val‖)⁻¹ ^ (d + 2) =
          ∑ n ∈ Finset.Ico M (max M (N + 1)),
            ∑ l ∈ F' with ⌊‖ξ - l.val‖⌋₊ = n, (1 + ‖ξ - l.val‖)⁻¹ ^ (d + 2) := by
        symm
        refine Finset.sum_fiberwise_of_maps_to (fun l hl ↦ ?_) _
        have hl_ge : M ≤ ⌊‖ξ - l.val‖⌋₊ :=
          Nat.le_floor ((Finset.mem_filter.mp hl).2)
        have hl_le : ⌊‖ξ - l.val‖⌋₊ < max M (N + 1) :=
          lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := fun l : Λ ↦ ⌊‖ξ - l.val‖⌋₊) hl))
            (le_max_right _ _)
        exact Finset.mem_Ico.mpr ⟨hl_ge, hl_le⟩
      rw [hpart]
      let K : ℕ := max M (N + 1) - M
      calc ∑ n ∈ Finset.Ico M (max M (N + 1)),
            ∑ l ∈ F' with ⌊‖ξ - l.val‖⌋₊ = n, (1 + ‖ξ - l.val‖)⁻¹ ^ (d + 2)
          ≤ ∑ n ∈ Finset.Ico M (max M (N + 1)), C₁ * ((n + 1 : ℝ) ^ 2)⁻¹ :=
            Finset.sum_le_sum fun n _ ↦ hshell ξ n _ fun l hl ↦ (Finset.mem_filter.mp hl).2
        _ = C₁ * ∑ n ∈ Finset.Ico M (M + K), ((n + 1 : ℝ) ^ 2)⁻¹ := by
            rw [← Finset.mul_sum, Nat.add_sub_cancel' (le_max_left _ _)]
        _ = C₁ * ∑ k ∈ Finset.range K, ((k + M + 1 : ℝ) ^ 2)⁻¹ := by
            congr 1
            rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            push_cast; ring_nf
        _ ≤ C₁ * ∑' k : ℕ, ((k + M + 1 : ℝ) ^ 2)⁻¹ := by
            gcongr
            have hsumm_shift : Summable fun k : ℕ ↦ ((k + M + 1 : ℝ) ^ 2)⁻¹ := by
              have h := (summable_nat_add_iff M).mpr hsum_nat
              simpa [Nat.cast_add, add_assoc] using h
            exact hsumm_shift.sum_le_tsum (Finset.range K) fun _ _ ↦ by positivity
    have hsumm_tail : Summable fun l : Λ ↦
        if (M : ℝ) ≤ ‖ξ - l.val‖ then (1 + ‖ξ - l.val‖)⁻¹ ^ (d + 2) else 0 :=
      summable_of_sum_le (fun _ ↦ by split_ifs <;> positivity) hfin_tail
    exact (hsumm_tail.tsum_le_of_sum_le hfin_tail).trans_lt hM

end BallPacking

/-! ### 2. Fourier $L^2$ Plancherel Identities -/

section Plancherel

/-- The Fourier transform of the indicator $\mathbf{1}_\Omega$ equals the measure Fourier
transform of the restricted Lebesgue measure `volume.restrict Ω`. -/
theorem fourier_indicator_one_eq_fourierMeasure {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hmeas : MeasurableSet Ω)
    (η : EuclideanSpace ℝ (Fin d)) :
    𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) η = fourierMeasure (volume.restrict Ω) η := by
  rw [Real.fourier_eq', fourierMeasure_def, ← integral_indicator hmeas]
  refine integral_congr_ae (ae_of_all volume fun x ↦ ?_)
  by_cases hx : x ∈ Ω
  · simp only [Set.indicator_of_mem hx, smul_eq_mul, mul_one, expChar_def, real_inner_comm x η]
    congr 1; push_cast; ring
  · simp [hx]

private lemma lintegral_enorm_sq_fourier_eq {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf_int : Integrable f volume) (hf_memLp : MemLp f 2 volume) :
    ∫⁻ η, ‖𝓕 f η‖ₑ ^ 2 ∂volume = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂volume := by
  have heq := hf_int.eLpNorm_fourier_two_eq hf_memLp
  have hp : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have hpt : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  rw [eLpNorm_eq_eLpNorm' hp hpt hf_int.continuous_fourier.aestronglyMeasurable,
    eLpNorm_eq_eLpNorm' hp hpt hf_int.aestronglyMeasurable,
    eLpNorm'_eq_lintegral_eNorm, eLpNorm'_eq_lintegral_eNorm] at heq
  have hpow := congrArg (fun x : ℝ≥0∞ ↦ x ^ (2 : ℝ)) heq
  simp only [ENNReal.toReal_ofNat, one_div] at hpow
  rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, inv_mul_cancel₀ (by norm_num),
    ENNReal.rpow_one, ENNReal.rpow_one] at hpow
  simpa using hpow

/-- Plancherel identity in extended nonnegative reals for the indicator of a measurable set of
finite Lebesgue measure. -/
theorem lintegral_enorm_sq_fourier_indicator {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hmeas : MeasurableSet Ω)
    (hfin : volume Ω < ⊤) :
    ∫⁻ η, ‖𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) η‖ₑ ^ 2 ∂volume = volume Ω := by
  let f : EuclideanSpace ℝ (Fin d) → ℂ := Ω.indicator fun _ ↦ 1
  have hf_int : Integrable f volume := (integrableOn_const hfin.ne).integrable_indicator hmeas
  have hf_memLp : MemLp f 2 volume :=
    memLp_indicator_const 2 hmeas.nullMeasurableSet 1 (Or.inr hfin.ne)
  rw [lintegral_enorm_sq_fourier_eq hf_int hf_memLp]
  have hfun : (fun x ↦ ‖f x‖ₑ ^ 2) = Ω.indicator fun _ ↦ (1 : ℝ≥0∞) := by
    ext x; by_cases hx : x ∈ Ω <;> simp [f, hx]
  rw [hfun, lintegral_indicator hmeas, setLIntegral_one]

/-- Plancherel identity for the measure Fourier transform of `volume.restrict Ω` when
$\Omega \subseteq \mathbb{R}^d$ is measurable with finite Lebesgue measure. -/
theorem lintegral_enorm_sq_fourierMeasure_restrict {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hmeas : MeasurableSet Ω)
    (hfin : volume Ω < ⊤) :
    ∫⁻ η, ‖fourierMeasure (volume.restrict Ω) η‖ₑ ^ 2 ∂volume = volume Ω := by
  simp_rw [← fourier_indicator_one_eq_fourierMeasure hmeas]
  exact lintegral_enorm_sq_fourier_indicator hmeas hfin

/-- Plancherel identity in real Bochner integrals for $f \in L^1(\mathbb{R}^d) \cap
L^2(\mathbb{R}^d)$. -/
theorem integral_norm_sq_fourier_eq {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf_int : Integrable f volume) (hf_mem : MemLp f 2 volume) :
    Integrable (fun x ↦ ‖f x‖ ^ 2) volume ∧
      Integrable (fun η ↦ ‖𝓕 f η‖ ^ 2) volume ∧
      ∫ η, ‖𝓕 f η‖ ^ 2 ∂volume = ∫ x, ‖f x‖ ^ 2 ∂volume := by
  have hmem_int : ∀ {g : EuclideanSpace ℝ (Fin d) → ℂ},
      MemLp g 2 volume → Integrable (fun x ↦ ‖g x‖ ^ 2) volume := fun {g} hg ↦ by
    have hlt : ∫⁻ x, ‖g x‖ₑ ^ 2 ∂volume < ⊤ := by
      have he := hg.eLpNorm_lt_top
      rw [eLpNorm_eq_eLpNorm' (by norm_num) ENNReal.ofNat_ne_top hg.aestronglyMeasurable,
        eLpNorm'_eq_lintegral_eNorm] at he
      have hpow := ENNReal.rpow_lt_top_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) he.ne
      simp only [ENNReal.toReal_ofNat, one_div] at hpow
      rw [← ENNReal.rpow_mul, inv_mul_cancel₀ (by norm_num), ENNReal.rpow_one] at hpow
      simpa using hpow
    refine ⟨hg.aestronglyMeasurable.norm.pow 2, ?_⟩
    refine lt_of_le_of_lt (lintegral_mono fun x ↦ ?_) hlt
    rw [Real.eNorm_of_nonneg (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have h1 := hmem_int hf_mem
  have h2 := hmem_int (hf_int.memLp_fourier_two hf_mem)
  refine ⟨h1, h2, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
      h2.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
      h1.aestronglyMeasurable]
  congr 1
  simp_rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  exact lintegral_enorm_sq_fourier_eq hf_int hf_mem

end Plancherel

/-! ### 3. Landau Lower Density Bound -/

section LandauDensity

private abbrev finOne (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ t)

private lemma finOne_ext {x y : EuclideanSpace ℝ (Fin 1)} (h : x 0 = y 0) : x = y := by
  ext i; fin_cases i; exact h

private lemma finOne_norm (t : ℝ) : ‖finOne t‖ = |t| := by
  rw [EuclideanSpace.norm_eq]
  simp [Real.sqrt_sq_eq_abs]

private def finOneMeasEquiv : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

private lemma volume_preserving_finOneMeasEquiv :
    MeasurePreserving finOneMeasEquiv (volume : Measure (EuclideanSpace ℝ (Fin 1))) volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).trans
    (volume_preserving_funUnique (Fin 1) ℝ)

private lemma finOne_image_eq_preimage (S : Set ℝ) :
    finOne '' S = finOneMeasEquiv ⁻¹' S := by
  ext x; simp only [Set.mem_image, Set.mem_preimage, finOneMeasEquiv]
  exact ⟨fun ⟨t, ht, htx⟩ ↦ htx ▸ ht, fun hx ↦ ⟨x 0, hx, finOne_ext rfl⟩⟩

private lemma spectral_ncard_closedBall_ge_large {d : ℕ}
    {Ω Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hmeas : MeasurableSet Ω) (hpos : 0 < volume Ω) (hfin : volume Ω < ⊤)
    (hpair : IsSpectralPair ((volume Ω)⁻¹ • volume.restrict Ω) Λ)
    {ε' : ℝ} (hε' : 0 < ε') :
    ∃ K₁ : ℕ, ∀ R : ℝ, 1 ≤ R →
      (volume.real Ω - ε') * volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) R) ≤
        ((Λ ∩ closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + K₁)).ncard : ℝ) := by
  classical
  have : Countable Λ := hpair.countable.to_subtype
  have hprob : IsProbabilityMeasure ((volume Ω)⁻¹ • volume.restrict Ω) :=
    isProbabilityMeasure_normalized_restrict hpos hfin
  let f : EuclideanSpace ℝ (Fin d) → ℂ := Ω.indicator fun _ ↦ 1
  have hf_int : Integrable f volume := (integrableOn_const hfin.ne).integrable_indicator hmeas
  have hF_cont : Continuous (𝓕 f) := hf_int.continuous_fourier
  have hF_meas : Measurable fun η ↦ ‖𝓕 f η‖ₑ ^ 2 := (hF_cont.measurable.eNorm).pow_const 2
  have hplanch : ∫⁻ η, ‖𝓕 f η‖ₑ ^ 2 ∂volume = volume Ω :=
    lintegral_enorm_sq_fourier_indicator hmeas hfin
  have hvol_pos : 0 < volume.real Ω := ENNReal.toReal_pos hpos.ne' hfin.ne
  have hsum_eq : ∀ ξ : EuclideanSpace ℝ (Fin d),
      ∑' l : Λ, ‖𝓕 f (ξ + l.val)‖ₑ ^ 2 = ENNReal.ofReal (volume.real Ω ^ 2) := by
    intro ξ
    have hspec₀ := (isSpectralPair_iff_spectralSum_eq_one _ Λ).mp hpair ξ
    have hsumm₀ := summable_of_spectralSum_eq_one hspec₀
    have hspec := hspec₀
    rw [spectralSum_def] at hspec
    have hterm : ∀ l : Λ,
        ‖fourierMeasure ((volume Ω)⁻¹ • volume.restrict Ω) (ξ + l.val)‖ ^ 2 =
          (volume.real Ω)⁻¹ ^ 2 * ‖𝓕 f (ξ + l.val)‖ ^ 2 := fun l ↦ by
      rw [fourierMeasure_smul, ENNReal.toReal_inv, ← measureReal_def,
        fourier_indicator_one_eq_fourierMeasure hmeas, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hvol_pos.le), mul_pow]
    simp_rw [hterm] at hspec hsumm₀
    have hsumm : Summable fun l : Λ ↦ ‖𝓕 f (ξ + l.val)‖ ^ 2 := by
      refine (hsumm₀.mul_left (volume.real Ω ^ 2)).congr fun l ↦ ?_
      rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hvol_pos.ne', one_pow, one_mul]
    rw [tsum_mul_left] at hspec
    have hreal_sum : ∑' l : Λ, ‖𝓕 f (ξ + l.val)‖ ^ 2 = volume.real Ω ^ 2 := by
      have hne0 : (volume.real Ω)⁻¹ ^ 2 ≠ 0 := pow_ne_zero 2 (inv_ne_zero hvol_pos.ne')
      calc ∑' l : Λ, ‖𝓕 f (ξ + l.val)‖ ^ 2
          = ((volume.real Ω)⁻¹ ^ 2)⁻¹ *
              ((volume.real Ω)⁻¹ ^ 2 * ∑' l : Λ, ‖𝓕 f (ξ + l.val)‖ ^ 2) := by
                rw [← mul_assoc, inv_mul_cancel₀ hne0, one_mul]
        _ = ((volume.real Ω)⁻¹ ^ 2)⁻¹ * 1 := by rw [hspec]
        _ = volume.real Ω ^ 2 := by rw [mul_one, inv_pow, inv_inv]
    rw [← hreal_sum, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsumm]
    refine tsum_congr fun l ↦ ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  obtain ⟨δ, hδ_pos, C₀, hC₀, _, hpack⟩ := exists_ball_packing_of_isSpectralPair hpair
  let v₁ : ℝ := volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hv₁ : 0 < v₁ := volume_real_closedBall_zero_one_pos d
  let C_ball : ℝ := C₀ * (1 + δ / 3) ^ d / v₁
  have hC_ball : 0 ≤ C_ball := by positivity
  let μF : Measure (EuclideanSpace ℝ (Fin d)) := volume.withDensity fun η ↦ ‖𝓕 f η‖ₑ ^ 2
  have hμF_fin : IsFiniteMeasure μF := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hplanch]; exact hfin⟩
  have hμF_tend : Tendsto (fun n : ℕ ↦ μF (closedBall 0 (n : ℝ))ᶜ) atTop (𝓝 0) := by
    have hinter : (⋂ n : ℕ, (closedBall (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ))ᶜ) = ∅ := by
      ext x; simp only [Set.mem_iInter, Set.mem_compl_iff, mem_closedBall, dist_zero_right,
        Set.mem_empty_iff_false, iff_false, not_forall, not_not]
      exact exists_nat_ge ‖x‖
    have h0 : μF (⋂ n : ℕ, (closedBall (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ))ᶜ) = 0 := by
      rw [hinter, measure_empty]
    rw [← h0]
    exact tendsto_measure_iInter_atTop
      (fun n ↦ measurableSet_closedBall.compl.nullMeasurableSet)
      (fun m n hmn ↦ Set.compl_subset_compl.mpr
        (closedBall_subset_closedBall (Nat.cast_le.mpr hmn)))
      ⟨0, measure_ne_top μF _⟩
  let thresh : ℝ := ε' * volume.real Ω / (C_ball + 1)
  have hthresh_pos : 0 < ENNReal.ofReal thresh := ENNReal.ofReal_pos.mpr (by positivity)
  obtain ⟨K₁, hK₁⟩ := (hμF_tend.eventually (gt_mem_nhds hthresh_pos)).exists
  have hK₁_int : ∫⁻ η in (closedBall (0 : EuclideanSpace ℝ (Fin d)) K₁)ᶜ,
      ‖𝓕 f η‖ₑ ^ 2 ∂volume ≤ ENNReal.ofReal thresh := by
    rw [← withDensity_apply _ measurableSet_closedBall.compl]
    exact hK₁.le
  refine ⟨K₁, fun R hR ↦ ?_⟩
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have hRK0 : 0 ≤ R + K₁ := by positivity
  let B : Set (EuclideanSpace ℝ (Fin d)) := closedBall 0 R
  have hB_fin : volume B ≠ ⊤ := (isCompact_closedBall 0 R).measure_lt_top.ne
  have hint_lhs : ∫⁻ ξ in B, ∑' l : Λ, ‖𝓕 f (ξ + l.val)‖ₑ ^ 2 ∂volume =
      ENNReal.ofReal (volume.real Ω ^ 2) * volume B := by
    simp_rw [hsum_eq]; rw [setLIntegral_const]
  have hint_swap : ∫⁻ ξ in B, ∑' l : Λ, ‖𝓕 f (ξ + l.val)‖ₑ ^ 2 ∂volume =
      ∑' l : Λ, ∫⁻ ξ in B, ‖𝓕 f (ξ + l.val)‖ₑ ^ 2 ∂volume := by
    refine lintegral_tsum fun l ↦ ?_
    exact ((hF_meas.comp (measurable_id.add measurable_const)).aemeasurable).restrict
  let F₀ := (hpack 0 (R + K₁) hRK0).1.toFinset
  let S : Finset Λ := F₀.subtype (· ∈ Λ)
  have hS_iff : ∀ l : Λ, l ∈ S ↔ l.val ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + K₁) :=
    fun l ↦ by simp [S, F₀, l.property]
  have hS_card : S.card ≤ (Λ ∩ closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + K₁)).ncard := by
    have hinj : Function.Injective (Subtype.val : Λ → EuclideanSpace ℝ (Fin d)) :=
      Subtype.coe_injective
    rw [← Finset.card_image_of_injective S hinj, ← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard (fun x hx ↦ ?_) (hpack 0 (R + K₁) hRK0).1
    rcases Finset.mem_image.mp hx with ⟨l, hl, rfl⟩
    exact ⟨l.property, (hS_iff l).mp hl⟩
  have hsplit : ∑' l : Λ, ∫⁻ ξ in B, ‖𝓕 f (ξ + l.val)‖ₑ ^ 2 ∂volume =
      (∑ l ∈ S, ∫⁻ ξ in B, ‖𝓕 f (ξ + l.val)‖ₑ ^ 2 ∂volume) +
        ∑' l : Λ, if l ∈ S then 0 else ∫⁻ ξ in B, ‖𝓕 f (ξ + l.val)‖ₑ ^ 2 ∂volume := by
    calc ∑' l : Λ, ∫⁻ ξ in B, ‖𝓕 f (ξ + l.val)‖ₑ ^ 2 ∂volume
        = ∑' l : Λ, ((if l ∈ S then ∫⁻ ξ in B, ‖𝓕 f (ξ + l.val)‖ₑ ^ 2 ∂volume else 0) +
            (if l ∈ S then 0 else ∫⁻ ξ in B, ‖𝓕 f (ξ + l.val)‖ₑ ^ 2 ∂volume)) :=
          tsum_congr fun l ↦ by by_cases hl : l ∈ S <;> simp [hl]
      _ = (∑' l : Λ, if l ∈ S then ∫⁻ ξ in B, ‖𝓕 f (ξ + l.val)‖ₑ ^ 2 ∂volume else 0) +
            ∑' l : Λ, if l ∈ S then 0 else ∫⁻ ξ in B, ‖𝓕 f (ξ + l.val)‖ₑ ^ 2 ∂volume := tsum_add
      _ = (∑ l ∈ S, ∫⁻ ξ in B, ‖𝓕 f (ξ + l.val)‖ₑ ^ 2 ∂volume) +
            ∑' l : Λ, if l ∈ S then 0 else ∫⁻ ξ in B, ‖𝓕 f (ξ + l.val)‖ₑ ^ 2 ∂volume := by
          rw [tsum_eq_sum (s := S) (fun l hl ↦ by simp [hl])]
          congr 1; exact Finset.sum_congr rfl fun l hl ↦ by simp [hl]
  have hfin_part : ∑ l ∈ S, ∫⁻ ξ in B, ‖𝓕 f (ξ + l.val)‖ₑ ^ 2 ∂volume ≤
      ((Λ ∩ closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + K₁)).ncard : ℝ≥0∞) * volume Ω := by
    have hterm_le : ∀ l ∈ S, ∫⁻ ξ in B, ‖𝓕 f (ξ + l.val)‖ₑ ^ 2 ∂volume ≤ volume Ω := fun l _ ↦ by
      calc ∫⁻ ξ in B, ‖𝓕 f (ξ + l.val)‖ₑ ^ 2 ∂volume
          ≤ ∫⁻ ξ, ‖𝓕 f (ξ + l.val)‖ₑ ^ 2 ∂volume := setLIntegral_le_lintegral _ _
        _ = ∫⁻ η, ‖𝓕 f η‖ₑ ^ 2 ∂volume :=
            lintegral_add_right_eq_self (μ := volume) (fun η ↦ ‖𝓕 f η‖ₑ ^ 2) l.val
        _ = volume Ω := hplanch
    calc ∑ l ∈ S, ∫⁻ ξ in B, ‖𝓕 f (ξ + l.val)‖ₑ ^ 2 ∂volume
        ≤ ∑ _ ∈ S, volume Ω := Finset.sum_le_sum hterm_le
      _ = (S.card : ℝ≥0∞) * volume Ω := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((Λ ∩ closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + K₁)).ncard : ℝ≥0∞) *
            volume Ω := by gcongr
  have htail_term : ∀ l : Λ,
      (if l ∈ S then (0 : ℝ≥0∞) else ∫⁻ ξ in B, ‖𝓕 f (ξ + l.val)‖ₑ ^ 2 ∂volume) ≤
        ∫⁻ η in (closedBall (0 : EuclideanSpace ℝ (Fin d)) K₁)ᶜ,
          (if l.val ∈ closedBall η R then ‖𝓕 f η‖ₑ ^ 2 else 0) ∂volume := by
    intro l
    split_ifs with hl
    · exact bot_le
    · have hl_gt : R + (K₁ : ℝ) < ‖l.val‖ := by
        have := (hS_iff l).not.mp hl
        simpa [mem_closedBall, dist_zero_right] using this
      have htr : ∫⁻ ξ in B, ‖𝓕 f (ξ + l.val)‖ₑ ^ 2 ∂volume =
          ∫⁻ η, (if η - l.val ∈ B then ‖𝓕 f η‖ₑ ^ 2 else 0) ∂volume := by
        rw [← lintegral_indicator measurableSet_closedBall]
        have hsub_eq : (fun ξ ↦ B.indicator (fun x ↦ ‖𝓕 f (x + l.val)‖ₑ ^ 2) ξ) =
            fun ξ ↦ (fun η ↦ if η - l.val ∈ B then ‖𝓕 f η‖ₑ ^ 2 else 0) (ξ + l.val) := by
          ext ξ; by_cases hξ : ξ ∈ B <;> simp [hξ]
        rw [hsub_eq, lintegral_add_right_eq_self (μ := volume)
          (fun η ↦ if η - l.val ∈ B then ‖𝓕 f η‖ₑ ^ 2 else 0) l.val]
      rw [htr, ← lintegral_indicator measurableSet_closedBall.compl]
      refine lintegral_mono fun η ↦ ?_
      by_cases hηB : η - l.val ∈ B
      · have hdist : l.val ∈ closedBall η R := by
          rw [mem_closedBall, dist_eq_norm, norm_sub_rev]
          simpa [B, mem_closedBall, dist_zero_right] using hηB
        have hη_compl : η ∈ (closedBall (0 : EuclideanSpace ℝ (Fin d)) K₁)ᶜ := by
          rw [Set.mem_compl_iff, mem_closedBall, dist_zero_right, not_le]
          have htri : ‖l.val‖ ≤ ‖l.val - η‖ + ‖η‖ := norm_le_norm_sub_add l.val η
          have h1 : ‖l.val - η‖ ≤ R := by simpa [mem_closedBall, dist_eq_norm] using hdist
          linarith
        have hdist' : dist l.val η ≤ R := by simpa [mem_closedBall] using hdist
        simp [hηB, hη_compl, hdist']
      · simp [hηB]
  have htail_part :
      (∑' l : Λ, if l ∈ S then 0 else ∫⁻ ξ in B, ‖𝓕 f (ξ + l.val)‖ₑ ^ 2 ∂volume) ≤
        ENNReal.ofReal (ε' * volume.real Ω * volume.real B) := by
    have h1 : (∑' l : Λ, if l ∈ S then 0 else ∫⁻ ξ in B, ‖𝓕 f (ξ + l.val)‖ₑ ^ 2 ∂volume) ≤
        ∑' l : Λ, ∫⁻ η in (closedBall (0 : EuclideanSpace ℝ (Fin d)) K₁)ᶜ,
          (if l.val ∈ closedBall η R then ‖𝓕 f η‖ₑ ^ 2 else 0) ∂volume :=
      tsum_le_tsum htail_term
    have hswap : (∑' l : Λ, ∫⁻ η in (closedBall (0 : EuclideanSpace ℝ (Fin d)) K₁)ᶜ,
          (if l.val ∈ closedBall η R then ‖𝓕 f η‖ₑ ^ 2 else 0) ∂volume) =
        ∫⁻ η in (closedBall (0 : EuclideanSpace ℝ (Fin d)) K₁)ᶜ,
          ∑' l : Λ, (if l.val ∈ closedBall η R then ‖𝓕 f η‖ₑ ^ 2 else 0) ∂volume := by
      symm
      refine lintegral_tsum fun l ↦ ?_
      have heq : (fun η ↦ if l.val ∈ closedBall η R then ‖𝓕 f η‖ₑ ^ 2 else 0) =
          (closedBall l.val R).indicator (fun η ↦ ‖𝓕 f η‖ₑ ^ 2) := by
        ext η
        by_cases hη : η ∈ closedBall l.val R
        · have h' : l.val ∈ closedBall η R := by simpa [mem_closedBall, dist_comm] using hη
          simp [hη, h']
        · have h' : l.val ∉ closedBall η R := by simpa [mem_closedBall, dist_comm] using hη
          simp [hη, h']
      rw [heq]
      exact (hF_meas.indicator measurableSet_closedBall).aemeasurable.restrict
    have hpoint : ∀ η : EuclideanSpace ℝ (Fin d),
        (∑' l : Λ, if l.val ∈ closedBall η R then ‖𝓕 f η‖ₑ ^ 2 else 0) ≤
          ENNReal.ofReal (C_ball * volume.real B) * ‖𝓕 f η‖ₑ ^ 2 := fun η ↦ by
      have hfactor : (fun l : Λ ↦ if l.val ∈ closedBall η R then ‖𝓕 f η‖ₑ ^ 2 else 0) =
          fun l : Λ ↦ (if l.val ∈ closedBall η R then (1 : ℝ≥0∞) else 0) * ‖𝓕 f η‖ₑ ^ 2 :=
        funext fun l ↦ by split_ifs <;> simp
      rw [hfactor, ENNReal.tsum_mul_right]
      gcongr
      let Fη := (hpack η R hR0).1.toFinset
      let Sη : Finset Λ := Fη.subtype (· ∈ Λ)
      have hSη_iff : ∀ l : Λ, l ∈ Sη ↔ l.val ∈ closedBall η R :=
        fun l ↦ by simp [Sη, Fη, l.property]
      have htsum_eq :
          (∑' l : Λ, if l.val ∈ closedBall η R then (1 : ℝ≥0∞) else 0) = Sη.card := by
        rw [tsum_eq_sum (s := Sη) (fun l hl ↦ by simp [(hSη_iff l).not.mp hl])]
        calc ∑ l ∈ Sη, (if l.val ∈ closedBall η R then (1 : ℝ≥0∞) else 0)
            = ∑ _ ∈ Sη, (1 : ℝ≥0∞) :=
              Finset.sum_congr rfl fun l hl ↦ by simp [(hSη_iff l).mp hl]
          _ = Sη.card := by simp
      have hSη_card : Sη.card ≤ (Λ ∩ closedBall η R).ncard := by
        have hinj : Function.Injective (Subtype.val : Λ → EuclideanSpace ℝ (Fin d)) :=
          Subtype.coe_injective
        rw [← Finset.card_image_of_injective Sη hinj, ← Set.ncard_coe_finset]
        refine Set.ncard_le_ncard (fun x hx ↦ ?_) (hpack η R hR0).1
        rcases Finset.mem_image.mp hx with ⟨l, hl, rfl⟩
        exact ⟨l.property, (hSη_iff l).mp hl⟩
      have hreal_bound : ((Λ ∩ closedBall η R).ncard : ℝ) ≤ C_ball * volume.real B := by
        have h2 : R + δ / 3 ≤ (1 + δ / 3) * R := by nlinarith [show 0 ≤ δ / 3 by positivity]
        calc ((Λ ∩ closedBall η R).ncard : ℝ)
            ≤ C₀ * (R + δ / 3) ^ d := (hpack η R hR0).2
          _ ≤ C₀ * ((1 + δ / 3) * R) ^ d := by gcongr
          _ = C_ball * (R ^ d * v₁) := by
              have hC_mul : C_ball * v₁ = C₀ * (1 + δ / 3) ^ d := by
                dsimp only [C_ball]; exact div_mul_cancel₀ _ hv₁.ne'
              rw [mul_pow, ← mul_assoc, ← hC_mul]; ring
          _ = C_ball * volume.real B := by rw [volume_real_closedBall_eq 0 hR0]
      calc (∑' l : Λ, if l.val ∈ closedBall η R then (1 : ℝ≥0∞) else 0)
          = (Sη.card : ℝ≥0∞) := htsum_eq
        _ ≤ ((Λ ∩ closedBall η R).ncard : ℝ≥0∞) := Nat.cast_le.mpr hSη_card
        _ = ENNReal.ofReal ((Λ ∩ closedBall η R).ncard : ℝ) := by simp
        _ ≤ ENNReal.ofReal (C_ball * volume.real B) := ENNReal.ofReal_le_ofReal hreal_bound
    calc (∑' l : Λ, if l ∈ S then 0 else ∫⁻ ξ in B, ‖𝓕 f (ξ + l.val)‖ₑ ^ 2 ∂volume)
        ≤ ∫⁻ η in (closedBall (0 : EuclideanSpace ℝ (Fin d)) K₁)ᶜ,
            ∑' l : Λ, (if l.val ∈ closedBall η R then ‖𝓕 f η‖ₑ ^ 2 else 0) ∂volume :=
          h1.trans_eq hswap
      _ ≤ ∫⁻ η in (closedBall (0 : EuclideanSpace ℝ (Fin d)) K₁)ᶜ,
            ENNReal.ofReal (C_ball * volume.real B) * ‖𝓕 f η‖ₑ ^ 2 ∂volume :=
          setLIntegral_mono_ae' measurableSet_closedBall.compl
            (ae_of_all volume fun η _ ↦ hpoint η)
      _ = ENNReal.ofReal (C_ball * volume.real B) *
            ∫⁻ η in (closedBall (0 : EuclideanSpace ℝ (Fin d)) K₁)ᶜ, ‖𝓕 f η‖ₑ ^ 2 ∂volume :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (C_ball * volume.real B) * ENNReal.ofReal thresh := by gcongr
      _ = ENNReal.ofReal (C_ball * volume.real B * thresh) :=
          (ENNReal.ofReal_mul (by positivity)).symm
      _ ≤ ENNReal.ofReal (ε' * volume.real Ω * volume.real B) := by
          refine ENNReal.ofReal_le_ofReal ?_
          dsimp only [thresh]
          have hfrac : C_ball / (C_ball + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
          calc C_ball * volume.real B * (ε' * volume.real Ω / (C_ball + 1))
              = (C_ball / (C_ball + 1)) * (ε' * volume.real Ω * volume.real B) := by ring
            _ ≤ 1 * (ε' * volume.real Ω * volume.real B) := by gcongr
            _ = ε' * volume.real Ω * volume.real B := one_mul _
  have hcombined :
      ENNReal.ofReal (volume.real Ω ^ 2 * volume.real B) ≤
        ENNReal.ofReal
          (((Λ ∩ closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + K₁)).ncard : ℝ) *
              volume.real Ω +
            ε' * volume.real Ω * volume.real B) := by
    have hvol_eq : volume Ω = ENNReal.ofReal (volume.real Ω) :=
      (ENNReal.ofReal_toReal hfin.ne).symm
    have hB_eq : volume B = ENNReal.ofReal (volume.real B) :=
      (ENNReal.ofReal_toReal hB_fin).symm
    calc ENNReal.ofReal (volume.real Ω ^ 2 * volume.real B)
        = ENNReal.ofReal (volume.real Ω ^ 2) * volume B := by
          rw [hB_eq, ENNReal.ofReal_mul (sq_nonneg _)]
      _ = ((∑ l ∈ S, ∫⁻ ξ in B, ‖𝓕 f (ξ + l.val)‖ₑ ^ 2 ∂volume) +
            ∑' l : Λ, if l ∈ S then 0 else ∫⁻ ξ in B, ‖𝓕 f (ξ + l.val)‖ₑ ^ 2 ∂volume) := by
          rw [← hint_lhs, hint_swap, hsplit]
      _ ≤ ((Λ ∩ closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + K₁)).ncard : ℝ≥0∞) *
            volume Ω +
            ENNReal.ofReal (ε' * volume.real Ω * volume.real B) :=
          add_le_add hfin_part htail_part
      _ = ENNReal.ofReal
            (((Λ ∩ closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + K₁)).ncard : ℝ) *
                volume.real Ω +
              ε' * volume.real Ω * volume.real B) := by
          rw [hvol_eq, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hreal_ineq :
      volume.real Ω ^ 2 * volume.real B ≤
        ((Λ ∩ closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + K₁)).ncard : ℝ) * volume.real Ω +
          ε' * volume.real Ω * volume.real B :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hcombined
  have hreal_ineq' : (volume.real Ω - ε') * volume.real B * volume.real Ω ≤
      ((Λ ∩ closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + K₁)).ncard : ℝ) * volume.real Ω := by
    linarith
  exact (mul_le_mul_iff_left₀ hvol_pos).mp hreal_ineq'

/-- **Landau lower density bound** for spectra of measurable sets $\Omega \subseteq \mathbb{R}^d$
of positive finite Lebesgue measure. -/
theorem spectral_ncard_closedBall_ge {d : ℕ}
    {Ω Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hmeas : MeasurableSet Ω) (hpos : 0 < volume Ω) (hfin : volume Ω < ⊤)
    (hpair : IsSpectralPair ((volume Ω)⁻¹ • volume.restrict Ω) Λ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ R : ℝ, 0 ≤ R →
      (volume.real Ω - ε) * volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) R) ≤
        ((Λ ∩ closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + K)).ncard : ℝ) := by
  by_cases hle : volume.real Ω ≤ ε
  · refine ⟨0, le_rfl, fun R _ ↦ ?_⟩
    have hnonpos :
        (volume.real Ω - ε) * volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) R) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) ENNReal.toReal_nonneg
    exact hnonpos.trans (Nat.cast_nonneg _)
  · have hε_lt : ε < volume.real Ω := lt_of_not_ge hle
    have hdiff_pos : 0 < volume.real Ω - ε := sub_pos.mpr hε_lt
    have hprob : IsProbabilityMeasure ((volume Ω)⁻¹ • volume.restrict Ω) :=
      isProbabilityMeasure_normalized_restrict hpos hfin
    obtain ⟨K₁, hK₁⟩ := spectral_ncard_closedBall_ge_large hmeas hpos hfin hpair hε
    obtain ⟨_, _, _, _, _, hpack⟩ := exists_ball_packing_of_isSpectralPair hpair
    by_cases hd : d = 0
    · subst hd
      refine ⟨(K₁ : ℝ) + 1, by positivity, fun R hR ↦ ?_⟩
      have h1 := hK₁ 1 le_rfl
      have hvol_eq : volume.real (closedBall (0 : EuclideanSpace ℝ (Fin 0)) R) =
          volume.real (closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1) := by
        rw [volume_real_closedBall_eq 0 hR, volume_real_closedBall_eq 0 zero_le_one]; simp
      have hsub : Λ ∩ closedBall (0 : EuclideanSpace ℝ (Fin 0)) (1 + K₁) ⊆
          Λ ∩ closedBall (0 : EuclideanSpace ℝ (Fin 0)) (R + ((K₁ : ℝ) + 1)) :=
        Set.inter_subset_inter_right _ (closedBall_subset_closedBall (by linarith))
      have hcard_le : (Λ ∩ closedBall (0 : EuclideanSpace ℝ (Fin 0)) (1 + K₁)).ncard ≤
          (Λ ∩ closedBall (0 : EuclideanSpace ℝ (Fin 0)) (R + ((K₁ : ℝ) + 1))).ncard :=
        Set.ncard_le_ncard hsub (hpack 0 _ (by positivity)).1
      rw [hvol_eq]
      exact h1.trans (Nat.cast_le.mpr hcard_le)
    · have hd_pos : 1 ≤ d := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hd)
      let R₁ : ℝ := max 1 (volume.real Ω / (volume.real Ω - ε))
      have hR₁_ge1 : 1 ≤ R₁ := le_max_left _ _
      have hR₁_pow : volume.real Ω / (volume.real Ω - ε) ≤ R₁ ^ d := by
        have hle_R₁ : volume.real Ω / (volume.real Ω - ε) ≤ R₁ := le_max_right _ _
        have hR₁_le_pow : R₁ ≤ R₁ ^ d := by
          calc R₁ = R₁ ^ 1 := (pow_one R₁).symm
            _ ≤ R₁ ^ d := pow_le_pow_right₀ hR₁_ge1 hd_pos
        exact hle_R₁.trans hR₁_le_pow
      refine ⟨R₁ + K₁, by positivity, fun R hR ↦ ?_⟩
      by_cases hR1 : 1 ≤ R
      · have h1 := hK₁ R hR1
        have hsub : Λ ∩ closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + K₁) ⊆
            Λ ∩ closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + (R₁ + K₁)) :=
          Set.inter_subset_inter_right _ (closedBall_subset_closedBall (by linarith))
        have hcard_le := Set.ncard_le_ncard hsub (hpack 0 _ (by positivity)).1
        exact h1.trans (Nat.cast_le.mpr hcard_le)
      · have hR_lt1 : R < 1 := lt_of_not_ge hR1
        have hv₁_pos : 0 < volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :=
          volume_real_closedBall_zero_one_pos d
        have hvol_le : volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) R) ≤
            volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
          rw [volume_real_closedBall_eq 0 hR, volume_real_closedBall_eq 0 zero_le_one,
            one_pow, one_mul]
          calc R ^ d * volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
              ≤ 1 * volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
                  gcongr; exact pow_le_one₀ hR hR_lt1.le
            _ = volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := one_mul _
        have h1 := hK₁ R₁ hR₁_ge1
        have hR₁_vol :
            volume.real Ω * volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) ≤
              (volume.real Ω - ε) *
                volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) R₁) := by
          rw [volume_real_closedBall_eq 0 zero_le_one,
            volume_real_closedBall_eq 0 (zero_le_one.trans hR₁_ge1), one_pow, one_mul]
          have hmul : volume.real Ω ≤ (volume.real Ω - ε) * R₁ ^ d := by
            calc volume.real Ω
                = (volume.real Ω - ε) * (volume.real Ω / (volume.real Ω - ε)) := by
                  field_simp [hdiff_pos.ne']
              _ ≤ (volume.real Ω - ε) * R₁ ^ d := by gcongr
          nlinarith
        have hsub : Λ ∩ closedBall (0 : EuclideanSpace ℝ (Fin d)) (R₁ + K₁) ⊆
            Λ ∩ closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + (R₁ + K₁)) :=
          Set.inter_subset_inter_right _ (closedBall_subset_closedBall (by linarith))
        have hcard_le := Set.ncard_le_ncard hsub (hpack 0 _ (by positivity)).1
        calc (volume.real Ω - ε) * volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) R)
            ≤ (volume.real Ω - ε) *
                volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by gcongr
          _ ≤ volume.real Ω * volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
                gcongr; linarith
          _ ≤ (volume.real Ω - ε) *
                volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) R₁) := hR₁_vol
          _ ≤ ((Λ ∩ closedBall (0 : EuclideanSpace ℝ (Fin d)) (R₁ + K₁)).ncard : ℝ) := h1
          _ ≤ ((Λ ∩ closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + (R₁ + K₁))).ncard : ℝ) :=
                Nat.cast_le.mpr hcard_le

/-- One-dimensional specialization of Landau's lower density bound. -/
theorem spectral_ncard_closedBall_ge_real {E Λ : Set ℝ}
    (hmeas : MeasurableSet E) (hpos : 0 < volume E) (hfin : volume E < ⊤)
    (hpair : IsSpectralPair
      ((volume ((fun t : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ t)) '' E))⁻¹ •
        volume.restrict ((fun t : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ t)) '' E))
      ((fun t : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ t)) '' Λ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ R : ℝ, 0 ≤ R →
      (volume.real E - ε) * (2 * R) ≤
        ((Λ ∩ Set.Icc (-(R + K)) (R + K)).ncard : ℝ) := by
  have himg_E : finOne '' E = finOneMeasEquiv ⁻¹' E := finOne_image_eq_preimage E
  have hmeas' : MeasurableSet (finOne '' E) := by
    rw [himg_E]; exact finOneMeasEquiv.measurableSet_preimage.mpr hmeas
  have hvol_eq : volume (finOne '' E) = volume E := by
    rw [himg_E]
    exact (volume_preserving_finOneMeasEquiv.measure_preimage_emb
      finOneMeasEquiv.measurableEmbedding) E
  have hpos' : 0 < volume (finOne '' E) := hvol_eq.symm ▸ hpos
  have hfin' : volume (finOne '' E) < ⊤ := hvol_eq.symm ▸ hfin
  obtain ⟨K, hK, hbound⟩ := spectral_ncard_closedBall_ge hmeas' hpos' hfin' hpair hε
  refine ⟨K, hK, fun R hR ↦ ?_⟩
  have hclosed_eq :
      ∀ r : ℝ, closedBall (0 : EuclideanSpace ℝ (Fin 1)) r = finOne '' Set.Icc (-r) r := by
    intro r; ext x; simp only [mem_closedBall, dist_zero_right, Set.mem_image, Set.mem_Icc]
    refine ⟨fun hx ↦ ⟨x 0, abs_le.mp ?_, finOne_ext rfl⟩, fun ⟨t, ht, htx⟩ ↦ ?_⟩
    · have hnorm_eq : ‖finOne (x 0)‖ = ‖x‖ := congrArg norm (finOne_ext rfl)
      rw [← finOne_norm (x 0), hnorm_eq]; exact hx
    · rw [← htx, finOne_norm]; exact abs_le.mpr ht
  have hvol_ball : volume.real (closedBall (0 : EuclideanSpace ℝ (Fin 1)) R) = 2 * R := by
    rw [hclosed_eq R, finOne_image_eq_preimage, measureReal_def,
      (volume_preserving_finOneMeasEquiv.measure_preimage_emb
        finOneMeasEquiv.measurableEmbedding) (Set.Icc (-R) R),
      ← measureReal_def, Real.volume_real_Icc]
    have : R - -R = 2 * R := by ring
    rw [this, max_eq_left (by linarith)]
  have hvol_real_eq : volume.real (finOne '' E) = volume.real E := by
    simp only [measureReal_def, hvol_eq]
  have hinj : Function.Injective finOne := fun a b hab ↦ by
    simpa [finOne] using congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) hab
  have hinter_eq : (finOne '' Λ) ∩ closedBall (0 : EuclideanSpace ℝ (Fin 1)) (R + K) =
      finOne '' (Λ ∩ Set.Icc (-(R + K)) (R + K)) := by
    rw [hclosed_eq (R + K), Set.image_inter hinj]
  have hncard_eq :
      ((finOne '' Λ) ∩ closedBall (0 : EuclideanSpace ℝ (Fin 1)) (R + K)).ncard =
        (Λ ∩ Set.Icc (-(R + K)) (R + K)).ncard := by
    rw [hinter_eq, Set.ncard_image_of_injective _ hinj]
  simpa [hvol_real_eq, hvol_ball, hncard_eq] using hbound R hR

end LandauDensity

end MeasureTheory
