/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.InfinitySubdiff
public import PaperLib.Optimization.VariationalAnalysis.PartialSubdiff

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Pointwise Extremum and Partial Subdifferential Calculus at Infinity

Finite-dimensional Mordukhovich subdifferential calculus at infinity on real inner product spaces,
extending `InfinitySubdiff` and `PartialSubdiff`:

1. **Pointwise max and min subdifferential rules**: finite-point and directional-at-infinity
   limiting and horizon subdifferential inclusions for `max (f₁ x) (f₂ x)` and
   `min (f₁ x) (f₂ x)`.
2. **Partial directional subdifferentials at infinity**: directional limiting and horizon
   partial subdifferential inclusions for `x ↦ F (WithLp.toLp 2 (x, yBar))` under the partial
   horizon qualification at infinity.

## Main declarations

- `VariationalAnalysis.innerLimitingSubdiff_max_subset`,
  `VariationalAnalysis.innerHorizonSubdiff_max_subset`,
  `VariationalAnalysis.innerDirInfLimitingSubdiff_max_subset`,
  `VariationalAnalysis.innerDirInfHorizonSubdiff_max_subset`,
  `VariationalAnalysis.innerLimitingSubdiff_min_subset`,
  `VariationalAnalysis.innerHorizonSubdiff_min_subset`,
  `VariationalAnalysis.innerDirInfLimitingSubdiff_min_subset`,
  `VariationalAnalysis.innerDirInfHorizonSubdiff_min_subset`.
- `VariationalAnalysis.innerDirInfLimitingSubdiff_partial_subset`,
  `VariationalAnalysis.innerDirInfHorizonSubdiff_partial_subset`.

## References

* Le Ngoc Kien, Nguyen Van Tuyen, Tran Van Nghi, *Directional Subdifferentials at Infinity and
  Its Applications*, arXiv:2510.09179 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped Topology NNReal Pointwise InnerProductSpace

namespace VariationalAnalysis

/-! ### Private Helpers -/

private lemma inv_nat_pos (k : ℕ) : (0 : ℝ) < (1 : ℝ) / ((k : ℝ) + 1) := by positivity

private lemma tendsto_inv_nat : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private lemma tendsto_nat_add_one : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
  tendsto_atTop_mono (fun k ↦ by linarith) tendsto_natCast_atTop_atTop

private lemma unit_mem_sphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E} (hv : 0 < ‖v‖) :
    ‖v‖⁻¹ • v ∈ Metric.sphere (0 : E) 1 := by
  rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hv.le),
    inv_mul_cancel₀ hv.ne']

private lemma strictMono_subseq_of_frequently {P : ℕ → Prop} (hP : ∀ N : ℕ, ∃ k ≥ N, P k) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ m, P (ψ m) := by
  choose k_step hk_ge hPk using hP
  let ψ : ℕ → ℕ := Nat.rec (k_step 0) fun _ pm ↦ k_step (pm + 1)
  refine ⟨ψ, strictMono_nat_of_lt_succ fun m ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hk_ge (ψ m + 1)), fun m ↦ ?_⟩
  cases m with
  | zero => exact hPk 0
  | succ m => exact hPk (ψ m + 1)

private lemma inv_subseq_tendsto_zero {a : ℕ → ℝ} {θ : ℕ → ℕ} (hθ : StrictMono θ)
    (ha : ∀ k : ℕ, (k : ℝ) + 1 ≤ a k) :
    Tendsto (fun k ↦ (a (θ k))⁻¹) atTop (𝓝 0) :=
  squeeze_zero
    (fun k : ℕ ↦ inv_nonneg.2 (le_trans (by positivity : (0 : ℝ) ≤ (θ k : ℝ) + 1) (ha (θ k))))
    (fun k : ℕ ↦ inv_le_of_inv_le₀ (by positivity : (0 : ℝ) < ((θ k : ℝ) + 1)⁻¹)
      (by simpa [one_div] using ha (θ k)))
    ((tendsto_inv_nat.congr fun (m : ℕ) ↦ one_div ((m : ℝ) + 1)).comp hθ.tendsto_atTop)

private lemma dirTendstoAtInf_subseq {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {x : ℕ → H} {u : H} (hdir : dirTendstoAtInf x u) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    dirTendstoAtInf (fun k ↦ x (φ k)) u :=
  ⟨hdir.1.comp hφ, hdir.2.comp hφ⟩

private lemma prodLp_sub_bounds {H : Type*} [NormedAddCommGroup H]
    (p : WithLp 2 (H × ℝ)) (x : H) (r δ : ℝ) (hδ : 0 ≤ δ)
    (h : ‖p - WithLp.toLp 2 (x, r)‖ < δ) :
    ‖p.ofLp.1 - x‖ ≤ δ ∧ |p.ofLp.2 - r| ≤ δ := by
  have hsq := WithLp.prod_norm_sq_eq_of_L2 (p - WithLp.toLp 2 (x, r))
  simp only [Real.norm_eq_abs] at hsq
  change ‖p - WithLp.toLp 2 (x, r)‖ ^ 2 = ‖p.ofLp.1 - x‖ ^ 2 + |p.ofLp.2 - r| ^ 2 at hsq
  refine ⟨le_of_sq_le_sq ?_ hδ, le_of_sq_le_sq ?_ hδ⟩ <;>
    nlinarith [sq_nonneg ‖p.ofLp.1 - x‖, sq_nonneg |p.ofLp.2 - r|,
      norm_nonneg (p - WithLp.toLp 2 (x, r))]

private lemma epigraph_max_eq_inter {H : Type*} (f₁ f₂ : H → EReal) :
    (WithLp.ofLp ⁻¹' epigraph (fun x ↦ max (f₁ x) (f₂ x)) : Set (WithLp 2 (H × ℝ))) =
      (WithLp.ofLp ⁻¹' epigraph f₁) ∩ (WithLp.ofLp ⁻¹' epigraph f₂) := by
  ext p
  simp only [mem_preimage, mem_epigraph_iff, mem_inter_iff, max_le_iff]

private lemma epigraph_min_eq_union {H : Type*} (f₁ f₂ : H → EReal) :
    (WithLp.ofLp ⁻¹' epigraph (fun x ↦ min (f₁ x) (f₂ x)) : Set (WithLp 2 (H × ℝ))) =
      (WithLp.ofLp ⁻¹' epigraph f₁) ∪ (WithLp.ofLp ⁻¹' epigraph f₂) := by
  ext p
  simp only [mem_preimage, mem_epigraph_iff, mem_union, min_le_iff]

private lemma isClosed_epigraph_prodLp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → EReal} (hf : LowerSemicontinuous f) :
    IsClosed (WithLp.ofLp ⁻¹' epigraph f : Set (WithLp 2 (H × ℝ))) := by
  have hepi : epigraph f =
      (fun q : H × ℝ ↦ (q.1, (q.2 : EReal))) ⁻¹' {q : H × EReal | f q.1 ≤ q.2} := by
    ext q; exact mem_epigraph_iff
  rw [hepi]
  exact hf.isClosed_epigraph.preimage ((continuous_fst.prodMk
    (continuous_coe_real_ereal.comp continuous_snd)).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ H ℝ).continuous)

private lemma snd_nonpos_of_mem_innerFrechetNormalCone_epigraph {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → EReal} {x v : H} {r μ : ℝ}
    (hn : WithLp.toLp 2 (v, μ) ∈ innerFrechetNormalCone
      (WithLp.ofLp ⁻¹' epigraph f) (WithLp.toLp 2 (x, r))) :
    μ ≤ 0 := by
  rw [mem_innerFrechetNormalCone_iff_exists_pos] at hn
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hball⟩ := hn.2 ε hε
  let t : ℝ := δ / 2
  have ht : 0 < t := half_pos hδ
  let y : WithLp 2 (H × ℝ) := WithLp.toLp 2 (x, r + t)
  have hy : y ∈ WithLp.ofLp ⁻¹' epigraph f := by
    change f x ≤ ((r + t : ℝ) : EReal)
    exact hn.1.trans (EReal.coe_le_coe_iff.2 (by linarith))
  have hnorm : ‖y - WithLp.toLp 2 (x, r)‖ = t := by
    rw [← sq_eq_sq₀ (norm_nonneg _) ht.le, WithLp.prod_norm_sq_eq_of_L2]
    simp [y, Real.norm_of_nonneg ht.le]
  have hineq := hball y hy (hnorm.symm ▸ half_lt_self hδ)
  rw [hnorm, WithLp.prod_inner_apply] at hineq
  have h1 : (y - WithLp.toLp 2 (x, r)).ofLp.1 = 0 := sub_self x
  have h2 : (y - WithLp.toLp 2 (x, r)).ofLp.2 = t := add_sub_cancel_left r t
  rw [h1, h2, inner_zero_right, zero_add] at hineq
  simp only [RCLike.inner_apply, conj_trivial] at hineq
  linarith [(mul_le_mul_iff_right₀ ht).1 (by linarith : t * μ ≤ t * ε)]

private lemma snd_nonpos_of_mem_innerLimitingNormalCone_epigraph {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → EReal}
    {x v : H} {r μ : ℝ}
    (hn : WithLp.toLp 2 (v, μ) ∈ innerLimitingNormalCone
      (WithLp.ofLp ⁻¹' epigraph f) (WithLp.toLp 2 (x, r))) :
    μ ≤ 0 := by
  obtain ⟨_, d', _, _, hd'_lim, hd'⟩ := mem_innerLimitingNormalCone_iff_exists_seq.1 hn
  have hd'_snd : Tendsto (fun m ↦ (d' m).ofLp.2) atTop (𝓝 μ) :=
    ((continuous_snd.comp (WithLp.prodContinuousLinearEquiv 2 ℝ H ℝ).continuous).tendsto
      (WithLp.toLp 2 (v, μ))).comp hd'_lim
  exact le_of_tendsto' hd'_snd fun m ↦ snd_nonpos_of_mem_innerFrechetNormalCone_epigraph (hd' m)

private lemma mem_innerHorizonSubdiff_iff_prodLp_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {f : H → EReal} {x v : H}
    (hf : IsLocallyLowerSemicontinuousAt f x) :
    v ∈ innerHorizonSubdiff f x ↔
      WithLp.toLp 2 (v, (0 : ℝ)) ∈ innerLimitingNormalCone
        (WithLp.ofLp ⁻¹' epigraph f) (WithLp.toLp 2 (x, (f x).toReal)) := by
  rw [mem_innerHorizonSubdiff_iff,
    ← mem_horizonSubdiff_iff_comp_fst_mem_limitingNormalCone hf]
  let e : WithLp 2 (H × ℝ) ≃L[ℝ] (H × ℝ) := WithLp.prodContinuousLinearEquiv 2 ℝ H ℝ
  have hlin : (innerSL ℝ (WithLp.toLp 2 (v, (0 : ℝ)))).comp
      (e.symm : (H × ℝ) →L[ℝ] WithLp 2 (H × ℝ)) =
      (innerSL ℝ v).comp (ContinuousLinearMap.fst ℝ H ℝ) :=
    ContinuousLinearMap.ext fun ⟨w, s⟩ ↦ by simp [e, WithLp.prod_inner_apply]
  rw [← hlin]
  change (innerSL ℝ (WithLp.toLp 2 (v, (0 : ℝ)))).comp
      (e.symm : (H × ℝ) →L[ℝ] WithLp 2 (H × ℝ)) ∈
    limitingNormalCone (epigraph f) (e (WithLp.toLp 2 (x, (f x).toReal))) ↔ _
  rw [← mem_limitingNormalCone_preimage_iff e, ← mem_innerLimitingNormalCone_iff]
  rfl

private lemma epigraph_normal_decomp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {f : H → EReal}
    (hf : LowerSemicontinuous f) (hbot : ∀ x, f x ≠ ⊥) {x v : H} {μ : ℝ}
    (hfin : f x ≠ ⊥ ∧ f x ≠ ⊤)
    (hn : WithLp.toLp 2 (v, μ) ∈ innerLimitingNormalCone
      (WithLp.ofLp ⁻¹' epigraph f) (WithLp.toLp 2 (x, (f x).toReal))) :
    μ ≤ 0 ∧
      (if 0 < -μ then v ∈ (-μ) • innerLimitingSubdiff f x
       else v ∈ innerHorizonSubdiff f x) := by
  have hμ : μ ≤ 0 := snd_nonpos_of_mem_innerLimitingNormalCone_epigraph hn
  refine ⟨hμ, ?_⟩
  split_ifs with hpos
  · have hfeq : f x = ((f x).toReal : EReal) := (EReal.coe_toReal hfin.2 hfin.1).symm
    have hsmul : (-μ)⁻¹ • WithLp.toLp 2 (v, μ) ∈ innerLimitingNormalCone
        (WithLp.ofLp ⁻¹' epigraph f) (WithLp.toLp 2 (x, (f x).toReal)) :=
      smul_mem_innerLimitingNormalCone (inv_nonneg.2 hpos.le) hn
    have hvec : (-μ)⁻¹ • WithLp.toLp 2 (v, μ) = WithLp.toLp 2 ((-μ)⁻¹ • v, (-1 : ℝ)) := by
      apply (WithLp.equiv 2 (H × ℝ)).injective
      simp only [WithLp.equiv_apply, WithLp.ofLp_smul]
      refine Prod.ext rfl ?_
      change (-μ)⁻¹ * μ = -1
      have hne : μ ≠ 0 := by linarith
      field_simp [hne]
    rw [hvec] at hsmul
    have hmem : (-μ)⁻¹ • v ∈ innerLimitingSubdiff f x :=
      (mem_innerLimitingSubdiff_iff_prodLp_mem_innerLimitingNormalCone_epigraph hfeq).2 hsmul
    exact ⟨(-μ)⁻¹ • v, hmem, smul_inv_smul₀ hpos.ne' v⟩
  · have hμ0 : μ = 0 := by linarith
    rw [hμ0] at hn
    exact (mem_innerHorizonSubdiff_iff_prodLp_zero
      (hf.isLocallyLowerSemicontinuousAt (hbot x) hfin.2)).2 hn

private lemma unbounded_subseq_norm_inf {H : Type*} [NormedAddCommGroup H] {v : ℕ → H}
    (hunb : ¬ ∃ C : ℝ, ∀ n, ‖v n‖ ≤ C) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ k : ℕ, (k : ℝ) + 1 ≤ ‖v (ψ k)‖ := by
  have htail : ∀ (N : ℕ) (C : ℝ), ∃ n ≥ N, C ≤ ‖v n‖ := fun N C ↦ by
    by_contra h; push Not at h
    let M : ℝ := (Finset.range (N + 1)).sup'
      ⟨0, Finset.mem_range.2 (Nat.zero_lt_succ N)⟩ (fun i ↦ ‖v i‖)
    refine hunb ⟨max C M, fun n ↦ ?_⟩
    by_cases hn : n < N + 1
    · exact le_max_of_le_right (Finset.le_sup' (fun i ↦ ‖v i‖) (Finset.mem_range.2 hn))
    · exact le_max_of_le_left (h n (by omega)).le
  choose next hnext_ge hnext_norm using fun (k : ℕ) (prev : ℕ) ↦ htail (prev + 1) ((k : ℝ) + 1)
  let ψ : ℕ → ℕ := Nat.rec (Classical.choose (htail 0 1)) fun k pk ↦ next (k + 1) pk
  refine ⟨ψ, strictMono_nat_of_lt_succ fun k ↦ Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
    (hnext_ge (k + 1) (ψ k)), fun k ↦ ?_⟩
  cases k with
  | zero => simpa [ψ] using (Classical.choose_spec (htail 0 1)).2
  | succ k => simpa [ψ] using hnext_norm (k + 1) (ψ k)

private lemma dirInf_epigraph_normal_approx {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : H → EReal} {u w : H} {c : ℝ} {x : ℕ → H} {r : ℕ → ℝ} {v : ℕ → H} {μ : ℕ → ℝ}
    (hdir : dirTendstoAtInf x u)
    (hn : ∀ k, WithLp.toLp 2 (v k, μ k) ∈ innerLimitingNormalCone
      (WithLp.ofLp ⁻¹' epigraph f) (WithLp.toLp 2 (x k, r k)))
    (hv : Tendsto v atTop (𝓝 w)) (hμ : Tendsto μ atTop (𝓝 c)) :
    ∃ (z : ℕ → H) (s : ℕ → ℝ) (v' : ℕ → H) (μ' : ℕ → ℝ),
      dirTendstoAtInf z u ∧
      (∀ k, WithLp.toLp 2 (v' k, μ' k) ∈ innerFrechetNormalCone
        (WithLp.ofLp ⁻¹' epigraph f) (WithLp.toLp 2 (z k, s k))) ∧
      Tendsto v' atTop (𝓝 w) ∧ Tendsto μ' atTop (𝓝 c) := by
  have hstep : ∀ k : ℕ, ∃ (z : H) (s : ℝ) (v' : H) (μ' : ℝ),
      WithLp.toLp 2 (v', μ') ∈ innerFrechetNormalCone
        (WithLp.ofLp ⁻¹' epigraph f) (WithLp.toLp 2 (z, s)) ∧
      ‖z - x k‖ ≤ (1 : ℝ) / ((k : ℝ) + 1) ∧
      ‖v' - v k‖ ≤ (1 : ℝ) / ((k : ℝ) + 1) ∧
      |μ' - μ k| ≤ (1 : ℝ) / ((k : ℝ) + 1) := fun k ↦ by
    obtain ⟨p', w', _, hp'_lim, hw'_lim, hw'⟩ :=
      mem_innerLimitingNormalCone_iff_exists_seq.1 (hn k)
    obtain ⟨m, hm1, hm2⟩ :=
      ((hp'_lim.eventually (Metric.ball_mem_nhds _ (inv_nat_pos k))).and
        (hw'_lim.eventually (Metric.ball_mem_nhds _ (inv_nat_pos k)))).exists
    have hb1 := prodLp_sub_bounds (p' m) (x k) (r k) _ (inv_nat_pos k).le
      (by simpa [dist_eq_norm] using Metric.mem_ball.1 hm1)
    have hb2 := prodLp_sub_bounds (w' m) (v k) (μ k) _ (inv_nat_pos k).le
      (by simpa [dist_eq_norm] using Metric.mem_ball.1 hm2)
    exact ⟨(p' m).ofLp.1, (p' m).ofLp.2, (w' m).ofLp.1, (w' m).ofLp.2,
      hw' m, hb1.1, hb2.1, hb2.2⟩
  choose z s v' μ' hw' hzx hvv hμμ using hstep
  refine ⟨z, s, v', μ',
    dirTendstoAtInf_of_sub_tendsto_zero hdir
      (squeeze_zero (fun _ ↦ norm_nonneg _) hzx tendsto_inv_nat), hw', ?_, ?_⟩
  · have h0 : Tendsto (fun k ↦ v' k - v k) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.2
        (squeeze_zero (fun _ ↦ norm_nonneg _) hvv tendsto_inv_nat)
    simpa using h0.add hv
  · have h0 : Tendsto (fun k ↦ μ' k - μ k) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.2
        (squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ by simpa using hμμ k) tendsto_inv_nat)
    simpa using h0.add hμ

/-! ### Pointwise Max and Min Subdifferential Rules -/

section MaxMinCalculus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

private lemma epigraph_max_normal_inter_subset
    {f₁ f₂ : H → EReal} (hf₁ : LowerSemicontinuous f₁) (hf₂ : LowerSemicontinuous f₂)
    {x : H} {r : ℝ}
    (hqual : ∀ w : H,
      WithLp.toLp 2 (w, (0 : ℝ)) ∈ innerLimitingNormalCone
        (WithLp.ofLp ⁻¹' epigraph f₁) (WithLp.toLp 2 (x, r)) →
      WithLp.toLp 2 (-w, (0 : ℝ)) ∈ innerLimitingNormalCone
        (WithLp.ofLp ⁻¹' epigraph f₂) (WithLp.toLp 2 (x, r)) → w = 0) :
    innerLimitingNormalCone
        (WithLp.ofLp ⁻¹' epigraph (fun z ↦ max (f₁ z) (f₂ z))) (WithLp.toLp 2 (x, r)) ⊆
      innerLimitingNormalCone (WithLp.ofLp ⁻¹' epigraph f₁) (WithLp.toLp 2 (x, r)) +
        innerLimitingNormalCone (WithLp.ofLp ⁻¹' epigraph f₂) (WithLp.toLp 2 (x, r)) := by
  rw [epigraph_max_eq_inter]
  refine innerLimitingNormalCone_inter_subset
    ⟨1, zero_lt_one, (isClosed_epigraph_prodLp hf₁).inter Metric.isClosed_closedBall⟩
    ⟨1, zero_lt_one, (isClosed_epigraph_prodLp hf₂).inter Metric.isClosed_closedBall⟩ ?_
  rintro p ⟨hp₁, hp₂⟩
  rw [Set.mem_neg] at hp₂
  have hμ₁ : p.ofLp.2 ≤ 0 := snd_nonpos_of_mem_innerLimitingNormalCone_epigraph hp₁
  have hμ₂ : -p.ofLp.2 ≤ 0 := snd_nonpos_of_mem_innerLimitingNormalCone_epigraph hp₂
  have hμ0 : p.ofLp.2 = 0 := by linarith
  have hw0 := hqual p.ofLp.1
    (by convert hp₁ using 1; apply (WithLp.equiv 2 (H × ℝ)).injective; exact Prod.ext rfl hμ0.symm)
    (by convert hp₂ using 1; apply (WithLp.equiv 2 (H × ℝ)).injective
        exact Prod.ext rfl (by change (0 : ℝ) = -p.ofLp.2; linarith))
  rw [mem_singleton_iff]
  apply (WithLp.equiv 2 (H × ℝ)).injective
  exact Prod.ext hw0 hμ0

private lemma epigraph_max_active_split
    {f₁ f₂ : H → EReal} (hf₁ : LowerSemicontinuous f₁) (hf₂ : LowerSemicontinuous f₂)
    (hbot₁ : ∀ x, f₁ x ≠ ⊥) (hbot₂ : ∀ x, f₂ x ≠ ⊥)
    {xBar : H} (heq : f₁ xBar = f₂ xBar)
    (hqual : innerHorizonSubdiff f₁ xBar ∩ (-innerHorizonSubdiff f₂ xBar) ⊆ {0})
    {ξ : H} {c : ℝ} (hfin : max (f₁ xBar) (f₂ xBar) ≠ ⊥ ∧ max (f₁ xBar) (f₂ xBar) ≠ ⊤)
    (hnorm : WithLp.toLp 2 (ξ, c) ∈
      innerLimitingNormalCone (WithLp.ofLp ⁻¹' epigraph (fun x ↦ max (f₁ x) (f₂ x)))
        (WithLp.toLp 2 (xBar, (max (f₁ xBar) (f₂ xBar)).toReal))) :
    ∃ (p₁ : WithLp 2 (H × ℝ)),
      p₁ ∈ innerLimitingNormalCone (WithLp.ofLp ⁻¹' epigraph f₁)
        (WithLp.toLp 2 (xBar, (f₁ xBar).toReal)) ∧
      ∃ (p₂ : WithLp 2 (H × ℝ)),
        p₂ ∈ innerLimitingNormalCone (WithLp.ofLp ⁻¹' epigraph f₂)
          (WithLp.toLp 2 (xBar, (f₂ xBar).toReal)) ∧
        p₁ + p₂ = WithLp.toLp 2 (ξ, c) := by
  have hfin₁ : f₁ xBar ≠ ⊥ ∧ f₁ xBar ≠ ⊤ :=
    ⟨hbot₁ xBar, fun htop ↦ hfin.2 (by rw [htop, max_eq_left le_top])⟩
  have hfin₂ : f₂ xBar ≠ ⊥ ∧ f₂ xBar ≠ ⊤ := ⟨hbot₂ xBar, heq ▸ hfin₁.2⟩
  set r : ℝ := (max (f₁ xBar) (f₂ xBar)).toReal
  have hr₁ : (f₁ xBar).toReal = r := by simp only [r, heq, max_self]
  have hr₂ : (f₂ xBar).toReal = r := by simp only [r, heq, max_self]
  rw [hr₁, hr₂]
  refine epigraph_max_normal_inter_subset hf₁ hf₂ (fun w hw₁ hw₂ ↦ ?_) hnorm
  rw [← hr₁] at hw₁; rw [← hr₂] at hw₂
  exact mem_singleton_iff.1 (hqual
    ⟨(mem_innerHorizonSubdiff_iff_prodLp_zero
        (hf₁.isLocallyLowerSemicontinuousAt hfin₁.1 hfin₁.2)).2 hw₁,
     by simpa using (mem_innerHorizonSubdiff_iff_prodLp_zero
        (hf₂.isLocallyLowerSemicontinuousAt hfin₂.1 hfin₂.2)).2 hw₂⟩)

/-- **Finite-point limiting subdifferential rule for pointwise maximum** at an active point
`f₁ xBar = f₂ xBar`. -/
theorem innerLimitingSubdiff_max_subset
    {f₁ f₂ : H → EReal} (hf₁ : LowerSemicontinuous f₁) (hf₂ : LowerSemicontinuous f₂)
    (hbot₁ : ∀ x, f₁ x ≠ ⊥) (hbot₂ : ∀ x, f₂ x ≠ ⊥)
    {xBar : H} (heq : f₁ xBar = f₂ xBar)
    (hqual : innerHorizonSubdiff f₁ xBar ∩ (-innerHorizonSubdiff f₂ xBar) ⊆ {0}) :
    innerLimitingSubdiff (fun x ↦ max (f₁ x) (f₂ x)) xBar ⊆
      {ξ : H | ∃ (lam₁ lam₂ : ℝ) (v₁ v₂ : H),
        0 ≤ lam₁ ∧ 0 ≤ lam₂ ∧ lam₁ + lam₂ = 1 ∧
        (if 0 < lam₁ then v₁ ∈ lam₁ • innerLimitingSubdiff f₁ xBar
         else v₁ ∈ innerHorizonSubdiff f₁ xBar) ∧
        (if 0 < lam₂ then v₂ ∈ lam₂ • innerLimitingSubdiff f₂ xBar
         else v₂ ∈ innerHorizonSubdiff f₂ xBar) ∧
        ξ = v₁ + v₂} := by
  intro ξ hξ
  have hfin : max (f₁ xBar) (f₂ xBar) ≠ ⊥ ∧ max (f₁ xBar) (f₂ xBar) ≠ ⊤ := ⟨hξ.1, hξ.2.1⟩
  have hfin₁ : f₁ xBar ≠ ⊥ ∧ f₁ xBar ≠ ⊤ :=
    ⟨hbot₁ xBar, fun htop ↦ hfin.2 (by rw [htop, max_eq_left le_top])⟩
  obtain ⟨p₁, hp₁, p₂, hp₂, hp_eq⟩ := epigraph_max_active_split hf₁ hf₂ hbot₁ hbot₂ heq hqual hfin
    ((mem_innerLimitingSubdiff_iff_prodLp_mem_innerLimitingNormalCone_epigraph
      (f := fun x ↦ max (f₁ x) (f₂ x)) (EReal.coe_toReal hfin.2 hfin.1).symm).1 hξ)
  obtain ⟨hμ₁, hd₁⟩ := epigraph_normal_decomp hf₁ hbot₁ hfin₁ hp₁
  obtain ⟨hμ₂, hd₂⟩ := epigraph_normal_decomp hf₂ hbot₂ ⟨hbot₂ xBar, heq ▸ hfin₁.2⟩ hp₂
  have hsum_snd : p₁.ofLp.2 + p₂.ofLp.2 = -1 := congrArg (fun p ↦ p.ofLp.2) hp_eq
  exact ⟨-p₁.ofLp.2, -p₂.ofLp.2, p₁.ofLp.1, p₂.ofLp.1, neg_nonneg.2 hμ₁, neg_nonneg.2 hμ₂,
    by linarith, hd₁, hd₂, (congrArg (fun p ↦ p.ofLp.1) hp_eq).symm⟩

/-- **Finite-point horizon subdifferential rule for pointwise maximum** at an active point
`f₁ xBar = f₂ xBar`. -/
theorem innerHorizonSubdiff_max_subset
    {f₁ f₂ : H → EReal} (hf₁ : LowerSemicontinuous f₁) (hf₂ : LowerSemicontinuous f₂)
    (hbot₁ : ∀ x, f₁ x ≠ ⊥) (hbot₂ : ∀ x, f₂ x ≠ ⊥)
    {xBar : H} (heq : f₁ xBar = f₂ xBar)
    (hqual : innerHorizonSubdiff f₁ xBar ∩ (-innerHorizonSubdiff f₂ xBar) ⊆ {0}) :
    innerHorizonSubdiff (fun x ↦ max (f₁ x) (f₂ x)) xBar ⊆
      innerHorizonSubdiff f₁ xBar + innerHorizonSubdiff f₂ xBar := by
  intro ξ hξ
  have hfin : max (f₁ xBar) (f₂ xBar) ≠ ⊥ ∧ max (f₁ xBar) (f₂ xBar) ≠ ⊤ := ⟨hξ.1, hξ.2.1⟩
  have hfin₁ : f₁ xBar ≠ ⊥ ∧ f₁ xBar ≠ ⊤ :=
    ⟨hbot₁ xBar, fun htop ↦ hfin.2 (by rw [htop, max_eq_left le_top])⟩
  have hlsc_max : LowerSemicontinuous (fun x ↦ max (f₁ x) (f₂ x)) := by convert hf₁.sup hf₂
  obtain ⟨p₁, hp₁, p₂, hp₂, hp_eq⟩ := epigraph_max_active_split hf₁ hf₂ hbot₁ hbot₂ heq hqual hfin
    ((mem_innerHorizonSubdiff_iff_prodLp_zero
      (hlsc_max.isLocallyLowerSemicontinuousAt hfin.1 hfin.2)).1 hξ)
  have hμ₁ : p₁.ofLp.2 ≤ 0 := snd_nonpos_of_mem_innerLimitingNormalCone_epigraph hp₁
  have hμ₂ : p₂.ofLp.2 ≤ 0 := snd_nonpos_of_mem_innerLimitingNormalCone_epigraph hp₂
  have hsum_snd : p₁.ofLp.2 + p₂.ofLp.2 = 0 := congrArg (fun p ↦ p.ofLp.2) hp_eq
  have hμ₁0 : p₁.ofLp.2 = 0 := by linarith
  have hμ₂0 : p₂.ofLp.2 = 0 := by linarith
  refine ⟨p₁.ofLp.1, (mem_innerHorizonSubdiff_iff_prodLp_zero
      (hf₁.isLocallyLowerSemicontinuousAt hfin₁.1 hfin₁.2)).2 ?_,
    p₂.ofLp.1, (mem_innerHorizonSubdiff_iff_prodLp_zero
      (hf₂.isLocallyLowerSemicontinuousAt (hbot₂ xBar) (heq ▸ hfin₁.2))).2 ?_,
    congrArg (fun p ↦ p.ofLp.1) hp_eq⟩
  · convert hp₁ using 1; apply (WithLp.equiv 2 (H × ℝ)).injective; exact Prod.ext rfl hμ₁0.symm
  · convert hp₂ using 1; apply (WithLp.equiv 2 (H × ℝ)).injective; exact Prod.ext rfl hμ₂0.symm

private lemma dirInf_epigraph_normal_horizon_mem
    {f : H → EReal} {u w : H} {x : ℕ → H} {r : ℕ → ℝ} {v : ℕ → H} {μ : ℕ → ℝ}
    (hbot : ∀ z, f z ≠ ⊥) (hdir : dirTendstoAtInf x u)
    (hn : ∀ k, WithLp.toLp 2 (v k, μ k) ∈ innerLimitingNormalCone
      (WithLp.ofLp ⁻¹' epigraph f) (WithLp.toLp 2 (x k, r k)))
    (hv : Tendsto v atTop (𝓝 w)) (hμ : Tendsto μ atTop (𝓝 0)) :
    w ∈ innerDirInfHorizonSubdiff f u := by
  obtain ⟨z, s, v', μ', hz_dir, hw', hv', hμ'⟩ :=
    dirInf_epigraph_normal_approx hdir hn hv hμ
  exact ⟨z, s, v', μ', fun k ↦ ⟨hbot (z k), (hw' k).1⟩, hz_dir, hw', hv', hμ'⟩

private lemma dirInf_epigraph_normal_decomp
    {f : H → EReal} {u v : H} {μ : ℝ} {x : ℕ → H} {r : ℕ → ℝ}
    {vk : ℕ → H} {μk : ℕ → ℝ}
    (hbot : ∀ z, f z ≠ ⊥) (hdir : dirTendstoAtInf x u)
    (hn : ∀ k, WithLp.toLp 2 (vk k, μk k) ∈ innerLimitingNormalCone
      (WithLp.ofLp ⁻¹' epigraph f) (WithLp.toLp 2 (x k, r k)))
    (hv : Tendsto vk atTop (𝓝 v)) (hμ : Tendsto μk atTop (𝓝 μ)) :
    μ ≤ 0 ∧
      (if 0 < -μ then v ∈ (-μ) • innerDirInfLimitingSubdiff f u
       else v ∈ innerDirInfHorizonSubdiff f u) := by
  have hμ_le : μ ≤ 0 := le_of_tendsto' hμ fun k ↦
    snd_nonpos_of_mem_innerLimitingNormalCone_epigraph (hn k)
  refine ⟨hμ_le, ?_⟩
  split_ifs with hpos
  · obtain ⟨z, s, v', μ', hz_dir, hw', hv'_lim, hμ'_lim⟩ :=
      dirInf_epigraph_normal_approx hdir hn hv hμ
    have hmem : (-μ)⁻¹ • v ∈ innerDirInfLimitingSubdiff f u := by
      refine ⟨z, s, fun k ↦ (-μ)⁻¹ • v' k, fun k ↦ (-μ)⁻¹ * μ' k,
        fun k ↦ ⟨hbot (z k), (hw' k).1⟩, hz_dir, fun k ↦ ?_,
        hv'_lim.const_smul (-μ)⁻¹, ?_⟩
      · convert smul_mem_innerFrechetNormalCone (inv_nonneg.2 hpos.le) (hw' k) using 1
        exact (WithLp.equiv 2 (H × ℝ)).injective (Prod.ext rfl rfl)
      · have h := hμ'_lim.const_mul (-μ)⁻¹
        have hne : μ ≠ 0 := by linarith
        have heq : (-μ)⁻¹ * μ = -1 := by field_simp [hne]
        rwa [heq] at h
    exact ⟨(-μ)⁻¹ • v, hmem, smul_inv_smul₀ hpos.ne' v⟩
  · have hμ0 : μ = 0 := by linarith
    rw [hμ0] at hμ
    exact dirInf_epigraph_normal_horizon_mem hbot hdir hn hv hμ

private lemma dirInf_max_epigraph_split
    {f₁ f₂ : H → EReal} (hf₁ : LowerSemicontinuous f₁) (hf₂ : LowerSemicontinuous f₂)
    (hbot₁ : ∀ x, f₁ x ≠ ⊥) (hbot₂ : ∀ x, f₂ x ≠ ⊥)
    {u ξ : H} {c : ℝ}
    (hqual : innerDirInfHorizonSubdiff f₁ u ∩ (-innerDirInfHorizonSubdiff f₂ u) ⊆ {0})
    {x : ℕ → H} {v : ℕ → H} {μ : ℕ → ℝ}
    (hdir : dirTendstoAtInf x u)
    (hn : ∀ k, WithLp.toLp 2 (v k, μ k) ∈ innerLimitingNormalCone
      (WithLp.ofLp ⁻¹' epigraph (fun z ↦ max (f₁ z) (f₂ z)))
      (WithLp.toLp 2 (x k, ((fun z ↦ max (f₁ z) (f₂ z)) (x k)).toReal)))
    (hv : Tendsto v atTop (𝓝 ξ)) (hμ : Tendsto μ atTop (𝓝 c)) :
    ∃ (v₁ v₂ : H) (μ₁ μ₂ : ℝ),
      μ₁ ≤ 0 ∧ μ₂ ≤ 0 ∧ μ₁ + μ₂ = c ∧ v₁ + v₂ = ξ ∧
      (if 0 < -μ₁ then v₁ ∈ (-μ₁) • innerDirInfLimitingSubdiff f₁ u
       else v₁ ∈ innerDirInfHorizonSubdiff f₁ u) ∧
      (if 0 < -μ₂ then v₂ ∈ (-μ₂) • innerDirInfLimitingSubdiff f₂ u
       else v₂ ∈ innerDirInfHorizonSubdiff f₂ u) := by
  let r : ℕ → ℝ := fun k ↦ ((fun z ↦ max (f₁ z) (f₂ z)) (x k)).toReal
  have hqual_ev : ∀ᶠ k in atTop,
      ∀ w : H,
        WithLp.toLp 2 (w, (0 : ℝ)) ∈ innerLimitingNormalCone
          (WithLp.ofLp ⁻¹' epigraph f₁) (WithLp.toLp 2 (x k, r k)) →
        WithLp.toLp 2 (-w, (0 : ℝ)) ∈ innerLimitingNormalCone
          (WithLp.ofLp ⁻¹' epigraph f₂) (WithLp.toLp 2 (x k, r k)) → w = 0 := by
    by_contra hnot
    rw [not_eventually] at hnot
    have hex : ∀ m : ℕ, ∃ k ≥ m, ∃ w : H, w ≠ 0 ∧
        WithLp.toLp 2 (w, (0 : ℝ)) ∈ innerLimitingNormalCone
          (WithLp.ofLp ⁻¹' epigraph f₁) (WithLp.toLp 2 (x k, r k)) ∧
        WithLp.toLp 2 (-w, (0 : ℝ)) ∈ innerLimitingNormalCone
          (WithLp.ofLp ⁻¹' epigraph f₂) (WithLp.toLp 2 (x k, r k)) := fun m ↦ by
      obtain ⟨k, hk, hkm⟩ := (hnot.and_eventually (eventually_ge_atTop m)).exists
      simp only [not_forall] at hk
      obtain ⟨w, hw1, hw2, hw0⟩ := hk
      exact ⟨k, hkm, w, hw0, hw1, hw2⟩
    choose k_step hk_ge w hw0 hw1 hw2 using hex
    let ψ : ℕ → ℕ := Nat.rec (k_step 0) fun _ pm ↦ k_step (pm + 1)
    have hψ : StrictMono ψ := strictMono_nat_of_lt_succ fun m ↦
      Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hk_ge (ψ m + 1))
    let idx : ℕ → ℕ := fun m ↦ match m with | 0 => 0 | m + 1 => ψ m + 1
    let w' : ℕ → H := fun m ↦ (‖w (idx m)‖)⁻¹ • w (idx m)
    have hw'_sph : ∀ m, w' m ∈ Metric.sphere (0 : H) 1 := fun m ↦ by
      have hpos : 0 < ‖w (idx m)‖ := norm_pos_iff.2 (hw0 (idx m))
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hpos.le),
        inv_mul_cancel₀ hpos.ne']
    obtain ⟨wBar, hwBar_sph, θ, hθ, hwBar_lim⟩ :=
      (isCompact_sphere (0 : H) 1).tendsto_subseq hw'_sph
    have hdir_sub : dirTendstoAtInf (fun m ↦ x (ψ (θ m))) u :=
      ⟨(hdir.1.comp hψ.tendsto_atTop).comp hθ.tendsto_atTop,
       (hdir.2.comp hψ.tendsto_atTop).comp hθ.tendsto_atTop⟩
    have hψ_idx : ∀ m, ψ m = k_step (idx m) := fun m ↦ by cases m <;> rfl
    have hwBar₁ : wBar ∈ innerDirInfHorizonSubdiff f₁ u := by
      refine dirInf_epigraph_normal_horizon_mem (r := fun m ↦ r (ψ (θ m))) hbot₁ hdir_sub
        (fun m ↦ ?_) hwBar_lim tendsto_const_nhds
      have hpos : 0 < ‖w (idx (θ m))‖ := norm_pos_iff.2 (hw0 (idx (θ m)))
      have hsmul := smul_mem_innerLimitingNormalCone (inv_nonneg.2 hpos.le) (hw1 (idx (θ m)))
      rw [← hψ_idx (θ m)] at hsmul
      convert hsmul using 1; exact (WithLp.equiv 2 (H × ℝ)).injective (Prod.ext rfl (by simp))
    have hwBar₂ : -wBar ∈ innerDirInfHorizonSubdiff f₂ u := by
      refine dirInf_epigraph_normal_horizon_mem (r := fun m ↦ r (ψ (θ m))) hbot₂ hdir_sub
        (fun m ↦ ?_) hwBar_lim.neg tendsto_const_nhds
      have hpos : 0 < ‖w (idx (θ m))‖ := norm_pos_iff.2 (hw0 (idx (θ m)))
      have hsmul := smul_mem_innerLimitingNormalCone (inv_nonneg.2 hpos.le) (hw2 (idx (θ m)))
      rw [← hψ_idx (θ m)] at hsmul
      convert hsmul using 1; apply (WithLp.equiv 2 (H × ℝ)).injective
      refine Prod.ext ?_ (by simp)
      change -w' (θ m) = (‖w (idx (θ m))‖)⁻¹ • (-w (idx (θ m))); dsimp [w']; rw [smul_neg]
    have hw0' : wBar = 0 := mem_singleton_iff.1 (hqual ⟨hwBar₁, by simpa using hwBar₂⟩)
    have h1 : ‖wBar‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hwBar_sph
    rw [hw0', norm_zero] at h1; norm_num at h1
  obtain ⟨N, hN⟩ := eventually_atTop.1 hqual_ev
  have hex_split : ∀ m : ℕ, ∃ (p₁ p₂ : WithLp 2 (H × ℝ)),
      p₁ ∈ innerLimitingNormalCone (WithLp.ofLp ⁻¹' epigraph f₁)
        (WithLp.toLp 2 (x (m + N), r (m + N))) ∧
      p₂ ∈ innerLimitingNormalCone (WithLp.ofLp ⁻¹' epigraph f₂)
        (WithLp.toLp 2 (x (m + N), r (m + N))) ∧
      p₁ + p₂ = WithLp.toLp 2 (v (m + N), μ (m + N)) := fun m ↦ by
    obtain ⟨p₁, hp₁, p₂, hp₂, hp_eq⟩ :=
      epigraph_max_normal_inter_subset hf₁ hf₂ (hN (m + N) (Nat.le_add_left N m)) (hn (m + N))
    exact ⟨p₁, p₂, hp₁, hp₂, hp_eq⟩
  choose p₁ p₂ hp₁ hp₂ hp_eq using hex_split
  let v₁k : ℕ → H := fun m ↦ (p₁ m).ofLp.1
  let v₂k : ℕ → H := fun m ↦ (p₂ m).ofLp.1
  let μ₁k : ℕ → ℝ := fun m ↦ (p₁ m).ofLp.2
  let μ₂k : ℕ → ℝ := fun m ↦ (p₂ m).ofLp.2
  have hv_sum : Tendsto (fun m ↦ v₁k m + v₂k m) atTop (𝓝 ξ) :=
    (hv.comp (tendsto_add_atTop_nat N)).congr fun m ↦
      (congrArg (fun p : WithLp 2 (H × ℝ) ↦ p.ofLp.1) (hp_eq m)).symm
  have hμ_sum : Tendsto (fun m ↦ μ₁k m + μ₂k m) atTop (𝓝 c) :=
    (hμ.comp (tendsto_add_atTop_nat N)).congr fun m ↦
      (congrArg (fun p : WithLp 2 (H × ℝ) ↦ p.ofLp.2) (hp_eq m)).symm
  have hμ₁_nonpos : ∀ m, μ₁k m ≤ 0 := fun m ↦
    snd_nonpos_of_mem_innerLimitingNormalCone_epigraph (hp₁ m)
  have hμ₂_nonpos : ∀ m, μ₂k m ≤ 0 := fun m ↦
    snd_nonpos_of_mem_innerLimitingNormalCone_epigraph (hp₂ m)
  obtain ⟨Mμ, hMμ⟩ := (tendsto_iff_dist_tendsto_zero.1 hμ_sum).bddAbove_range
  have hμ₁_bdd : ∀ m, |μ₁k m| ≤ |c| + max Mμ 0 := fun m ↦ by
    have h1 : dist (μ₁k m + μ₂k m) c ≤ max Mμ 0 := (hMμ ⟨m, rfl⟩).trans (le_max_left _ _)
    rw [Real.dist_eq, abs_le] at h1
    rw [abs_of_nonpos (hμ₁_nonpos m)]
    linarith [hμ₂_nonpos m, neg_abs_le c]
  have hv₁_bdd : ∃ C : ℝ, ∀ m, ‖v₁k m‖ ≤ C := by
    by_contra hunb
    obtain ⟨ψ, hψ, hψ_norm⟩ := unbounded_subseq_norm_inf hunb
    let s : ℕ → H := fun k ↦ (‖v₁k (ψ k)‖)⁻¹ • v₁k (ψ k)
    have hs_sph : ∀ k, s k ∈ Metric.sphere (0 : H) 1 := fun k ↦ by
      have hpos : 0 < ‖v₁k (ψ k)‖ := lt_of_lt_of_le (by positivity) (hψ_norm k)
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hpos.le),
        inv_mul_cancel₀ hpos.ne']
    obtain ⟨wBar, hwBar_sph, θ, hθ, hwBar_lim⟩ := (isCompact_sphere (0 : H) 1).tendsto_subseq hs_sph
    have hinv_lim : Tendsto (fun k ↦ (‖v₁k (ψ (θ k))‖)⁻¹) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ inv_nonneg.2 (norm_nonneg _)) (fun k ↦
        inv_le_of_inv_le₀ (by positivity : (0 : ℝ) < ((θ k : ℝ) + 1)⁻¹)
          (by simpa [one_div] using hψ_norm (θ k)))
        ((tendsto_inv_nat.congr fun (m : ℕ) ↦ one_div ((m : ℝ) + 1)).comp hθ.tendsto_atTop)
    have hv₂_lim : Tendsto (fun k ↦ (‖v₁k (ψ (θ k))‖)⁻¹ • v₂k (ψ (θ k))) atTop (𝓝 (-wBar)) := by
      have heq : (fun k ↦ (‖v₁k (ψ (θ k))‖)⁻¹ • v₂k (ψ (θ k))) =
          fun k ↦ (‖v₁k (ψ (θ k))‖)⁻¹ • (v₁k (ψ (θ k)) + v₂k (ψ (θ k))) - s (θ k) := by
        ext k; dsimp [s]; rw [smul_add]; abel
      rw [heq]; simpa [zero_smul, zero_sub] using
        (hinv_lim.smul ((hv_sum.comp hψ.tendsto_atTop).comp hθ.tendsto_atTop)).sub hwBar_lim
    have hμ₁_s_lim : Tendsto (fun k ↦ (‖v₁k (ψ (θ k))‖)⁻¹ * μ₁k (ψ (θ k))) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        (by simpa [zero_mul] using hinv_lim.mul_const (|c| + max Mμ 0)))
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.2 (norm_nonneg _))]
      exact mul_le_mul_of_nonneg_left (hμ₁_bdd _) (inv_nonneg.2 (norm_nonneg _))
    have hμ₂_s_lim : Tendsto (fun k ↦ (‖v₁k (ψ (θ k))‖)⁻¹ * μ₂k (ψ (θ k))) atTop (𝓝 0) := by
      have heq : (fun k ↦ (‖v₁k (ψ (θ k))‖)⁻¹ * μ₂k (ψ (θ k))) =
          fun k ↦ (‖v₁k (ψ (θ k))‖)⁻¹ * (μ₁k (ψ (θ k)) + μ₂k (ψ (θ k))) -
            (‖v₁k (ψ (θ k))‖)⁻¹ * μ₁k (ψ (θ k)) := by ext k; ring
      rw [heq]; simpa using
        (hinv_lim.mul ((hμ_sum.comp hψ.tendsto_atTop).comp hθ.tendsto_atTop)).sub hμ₁_s_lim
    have hx_sub : dirTendstoAtInf (fun k ↦ x (ψ (θ k) + N)) u :=
      ⟨(hdir.1.comp ((tendsto_add_atTop_nat N).comp hψ.tendsto_atTop)).comp hθ.tendsto_atTop,
       (hdir.2.comp ((tendsto_add_atTop_nat N).comp hψ.tendsto_atTop)).comp hθ.tendsto_atTop⟩
    have hwBar₁ : wBar ∈ innerDirInfHorizonSubdiff f₁ u := by
      refine dirInf_epigraph_normal_horizon_mem (r := fun k ↦ r (ψ (θ k) + N)) hbot₁ hx_sub
        (fun k ↦ ?_) hwBar_lim hμ₁_s_lim
      have hpos : 0 < ‖v₁k (ψ (θ k))‖ := lt_of_lt_of_le (by positivity) (hψ_norm (θ k))
      convert smul_mem_innerLimitingNormalCone (inv_nonneg.2 hpos.le) (hp₁ (ψ (θ k))) using 1
      exact (WithLp.equiv 2 (H × ℝ)).injective (Prod.ext rfl rfl)
    have hwBar₂ : -wBar ∈ innerDirInfHorizonSubdiff f₂ u := by
      refine dirInf_epigraph_normal_horizon_mem (r := fun k ↦ r (ψ (θ k) + N)) hbot₂ hx_sub
        (fun k ↦ ?_) hv₂_lim hμ₂_s_lim
      have hpos : 0 < ‖v₁k (ψ (θ k))‖ := lt_of_lt_of_le (by positivity) (hψ_norm (θ k))
      convert smul_mem_innerLimitingNormalCone (inv_nonneg.2 hpos.le) (hp₂ (ψ (θ k))) using 1
      exact (WithLp.equiv 2 (H × ℝ)).injective (Prod.ext rfl rfl)
    have hw0' : wBar = 0 := mem_singleton_iff.1 (hqual ⟨hwBar₁, by simpa using hwBar₂⟩)
    have h1 : ‖wBar‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hwBar_sph
    rw [hw0', norm_zero] at h1; norm_num at h1
  obtain ⟨C, hC⟩ := hv₁_bdd
  obtain ⟨v₁, _, ψ, hψ, hv₁_lim⟩ := (isCompact_closedBall (0 : H) C).tendsto_subseq
    (fun m ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hC m)
  obtain ⟨μ₁, _, θ, hθ, hμ₁_lim⟩ :=
    (isCompact_closedBall (0 : ℝ) (|c| + max Mμ 0)).tendsto_subseq
      (fun k ↦ by simpa [Metric.mem_closedBall, Real.dist_eq] using hμ₁_bdd (ψ k))
  let φ : ℕ → ℕ := fun k ↦ ψ (θ k)
  have hφ : StrictMono φ := hψ.comp hθ
  have hv₁_sub : Tendsto (fun k ↦ v₁k (φ k)) atTop (𝓝 v₁) := hv₁_lim.comp hθ.tendsto_atTop
  have hv₂_sub : Tendsto (fun k ↦ v₂k (φ k)) atTop (𝓝 (ξ - v₁)) := by
    have heq : (fun k ↦ v₂k (φ k)) = fun k ↦ (v₁k (φ k) + v₂k (φ k)) - v₁k (φ k) := by ext k; abel
    rw [heq]; exact (hv_sum.comp hφ.tendsto_atTop).sub hv₁_sub
  have hμ₂_sub : Tendsto (fun k ↦ μ₂k (φ k)) atTop (𝓝 (c - μ₁)) := by
    have heq : (fun k ↦ μ₂k (φ k)) = fun k ↦ (μ₁k (φ k) + μ₂k (φ k)) - μ₁k (φ k) := by ext k; abel
    rw [heq]; exact (hμ_sum.comp hφ.tendsto_atTop).sub hμ₁_lim
  have hx_sub : dirTendstoAtInf (fun k ↦ x (φ k + N)) u :=
    ⟨hdir.1.comp ((tendsto_add_atTop_nat N).comp hφ.tendsto_atTop),
     hdir.2.comp ((tendsto_add_atTop_nat N).comp hφ.tendsto_atTop)⟩
  obtain ⟨hμ₁_le, hd₁⟩ := dirInf_epigraph_normal_decomp (r := fun k ↦ r (φ k + N)) hbot₁ hx_sub
    (fun k ↦ hp₁ (φ k)) hv₁_sub hμ₁_lim
  obtain ⟨hμ₂_le, hd₂⟩ := dirInf_epigraph_normal_decomp (r := fun k ↦ r (φ k + N)) hbot₂ hx_sub
    (fun k ↦ hp₂ (φ k)) hv₂_sub hμ₂_sub
  exact ⟨v₁, ξ - v₁, μ₁, c - μ₁, hμ₁_le, hμ₂_le, add_sub_cancel μ₁ c, add_sub_cancel v₁ ξ,
    hd₁, hd₂⟩

/-- **Directional limiting subdifferential rule for pointwise maximum at infinity**. -/
theorem innerDirInfLimitingSubdiff_max_subset
    {f₁ f₂ : H → EReal} (hf₁ : LowerSemicontinuous f₁) (hf₂ : LowerSemicontinuous f₂)
    (hbot₁ : ∀ x, f₁ x ≠ ⊥) (hbot₂ : ∀ x, f₂ x ≠ ⊥) (u : H)
    (hqual : innerDirInfHorizonSubdiff f₁ u ∩ (-innerDirInfHorizonSubdiff f₂ u) ⊆ {0}) :
    innerDirInfLimitingSubdiff (fun x ↦ max (f₁ x) (f₂ x)) u ⊆
      {ξ : H | ∃ (lam₁ lam₂ : ℝ) (v₁ v₂ : H),
        0 ≤ lam₁ ∧ 0 ≤ lam₂ ∧ lam₁ + lam₂ = 1 ∧
        (if 0 < lam₁ then v₁ ∈ lam₁ • innerDirInfLimitingSubdiff f₁ u
         else v₁ ∈ innerDirInfHorizonSubdiff f₁ u) ∧
        (if 0 < lam₂ then v₂ ∈ lam₂ • innerDirInfLimitingSubdiff f₂ u
         else v₂ ∈ innerDirInfHorizonSubdiff f₂ u) ∧
        ξ = v₁ + v₂} := by
  intro ξ hξ
  obtain ⟨x, v, μ, _, hdir, hn, hv, hμ⟩ :=
    (mem_innerDirInfLimitingSubdiff_iff_exists_seq_limiting).1 hξ
  obtain ⟨v₁, v₂, μ₁, μ₂, hμ₁, hμ₂, hsum_μ, hsum_v, hd₁, hd₂⟩ :=
    dirInf_max_epigraph_split hf₁ hf₂ hbot₁ hbot₂ hqual hdir hn hv hμ
  exact ⟨-μ₁, -μ₂, v₁, v₂, neg_nonneg.2 hμ₁, neg_nonneg.2 hμ₂, by linarith, hd₁, hd₂, hsum_v.symm⟩

/-- **Directional horizon subdifferential rule for pointwise maximum at infinity**. -/
theorem innerDirInfHorizonSubdiff_max_subset
    {f₁ f₂ : H → EReal} (hf₁ : LowerSemicontinuous f₁) (hf₂ : LowerSemicontinuous f₂)
    (hbot₁ : ∀ x, f₁ x ≠ ⊥) (hbot₂ : ∀ x, f₂ x ≠ ⊥) (u : H)
    (hqual : innerDirInfHorizonSubdiff f₁ u ∩ (-innerDirInfHorizonSubdiff f₂ u) ⊆ {0}) :
    innerDirInfHorizonSubdiff (fun x ↦ max (f₁ x) (f₂ x)) u ⊆
      innerDirInfHorizonSubdiff f₁ u + innerDirInfHorizonSubdiff f₂ u := by
  have hbot_max : ∀ x, (fun z ↦ max (f₁ z) (f₂ z)) x ≠ ⊥ := fun x ↦ by
    dsimp; intro hbot; exact hbot₁ x (le_bot_iff.1 (hbot ▸ le_max_left _ _))
  intro ξ hξ
  obtain ⟨x, v, μ, _, hdir, hn, hv, hμ⟩ :=
    (mem_innerDirInfHorizonSubdiff_iff_exists_seq_limiting hbot_max).1 hξ
  obtain ⟨v₁, v₂, μ₁, μ₂, hμ₁, hμ₂, hsum_μ, hsum_v, hd₁, hd₂⟩ :=
    dirInf_max_epigraph_split hf₁ hf₂ hbot₁ hbot₂ hqual hdir hn hv hμ
  have hμ₁0 : μ₁ = 0 := by linarith
  have hμ₂0 : μ₂ = 0 := by linarith
  simp only [hμ₁0, neg_zero, lt_self_iff_false, ↓reduceIte] at hd₁
  simp only [hμ₂0, neg_zero, lt_self_iff_false, ↓reduceIte] at hd₂
  exact ⟨v₁, hd₁, v₂, hd₂, hsum_v⟩

private lemma innerFrechetNormalCone_mono_left {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {A B : Set E} (hAB : A ⊆ B) {x v : E} (hx : x ∈ A)
    (hv : v ∈ innerFrechetNormalCone B x) :
    v ∈ innerFrechetNormalCone A x := by
  rw [mem_innerFrechetNormalCone_iff_exists_pos] at hv ⊢
  refine ⟨hx, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hball⟩ := hv.2 ε hε
  exact ⟨δ, hδ, fun y hy hlt ↦ hball y (hAB hy) hlt⟩

private lemma innerLimitingNormalCone_union_subset {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (A B : Set E) (xBar : E) :
    innerLimitingNormalCone (A ∪ B) xBar ⊆
      innerLimitingNormalCone A xBar ∪ innerLimitingNormalCone B xBar := by
  intro w₀ hw₀
  obtain ⟨p, w, hp_mem, hp_lim, hw_lim, hw⟩ := mem_innerLimitingNormalCone_iff_exists_seq.1 hw₀
  by_cases h1 : ∀ N : ℕ, ∃ k ≥ N, p k ∈ A
  · choose k_step hk_ge hp1 using h1
    let ψ : ℕ → ℕ := Nat.rec (k_step 0) fun _ pm ↦ k_step (pm + 1)
    have hψ : StrictMono ψ := strictMono_nat_of_lt_succ fun m ↦
      Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hk_ge (ψ m + 1))
    have hp1' : ∀ m, p (ψ m) ∈ A := fun m ↦ by
      cases m with | zero => exact hp1 0 | succ m => exact hp1 (ψ m + 1)
    exact Or.inl ((mem_innerLimitingNormalCone_iff_exists_seq (S := A)).2
      ⟨fun m ↦ p (ψ m), fun m ↦ w (ψ m), hp1', hp_lim.comp hψ.tendsto_atTop,
       hw_lim.comp hψ.tendsto_atTop, fun m ↦
         innerFrechetNormalCone_mono_left subset_union_left (hp1' m) (hw (ψ m))⟩)
  · push Not at h1
    obtain ⟨N, hN⟩ := h1
    have hp2 : ∀ m, p (m + N) ∈ B := fun m ↦
      (hp_mem (m + N)).resolve_left (hN (m + N) (Nat.le_add_left N m))
    exact Or.inr ((mem_innerLimitingNormalCone_iff_exists_seq (S := B)).2
      ⟨fun m ↦ p (m + N), fun m ↦ w (m + N), hp2, hp_lim.comp (tendsto_add_atTop_nat N),
       hw_lim.comp (tendsto_add_atTop_nat N), fun m ↦
         innerFrechetNormalCone_mono_left subset_union_right (hp2 m) (hw (m + N))⟩)

private lemma epigraph_min_split
    {f₁ f₂ : H → EReal} (hf₁ : LowerSemicontinuous f₁) (hf₂ : LowerSemicontinuous f₂)
    {xBar : H} {ξ : H} {c : ℝ}
    (hfin : min (f₁ xBar) (f₂ xBar) ≠ ⊥ ∧ min (f₁ xBar) (f₂ xBar) ≠ ⊤)
    (hnorm : WithLp.toLp 2 (ξ, c) ∈
      innerLimitingNormalCone (WithLp.ofLp ⁻¹' epigraph (fun x ↦ min (f₁ x) (f₂ x)))
        (WithLp.toLp 2 (xBar, (min (f₁ xBar) (f₂ xBar)).toReal))) :
    (f₁ xBar = ((min (f₁ xBar) (f₂ xBar)).toReal : EReal) ∧
      WithLp.toLp 2 (ξ, c) ∈ innerLimitingNormalCone (WithLp.ofLp ⁻¹' epigraph f₁)
        (WithLp.toLp 2 (xBar, (min (f₁ xBar) (f₂ xBar)).toReal))) ∨
    (f₂ xBar = ((min (f₁ xBar) (f₂ xBar)).toReal : EReal) ∧
      WithLp.toLp 2 (ξ, c) ∈ innerLimitingNormalCone (WithLp.ofLp ⁻¹' epigraph f₂)
        (WithLp.toLp 2 (xBar, (min (f₁ xBar) (f₂ xBar)).toReal))) := by
  set r : ℝ := (min (f₁ xBar) (f₂ xBar)).toReal
  have hr : min (f₁ xBar) (f₂ xBar) = (r : EReal) := (EReal.coe_toReal hfin.2 hfin.1).symm
  rw [epigraph_min_eq_union] at hnorm
  rcases innerLimitingNormalCone_union_subset _ _ _ hnorm with h1 | h2
  · obtain ⟨p, _, hp_mem, hp_lim, _, _⟩ := mem_innerLimitingNormalCone_iff_exists_seq.1 h1
    have hmem : WithLp.toLp 2 (xBar, r) ∈ WithLp.ofLp ⁻¹' epigraph f₁ :=
      (isClosed_epigraph_prodLp hf₁).mem_of_tendsto hp_lim (Eventually.of_forall hp_mem)
    exact Or.inl ⟨le_antisymm hmem (hr ▸ min_le_left _ _), h1⟩
  · obtain ⟨p, _, hp_mem, hp_lim, _, _⟩ := mem_innerLimitingNormalCone_iff_exists_seq.1 h2
    have hmem : WithLp.toLp 2 (xBar, r) ∈ WithLp.ofLp ⁻¹' epigraph f₂ :=
      (isClosed_epigraph_prodLp hf₂).mem_of_tendsto hp_lim (Eventually.of_forall hp_mem)
    exact Or.inr ⟨le_antisymm hmem (hr ▸ min_le_right _ _), h2⟩

/-- **Finite-point limiting subdifferential rule for pointwise minimum**. -/
theorem innerLimitingSubdiff_min_subset
    {f₁ f₂ : H → EReal} (hf₁ : LowerSemicontinuous f₁) (hf₂ : LowerSemicontinuous f₂) (xBar : H) :
    innerLimitingSubdiff (fun x ↦ min (f₁ x) (f₂ x)) xBar ⊆
      innerLimitingSubdiff f₁ xBar ∪ innerLimitingSubdiff f₂ xBar := by
  intro ξ hξ
  have hfin : min (f₁ xBar) (f₂ xBar) ≠ ⊥ ∧ min (f₁ xBar) (f₂ xBar) ≠ ⊤ := ⟨hξ.1, hξ.2.1⟩
  rcases epigraph_min_split hf₁ hf₂ hfin
    ((mem_innerLimitingSubdiff_iff_prodLp_mem_innerLimitingNormalCone_epigraph
      (f := fun x ↦ min (f₁ x) (f₂ x)) (EReal.coe_toReal hfin.2 hfin.1).symm).1 hξ) with
    ⟨heq, h1⟩ | ⟨heq, h2⟩
  · exact Or.inl
      ((mem_innerLimitingSubdiff_iff_prodLp_mem_innerLimitingNormalCone_epigraph heq).2 h1)
  · exact Or.inr
      ((mem_innerLimitingSubdiff_iff_prodLp_mem_innerLimitingNormalCone_epigraph heq).2 h2)

/-- **Finite-point horizon subdifferential rule for pointwise minimum**. -/
theorem innerHorizonSubdiff_min_subset
    {f₁ f₂ : H → EReal} (hf₁ : LowerSemicontinuous f₁) (hf₂ : LowerSemicontinuous f₂)
    (hbot₁ : ∀ x, f₁ x ≠ ⊥) (hbot₂ : ∀ x, f₂ x ≠ ⊥) (xBar : H) :
    innerHorizonSubdiff (fun x ↦ min (f₁ x) (f₂ x)) xBar ⊆
      innerHorizonSubdiff f₁ xBar ∪ innerHorizonSubdiff f₂ xBar := by
  intro ξ hξ
  have hfin : min (f₁ xBar) (f₂ xBar) ≠ ⊥ ∧ min (f₁ xBar) (f₂ xBar) ≠ ⊤ := ⟨hξ.1, hξ.2.1⟩
  have hlsc_min : LowerSemicontinuous (fun x ↦ min (f₁ x) (f₂ x)) := by convert hf₁.inf hf₂
  rcases epigraph_min_split hf₁ hf₂ hfin
    ((mem_innerHorizonSubdiff_iff_prodLp_zero
      (hlsc_min.isLocallyLowerSemicontinuousAt hfin.1 hfin.2)).1 hξ) with ⟨heq, h1⟩ | ⟨heq, h2⟩
  · have hr₁ : (f₁ xBar).toReal = (min (f₁ xBar) (f₂ xBar)).toReal := by
      conv_lhs => rw [heq]; rw [EReal.toReal_coe]
    refine Or.inl ((mem_innerHorizonSubdiff_iff_prodLp_zero (hf₁.isLocallyLowerSemicontinuousAt
      (hbot₁ xBar) (by rw [heq]; exact EReal.coe_ne_top _))).2 ?_)
    rwa [hr₁]
  · have hr₂ : (f₂ xBar).toReal = (min (f₁ xBar) (f₂ xBar)).toReal := by
      conv_lhs => rw [heq]; rw [EReal.toReal_coe]
    refine Or.inr ((mem_innerHorizonSubdiff_iff_prodLp_zero (hf₂.isLocallyLowerSemicontinuousAt
      (hbot₂ xBar) (by rw [heq]; exact EReal.coe_ne_top _))).2 ?_)
    rwa [hr₂]

omit [FiniteDimensional ℝ H] in
private lemma dirInf_min_epi_subseq {f₁ f₂ : H → EReal} {u ξ : H} {c : ℝ}
    {x : ℕ → H} {r : ℕ → ℝ} {v : ℕ → H} {μ : ℕ → ℝ}
    (hfr : ∀ k, (fun z ↦ min (f₁ z) (f₂ z)) (x k) ≠ ⊥ ∧
      (fun z ↦ min (f₁ z) (f₂ z)) (x k) ≤ (r k : EReal))
    (hdir : dirTendstoAtInf x u)
    (hn : ∀ k, WithLp.toLp 2 (v k, μ k) ∈ innerFrechetNormalCone
      (WithLp.ofLp ⁻¹' epigraph (fun z ↦ min (f₁ z) (f₂ z))) (WithLp.toLp 2 (x k, r k)))
    (hv : Tendsto v atTop (𝓝 ξ)) (hμ : Tendsto μ atTop (𝓝 c)) :
    (∃ (x' : ℕ → H) (r' : ℕ → ℝ) (v' : ℕ → H) (μ' : ℕ → ℝ),
      (∀ k, f₁ (x' k) ≠ ⊥ ∧ f₁ (x' k) ≤ (r' k : EReal)) ∧ dirTendstoAtInf x' u ∧
      (∀ k, WithLp.toLp 2 (v' k, μ' k) ∈ innerFrechetNormalCone
        (WithLp.ofLp ⁻¹' epigraph f₁) (WithLp.toLp 2 (x' k, r' k))) ∧
      Tendsto v' atTop (𝓝 ξ) ∧ Tendsto μ' atTop (𝓝 c)) ∨
    (∃ (x' : ℕ → H) (r' : ℕ → ℝ) (v' : ℕ → H) (μ' : ℕ → ℝ),
      (∀ k, f₂ (x' k) ≠ ⊥ ∧ f₂ (x' k) ≤ (r' k : EReal)) ∧ dirTendstoAtInf x' u ∧
      (∀ k, WithLp.toLp 2 (v' k, μ' k) ∈ innerFrechetNormalCone
        (WithLp.ofLp ⁻¹' epigraph f₂) (WithLp.toLp 2 (x' k, r' k))) ∧
      Tendsto v' atTop (𝓝 ξ) ∧ Tendsto μ' atTop (𝓝 c)) := by
  by_cases h1 : ∀ N : ℕ, ∃ k ≥ N, f₁ (x k) ≠ ⊥ ∧ f₁ (x k) ≤ (r k : EReal)
  · choose k_step hk_ge hfr1 using h1
    let ψ : ℕ → ℕ := Nat.rec (k_step 0) fun _ pm ↦ k_step (pm + 1)
    have hψ : StrictMono ψ := strictMono_nat_of_lt_succ fun m ↦
      Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hk_ge (ψ m + 1))
    have hfr1' : ∀ m, f₁ (x (ψ m)) ≠ ⊥ ∧ f₁ (x (ψ m)) ≤ (r (ψ m) : EReal) := fun m ↦ by
      cases m with | zero => exact hfr1 0 | succ m => exact hfr1 (ψ m + 1)
    refine Or.inl ⟨fun m ↦ x (ψ m), fun m ↦ r (ψ m), fun m ↦ v (ψ m), fun m ↦ μ (ψ m),
      hfr1', ⟨hdir.1.comp hψ.tendsto_atTop, hdir.2.comp hψ.tendsto_atTop⟩, fun m ↦ ?_,
      hv.comp hψ.tendsto_atTop, hμ.comp hψ.tendsto_atTop⟩
    have hnk := hn (ψ m)
    rw [epigraph_min_eq_union] at hnk
    exact innerFrechetNormalCone_mono_left subset_union_left (hfr1' m).2 hnk
  · push Not at h1
    obtain ⟨N, hN⟩ := h1
    have hfr2 : ∀ m, f₂ (x (m + N)) ≠ ⊥ ∧ f₂ (x (m + N)) ≤ (r (m + N) : EReal) := fun m ↦ by
      have hm := (hfr (m + N)).2
      rw [min_le_iff] at hm
      have hnot1 := hN (m + N) (Nat.le_add_left N m)
      have hbot1 : f₁ (x (m + N)) ≠ ⊥ := fun hbot ↦ (hfr (m + N)).1 (by
        dsimp; rw [hbot, min_eq_left bot_le])
      have hle2 : f₂ (x (m + N)) ≤ (r (m + N) : EReal) :=
        hm.resolve_left (fun hle1 ↦ not_lt_of_ge hle1 (hnot1 hbot1))
      exact ⟨fun hbot ↦ (hfr (m + N)).1 (by dsimp; rw [hbot, min_eq_right bot_le]), hle2⟩
    refine Or.inr ⟨fun m ↦ x (m + N), fun m ↦ r (m + N), fun m ↦ v (m + N), fun m ↦ μ (m + N),
      hfr2, ⟨hdir.1.comp (tendsto_add_atTop_nat N), hdir.2.comp (tendsto_add_atTop_nat N)⟩,
      fun m ↦ ?_, hv.comp (tendsto_add_atTop_nat N), hμ.comp (tendsto_add_atTop_nat N)⟩
    have hnk := hn (m + N)
    rw [epigraph_min_eq_union] at hnk
    exact innerFrechetNormalCone_mono_left subset_union_right (hfr2 m).2 hnk

omit [FiniteDimensional ℝ H] in
/-- **Directional limiting subdifferential rule for pointwise minimum at infinity**. -/
theorem innerDirInfLimitingSubdiff_min_subset (f₁ f₂ : H → EReal) (u : H) :
    innerDirInfLimitingSubdiff (fun x ↦ min (f₁ x) (f₂ x)) u ⊆
      innerDirInfLimitingSubdiff f₁ u ∪ innerDirInfLimitingSubdiff f₂ u := by
  rintro ξ ⟨x, r, v, μ, hfr, hdir, hn, hv, hμ⟩
  exact dirInf_min_epi_subseq hfr hdir hn hv hμ

omit [FiniteDimensional ℝ H] in
/-- **Directional horizon subdifferential rule for pointwise minimum at infinity**. -/
theorem innerDirInfHorizonSubdiff_min_subset (f₁ f₂ : H → EReal) (u : H) :
    innerDirInfHorizonSubdiff (fun x ↦ min (f₁ x) (f₂ x)) u ⊆
      innerDirInfHorizonSubdiff f₁ u ∪ innerDirInfHorizonSubdiff f₂ u := by
  rintro ξ ⟨x, r, v, μ, hfr, hdir, hn, hv, hμ⟩
  exact dirInf_min_epi_subseq hfr hdir hn hv hμ

end MaxMinCalculus

/-! ### Partial Directional Subdifferentials at Infinity -/

section PartialDirInfSubdiff

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]

omit [FiniteDimensional ℝ H₁] [FiniteDimensional ℝ H₂] in
private lemma dirTendstoAtInf_prodLp_right_const {x : ℕ → H₁} {u : H₁}
    (hdir : dirTendstoAtInf x u) (yBar : H₂) :
    dirTendstoAtInf (fun k ↦ WithLp.toLp 2 (x k, yBar)) (WithLp.toLp 2 (u, (0 : H₂))) := by
  have hnorm_ge : ∀ k, ‖x k‖ ≤ ‖WithLp.toLp 2 (x k, yBar)‖ := fun k ↦
    le_of_sq_le_sq (by rw [WithLp.prod_norm_sq_eq_of_L2]; simp) (norm_nonneg _)
  have hinf : Tendsto (fun k ↦ ‖WithLp.toLp 2 (x k, yBar)‖) atTop atTop :=
    tendsto_atTop_mono hnorm_ge hdir.1
  have hnorm_le : ∀ k, ‖WithLp.toLp 2 (x k, yBar)‖ ≤ ‖x k‖ + ‖yBar‖ := fun k ↦
    le_of_sq_le_sq (by
      rw [WithLp.prod_norm_sq_eq_of_L2]; simp
      nlinarith [norm_nonneg (x k), norm_nonneg yBar]) (by positivity)
  have hinv_lim : Tendsto (fun k ↦ ‖WithLp.toLp 2 (x k, yBar)‖⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hinf
  have hratio : Tendsto (fun k ↦ ‖WithLp.toLp 2 (x k, yBar)‖⁻¹ * ‖x k‖) atTop (𝓝 1) := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hinf.eventually (eventually_gt_atTop (0 : ℝ)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using tendsto_const_nhds.sub (hinv_lim.mul_const ‖yBar‖))
      tendsto_const_nhds ?_
      (Eventually.of_forall fun k ↦
        (mul_le_mul_of_nonneg_left (hnorm_ge k) (inv_nonneg.2 (norm_nonneg _))).trans
          inv_mul_le_one)
    filter_upwards [eventually_ge_atTop N] with k hk
    have hpos : 0 < ‖WithLp.toLp 2 (x k, yBar)‖ := hN k hk
    have hmul := mul_le_mul_of_nonneg_left (hnorm_le k) (inv_nonneg.2 hpos.le)
    rw [inv_mul_cancel₀ hpos.ne', mul_add] at hmul
    linarith
  have hratio_sub : Tendsto (fun k ↦ ‖WithLp.toLp 2 (x k, yBar)‖⁻¹ * ‖x k‖ - 1) atTop (𝓝 0) := by
    simpa using hratio.sub (tendsto_const_nhds (x := (1 : ℝ)))
  refine ⟨hinf, tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun k ↦ ?_) (by
      have hsum : Tendsto (fun k ↦ |‖WithLp.toLp 2 (x k, yBar)‖⁻¹ * ‖x k‖ - 1| +
          ‖‖x k‖⁻¹ • x k - u‖ + ‖WithLp.toLp 2 (x k, yBar)‖⁻¹ * ‖yBar‖) atTop (𝓝 0) := by
        simpa [add_assoc] using ((continuous_abs.tendsto (0 : ℝ)).comp hratio_sub).add
          ((tendsto_iff_norm_sub_tendsto_zero.1 hdir.2).add (hinv_lim.mul_const ‖yBar‖))
      exact hsum))⟩
  let p : WithLp 2 (H₁ × H₂) := WithLp.toLp 2 (x k, yBar)
  have hsplit : ‖p‖⁻¹ • p - WithLp.toLp 2 (u, (0 : H₂)) =
      WithLp.toLp 2 ((‖p‖⁻¹ * ‖x k‖ - 1) • (‖x k‖⁻¹ • x k) + (‖x k‖⁻¹ • x k - u),
        ‖p‖⁻¹ • yBar) := by
    apply (WithLp.equiv 2 (H₁ × H₂)).injective
    refine Prod.ext ?_ (by simp [p])
    change ‖p‖⁻¹ • x k - u = (‖p‖⁻¹ * ‖x k‖ - 1) • (‖x k‖⁻¹ • x k) + (‖x k‖⁻¹ • x k - u)
    by_cases hx0 : x k = 0
    · simp [hx0]
    · rw [sub_smul, one_smul, smul_smul, mul_assoc,
        mul_inv_cancel₀ (norm_ne_zero_iff.2 hx0), mul_one]
      abel
  rw [hsplit]
  have hnorm_bound : ∀ (a : H₁) (b : H₂), ‖WithLp.toLp 2 (a, b)‖ ≤ ‖a‖ + ‖b‖ := fun a b ↦
    le_of_sq_le_sq (by
      rw [WithLp.prod_norm_sq_eq_of_L2]; simp
      nlinarith [norm_nonneg a, norm_nonneg b]) (by positivity)
  have hunit : ‖‖x k‖⁻¹ • x k‖ ≤ 1 := by
    by_cases hx0 : x k = 0
    · simp [hx0]
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hx0)]
  calc ‖WithLp.toLp 2 ((‖p‖⁻¹ * ‖x k‖ - 1) • (‖x k‖⁻¹ • x k) + (‖x k‖⁻¹ • x k - u),
          ‖p‖⁻¹ • yBar)‖
      ≤ ‖(‖p‖⁻¹ * ‖x k‖ - 1) • (‖x k‖⁻¹ • x k) + (‖x k‖⁻¹ • x k - u)‖ + ‖‖p‖⁻¹ • yBar‖ :=
          hnorm_bound _ _
    _ ≤ ‖(‖p‖⁻¹ * ‖x k‖ - 1) • (‖x k‖⁻¹ • x k)‖ + ‖‖x k‖⁻¹ • x k - u‖ + ‖‖p‖⁻¹ • yBar‖ := by
          linarith [norm_add_le ((‖p‖⁻¹ * ‖x k‖ - 1) • (‖x k‖⁻¹ • x k)) (‖x k‖⁻¹ • x k - u)]
    _ ≤ |‖p‖⁻¹ * ‖x k‖ - 1| + ‖‖x k‖⁻¹ • x k - u‖ + ‖p‖⁻¹ * ‖yBar‖ := by
          have hterm1 : ‖(‖p‖⁻¹ * ‖x k‖ - 1) • (‖x k‖⁻¹ • x k)‖ ≤ |‖p‖⁻¹ * ‖x k‖ - 1| := by
            rw [norm_smul, Real.norm_eq_abs]
            simpa using mul_le_mul_of_nonneg_left hunit (abs_nonneg (‖p‖⁻¹ * ‖x k‖ - 1))
          have hterm2 : ‖‖p‖⁻¹ • yBar‖ = ‖p‖⁻¹ * ‖yBar‖ := by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _))]
          linarith

private lemma dirInf_partial_lift_seq
    {F : WithLp 2 (H₁ × H₂) → EReal} (hF : LowerSemicontinuous F)
    {yBar : H₂} {u : H₁}
    (hqual : ∀ η : H₂,
      WithLp.toLp 2 ((0 : H₁), η) ∈ innerDirInfHorizonSubdiff F (WithLp.toLp 2 (u, (0 : H₂))) →
        η = 0)
    {x : ℕ → H₁} {ξs : ℕ → H₁} (hdir : dirTendstoAtInf x u)
    (hξs : ∀ k, ξs k ∈ innerLimitingSubdiff (fun z ↦ F (WithLp.toLp 2 (z, yBar))) (x k)) :
    ∃ (N : ℕ) (η : ℕ → H₂), ∀ m : ℕ,
      WithLp.toLp 2 (ξs (m + N), η m) ∈
        innerLimitingSubdiff F (WithLp.toLp 2 (x (m + N), yBar)) := by
  have hqual_ev : ∀ᶠ k in atTop, ∀ η : H₂,
      WithLp.toLp 2 ((0 : H₁), η) ∈ innerHorizonSubdiff F (WithLp.toLp 2 (x k, yBar)) →
        η = 0 := by
    by_contra hnot
    rw [not_eventually] at hnot
    have hex : ∀ m : ℕ, ∃ k ≥ m, ∃ η : H₂, η ≠ 0 ∧
        WithLp.toLp 2 ((0 : H₁), η) ∈
          innerHorizonSubdiff F (WithLp.toLp 2 (x k, yBar)) := fun m ↦ by
      obtain ⟨k, hk, hkm⟩ := (hnot.and_eventually (eventually_ge_atTop m)).exists
      simp only [not_forall] at hk
      obtain ⟨η, hη_mem, hη0⟩ := hk
      exact ⟨k, hkm, η, hη0, hη_mem⟩
    choose k_step hk_ge η hη0 hη_mem using hex
    let ψ : ℕ → ℕ := Nat.rec (k_step 0) fun _ pm ↦ k_step (pm + 1)
    have hψ : StrictMono ψ := strictMono_nat_of_lt_succ fun m ↦
      Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hk_ge (ψ m + 1))
    let idx : ℕ → ℕ := fun m ↦ match m with | 0 => 0 | m + 1 => ψ m + 1
    have hψ_idx : ∀ m, ψ m = k_step (idx m) := fun m ↦ by cases m <;> rfl
    let η' : ℕ → H₂ := fun m ↦ (‖η (idx m)‖)⁻¹ • η (idx m)
    obtain ⟨ηBar, hηBar_sph, θ, hθ, hηBar_lim⟩ := (isCompact_sphere (0 : H₂) 1).tendsto_subseq
      (fun m ↦ unit_mem_sphere (norm_pos_iff.2 (hη0 (idx m))))
    have hcont0 : Continuous (fun w : H₂ ↦ WithLp.toLp 2 ((0 : H₁), w)) :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).symm.continuous.comp
        (continuous_const.prodMk continuous_id)
    have hmem_hor : WithLp.toLp 2 ((0 : H₁), ηBar) ∈
        innerDirInfHorizonSubdiff F (WithLp.toLp 2 (u, (0 : H₂))) := by
      refine limsup_horizon_subset_innerDirInfHorizonSubdiff F (WithLp.toLp 2 (u, (0 : H₂)))
        ⟨fun m ↦ WithLp.toLp 2 (x (ψ (θ m)), yBar),
         fun m ↦ WithLp.toLp 2 ((0 : H₁), η' (θ m)), fun m ↦ ?_,
         dirTendstoAtInf_prodLp_right_const
           (dirTendstoAtInf_subseq hdir (hψ.comp hθ).tendsto_atTop) yBar,
         (hcont0.tendsto ηBar).comp hηBar_lim⟩
      have hlsc_k := hF.isLocallyLowerSemicontinuousAt (hξs (ψ (θ m))).1 (hξs (ψ (θ m))).2.1
      rw [mem_innerHorizonSubdiff_iff_prodLp_zero hlsc_k]
      have hpos : 0 < ‖η (idx (θ m))‖ := norm_pos_iff.2 (hη0 (idx (θ m)))
      have hη_psi : WithLp.toLp 2 ((0 : H₁), η (idx (θ m))) ∈
          innerHorizonSubdiff F (WithLp.toLp 2 (x (ψ (θ m)), yBar)) := by
        rw [hψ_idx (θ m)]
        exact hη_mem (idx (θ m))
      have hraw := (mem_innerHorizonSubdiff_iff_prodLp_zero hlsc_k).1 hη_psi
      convert smul_mem_innerLimitingNormalCone (inv_nonneg.2 hpos.le) hraw using 1
      apply (WithLp.equiv 2 (WithLp 2 (H₁ × H₂) × ℝ)).injective
      simp only [WithLp.equiv_apply, WithLp.ofLp_smul]
      refine Prod.ext ?_ (by simp)
      apply (WithLp.equiv 2 (H₁ × H₂)).injective
      simp [η']
    have h1 : ‖ηBar‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hηBar_sph
    rw [hqual ηBar hmem_hor, norm_zero] at h1; norm_num at h1
  obtain ⟨N, hN⟩ := eventually_atTop.1 hqual_ev
  choose η hη using fun m : ℕ ↦
    innerLimitingSubdiff_partial_subset
      (hF.isLocallyLowerSemicontinuousAt (hξs (m + N)).1 (hξs (m + N)).2.1)
      (hN (m + N) (Nat.le_add_left N m)) (hξs (m + N))
  exact ⟨N, η, hη⟩

/-- **Partial directional limiting subdifferential rule at infinity**. -/
theorem innerDirInfLimitingSubdiff_partial_subset
    {F : WithLp 2 (H₁ × H₂) → EReal} (hF : LowerSemicontinuous F) (hbot : ∀ p, F p ≠ ⊥)
    (yBar : H₂) (u : H₁)
    (hqual : ∀ η : H₂,
      WithLp.toLp 2 ((0 : H₁), η) ∈ innerDirInfHorizonSubdiff F (WithLp.toLp 2 (u, (0 : H₂))) →
        η = 0) :
    innerDirInfLimitingSubdiff (fun x ↦ F (WithLp.toLp 2 (x, yBar))) u ⊆
      {ξ : H₁ | ∃ η : H₂,
        WithLp.toLp 2 (ξ, η) ∈ innerDirInfLimitingSubdiff F (WithLp.toLp 2 (u, (0 : H₂)))} := by
  intro ξ hξ
  rw [innerDirInfLimitingSubdiff_eq_limsup_limiting] at hξ
  obtain ⟨x, ξs, hξs, hdir, hξs_lim⟩ := hξ
  obtain ⟨N, η, hη⟩ := dirInf_partial_lift_seq hF hqual hdir hξs
  have hcont : Continuous (fun q : H₁ × H₂ ↦ WithLp.toLp 2 q) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).symm.continuous
  have hη_bdd : ∃ C : ℝ, ∀ m, ‖η m‖ ≤ C := by
    by_contra hunb
    obtain ⟨ψ, hψ, hψ_norm⟩ := unbounded_subseq_norm_inf hunb
    obtain ⟨ηBar, hηBar_sph, θ, hθ, hηBar_lim⟩ := (isCompact_sphere (0 : H₂) 1).tendsto_subseq
      (fun k ↦ unit_mem_sphere (lt_of_lt_of_le (by positivity) (hψ_norm k)))
    have hinv_lim := inv_subseq_tendsto_zero (a := fun k ↦ ‖η (ψ k)‖) hθ hψ_norm
    let idx : ℕ → ℕ := fun k ↦ ψ (θ k) + N
    have hidx_lim : Tendsto idx atTop atTop :=
      (tendsto_add_atTop_nat N).comp (hψ.comp hθ).tendsto_atTop
    have h1 : Tendsto (fun k ↦ (‖η (ψ (θ k))‖)⁻¹ • ξs (idx k)) atTop (𝓝 0) := by
      simpa [zero_smul] using hinv_lim.smul (hξs_lim.comp hidx_lim)
    have hprod : Tendsto (fun k ↦ ((‖η (ψ (θ k))‖)⁻¹ • ξs (idx k),
        (‖η (ψ (θ k))‖)⁻¹ • η (ψ (θ k)))) atTop (𝓝 (0, ηBar)) := by
      rw [nhds_prod_eq]; exact h1.prodMk hηBar_lim
    have hsmul_lim : Tendsto (fun k ↦
        (‖η (ψ (θ k))‖)⁻¹ • WithLp.toLp 2 (ξs (idx k), η (ψ (θ k))))
        atTop (𝓝 (WithLp.toLp 2 ((0 : H₁), ηBar))) :=
      ((hcont.tendsto (0, ηBar)).comp hprod).congr fun k ↦ by
        apply (WithLp.equiv 2 (H₁ × H₂)).injective; simp
    have hmem_hor : WithLp.toLp 2 ((0 : H₁), ηBar) ∈
        innerDirInfHorizonSubdiff F (WithLp.toLp 2 (u, (0 : H₂))) := by
      rw [innerDirInfHorizonSubdiff_eq_limsup_smul_limiting hF hbot]
      exact ⟨fun k ↦ WithLp.toLp 2 (x (idx k), yBar),
        fun k ↦ WithLp.toLp 2 (ξs (idx k), η (ψ (θ k))),
        fun k ↦ (‖η (ψ (θ k))‖)⁻¹,
        fun k ↦ inv_pos.2 (lt_of_lt_of_le (by positivity) (hψ_norm (θ k))),
        hinv_lim, fun k ↦ hη (ψ (θ k)),
        dirTendstoAtInf_prodLp_right_const (dirTendstoAtInf_subseq hdir hidx_lim) yBar,
        hsmul_lim⟩
    have h1' : ‖ηBar‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hηBar_sph
    rw [hqual ηBar hmem_hor, norm_zero] at h1'; norm_num at h1'
  obtain ⟨C, hC⟩ := hη_bdd
  obtain ⟨η₀, _, φ, hφ, hη_lim⟩ := (isCompact_closedBall (0 : H₂) C).tendsto_subseq
    (fun m ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hC m)
  refine ⟨η₀, ?_⟩
  rw [innerDirInfLimitingSubdiff_eq_limsup_limiting]
  have hshift : Tendsto (fun k ↦ φ k + N) atTop atTop :=
    (tendsto_add_atTop_nat N).comp hφ.tendsto_atTop
  have hprod : Tendsto (fun k ↦ (ξs (φ k + N), η (φ k))) atTop (𝓝 (ξ, η₀)) := by
    rw [nhds_prod_eq]; exact (hξs_lim.comp hshift).prodMk hη_lim
  exact ⟨fun k ↦ WithLp.toLp 2 (x (φ k + N), yBar),
    fun k ↦ WithLp.toLp 2 (ξs (φ k + N), η (φ k)),
    fun k ↦ hη (φ k),
    dirTendstoAtInf_prodLp_right_const (dirTendstoAtInf_subseq hdir hshift) yBar,
    (hcont.tendsto (ξ, η₀)).comp hprod⟩

/-- **Partial directional horizon subdifferential rule at infinity**. -/
theorem innerDirInfHorizonSubdiff_partial_subset
    {F : WithLp 2 (H₁ × H₂) → EReal} (hF : LowerSemicontinuous F) (hbot : ∀ p, F p ≠ ⊥)
    (yBar : H₂) (u : H₁)
    (hqual : ∀ η : H₂,
      WithLp.toLp 2 ((0 : H₁), η) ∈ innerDirInfHorizonSubdiff F (WithLp.toLp 2 (u, (0 : H₂))) →
        η = 0) :
    innerDirInfHorizonSubdiff (fun x ↦ F (WithLp.toLp 2 (x, yBar))) u ⊆
      {ξ : H₁ | ∃ η : H₂,
        WithLp.toLp 2 (ξ, η) ∈ innerDirInfHorizonSubdiff F (WithLp.toLp 2 (u, (0 : H₂)))} := by
  have hFx_lsc : LowerSemicontinuous (fun x ↦ F (WithLp.toLp 2 (x, yBar))) :=
    hF.comp ((WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).symm.continuous.comp
      (continuous_id.prodMk continuous_const))
  intro ξ hξ
  rw [innerDirInfHorizonSubdiff_eq_limsup_smul_limiting hFx_lsc (fun x ↦ hbot _)] at hξ
  obtain ⟨x, ξs, t, ht_pos, ht_lim, hξs, hdir, htx_lim⟩ := hξ
  obtain ⟨N, η, hη⟩ := dirInf_partial_lift_seq hF hqual hdir hξs
  have hcont : Continuous (fun q : H₁ × H₂ ↦ WithLp.toLp 2 q) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).symm.continuous
  let w : ℕ → H₂ := fun m ↦ t (m + N) • η m
  have hw_bdd : ∃ C : ℝ, ∀ m, ‖w m‖ ≤ C := by
    by_contra hunb
    obtain ⟨ψ, hψ, hψ_norm⟩ := unbounded_subseq_norm_inf hunb
    obtain ⟨ηBar, hηBar_sph, θ, hθ, hηBar_lim⟩ := (isCompact_sphere (0 : H₂) 1).tendsto_subseq
      (fun k ↦ unit_mem_sphere (lt_of_lt_of_le (by positivity) (hψ_norm k)))
    have hinv_lim := inv_subseq_tendsto_zero (a := fun k ↦ ‖w (ψ k)‖) hθ hψ_norm
    let idx : ℕ → ℕ := fun k ↦ ψ (θ k) + N
    have hidx_lim : Tendsto idx atTop atTop :=
      (tendsto_add_atTop_nat N).comp (hψ.comp hθ).tendsto_atTop
    let sc : ℕ → ℝ := fun k ↦ (‖w (ψ (θ k))‖)⁻¹ * t (idx k)
    have hsc_pos : ∀ k, 0 < sc k := fun k ↦
      mul_pos (inv_pos.2 (lt_of_lt_of_le (by positivity) (hψ_norm (θ k)))) (ht_pos _)
    have hsc_lim : Tendsto sc atTop (𝓝 0) := by
      simpa using hinv_lim.mul (ht_lim.comp hidx_lim)
    have h1 : Tendsto (fun k ↦ (‖w (ψ (θ k))‖)⁻¹ • (t (idx k) • ξs (idx k))) atTop (𝓝 0) := by
      simpa [zero_smul] using hinv_lim.smul (htx_lim.comp hidx_lim)
    have hprod : Tendsto (fun k ↦ ((‖w (ψ (θ k))‖)⁻¹ • (t (idx k) • ξs (idx k)),
        (‖w (ψ (θ k))‖)⁻¹ • w (ψ (θ k)))) atTop (𝓝 (0, ηBar)) := by
      rw [nhds_prod_eq]; exact h1.prodMk hηBar_lim
    have hsmul_lim : Tendsto (fun k ↦ sc k • WithLp.toLp 2 (ξs (idx k), η (ψ (θ k))))
        atTop (𝓝 (WithLp.toLp 2 ((0 : H₁), ηBar))) :=
      ((hcont.tendsto (0, ηBar)).comp hprod).congr fun k ↦ by
        apply (WithLp.equiv 2 (H₁ × H₂)).injective
        simp [sc, w, idx, smul_smul]
    have hmem_hor : WithLp.toLp 2 ((0 : H₁), ηBar) ∈
        innerDirInfHorizonSubdiff F (WithLp.toLp 2 (u, (0 : H₂))) := by
      rw [innerDirInfHorizonSubdiff_eq_limsup_smul_limiting hF hbot]
      exact ⟨fun k ↦ WithLp.toLp 2 (x (idx k), yBar),
        fun k ↦ WithLp.toLp 2 (ξs (idx k), η (ψ (θ k))),
        sc, hsc_pos, hsc_lim, fun k ↦ hη (ψ (θ k)),
        dirTendstoAtInf_prodLp_right_const (dirTendstoAtInf_subseq hdir hidx_lim) yBar,
        hsmul_lim⟩
    have h1' : ‖ηBar‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hηBar_sph
    rw [hqual ηBar hmem_hor, norm_zero] at h1'; norm_num at h1'
  obtain ⟨C, hC⟩ := hw_bdd
  obtain ⟨η₀, _, φ, hφ, hη_lim⟩ := (isCompact_closedBall (0 : H₂) C).tendsto_subseq
    (fun m ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hC m)
  refine ⟨η₀, ?_⟩
  rw [innerDirInfHorizonSubdiff_eq_limsup_smul_limiting hF hbot]
  have hshift : Tendsto (fun k ↦ φ k + N) atTop atTop :=
    (tendsto_add_atTop_nat N).comp hφ.tendsto_atTop
  have hprod : Tendsto (fun k ↦ (t (φ k + N) • ξs (φ k + N), t (φ k + N) • η (φ k)))
      atTop (𝓝 (ξ, η₀)) := by
    rw [nhds_prod_eq]; exact (htx_lim.comp hshift).prodMk hη_lim
  exact ⟨fun k ↦ WithLp.toLp 2 (x (φ k + N), yBar),
    fun k ↦ WithLp.toLp 2 (ξs (φ k + N), η (φ k)),
    fun k ↦ t (φ k + N), fun k ↦ ht_pos (φ k + N), ht_lim.comp hshift,
    fun k ↦ hη (φ k),
    dirTendstoAtInf_prodLp_right_const (dirTendstoAtInf_subseq hdir hshift) yBar,
    ((hcont.tendsto (ξ, η₀)).comp hprod).congr fun k ↦ by
      apply (WithLp.equiv 2 (H₁ × H₂)).injective; simp⟩

end PartialDirInfSubdiff

end VariationalAnalysis
