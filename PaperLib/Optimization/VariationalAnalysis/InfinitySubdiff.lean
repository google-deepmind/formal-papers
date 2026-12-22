/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.AsymptoticCone

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Directional Subdifferentials at Infinity

Finite-dimensional Mordukhovich directional subdifferential calculus at infinity for extended-real
functions on real inner product spaces, extending `AsymptoticCone`:

1. **Directional subdifferentials and Lipschitz properties at infinity**:
   `innerDirInfLimitingSubdiff`, `innerDirInfHorizonSubdiff`, and `IsDirLipschitzAtInf`, together
   with global-to-directional implication from `IsLipschitzAtInfinity` and directional horizon
   triviality under directional Lipschitz continuity at infinity.
2. **Epigraph, sequential, and indicator characterizations**: equivalence of Fréchet and limiting
   epigraph normal definitions, sequential outer-limit representations, and indicator recovery.
3. **Sphere union, nonemptiness, and directional sum rules**: decomposition of
   `limitingSubdiffAtInfinity` and `horizonSubdiffAtInfinity` over unit asymptotic directions,
   nonemptiness of `innerDirInfLimitingSubdiff f u ∪ (innerDirInfHorizonSubdiff f u \ {0})`, and
   directional limiting and horizon sum rules at infinity.
4. **Witnesses**: affine and quadratic witnesses on `ℝ`.

## Main declarations

- `VariationalAnalysis.innerDirInfLimitingSubdiff`,
  `VariationalAnalysis.innerDirInfHorizonSubdiff`.
- `VariationalAnalysis.IsDirLipschitzAtInf`.
- `VariationalAnalysis.mem_innerDirInfLimitingSubdiff_iff_exists_seq_limiting`,
  `VariationalAnalysis.mem_innerDirInfHorizonSubdiff_iff_exists_seq_limiting`.
- `VariationalAnalysis.innerDirInfLimitingSubdiff_eq_limsup_limiting`,
  `VariationalAnalysis.innerDirInfLimitingSubdiff_eq_limsup_frechet`,
  `VariationalAnalysis.innerDirInfHorizonSubdiff_eq_limsup_smul_limiting`,
  `VariationalAnalysis.limsup_horizon_subset_innerDirInfHorizonSubdiff`.
- `VariationalAnalysis.innerDirInfLimitingSubdiff_charIndicator_eq`,
  `VariationalAnalysis.innerDirInfHorizonSubdiff_charIndicator_eq`.
- `VariationalAnalysis.innerDirInfLimitingSubdiff_subset_limitingSubdiffAtInfinity`,
  `VariationalAnalysis.innerDirInfHorizonSubdiff_subset_horizonSubdiffAtInfinity`,
  `VariationalAnalysis.limitingSubdiffAtInfinity_eq_iUnion_innerDirInfLimitingSubdiff`,
  `VariationalAnalysis.horizonSubdiffAtInfinity_eq_iUnion_innerDirInfHorizonSubdiff`.
- `VariationalAnalysis.nonempty_innerDirInfLimitingSubdiff_union_innerDirInfHorizonSubdiff`,
  `VariationalAnalysis.innerDirInfLimitingSubdiff_add_subset`,
  `VariationalAnalysis.innerDirInfHorizonSubdiff_add_subset`.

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

private lemma unbounded_subseq_norm_inf {H : Type*} [NormedAddCommGroup H] {v : ℕ → H}
    (hunb : ¬ ∃ C : ℝ, ∀ n, ‖v n‖ ≤ C) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ k : ℕ, (k : ℝ) + 1 ≤ ‖v (ψ k)‖ := by
  have htail : ∀ (N : ℕ) (C : ℝ), ∃ n ≥ N, C ≤ ‖v n‖ := fun N C ↦ by
    by_contra h
    push Not at h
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

private lemma exists_dirTendstoAtInf_subseq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {x : ℕ → H}
    (hx_inf : Tendsto (fun k ↦ ‖x k‖) atTop atTop) :
    ∃ (u : H) (φ : ℕ → ℕ), StrictMono φ ∧ u ∈ Metric.sphere (0 : H) 1 ∧
      dirTendstoAtInf (fun k ↦ x (φ k)) u := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hx_inf.eventually (eventually_gt_atTop (0 : ℝ)))
  let y : ℕ → H := fun k ↦ ‖x (k + N)‖⁻¹ • x (k + N)
  have hy_sph : ∀ k, y k ∈ Metric.sphere (0 : H) 1 := fun k ↦ by
    have hpos : 0 < ‖x (k + N)‖ := hN (k + N) (Nat.le_add_left N k)
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hpos.le),
      inv_mul_cancel₀ hpos.ne']
  obtain ⟨u, hu_sph, θ, hθ, hu_lim⟩ := (isCompact_sphere (0 : H) 1).tendsto_subseq hy_sph
  let φ : ℕ → ℕ := fun k ↦ θ k + N
  have hφ : StrictMono φ := fun a b hab ↦ Nat.add_lt_add_right (hθ hab) N
  exact ⟨u, φ, hφ, hu_sph, hx_inf.comp hφ.tendsto_atTop, hu_lim⟩

private lemma innerFrechetNormalCone_epigraph_shift_up {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → EReal} {x v : H} {r μ : ℝ}
    (hbot : f x ≠ ⊥) (hle : f x ≤ (r : EReal))
    (hn : WithLp.toLp 2 (v, μ) ∈ innerFrechetNormalCone
      (WithLp.ofLp ⁻¹' epigraph f) (WithLp.toLp 2 (x, r))) :
    WithLp.toLp 2 (v, μ) ∈ innerFrechetNormalCone
      (WithLp.ofLp ⁻¹' epigraph f) (WithLp.toLp 2 (x, (f x).toReal)) := by
  have htop : f x ≠ ⊤ := fun htop ↦ not_le_of_gt (EReal.coe_lt_top r) (htop ▸ hle)
  have hfx : f x = ((f x).toReal : EReal) := (EReal.coe_toReal htop hbot).symm
  have hαr : (f x).toReal ≤ r := EReal.coe_le_coe_iff.1 (hfx ▸ hle)
  rw [mem_innerFrechetNormalCone_iff_exists_pos] at hn ⊢
  refine ⟨by change f x ≤ ((f x).toReal : EReal); exact hfx.le, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hball⟩ := hn.2 ε hε
  refine ⟨δ, hδ, fun p hp hp_norm ↦ ?_⟩
  let d : ℝ := r - (f x).toReal
  have hd : 0 ≤ d := sub_nonneg.2 hαr
  let p' : WithLp 2 (H × ℝ) := WithLp.toLp 2 (p.ofLp.1, p.ofLp.2 + d)
  have hp' : p' ∈ WithLp.ofLp ⁻¹' epigraph f := by
    change f p.ofLp.1 ≤ ((p.ofLp.2 + d : ℝ) : EReal)
    exact hp.trans (EReal.coe_le_coe_iff.2 (by linarith))
  have hdiff : p' - WithLp.toLp 2 (x, r) = p - WithLp.toLp 2 (x, (f x).toReal) := by
    apply (WithLp.equiv 2 (H × ℝ)).injective
    refine Prod.ext rfl ?_
    change (p.ofLp.2 + (r - (f x).toReal)) - r = p.ofLp.2 - (f x).toReal
    ring
  have hineq := hball p' hp' (hdiff.symm ▸ hp_norm)
  rwa [hdiff] at hineq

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

private lemma eq_coe_of_mem_innerFrechetNormalCone_epigraph_of_snd_neg {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {f : H → EReal} {x v : H} {r μ : ℝ}
    (hn : WithLp.toLp 2 (v, μ) ∈ innerFrechetNormalCone
      (WithLp.ofLp ⁻¹' epigraph f) (WithLp.toLp 2 (x, r)))
    (hμ : μ < 0) :
    f x = (r : EReal) := by
  by_contra hne
  obtain ⟨s, hfs, hsr⟩ := EReal.exists_between_coe_real (lt_of_le_of_ne hn.1 hne)
  rw [mem_innerFrechetNormalCone_iff_exists_pos] at hn
  obtain ⟨δ, hδ, hball⟩ := hn.2 (-μ / 2) (half_pos (neg_pos.2 hμ))
  let t : ℝ := min (δ / 2) (r - s)
  have ht : 0 < t := lt_min (half_pos hδ) (sub_pos.2 (EReal.coe_lt_coe_iff.1 hsr))
  let y : WithLp 2 (H × ℝ) := WithLp.toLp 2 (x, r - t)
  have hy : y ∈ WithLp.ofLp ⁻¹' epigraph f := by
    change f x ≤ ((r - t : ℝ) : EReal)
    exact hfs.le.trans (EReal.coe_le_coe_iff.2 (by linarith [min_le_right (δ / 2) (r - s)]))
  have hnorm : ‖y - WithLp.toLp 2 (x, r)‖ = t := by
    rw [← sq_eq_sq₀ (norm_nonneg _) ht.le, WithLp.prod_norm_sq_eq_of_L2]
    simp [y, Real.norm_of_nonneg ht.le]
  have hineq := hball y hy (hnorm.symm ▸ (min_le_left _ _).trans_lt (half_lt_self hδ))
  rw [hnorm, WithLp.prod_inner_apply] at hineq
  have h1 : (y - WithLp.toLp 2 (x, r)).ofLp.1 = 0 := sub_self x
  have h2 : (y - WithLp.toLp 2 (x, r)).ofLp.2 = -t := sub_sub_cancel_left r t
  rw [h1, h2, inner_zero_right, zero_add] at hineq
  simp only [RCLike.inner_apply, conj_trivial] at hineq
  linarith [(mul_le_mul_iff_right₀ ht).1 (by linarith : t * (-μ) ≤ t * (-μ / 2))]

private lemma mem_innerFrechetSubdiff_iff_prodLp_mem_innerFrechetNormalCone_epigraph {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {f : H → EReal} {x g : H} {r : ℝ}
    (hr : f x = (r : EReal)) :
    g ∈ innerFrechetSubdiff f x ↔
      WithLp.toLp 2 (g, (-1 : ℝ)) ∈ innerFrechetNormalCone
        (WithLp.ofLp ⁻¹' epigraph f) (WithLp.toLp 2 (x, r)) := by
  let e : WithLp 2 (H × ℝ) ≃L[ℝ] (H × ℝ) := WithLp.prodContinuousLinearEquiv 2 ℝ H ℝ
  have hlin : (innerSL ℝ (WithLp.toLp 2 (g, (-1 : ℝ)))).comp
      (e.symm : (H × ℝ) →L[ℝ] WithLp 2 (H × ℝ)) =
      epigraphLinear (innerSL ℝ g) := by
    refine ContinuousLinearMap.ext fun q ↦ ?_
    rcases q with ⟨v, s⟩
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, innerSL_apply_apply,
      epigraphLinear_apply, e, WithLp.prodContinuousLinearEquiv_symm_apply,
      WithLp.prod_inner_apply, RCLike.inner_apply, conj_trivial]
    ring
  rw [mem_innerFrechetSubdiff_iff, mem_frechetSubdiff_iff_epigraphLinear_mem_frechetNormalCone hr,
    ← hlin]
  change (innerSL ℝ (WithLp.toLp 2 (g, (-1 : ℝ)))).comp
      (e.symm : (H × ℝ) →L[ℝ] WithLp 2 (H × ℝ)) ∈
    frechetNormalCone (epigraph f) (e (WithLp.toLp 2 (x, r))) ↔ _
  rw [← mem_frechetNormalCone_preimage_iff e, mem_innerFrechetNormalCone_iff]
  rfl

private lemma lowerSemicontinuous_add_of_ne_bot {H : Type*} [TopologicalSpace H]
    {f₁ f₂ : H → EReal} (hf₁ : LowerSemicontinuous f₁) (hf₂ : LowerSemicontinuous f₂)
    (hbot₁ : ∀ x, f₁ x ≠ ⊥) (hbot₂ : ∀ x, f₂ x ≠ ⊥) :
    LowerSemicontinuous (f₁ + f₂) := by
  intro x y hy
  change y < f₁ x + f₂ x at hy
  cases y with
  | bot =>
    refine Filter.Eventually.of_forall fun z ↦ ?_
    change ⊥ < f₁ z + f₂ z
    rw [bot_lt_iff_ne_bot]
    exact EReal.add_ne_bot_iff.2 ⟨hbot₁ z, hbot₂ z⟩
  | top => exact absurd hy not_top_lt
  | coe r =>
    by_cases h1 : f₁ x = ⊤
    · obtain ⟨b, hb⟩ := EReal.exists_between_coe_real (bot_lt_iff_ne_bot.2 (hbot₂ x))
      have h1' : ((r - b : ℝ) : EReal) < f₁ x := by rw [h1]; exact EReal.coe_lt_top _
      filter_upwards [hf₁ x ((r - b : ℝ) : EReal) h1', hf₂ x (b : EReal) hb.2] with z hz1 hz2
      change ((r : ℝ) : EReal) < f₁ z + f₂ z
      have hsum : ((r : ℝ) : EReal) = ((r - b : ℝ) : EReal) + (b : EReal) := by
        rw [← EReal.coe_add]; congr 1; ring
      rw [hsum]; exact EReal.add_lt_add hz1 hz2
    · by_cases h2 : f₂ x = ⊤
      · obtain ⟨a, ha⟩ := EReal.exists_between_coe_real (bot_lt_iff_ne_bot.2 (hbot₁ x))
        have h2' : ((r - a : ℝ) : EReal) < f₂ x := by rw [h2]; exact EReal.coe_lt_top _
        filter_upwards [hf₁ x (a : EReal) ha.2, hf₂ x ((r - a : ℝ) : EReal) h2'] with z hz1 hz2
        change ((r : ℝ) : EReal) < f₁ z + f₂ z
        have hsum : ((r : ℝ) : EReal) = (a : EReal) + ((r - a : ℝ) : EReal) := by
          rw [← EReal.coe_add]; congr 1; ring
        rw [hsum]; exact EReal.add_lt_add hz1 hz2
      · have h1_eq : f₁ x = ((f₁ x).toReal : EReal) := (EReal.coe_toReal h1 (hbot₁ x)).symm
        have h2_eq : f₂ x = ((f₂ x).toReal : EReal) := (EReal.coe_toReal h2 (hbot₂ x)).symm
        have hr_lt : r < (f₁ x).toReal + (f₂ x).toReal := by
          rw [h1_eq, h2_eq, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hy; exact hy
        let ε : ℝ := ((f₁ x).toReal + (f₂ x).toReal - r) / 2
        have hε : 0 < ε := by positivity
        have h1_lt : (((f₁ x).toReal - ε : ℝ) : EReal) < f₁ x :=
          (EReal.coe_lt_coe_iff.2 (by linarith)).trans_eq h1_eq.symm
        have h2_lt : (((f₂ x).toReal - ε : ℝ) : EReal) < f₂ x :=
          (EReal.coe_lt_coe_iff.2 (by linarith)).trans_eq h2_eq.symm
        filter_upwards [hf₁ x _ h1_lt, hf₂ x _ h2_lt] with z hz1 hz2
        change ((r : ℝ) : EReal) < f₁ z + f₂ z
        have hsum : ((r : ℝ) : EReal) =
            (((f₁ x).toReal - ε : ℝ) : EReal) + (((f₂ x).toReal - ε : ℝ) : EReal) := by
          rw [← EReal.coe_add]; congr 1; dsimp [ε]; ring
        rw [hsum]; exact EReal.add_lt_add hz1 hz2

/-! ### Subdifferentials and Lipschitz Properties at Infinity -/

section SubdiffAtInfDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Directional limiting subdifferential at infinity `\partial f(\infty; u)` in direction `u`. -/
@[expose] def innerDirInfLimitingSubdiff (f : H → EReal) (u : H) : Set H :=
  {ξ : H | ∃ (x : ℕ → H) (r : ℕ → ℝ) (v : ℕ → H) (μ : ℕ → ℝ),
    (∀ k, f (x k) ≠ ⊥ ∧ f (x k) ≤ (r k : EReal)) ∧
    dirTendstoAtInf x u ∧
    (∀ k, WithLp.toLp 2 (v k, μ k) ∈ innerFrechetNormalCone
      (WithLp.ofLp ⁻¹' epigraph f) (WithLp.toLp 2 (x k, r k))) ∧
    Tendsto v atTop (𝓝 ξ) ∧ Tendsto μ atTop (𝓝 (-1))}

theorem innerDirInfLimitingSubdiff_def (f : H → EReal) (u : H) :
    innerDirInfLimitingSubdiff f u = {ξ : H | ∃ (x : ℕ → H) (r : ℕ → ℝ) (v : ℕ → H) (μ : ℕ → ℝ),
      (∀ k, f (x k) ≠ ⊥ ∧ f (x k) ≤ (r k : EReal)) ∧ dirTendstoAtInf x u ∧
      (∀ k, WithLp.toLp 2 (v k, μ k) ∈ innerFrechetNormalCone
        (WithLp.ofLp ⁻¹' epigraph f) (WithLp.toLp 2 (x k, r k))) ∧
      Tendsto v atTop (𝓝 ξ) ∧ Tendsto μ atTop (𝓝 (-1))} := rfl

@[simp, grind =]
theorem mem_innerDirInfLimitingSubdiff_iff {f : H → EReal} {u ξ : H} :
    ξ ∈ innerDirInfLimitingSubdiff f u ↔
      ∃ (x : ℕ → H) (r : ℕ → ℝ) (v : ℕ → H) (μ : ℕ → ℝ),
        (∀ k, f (x k) ≠ ⊥ ∧ f (x k) ≤ (r k : EReal)) ∧ dirTendstoAtInf x u ∧
        (∀ k, WithLp.toLp 2 (v k, μ k) ∈ innerFrechetNormalCone
          (WithLp.ofLp ⁻¹' epigraph f) (WithLp.toLp 2 (x k, r k))) ∧
        Tendsto v atTop (𝓝 ξ) ∧ Tendsto μ atTop (𝓝 (-1)) := Iff.rfl

/-- Directional horizon subdifferential at infinity `\partial^\infty f(\infty; u)` in direction
`u`. -/
@[expose] def innerDirInfHorizonSubdiff (f : H → EReal) (u : H) : Set H :=
  {ξ : H | ∃ (x : ℕ → H) (r : ℕ → ℝ) (v : ℕ → H) (μ : ℕ → ℝ),
    (∀ k, f (x k) ≠ ⊥ ∧ f (x k) ≤ (r k : EReal)) ∧
    dirTendstoAtInf x u ∧
    (∀ k, WithLp.toLp 2 (v k, μ k) ∈ innerFrechetNormalCone
      (WithLp.ofLp ⁻¹' epigraph f) (WithLp.toLp 2 (x k, r k))) ∧
    Tendsto v atTop (𝓝 ξ) ∧ Tendsto μ atTop (𝓝 0)}

theorem innerDirInfHorizonSubdiff_def (f : H → EReal) (u : H) :
    innerDirInfHorizonSubdiff f u = {ξ : H | ∃ (x : ℕ → H) (r : ℕ → ℝ) (v : ℕ → H) (μ : ℕ → ℝ),
      (∀ k, f (x k) ≠ ⊥ ∧ f (x k) ≤ (r k : EReal)) ∧ dirTendstoAtInf x u ∧
      (∀ k, WithLp.toLp 2 (v k, μ k) ∈ innerFrechetNormalCone
        (WithLp.ofLp ⁻¹' epigraph f) (WithLp.toLp 2 (x k, r k))) ∧
      Tendsto v atTop (𝓝 ξ) ∧ Tendsto μ atTop (𝓝 0)} := rfl

@[simp, grind =]
theorem mem_innerDirInfHorizonSubdiff_iff {f : H → EReal} {u ξ : H} :
    ξ ∈ innerDirInfHorizonSubdiff f u ↔
      ∃ (x : ℕ → H) (r : ℕ → ℝ) (v : ℕ → H) (μ : ℕ → ℝ),
        (∀ k, f (x k) ≠ ⊥ ∧ f (x k) ≤ (r k : EReal)) ∧ dirTendstoAtInf x u ∧
        (∀ k, WithLp.toLp 2 (v k, μ k) ∈ innerFrechetNormalCone
          (WithLp.ofLp ⁻¹' epigraph f) (WithLp.toLp 2 (x k, r k))) ∧
        Tendsto v atTop (𝓝 ξ) ∧ Tendsto μ atTop (𝓝 0) := Iff.rfl

theorem innerDirInfLimitingSubdiff_subset_limitingSubdiffAtInfinity (f : H → EReal) (u : H) :
    innerDirInfLimitingSubdiff f u ⊆ limitingSubdiffAtInfinity f := by
  rintro ξ ⟨x, r, v, μ, hfr, hdir, hn, hv, hμ⟩
  refine ⟨x, fun k ↦ WithLp.toLp 2 (v k, μ k), fun k ↦ ⟨(hfr k).1, fun htop ↦
      not_le_of_gt (EReal.coe_lt_top (r k)) (htop ▸ (hfr k).2)⟩, hdir.1, fun k ↦ ?_, hv, hμ⟩
  exact innerFrechetNormalCone_subset_innerLimitingNormalCone _ _
    (innerFrechetNormalCone_epigraph_shift_up (hfr k).1 (hfr k).2 (hn k))

theorem innerDirInfHorizonSubdiff_subset_horizonSubdiffAtInfinity (f : H → EReal) (u : H) :
    innerDirInfHorizonSubdiff f u ⊆ horizonSubdiffAtInfinity f := by
  rintro ξ ⟨x, r, v, μ, hfr, hdir, hn, hv, hμ⟩
  refine ⟨x, fun k ↦ WithLp.toLp 2 (v k, μ k), fun k ↦ ⟨(hfr k).1, fun htop ↦
      not_le_of_gt (EReal.coe_lt_top (r k)) (htop ▸ (hfr k).2)⟩, hdir.1, fun k ↦ ?_, hv, hμ⟩
  exact innerFrechetNormalCone_subset_innerLimitingNormalCone _ _
    (innerFrechetNormalCone_epigraph_shift_up (hfr k).1 (hfr k).2 (hn k))

theorem smul_mem_innerDirInfHorizonSubdiff {f : H → EReal} {u ξ : H} {t : ℝ} (ht : 0 ≤ t)
    (hξ : ξ ∈ innerDirInfHorizonSubdiff f u) :
    t • ξ ∈ innerDirInfHorizonSubdiff f u := by
  obtain ⟨x, r, v, μ, hfr, hdir, hn, hv, hμ⟩ := hξ
  refine ⟨x, r, fun k ↦ t • v k, fun k ↦ t * μ k, hfr, hdir, fun k ↦ ?_,
    hv.const_smul t, by simpa [mul_zero] using hμ.const_mul t⟩
  convert smul_mem_innerFrechetNormalCone ht (hn k) using 1
  apply (WithLp.equiv 2 (H × ℝ)).injective
  exact Prod.ext rfl rfl

end SubdiffAtInfDefs

section LipschitzAtInf

/-- Directional Lipschitz continuity at infinity along a directional neighborhood
`dirInfNhds R δ u`. -/
@[expose] def IsDirLipschitzAtInf {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (u : E) : Prop :=
  ∃ L > (0 : ℝ), ∃ R > (0 : ℝ), ∃ δ > (0 : ℝ),
    ∀ x ∈ dirInfNhds R δ u, ∀ y ∈ dirInfNhds R δ u, |f x - f y| ≤ L * ‖x - y‖

theorem isDirLipschitzAtInf_def {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (u : E) :
    IsDirLipschitzAtInf f u ↔
      ∃ L > (0 : ℝ), ∃ R > (0 : ℝ), ∃ δ > (0 : ℝ),
        ∀ x ∈ dirInfNhds R δ u, ∀ y ∈ dirInfNhds R δ u, |f x - f y| ≤ L * ‖x - y‖ := Iff.rfl

@[simp, grind =]
theorem isDirLipschitzAtInf_iff {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {u : E} :
    IsDirLipschitzAtInf f u ↔
      ∃ L > (0 : ℝ), ∃ R > (0 : ℝ), ∃ δ > (0 : ℝ),
        ∀ x ∈ dirInfNhds R δ u, ∀ y ∈ dirInfNhds R δ u, |f x - f y| ≤ L * ‖x - y‖ := Iff.rfl

theorem IsLipschitzAtInfinity.isDirLipschitzAtInf {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} (hf : IsLipschitzAtInfinity f) (u : E) :
    IsDirLipschitzAtInf f u := by
  obtain ⟨L, hL, R, _, hlip⟩ := hf
  refine ⟨L, hL, max R 0, by positivity, 1, zero_lt_one, fun x hx y hy ↦ hlip x y ?_ ?_⟩
  · exact lt_of_le_of_lt (le_max_left R 0) hx.1
  · exact lt_of_le_of_lt (le_max_left R 0) hy.1

private lemma dirLip_norm_le_abs_mul_add_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → ℝ} {u : H} {L R δ : ℝ} (hL : 0 < L) (hδ : 0 < δ)
    (hlip : ∀ x ∈ dirInfNhds R δ u, ∀ y ∈ dirInfNhds R δ u, |f x - f y| ≤ L * ‖x - y‖)
    (hu : ‖u‖ = 1) {x : ℕ → H} {r : ℕ → ℝ} {v : ℕ → H} {μ : ℕ → ℝ}
    (hfr : ∀ k, (f (x k) : EReal) ≤ (r k : EReal)) (hdir : dirTendstoAtInf x u)
    (hn : ∀ k, WithLp.toLp 2 (v k, μ k) ∈ innerFrechetNormalCone
      (WithLp.ofLp ⁻¹' epigraph (fun z ↦ (f z : EReal))) (WithLp.toLp 2 (x k, r k))) :
    ∀ᶠ k in atTop, ‖v k‖ ≤ |μ k| * L + 1 := by
  let R' : ℝ := max R 0
  have hR' : 0 ≤ R' := le_max_right R 0
  filter_upwards [(dirTendstoAtInf_iff_forall_dirInfNhds hu).1 hdir (R' + 1) (δ / 2)
    (by positivity) (half_pos hδ)] with k hk
  have hxk_in : x k ∈ dirInfNhds R' δ u :=
    dirInfNhds_mono (by linarith) (half_lt_self hδ).le hk
  have hxk_int : x k ∈ interior (dirInfNhds R' δ u) :=
    mem_dirInfNhds_interior_of_lt hR' (by linarith) (half_lt_self hδ) hu hk
  obtain ⟨ρ₁, hρ₁, hball₁⟩ := Metric.isOpen_iff.1 isOpen_interior (x k) hxk_int
  have hnk := hn k
  rw [mem_innerFrechetNormalCone_iff_exists_pos] at hnk
  obtain ⟨ρ₂, hρ₂, hball₂⟩ := hnk.2 (1 / (1 + L)) (by positivity)
  by_cases hvk0 : v k = 0
  · rw [hvk0, norm_zero]; positivity
  · have hvk_pos : 0 < ‖v k‖ := norm_pos_iff.2 hvk0
    let t : ℝ := min (ρ₁ / (2 * ‖v k‖)) (ρ₂ / (2 * (1 + L) * ‖v k‖))
    have ht : 0 < t := by positivity
    let y : H := x k + t • v k
    have hyx_vec : y - x k = t • v k := by dsimp [y]; abel
    have hyx : ‖y - x k‖ = t * ‖v k‖ := by
      rw [hyx_vec, norm_smul, Real.norm_of_nonneg ht.le]
    have hy_ρ₁ : y ∈ Metric.ball (x k) ρ₁ := by
      rw [Metric.mem_ball, dist_eq_norm, hyx]
      calc t * ‖v k‖ ≤ (ρ₁ / (2 * ‖v k‖)) * ‖v k‖ :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) hvk_pos.le
        _ = ρ₁ / 2 := by field_simp [hvk_pos.ne']
        _ < ρ₁ := half_lt_self hρ₁
    have hy_nhds : y ∈ dirInfNhds R δ u :=
      dirInfNhds_mono (le_max_left R 0) le_rfl (interior_subset (hball₁ hy_ρ₁))
    have hxk_nhds : x k ∈ dirInfNhds R δ u :=
      dirInfNhds_mono (le_max_left R 0) le_rfl hxk_in
    have hfy_le : f y ≤ r k + L * ‖y - x k‖ := by
      have h1 : f y - f (x k) ≤ L * ‖y - x k‖ :=
        (le_abs_self _).trans (hlip y hy_nhds (x k) hxk_nhds)
      have h2 : f (x k) ≤ r k := EReal.coe_le_coe_iff.1 (hfr k)
      linarith
    let p : WithLp 2 (H × ℝ) := WithLp.toLp 2 (y, r k + L * ‖y - x k‖)
    have hsub : p - WithLp.toLp 2 (x k, r k) = WithLp.toLp 2 (y - x k, L * ‖y - x k‖) := by
      apply (WithLp.equiv 2 (H × ℝ)).injective
      refine Prod.ext rfl ?_
      change (r k + L * ‖y - x k‖) - r k = L * ‖y - x k‖
      ring
    have hp_norm : ‖p - WithLp.toLp 2 (x k, r k)‖ ≤ (1 + L) * (t * ‖v k‖) := by
      rw [hsub, ← sq_le_sq₀ (norm_nonneg _) (by positivity), WithLp.prod_norm_sq_eq_of_L2]
      change ‖y - x k‖ ^ 2 + ‖L * ‖y - x k‖‖ ^ 2 ≤ ((1 + L) * (t * ‖v k‖)) ^ 2
      rw [hyx, Real.norm_of_nonneg (mul_nonneg hL.le (mul_nonneg ht.le hvk_pos.le))]
      nlinarith [sq_nonneg (t * ‖v k‖), hL]
    have hp_lt : ‖p - WithLp.toLp 2 (x k, r k)‖ < ρ₂ := by
      calc ‖p - WithLp.toLp 2 (x k, r k)‖ ≤ (1 + L) * (t * ‖v k‖) := hp_norm
        _ ≤ (1 + L) * ((ρ₂ / (2 * (1 + L) * ‖v k‖)) * ‖v k‖) := by
            gcongr; exact min_le_right _ _
        _ = ρ₂ / 2 := by field_simp [hvk_pos.ne', (show 1 + L ≠ 0 by positivity)]
        _ < ρ₂ := half_lt_self hρ₂
    have hineq := hball₂ p (EReal.coe_le_coe_iff.2 hfy_le) hp_lt
    rw [hsub, WithLp.prod_inner_apply] at hineq
    simp only [hyx_vec, real_inner_smul_right, real_inner_self_eq_norm_sq,
      RCLike.inner_apply, conj_trivial] at hineq
    rw [← hyx_vec, ← hsub, hyx] at hineq
    have hrhs : (1 / (1 + L)) * ‖p - WithLp.toLp 2 (x k, r k)‖ ≤ t * ‖v k‖ := by
      calc (1 / (1 + L)) * ‖p - WithLp.toLp 2 (x k, r k)‖
          ≤ (1 / (1 + L)) * ((1 + L) * (t * ‖v k‖)) :=
            mul_le_mul_of_nonneg_left hp_norm (by positivity)
        _ = t * ‖v k‖ := by field_simp [(show 1 + L ≠ 0 by positivity)]
    have hmu_le : -(|μ k| * L) ≤ μ k * L := by
      have := neg_abs_le (μ k); nlinarith
    have hmul : -((t * ‖v k‖) * (|μ k| * L)) ≤ L * (t * ‖v k‖) * μ k := by
      nlinarith [mul_nonneg ht.le hvk_pos.le, hmu_le]
    have h2 : (t * ‖v k‖) * ‖v k‖ ≤ (t * ‖v k‖) * (|μ k| * L + 1) := by nlinarith
    exact (mul_le_mul_iff_right₀ (by positivity)).1 h2

theorem IsDirLipschitzAtInf.innerDirInfHorizonSubdiff_subset_singleton_zero {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {f : H → ℝ} {u : H}
    (hf : IsDirLipschitzAtInf f u) (hu : ‖u‖ = 1) :
    innerDirInfHorizonSubdiff (fun x ↦ (f x : EReal)) u ⊆ {0} := by
  obtain ⟨L, hL, R, _, δ, hδ, hlip⟩ := hf
  intro ξ hξ
  rw [mem_singleton_iff]
  by_contra hξ0
  have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.2 hξ0
  have h_all : ∀ m : ℕ, ((m : ℝ) + 2) * ‖ξ‖ ≤ 1 := fun m ↦ by
    obtain ⟨x', r', v', μ', hfr', hdir', hn', hv', hμ'⟩ :=
      smul_mem_innerDirInfHorizonSubdiff (by positivity : (0 : ℝ) ≤ (m : ℝ) + 2) hξ
    have hlim1' : Tendsto (fun k ↦ ‖v' k‖) atTop (𝓝 (((m : ℝ) + 2) * ‖ξ‖)) := by
      have h := (continuous_norm.tendsto (((m : ℝ) + 2) • ξ)).comp hv'
      rwa [norm_smul, Real.norm_of_nonneg (by positivity)] at h
    have hlim2' : Tendsto (fun k ↦ |μ' k| * L + 1) atTop (𝓝 1) := by
      simpa using (((continuous_abs.tendsto 0).comp hμ').mul_const L).add tendsto_const_nhds
    exact le_of_tendsto_of_tendsto hlim1' hlim2'
      (dirLip_norm_le_abs_mul_add_one hL hδ hlip hu (fun k ↦ (hfr' k).2) hdir' hn')
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ‖ξ‖)
  have h1 : 1 < (m : ℝ) * ‖ξ‖ := (div_lt_iff₀ hξ_pos).1 hm
  linarith [h_all m]

end LipschitzAtInf

/-! ### Epigraph Limiting Normal and Sequential Characterizations -/

section EpigraphAndSequential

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

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma exists_frechet_approx_seq_limiting [CompleteSpace H] {f : H → EReal}
    {u ξ : H} {c : ℝ} {x v : ℕ → H} {μ : ℕ → ℝ} (hdir : dirTendstoAtInf x u)
    (hn : ∀ k, WithLp.toLp 2 (v k, μ k) ∈ innerLimitingNormalCone
      (WithLp.ofLp ⁻¹' epigraph f) (WithLp.toLp 2 (x k, (f (x k)).toReal)))
    (hv : Tendsto v atTop (𝓝 ξ)) (hμ : Tendsto μ atTop (𝓝 c)) :
    ∃ (z : ℕ → H) (r : ℕ → ℝ) (v' : ℕ → H) (μ' : ℕ → ℝ),
      dirTendstoAtInf z u ∧
      (∀ k, WithLp.toLp 2 (v' k, μ' k) ∈ innerFrechetNormalCone
        (WithLp.ofLp ⁻¹' epigraph f) (WithLp.toLp 2 (z k, r k))) ∧
      Tendsto v' atTop (𝓝 ξ) ∧ Tendsto μ' atTop (𝓝 c) := by
  have hstep : ∀ k : ℕ, ∃ (z : H) (r : ℝ) (v' : H) (μ' : ℝ),
      WithLp.toLp 2 (v', μ') ∈ innerFrechetNormalCone
        (WithLp.ofLp ⁻¹' epigraph f) (WithLp.toLp 2 (z, r)) ∧
      ‖z - x k‖ ≤ (1 : ℝ) / ((k : ℝ) + 1) ∧
      ‖v' - v k‖ ≤ (1 : ℝ) / ((k : ℝ) + 1) ∧
      |μ' - μ k| ≤ (1 : ℝ) / ((k : ℝ) + 1) := fun k ↦ by
    obtain ⟨p', w', _, hp'_lim, hw'_lim, hw'⟩ :=
      mem_innerLimitingNormalCone_iff_exists_seq.1 (hn k)
    obtain ⟨m, hm1, hm2⟩ :=
      ((hp'_lim.eventually (Metric.ball_mem_nhds _ (inv_nat_pos k))).and
        (hw'_lim.eventually (Metric.ball_mem_nhds _ (inv_nat_pos k)))).exists
    have hb1 := prodLp_sub_bounds (p' m) (x k) ((f (x k)).toReal) _ (inv_nat_pos k).le
      (by simpa [dist_eq_norm] using Metric.mem_ball.1 hm1)
    have hb2 := prodLp_sub_bounds (w' m) (v k) (μ k) _ (inv_nat_pos k).le
      (by simpa [dist_eq_norm] using Metric.mem_ball.1 hm2)
    exact ⟨(p' m).ofLp.1, (p' m).ofLp.2, (w' m).ofLp.1, (w' m).ofLp.2,
      hw' m, hb1.1, hb2.1, hb2.2⟩
  choose z r v' μ' hw' hzx hvv hμμ using hstep
  refine ⟨z, r, v', μ',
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

/-- **Epigraph limiting normal characterization of `innerDirInfLimitingSubdiff`**. -/
theorem mem_innerDirInfLimitingSubdiff_iff_exists_seq_limiting [CompleteSpace H]
    {f : H → EReal} {u ξ : H} :
    ξ ∈ innerDirInfLimitingSubdiff f u ↔
      ∃ (x : ℕ → H) (v : ℕ → H) (μ : ℕ → ℝ),
        (∀ k, f (x k) ≠ ⊥ ∧ f (x k) ≠ ⊤) ∧
        dirTendstoAtInf x u ∧
        (∀ k, WithLp.toLp 2 (v k, μ k) ∈ innerLimitingNormalCone
          (WithLp.ofLp ⁻¹' epigraph f) (WithLp.toLp 2 (x k, (f (x k)).toReal))) ∧
        Tendsto v atTop (𝓝 ξ) ∧ Tendsto μ atTop (𝓝 (-1)) := by
  constructor
  · rintro ⟨x, r, v, μ, hfr, hdir, hn, hv, hμ⟩
    refine ⟨x, v, μ, fun k ↦ ⟨(hfr k).1, fun htop ↦
        not_le_of_gt (EReal.coe_lt_top (r k)) (htop ▸ (hfr k).2)⟩, hdir, fun k ↦ ?_, hv, hμ⟩
    exact innerFrechetNormalCone_subset_innerLimitingNormalCone _ _
      (innerFrechetNormalCone_epigraph_shift_up (hfr k).1 (hfr k).2 (hn k))
  · rintro ⟨x, v, μ, _, hdir, hn, hv, hμ⟩
    obtain ⟨z, r, v', μ', hz_dir, hw', hv'_lim, hμ'_lim⟩ :=
      exists_frechet_approx_seq_limiting hdir hn hv hμ
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (hμ'_lim.eventually (Iio_mem_nhds (by norm_num : (-1 : ℝ) < 0)))
    refine ⟨fun k ↦ z (k + N), fun k ↦ r (k + N), fun k ↦ v' (k + N), fun k ↦ μ' (k + N),
      fun k ↦ ?_,
      ⟨hz_dir.1.comp (tendsto_add_atTop_nat N), hz_dir.2.comp (tendsto_add_atTop_nat N)⟩,
      fun k ↦ hw' (k + N), hv'_lim.comp (tendsto_add_atTop_nat N),
      hμ'_lim.comp (tendsto_add_atTop_nat N)⟩
    have hfeq := eq_coe_of_mem_innerFrechetNormalCone_epigraph_of_snd_neg
      (hw' (k + N)) (hN (k + N) (Nat.le_add_left N k))
    exact ⟨by rw [hfeq]; exact EReal.coe_ne_bot _, (hw' (k + N)).1⟩

/-- **Epigraph limiting normal characterization of `innerDirInfHorizonSubdiff`**. -/
theorem mem_innerDirInfHorizonSubdiff_iff_exists_seq_limiting [CompleteSpace H]
    {f : H → EReal} (hbot : ∀ x, f x ≠ ⊥) {u ξ : H} :
    ξ ∈ innerDirInfHorizonSubdiff f u ↔
      ∃ (x : ℕ → H) (v : ℕ → H) (μ : ℕ → ℝ),
        (∀ k, f (x k) ≠ ⊥ ∧ f (x k) ≠ ⊤) ∧
        dirTendstoAtInf x u ∧
        (∀ k, WithLp.toLp 2 (v k, μ k) ∈ innerLimitingNormalCone
          (WithLp.ofLp ⁻¹' epigraph f) (WithLp.toLp 2 (x k, (f (x k)).toReal))) ∧
        Tendsto v atTop (𝓝 ξ) ∧ Tendsto μ atTop (𝓝 0) := by
  constructor
  · rintro ⟨x, r, v, μ, hfr, hdir, hn, hv, hμ⟩
    refine ⟨x, v, μ, fun k ↦ ⟨(hfr k).1, fun htop ↦
        not_le_of_gt (EReal.coe_lt_top (r k)) (htop ▸ (hfr k).2)⟩, hdir, fun k ↦ ?_, hv, hμ⟩
    exact innerFrechetNormalCone_subset_innerLimitingNormalCone _ _
      (innerFrechetNormalCone_epigraph_shift_up (hfr k).1 (hfr k).2 (hn k))
  · rintro ⟨x, v, μ, _, hdir, hn, hv, hμ⟩
    obtain ⟨z, r, v', μ', hz_dir, hw', hv'_lim, hμ'_lim⟩ :=
      exists_frechet_approx_seq_limiting hdir hn hv hμ
    exact ⟨z, r, v', μ', fun k ↦ ⟨hbot (z k), (hw' k).1⟩, hz_dir, hw', hv'_lim, hμ'_lim⟩

/-- Sequential Fréchet-subdifferential outer-limit characterization of
`innerDirInfLimitingSubdiff`. -/
theorem innerDirInfLimitingSubdiff_eq_limsup_frechet (f : H → EReal) (u : H) :
    innerDirInfLimitingSubdiff f u =
      {ξ : H | ∃ (x ξs : ℕ → H), (∀ k, ξs k ∈ innerFrechetSubdiff f (x k)) ∧
        dirTendstoAtInf x u ∧ Tendsto ξs atTop (𝓝 ξ)} := by
  ext ξ
  constructor
  · rintro ⟨x, r, v, μ, hfr, hdir, hn, hv, hμ⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (hμ.eventually (Iio_mem_nhds (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))))
    refine ⟨fun k ↦ x (k + N), fun k ↦ (-μ (k + N))⁻¹ • v (k + N), fun k ↦ ?_,
      ⟨hdir.1.comp (tendsto_add_atTop_nat N), hdir.2.comp (tendsto_add_atTop_nat N)⟩, ?_⟩
    · have hμ_neg : μ (k + N) < 0 := lt_trans (hN (k + N) (Nat.le_add_left N k)) (by norm_num)
      have hc_pos : 0 < -μ (k + N) := neg_pos.2 hμ_neg
      have hfeq := eq_coe_of_mem_innerFrechetNormalCone_epigraph_of_snd_neg (hn (k + N)) hμ_neg
      rw [mem_innerFrechetSubdiff_iff_prodLp_mem_innerFrechetNormalCone_epigraph hfeq]
      convert smul_mem_innerFrechetNormalCone (inv_nonneg.2 hc_pos.le) (hn (k + N)) using 1
      apply (WithLp.equiv 2 (H × ℝ)).injective
      simp only [WithLp.equiv_apply, WithLp.ofLp_smul]
      refine Prod.ext rfl ?_
      change (-1 : ℝ) = (-μ (k + N))⁻¹ * μ (k + N)
      have hne : μ (k + N) ≠ 0 := hμ_neg.ne
      field_simp [hne]
    · have hc_lim : Tendsto (fun k ↦ (-μ (k + N))⁻¹) atTop (𝓝 1) := by
        simpa using ((hμ.comp (tendsto_add_atTop_nat N)).neg).inv₀ (by norm_num : -(-1 : ℝ) ≠ 0)
      simpa [one_smul] using hc_lim.smul (hv.comp (tendsto_add_atTop_nat N))
  · rintro ⟨x, ξs, hξs, hdir, hlim⟩
    refine ⟨x, fun k ↦ (f (x k)).toReal, ξs, fun _ ↦ (-1 : ℝ),
      fun k ↦ ⟨(hξs k).1, (EReal.coe_toReal (hξs k).2.1 (hξs k).1).symm.le⟩, hdir,
      fun k ↦ (mem_innerFrechetSubdiff_iff_prodLp_mem_innerFrechetNormalCone_epigraph
        (EReal.coe_toReal (hξs k).2.1 (hξs k).1).symm).1 (hξs k),
      hlim, tendsto_const_nhds⟩

/-- Sequential limiting-subdifferential outer-limit characterization of
`innerDirInfLimitingSubdiff`. -/
theorem innerDirInfLimitingSubdiff_eq_limsup_limiting [CompleteSpace H] (f : H → EReal) (u : H) :
    innerDirInfLimitingSubdiff f u =
      {ξ : H | ∃ (x ξs : ℕ → H), (∀ k, ξs k ∈ innerLimitingSubdiff f (x k)) ∧
        dirTendstoAtInf x u ∧ Tendsto ξs atTop (𝓝 ξ)} := by
  ext ξ
  constructor
  · intro hξ
    rw [innerDirInfLimitingSubdiff_eq_limsup_frechet] at hξ
    obtain ⟨x, ξs, hξs, hdir, hlim⟩ := hξ
    exact ⟨x, ξs, fun k ↦ innerFrechetSubdiff_subset_innerLimitingSubdiff f (x k) (hξs k),
      hdir, hlim⟩
  · rintro ⟨x, ξs, hξs, hdir, hlim⟩
    rw [mem_innerDirInfLimitingSubdiff_iff_exists_seq_limiting]
    refine ⟨x, ξs, fun _ ↦ (-1 : ℝ),
      fun k ↦ ⟨ne_bot_of_mem_limitingSubdiff (hξs k), ne_top_of_mem_limitingSubdiff (hξs k)⟩,
      hdir, fun k ↦ (mem_innerLimitingSubdiff_iff_prodLp_mem_innerLimitingNormalCone_epigraph
        (EReal.coe_toReal (ne_top_of_mem_limitingSubdiff (hξs k))
          (ne_bot_of_mem_limitingSubdiff (hξs k))).symm).1 (hξs k),
      hlim, tendsto_const_nhds⟩

private lemma exists_frechet_approx_of_mem_innerHorizonSubdiff
    [CompleteSpace H] {f : H → EReal} {x v : H}
    (hv : v ∈ innerHorizonSubdiff f x) {ε : ℝ} (hε : 0 < ε) :
    ∃ (z d : H) (t : ℝ), 0 < t ∧ t ≤ ε ∧ d ∈ innerFrechetSubdiff f z ∧
      ‖z - x‖ ≤ ε ∧ ‖t • d - v‖ ≤ ε := by
  obtain ⟨_, _, u', d', t', ht'_pos, ht'_lim, hd'_mem, hu'_lim, _, htd'_lim⟩ :=
    mem_innerHorizonSubdiff_iff_exists_seq.1 hv
  obtain ⟨m, hm1, hm2, hm3⟩ :=
    ((ht'_lim.eventually (Metric.ball_mem_nhds 0 hε)).and
      ((hu'_lim.eventually (Metric.ball_mem_nhds x hε)).and
        (htd'_lim.eventually (Metric.ball_mem_nhds v hε)))).exists
  have ht_lt : t' m < ε :=
    (le_abs_self _).trans_lt (by simpa [Real.dist_eq] using Metric.mem_ball.1 hm1)
  exact ⟨u' m, d' m, t' m, ht'_pos m, ht_lt.le, hd'_mem m,
    le_of_lt (by simpa [dist_eq_norm] using Metric.mem_ball.1 hm2),
    le_of_lt (by simpa [dist_eq_norm] using Metric.mem_ball.1 hm3)⟩

/-- Sequential scaled limiting-subdifferential characterization of `innerDirInfHorizonSubdiff`
for proper lower semicontinuous functions in finite dimensions. -/
theorem innerDirInfHorizonSubdiff_eq_limsup_smul_limiting [FiniteDimensional ℝ H]
    {f : H → EReal} (hf : LowerSemicontinuous f) (hbot : ∀ x, f x ≠ ⊥) (u : H) :
    innerDirInfHorizonSubdiff f u =
      {ξ : H | ∃ (x ξs : ℕ → H) (t : ℕ → ℝ), (∀ k, 0 < t k) ∧ Tendsto t atTop (𝓝 0) ∧
        (∀ k, ξs k ∈ innerLimitingSubdiff f (x k)) ∧ dirTendstoAtInf x u ∧
        Tendsto (fun k ↦ t k • ξs k) atTop (𝓝 ξ)} := by
  ext ξ
  constructor
  · rintro ⟨x, r, v, μ, hfr, hdir, hn, hv, hμ⟩
    have hstep : ∀ k : ℕ, ∃ (z : H) (g : H) (t : ℝ),
        0 < t ∧ t ≤ |μ k| + (1 : ℝ) / ((k : ℝ) + 1) ∧
        g ∈ innerLimitingSubdiff f z ∧
        ‖z - x k‖ ≤ (1 : ℝ) / ((k : ℝ) + 1) ∧
        ‖t • g - v k‖ ≤ (1 : ℝ) / ((k : ℝ) + 1) := fun k ↦ by
      rcases lt_or_eq_of_le (snd_nonpos_of_mem_innerFrechetNormalCone_epigraph (hn k)) with
        hμ_neg | hμ_zero
      · have hc_pos : 0 < -μ k := neg_pos.2 hμ_neg
        have hfeq := eq_coe_of_mem_innerFrechetNormalCone_epigraph_of_snd_neg (hn k) hμ_neg
        have hg_fr : (-μ k)⁻¹ • v k ∈ innerFrechetSubdiff f (x k) := by
          rw [mem_innerFrechetSubdiff_iff_prodLp_mem_innerFrechetNormalCone_epigraph hfeq]
          convert smul_mem_innerFrechetNormalCone (inv_nonneg.2 hc_pos.le) (hn k) using 1
          apply (WithLp.equiv 2 (H × ℝ)).injective
          simp only [WithLp.equiv_apply, WithLp.ofLp_smul]
          refine Prod.ext rfl ?_
          change (-1 : ℝ) = (-μ k)⁻¹ * μ k
          have hne : μ k ≠ 0 := hμ_neg.ne
          field_simp [hne]
        refine ⟨x k, (-μ k)⁻¹ • v k, -μ k, hc_pos, by linarith [neg_le_abs (μ k), inv_nat_pos k],
          innerFrechetSubdiff_subset_innerLimitingSubdiff f (x k) hg_fr,
          by simpa using (inv_nat_pos k).le, ?_⟩
        rw [smul_smul, mul_inv_cancel₀ hc_pos.ne', one_smul, sub_self, norm_zero]
        exact (inv_nat_pos k).le
      · have hn_shift := innerFrechetNormalCone_epigraph_shift_up (hfr k).1 (hfr k).2 (hn k)
        rw [hμ_zero] at hn_shift
        have htop : f (x k) ≠ ⊤ := fun htop ↦
          not_le_of_gt (EReal.coe_lt_top (r k)) (htop ▸ (hfr k).2)
        have hlsc := hf.isLocallyLowerSemicontinuousAt (hfr k).1 htop
        have hvk_hor : v k ∈ innerHorizonSubdiff f (x k) := by
          rw [mem_innerHorizonSubdiff_iff,
            ← mem_horizonSubdiff_iff_comp_fst_mem_limitingNormalCone hlsc]
          let e : WithLp 2 (H × ℝ) ≃L[ℝ] (H × ℝ) := WithLp.prodContinuousLinearEquiv 2 ℝ H ℝ
          have hlin : (innerSL ℝ (WithLp.toLp 2 (v k, (0 : ℝ)))).comp
              (e.symm : (H × ℝ) →L[ℝ] WithLp 2 (H × ℝ)) =
              (innerSL ℝ (v k)).comp (ContinuousLinearMap.fst ℝ H ℝ) :=
            ContinuousLinearMap.ext fun ⟨w, s⟩ ↦ by simp [e, WithLp.prod_inner_apply]
          rw [← hlin]
          change (innerSL ℝ (WithLp.toLp 2 (v k, (0 : ℝ)))).comp
              (e.symm : (H × ℝ) →L[ℝ] WithLp 2 (H × ℝ)) ∈
            limitingNormalCone (epigraph f) (e (WithLp.toLp 2 (x k, (f (x k)).toReal)))
          rw [← mem_limitingNormalCone_preimage_iff e, ← mem_innerLimitingNormalCone_iff]
          exact innerFrechetNormalCone_subset_innerLimitingNormalCone _ _ hn_shift
        obtain ⟨u', d', t', ht'_pos, ht'_le, hd'_mem, hu'_le, htd'_le⟩ :=
          exists_frechet_approx_of_mem_innerHorizonSubdiff hvk_hor (inv_nat_pos k)
        exact ⟨u', d', t', ht'_pos, by linarith [abs_nonneg (μ k)],
          innerFrechetSubdiff_subset_innerLimitingSubdiff f u' hd'_mem, hu'_le, htd'_le⟩
    choose z g t ht_pos ht_le hg_mem hzx htgv using hstep
    refine ⟨z, g, t, ht_pos,
      squeeze_zero (fun k ↦ (ht_pos k).le) ht_le
        (by simpa using ((continuous_abs.tendsto 0).comp hμ).add tendsto_inv_nat),
      hg_mem,
      dirTendstoAtInf_of_sub_tendsto_zero hdir
        (squeeze_zero (fun _ ↦ norm_nonneg _) hzx tendsto_inv_nat), ?_⟩
    have h0 : Tendsto (fun k ↦ t k • g k - v k) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.2
        (squeeze_zero (fun _ ↦ norm_nonneg _) htgv tendsto_inv_nat)
    simpa using h0.add hv
  · rintro ⟨x, ξs, t, ht_pos, ht_lim, hξs, hdir, hlim⟩
    rw [mem_innerDirInfHorizonSubdiff_iff_exists_seq_limiting hbot]
    refine ⟨x, fun k ↦ t k • ξs k, fun k ↦ -t k,
      fun k ↦ ⟨ne_bot_of_mem_limitingSubdiff (hξs k), ne_top_of_mem_limitingSubdiff (hξs k)⟩,
      hdir, fun k ↦ ?_, hlim, by simpa using ht_lim.neg⟩
    have hn := (mem_innerLimitingSubdiff_iff_prodLp_mem_innerLimitingNormalCone_epigraph
      (EReal.coe_toReal (ne_top_of_mem_limitingSubdiff (hξs k))
        (ne_bot_of_mem_limitingSubdiff (hξs k))).symm).1 (hξs k)
    convert smul_mem_innerLimitingNormalCone (ht_pos k).le hn using 1
    apply (WithLp.equiv 2 (H × ℝ)).injective
    exact Prod.ext rfl (by simp)

/-- Outer limits of `innerHorizonSubdiff f (x k)` along `x k →_u ∞` lie inside
`innerDirInfHorizonSubdiff f u`. -/
theorem limsup_horizon_subset_innerDirInfHorizonSubdiff [CompleteSpace H] (f : H → EReal) (u : H) :
    {ξ : H | ∃ (x ξs : ℕ → H), (∀ k, ξs k ∈ innerHorizonSubdiff f (x k)) ∧
      dirTendstoAtInf x u ∧ Tendsto ξs atTop (𝓝 ξ)} ⊆
    innerDirInfHorizonSubdiff f u := by
  rintro ξ ⟨x, ξs, hξs, hdir, hlim⟩
  choose z d t ht_pos ht_le hd_mem hzd htd using
    fun k ↦ exists_frechet_approx_of_mem_innerHorizonSubdiff (hξs k) (inv_nat_pos k)
  refine ⟨z, fun k ↦ (f (z k)).toReal, fun k ↦ t k • d k, fun k ↦ -t k,
    fun k ↦ ⟨(hd_mem k).1, (EReal.coe_toReal (hd_mem k).2.1 (hd_mem k).1).symm.le⟩,
    dirTendstoAtInf_of_sub_tendsto_zero hdir
      (squeeze_zero (fun _ ↦ norm_nonneg _) hzd tendsto_inv_nat),
    fun k ↦ ?_, ?_, ?_⟩
  · have hn := (mem_innerFrechetSubdiff_iff_prodLp_mem_innerFrechetNormalCone_epigraph
      (EReal.coe_toReal (hd_mem k).2.1 (hd_mem k).1).symm).1 (hd_mem k)
    convert smul_mem_innerFrechetNormalCone (ht_pos k).le hn using 1
    apply (WithLp.equiv 2 (H × ℝ)).injective
    exact Prod.ext rfl (by simp)
  · have h0 : Tendsto (fun k ↦ t k • d k - ξs k) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.2
        (squeeze_zero (fun _ ↦ norm_nonneg _) htd tendsto_inv_nat)
    simpa using h0.add hlim
  · simpa using (squeeze_zero (fun k ↦ (ht_pos k).le) ht_le tendsto_inv_nat).neg

end EpigraphAndSequential

/-! ### Indicator Function Identities and Global Union Characterizations -/

section IndicatorAndGlobal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] in
private lemma epigraph_charIndicator_eq (Ω : Set H) :
    (WithLp.ofLp ⁻¹' epigraph (charIndicator Ω) : Set (WithLp 2 (H × ℝ))) =
      WithLp.ofLp ⁻¹' (Ω ×ˢ Set.Ici (0 : ℝ)) := by
  ext p
  simp only [mem_preimage, mem_epigraph_iff, mem_prod, mem_Ici]
  by_cases hx : p.fst ∈ Ω
  · simp [hx]
  · simp [hx]

/-- For the indicator function `charIndicator Ω`, the directional limiting subdifferential at
infinity in direction `u` coincides with `innerDirInfNormalCone Ω u`. -/
theorem innerDirInfLimitingSubdiff_charIndicator_eq (Ω : Set H) (u : H) :
    innerDirInfLimitingSubdiff (charIndicator Ω) u = innerDirInfNormalCone Ω u := by
  ext ξ
  constructor
  · rintro ⟨x, r, v, μ, _, hdir, hn, hv, _⟩
    refine ⟨x, v, fun k ↦ ?_, hdir, hv⟩
    have hnk := hn k
    rw [epigraph_charIndicator_eq, mem_innerFrechetNormalCone_prodLp_iff] at hnk
    exact hnk.1
  · rintro ⟨x, v, hv_mem, hdir, hv⟩
    refine ⟨x, fun _ ↦ (0 : ℝ), v, fun _ ↦ (-1 : ℝ),
      fun k ↦ ⟨charIndicator_ne_bot Ω (x k),
        by rw [charIndicator_of_mem (hv_mem k).1]; exact le_rfl⟩,
      hdir, fun k ↦ ?_, hv, tendsto_const_nhds⟩
    rw [epigraph_charIndicator_eq, mem_innerFrechetNormalCone_prodLp_iff]
    refine ⟨hv_mem k, ?_⟩
    rw [mem_innerFrechetNormalCone_iff_exists_pos]
    refine ⟨le_rfl, fun ε hε ↦ ⟨1, zero_lt_one, fun y hy _ ↦ ?_⟩⟩
    have hy0 : 0 ≤ y := hy
    simp only [WithLp.toLp_snd, sub_zero, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs]
    linarith [mul_nonneg hε.le (abs_nonneg y)]

/-- For the indicator function `charIndicator Ω`, the directional horizon subdifferential at
infinity in direction `u` coincides with `innerDirInfNormalCone Ω u`. -/
theorem innerDirInfHorizonSubdiff_charIndicator_eq (Ω : Set H) (u : H) :
    innerDirInfHorizonSubdiff (charIndicator Ω) u = innerDirInfNormalCone Ω u := by
  ext ξ
  constructor
  · rintro ⟨x, r, v, μ, _, hdir, hn, hv, _⟩
    refine ⟨x, v, fun k ↦ ?_, hdir, hv⟩
    have hnk := hn k
    rw [epigraph_charIndicator_eq, mem_innerFrechetNormalCone_prodLp_iff] at hnk
    exact hnk.1
  · rintro ⟨x, v, hv_mem, hdir, hv⟩
    refine ⟨x, fun _ ↦ (0 : ℝ), v, fun _ ↦ (0 : ℝ),
      fun k ↦ ⟨charIndicator_ne_bot Ω (x k),
        by rw [charIndicator_of_mem (hv_mem k).1]; exact le_rfl⟩,
      hdir, fun k ↦ ?_, hv, tendsto_const_nhds⟩
    rw [epigraph_charIndicator_eq, mem_innerFrechetNormalCone_prodLp_iff]
    exact ⟨hv_mem k, zero_mem_innerFrechetNormalCone_iff.2 le_rfl⟩

private lemma mem_asymptoticCone_dom_of_dirTendstoAtInf
    {f : H → EReal} {x : ℕ → H} {u : H}
    (hu_sph : u ∈ Metric.sphere (0 : H) 1) (hfin : ∀ k, f (x k) ≠ ⊥ ∧ f (x k) ≠ ⊤)
    (hdir : dirTendstoAtInf x u) :
    u ∈ asymptoticCone ℝ {z : H | f z ≠ ⊥ ∧ f z ≠ ⊤} :=
  (mem_asymptoticCone_iff_exists_seq_of_norm_eq_one
    (by simpa [Metric.mem_sphere, dist_zero_right] using hu_sph)).2 ⟨x, hfin, hdir.1, hdir.2⟩

/-- **Union over unit asymptotic directions**: `limitingSubdiffAtInfinity f` is the union of
`innerDirInfLimitingSubdiff f u` over
`u ∈ asymptoticCone ℝ {x | f x ≠ ⊥ ∧ f x ≠ ⊤} ∩ Metric.sphere 0 1`. -/
theorem limitingSubdiffAtInfinity_eq_iUnion_innerDirInfLimitingSubdiff [FiniteDimensional ℝ H]
    (f : H → EReal) :
    limitingSubdiffAtInfinity f =
      ⋃ u ∈ asymptoticCone ℝ {x : H | f x ≠ ⊥ ∧ f x ≠ ⊤} ∩ Metric.sphere (0 : H) 1,
        innerDirInfLimitingSubdiff f u := by
  ext ξ
  constructor
  · rintro ⟨x, w, hfin, hx_inf, hn, hv, hμ⟩
    obtain ⟨u, φ, hφ, hu_sph, hdir⟩ := exists_dirTendstoAtInf_subseq hx_inf
    refine mem_iUnion₂.2 ⟨u, ⟨mem_asymptoticCone_dom_of_dirTendstoAtInf hu_sph
      (fun k ↦ hfin (φ k)) hdir, hu_sph⟩, ?_⟩
    rw [mem_innerDirInfLimitingSubdiff_iff_exists_seq_limiting]
    exact ⟨fun k ↦ x (φ k), fun k ↦ (w (φ k)).fst, fun k ↦ (w (φ k)).snd,
      fun k ↦ hfin (φ k), hdir, fun k ↦ by
        rw [show WithLp.toLp 2 ((w (φ k)).fst, (w (φ k)).snd) = w (φ k) from
          (WithLp.equiv 2 (H × ℝ)).injective (Prod.ext rfl rfl)]
        exact hn (φ k),
      hv.comp hφ.tendsto_atTop, hμ.comp hφ.tendsto_atTop⟩
  · intro h
    obtain ⟨u, _, hξ⟩ := mem_iUnion₂.1 h
    exact innerDirInfLimitingSubdiff_subset_limitingSubdiffAtInfinity f u hξ

/-- **Union over unit asymptotic directions**: `horizonSubdiffAtInfinity f` is the union of
`innerDirInfHorizonSubdiff f u` over
`u ∈ asymptoticCone ℝ {x | f x ≠ ⊥ ∧ f x ≠ ⊤} ∩ Metric.sphere 0 1`. -/
theorem horizonSubdiffAtInfinity_eq_iUnion_innerDirInfHorizonSubdiff [FiniteDimensional ℝ H]
    {f : H → EReal} (hbot : ∀ x, f x ≠ ⊥) :
    horizonSubdiffAtInfinity f =
      ⋃ u ∈ asymptoticCone ℝ {x : H | f x ≠ ⊥ ∧ f x ≠ ⊤} ∩ Metric.sphere (0 : H) 1,
        innerDirInfHorizonSubdiff f u := by
  ext ξ
  constructor
  · rintro ⟨x, w, hfin, hx_inf, hn, hv, hμ⟩
    obtain ⟨u, φ, hφ, hu_sph, hdir⟩ := exists_dirTendstoAtInf_subseq hx_inf
    refine mem_iUnion₂.2 ⟨u, ⟨mem_asymptoticCone_dom_of_dirTendstoAtInf hu_sph
      (fun k ↦ hfin (φ k)) hdir, hu_sph⟩, ?_⟩
    rw [mem_innerDirInfHorizonSubdiff_iff_exists_seq_limiting hbot]
    exact ⟨fun k ↦ x (φ k), fun k ↦ (w (φ k)).fst, fun k ↦ (w (φ k)).snd,
      fun k ↦ hfin (φ k), hdir, fun k ↦ by
        rw [show WithLp.toLp 2 ((w (φ k)).fst, (w (φ k)).snd) = w (φ k) from
          (WithLp.equiv 2 (H × ℝ)).injective (Prod.ext rfl rfl)]
        exact hn (φ k),
      hv.comp hφ.tendsto_atTop, hμ.comp hφ.tendsto_atTop⟩
  · intro h
    obtain ⟨u, _, hξ⟩ := mem_iUnion₂.1 h
    exact innerDirInfHorizonSubdiff_subset_horizonSubdiffAtInfinity f u hξ

end IndicatorAndGlobal

/-! ### Nonemptiness and Directional Sum Rules at Infinity -/

section NonemptinessAndSumRule

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- **Nonemptiness at infinity**: for a proper lower semicontinuous function `f : H → EReal`
and a unit asymptotic direction `u` of `{x | f x ≠ ⊤}`, either `innerDirInfLimitingSubdiff f u`
is nonempty or `innerDirInfHorizonSubdiff f u` contains a nonzero vector. -/
theorem nonempty_innerDirInfLimitingSubdiff_union_innerDirInfHorizonSubdiff
    {f : H → EReal} (hf : LowerSemicontinuous f) (hbot : ∀ x, f x ≠ ⊥)
    {u : H} (hu : ‖u‖ = 1) (hu_dom : u ∈ asymptoticCone ℝ {x : H | f x ≠ ⊤}) :
    (innerDirInfLimitingSubdiff f u ∪ (innerDirInfHorizonSubdiff f u \ {0})).Nonempty := by
  obtain ⟨z, hz_dom, hz_inf, hz_dir⟩ :=
    (mem_asymptoticCone_iff_exists_seq_of_norm_eq_one hu).1 hu_dom
  let E : Set (WithLp 2 (H × ℝ)) := WithLp.ofLp ⁻¹' epigraph f
  have hepi_eq : epigraph f =
      (fun q : H × ℝ ↦ (q.1, (q.2 : EReal))) ⁻¹' {q : H × EReal | f q.1 ≤ q.2} := by
    ext q; exact mem_epigraph_iff
  have hE_cl : IsClosed E := by
    change IsClosed (WithLp.ofLp ⁻¹' epigraph f)
    rw [hepi_eq]
    exact hf.isClosed_epigraph.preimage ((continuous_fst.prodMk
      (continuous_coe_real_ereal.comp continuous_snd)).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ H ℝ).continuous)
  let p : ℕ → WithLp 2 (H × ℝ) := fun k ↦ WithLp.toLp 2 (z k, (f (z k)).toReal)
  have hp_fr : ∀ k, p k ∈ frontier E := fun k ↦ by
    have hfk : f (z k) = ((f (z k)).toReal : EReal) :=
      (EReal.coe_toReal (hz_dom k) (hbot (z k))).symm
    have hpE : p k ∈ E := by change f (z k) ≤ ((f (z k)).toReal : EReal); exact hfk.le
    rw [frontier_eq_closure_inter_closure, mem_inter_iff]
    refine ⟨subset_closure hpE, Metric.mem_closure_iff.2 fun ε hε ↦ ?_⟩
    refine ⟨WithLp.toLp 2 (z k, (f (z k)).toReal - ε / 2), ?_, ?_⟩
    · intro hmem
      have hle : f (z k) ≤ ((f (z k)).toReal - ε / 2 : ℝ) := mem_epigraph_iff.1 hmem
      have hle' : ((f (z k)).toReal : EReal) ≤ ((f (z k)).toReal - ε / 2 : ℝ) := hfk ▸ hle
      rw [EReal.coe_le_coe_iff] at hle'
      linarith
    · rw [dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) hε.le, WithLp.prod_norm_sq_eq_of_L2]
      have hfst : (p k - WithLp.toLp 2 (z k, (f (z k)).toReal - ε / 2)).fst = 0 := sub_self _
      have hsnd : (p k - WithLp.toLp 2 (z k, (f (z k)).toReal - ε / 2)).snd = ε / 2 := by
        change (f (z k)).toReal - ((f (z k)).toReal - ε / 2) = ε / 2
        ring
      rw [hfst, hsnd, norm_zero, Real.norm_of_nonneg (half_pos hε).le]
      nlinarith
  have hneE : E.Nonempty := ⟨p 0, (frontier_subset_iff_isClosed.2 hE_cl) (hp_fr 0)⟩
  choose w hw_mem hw_norm using fun k ↦
    exists_unit_mem_innerLimitingNormalCone_of_mem_frontier hE_cl hneE (hp_fr k)
  have hw_sph : ∀ k, w k ∈ Metric.sphere (0 : WithLp 2 (H × ℝ)) 1 := fun k ↦ by
    simpa [Metric.mem_sphere, dist_zero_right] using hw_norm k
  obtain ⟨wBar, hwBar_sph, φ, hφ, hw_lim⟩ :=
    (isCompact_sphere (0 : WithLp 2 (H × ℝ)) 1).tendsto_subseq hw_sph
  have hwBar_norm : ‖wBar‖ = 1 := by
    simpa [Metric.mem_sphere, dist_zero_right] using hwBar_sph
  have hv_lim : Tendsto (fun k ↦ (w (φ k)).ofLp.1) atTop (𝓝 wBar.ofLp.1) :=
    ((continuous_fst.comp (WithLp.prodContinuousLinearEquiv 2 ℝ H ℝ).continuous).tendsto
      wBar).comp hw_lim
  have hμ_lim : Tendsto (fun k ↦ (w (φ k)).ofLp.2) atTop (𝓝 wBar.ofLp.2) :=
    ((continuous_snd.comp (WithLp.prodContinuousLinearEquiv 2 ℝ H ℝ).continuous).tendsto
      wBar).comp hw_lim
  have hμ_nonpos : wBar.ofLp.2 ≤ 0 := by
    refine le_of_tendsto' hμ_lim fun k ↦ ?_
    obtain ⟨q', d', _, _, hd'_lim, hd'⟩ :=
      mem_innerLimitingNormalCone_iff_exists_seq.1 (hw_mem (φ k))
    have hd'_snd : Tendsto (fun m ↦ (d' m).ofLp.2) atTop (𝓝 (w (φ k)).ofLp.2) :=
      ((continuous_snd.comp (WithLp.prodContinuousLinearEquiv 2 ℝ H ℝ).continuous).tendsto
        (w (φ k))).comp hd'_lim
    exact le_of_tendsto' hd'_snd fun m ↦
      snd_nonpos_of_mem_innerFrechetNormalCone_epigraph (hd' m)
  have hz_sub_dir : dirTendstoAtInf (fun k ↦ z (φ k)) u :=
    ⟨hz_inf.comp hφ.tendsto_atTop, hz_dir.comp hφ.tendsto_atTop⟩
  rcases lt_or_eq_of_le hμ_nonpos with hμ_neg | hμ_zero
  · let c : ℝ := -wBar.ofLp.2
    have hc_pos : 0 < c := neg_pos.2 hμ_neg
    refine ⟨c⁻¹ • wBar.ofLp.1, Or.inl ?_⟩
    rw [mem_innerDirInfLimitingSubdiff_iff_exists_seq_limiting]
    refine ⟨fun k ↦ z (φ k), fun k ↦ c⁻¹ • (w (φ k)).ofLp.1, fun k ↦ c⁻¹ * (w (φ k)).ofLp.2,
      fun k ↦ ⟨hbot (z (φ k)), hz_dom (φ k)⟩, hz_sub_dir, fun k ↦ ?_,
      hv_lim.const_smul c⁻¹, ?_⟩
    · convert smul_mem_innerLimitingNormalCone (inv_nonneg.2 hc_pos.le) (hw_mem (φ k)) using 1
      apply (WithLp.equiv 2 (H × ℝ)).injective; exact Prod.ext rfl rfl
    · have h := hμ_lim.const_mul c⁻¹
      have hc_ne : wBar.ofLp.2 ≠ 0 := hμ_neg.ne
      have heq : c⁻¹ * wBar.ofLp.2 = -1 := by
        change (-wBar.ofLp.2)⁻¹ * wBar.ofLp.2 = -1; field_simp [hc_ne]
      rwa [heq] at h
  · have hvBar_ne : wBar.ofLp.1 ≠ 0 := by
      intro hv0
      have hsq := WithLp.prod_norm_sq_eq_of_L2 wBar
      change wBar.fst = 0 at hv0
      have hμ0 : wBar.snd = 0 := hμ_zero
      rw [hwBar_norm, hv0, hμ0] at hsq
      simp at hsq
    refine ⟨wBar.ofLp.1, Or.inr ⟨?_, mem_singleton_iff.not.2 hvBar_ne⟩⟩
    rw [mem_innerDirInfHorizonSubdiff_iff_exists_seq_limiting hbot]
    exact ⟨fun k ↦ z (φ k), fun k ↦ (w (φ k)).ofLp.1, fun k ↦ (w (φ k)).ofLp.2,
      fun k ↦ ⟨hbot (z (φ k)), hz_dom (φ k)⟩, hz_sub_dir, fun k ↦ hw_mem (φ k),
      hv_lim, hμ_zero ▸ hμ_lim⟩

private lemma dirInfNhds_horizon_qual_of_dir_qual {f₁ f₂ : H → EReal}
    {u : H} (hu : ‖u‖ = 1)
    (hqual : innerDirInfHorizonSubdiff f₁ u ∩ (-innerDirInfHorizonSubdiff f₂ u) ⊆ {0}) :
    ∃ R > (0 : ℝ), ∀ x ∈ dirInfNhds R (1 / R) u,
      innerHorizonSubdiff f₁ x ∩ (-innerHorizonSubdiff f₂ x) ⊆ {0} := by
  by_contra h
  push Not at h
  choose x hx_mem hneq using fun k : ℕ ↦ h ((k : ℝ) + 1) (by positivity)
  have hex_w : ∀ k : ℕ, ∃ w : H,
      w ∈ innerHorizonSubdiff f₁ (x k) ∩ (-innerHorizonSubdiff f₂ (x k)) ∧ w ≠ 0 := by
    intro k; by_contra hnone; push Not at hnone; exact hneq k fun w hw ↦ hnone w hw
  choose w hw_mem hw0 using hex_w
  let η : ℕ → H := fun k ↦ (‖w k‖)⁻¹ • w k
  have hη_sph : ∀ k, η k ∈ Metric.sphere (0 : H) 1 := fun k ↦ by
    have hpos : 0 < ‖w k‖ := norm_pos_iff.2 (hw0 k)
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hpos.le),
      inv_mul_cancel₀ hpos.ne']
  obtain ⟨ηBar, hηBar_sph, φ, hφ, hη_lim⟩ := (isCompact_sphere (0 : H) 1).tendsto_subseq hη_sph
  have hx_dir : dirTendstoAtInf x u := by
    rw [dirTendstoAtInf_iff_forall_dirInfNhds hu]
    intro R δ hR hδ
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt R
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (1 / δ)
    let N : ℕ := max N₁ N₂
    have hN₁' : R < (N : ℝ) := lt_of_lt_of_le hN₁ (by exact_mod_cast le_max_left N₁ N₂)
    have hN₂' : 1 / δ < (N : ℝ) := lt_of_lt_of_le hN₂ (by exact_mod_cast le_max_right N₁ N₂)
    filter_upwards [eventually_ge_atTop N] with k hk
    have hNk : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    refine dirInfNhds_mono (by linarith) ?_ (hx_mem k)
    have h1 : 1 / δ < (k : ℝ) + 1 := by linarith
    rw [div_le_iff₀ (by positivity)]
    linarith [(div_lt_iff₀ hδ).1 h1]
  have hx_sub : dirTendstoAtInf (fun k ↦ x (φ k)) u :=
    ⟨hx_dir.1.comp hφ.tendsto_atTop, hx_dir.2.comp hφ.tendsto_atTop⟩
  have hη₁ : ηBar ∈ innerDirInfHorizonSubdiff f₁ u :=
    limsup_horizon_subset_innerDirInfHorizonSubdiff f₁ u
      ⟨fun k ↦ x (φ k), fun k ↦ η (φ k), fun k ↦
        smul_mem_innerHorizonSubdiff (inv_pos.2 (norm_pos_iff.2 (hw0 (φ k)))) (hw_mem (φ k)).1,
        hx_sub, hη_lim⟩
  have hη₂ : -ηBar ∈ innerDirInfHorizonSubdiff f₂ u :=
    limsup_horizon_subset_innerDirInfHorizonSubdiff f₂ u
      ⟨fun k ↦ x (φ k), fun k ↦ (‖w (φ k)‖)⁻¹ • (-w (φ k)), fun k ↦
        smul_mem_innerHorizonSubdiff (inv_pos.2 (norm_pos_iff.2 (hw0 (φ k))))
          (by simpa [Set.mem_neg] using (hw_mem (φ k)).2),
        hx_sub, by simpa [smul_neg] using hη_lim.neg⟩
  have hη0 : ηBar = 0 := mem_singleton_iff.1 (hqual ⟨hη₁, by simpa using hη₂⟩)
  have h1 : ‖ηBar‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hηBar_sph
  rw [hη0, norm_zero] at h1
  norm_num at h1

private lemma dirInfSubdiff_add_decomp_step {f₁ f₂ : H → EReal}
    (hf₁ : LowerSemicontinuous f₁) (hf₂ : LowerSemicontinuous f₂)
    (hbot₁ : ∀ x, f₁ x ≠ ⊥) (hbot₂ : ∀ x, f₂ x ≠ ⊥)
    {u ξ : H} (hu : ‖u‖ = 1)
    (hqual : innerDirInfHorizonSubdiff f₁ u ∩ (-innerDirInfHorizonSubdiff f₂ u) ⊆ {0})
    {x ξs : ℕ → H} {t : ℕ → ℝ} {c : ℝ}
    (ht_pos : ∀ k, 0 < t k) (ht_lim : Tendsto t atTop (𝓝 c))
    (hξs : ∀ k, ξs k ∈ innerLimitingSubdiff (f₁ + f₂) (x k))
    (hx_dir : dirTendstoAtInf x u) (hlim : Tendsto (fun k ↦ t k • ξs k) atTop (𝓝 ξ)) :
    ∃ ξ₁ ξ₂ : H,
      (∃ (y g₁ : ℕ → H) (s : ℕ → ℝ), (∀ m, 0 < s m) ∧ Tendsto s atTop (𝓝 c) ∧
        (∀ m, g₁ m ∈ innerLimitingSubdiff f₁ (y m)) ∧
        dirTendstoAtInf y u ∧ Tendsto (fun m ↦ s m • g₁ m) atTop (𝓝 ξ₁)) ∧
      (∃ (y g₂ : ℕ → H) (s : ℕ → ℝ), (∀ m, 0 < s m) ∧ Tendsto s atTop (𝓝 c) ∧
        (∀ m, g₂ m ∈ innerLimitingSubdiff f₂ (y m)) ∧
        dirTendstoAtInf y u ∧ Tendsto (fun m ↦ s m • g₂ m) atTop (𝓝 ξ₂)) ∧
      ξ₁ + ξ₂ = ξ := by
  obtain ⟨R, hR, hR_qual⟩ := dirInfNhds_horizon_qual_of_dir_qual hu hqual
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((dirTendstoAtInf_iff_forall_dirInfNhds hu).1 hx_dir R (1 / R) hR (by positivity))
  have hex_split : ∀ k : ℕ, ∃ g₁ g₂ : H,
      g₁ ∈ innerLimitingSubdiff f₁ (x (k + N)) ∧
      g₂ ∈ innerLimitingSubdiff f₂ (x (k + N)) ∧
      ξs (k + N) = g₁ + g₂ := fun k ↦ by
    have hbot_k1 : f₁ (x (k + N)) ≠ ⊥ := hbot₁ _
    have hbot_k2 : f₂ (x (k + N)) ≠ ⊥ := hbot₂ _
    have htop_sum : (f₁ + f₂) (x (k + N)) ≠ ⊤ := ne_top_of_mem_limitingSubdiff (hξs (k + N))
    have htop₁ : f₁ (x (k + N)) ≠ ⊤ := fun htop ↦ htop_sum (by
      change f₁ (x (k + N)) + f₂ (x (k + N)) = ⊤
      rw [htop, EReal.top_add_of_ne_bot hbot_k2])
    have htop₂ : f₂ (x (k + N)) ≠ ⊤ := fun htop ↦ htop_sum (by
      change f₁ (x (k + N)) + f₂ (x (k + N)) = ⊤
      rw [htop, EReal.add_top_of_ne_bot hbot_k1])
    have hsub := innerLimitingSubdiff_add_subset_of_lowerSemicontinuous hf₁ hbot_k1 htop₁
      hf₂ hbot_k2 htop₂ (hR_qual (x (k + N)) (hN (k + N) (Nat.le_add_left N k)))
    obtain ⟨g₁, hg₁, g₂, hg₂, hg_eq⟩ := hsub (hξs (k + N))
    exact ⟨g₁, g₂, hg₁, hg₂, hg_eq.symm⟩
  choose g₁ g₂ hg₁ hg₂ hg_eq using hex_split
  let w₁ : ℕ → H := fun k ↦ t (k + N) • g₁ k
  let w₂ : ℕ → H := fun k ↦ t (k + N) • g₂ k
  have hw_sum : Tendsto (fun k ↦ w₁ k + w₂ k) atTop (𝓝 ξ) :=
    (hlim.comp (tendsto_add_atTop_nat N)).congr fun k ↦ by
      dsimp [w₁, w₂]; rw [← smul_add, ← hg_eq k]
  have hw₁_bdd : ∃ C : ℝ, ∀ k, ‖w₁ k‖ ≤ C := by
    by_contra hunb
    obtain ⟨ψ, hψ, hψ_norm⟩ := unbounded_subseq_norm_inf hunb
    let s : ℕ → H := fun m ↦ (‖w₁ (ψ m)‖)⁻¹ • w₁ (ψ m)
    have hs_mem : ∀ m, s m ∈ Metric.sphere (0 : H) 1 := fun m ↦ by
      have hpos : 0 < ‖w₁ (ψ m)‖ := lt_of_lt_of_le (by positivity) (hψ_norm m)
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hpos.le),
        inv_mul_cancel₀ hpos.ne']
    obtain ⟨wBar, hwBar_sph, θ, hθ, hwBar_lim⟩ := (isCompact_sphere (0 : H) 1).tendsto_subseq hs_mem
    have hinv_lim : Tendsto (fun m ↦ (‖w₁ (ψ (θ m))‖)⁻¹) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ inv_nonneg.2 (norm_nonneg _)) (fun m ↦
        inv_le_of_inv_le₀ (by positivity : (0 : ℝ) < ((θ m : ℝ) + 1)⁻¹)
          (by simpa [one_div] using hψ_norm (θ m)))
        ((tendsto_inv_nat.congr fun (k : ℕ) ↦ one_div ((k : ℝ) + 1)).comp hθ.tendsto_atTop)
    have hscaled : Tendsto (fun m ↦ (‖w₁ (ψ (θ m))‖)⁻¹ • (w₁ (ψ (θ m)) + w₂ (ψ (θ m))))
        atTop (𝓝 0) := by
      simpa [zero_smul] using hinv_lim.smul ((hw_sum.comp hψ.tendsto_atTop).comp hθ.tendsto_atTop)
    have hw₂_lim : Tendsto (fun m ↦ (‖w₁ (ψ (θ m))‖)⁻¹ • w₂ (ψ (θ m))) atTop (𝓝 (-wBar)) := by
      have heq : (fun m ↦ (‖w₁ (ψ (θ m))‖)⁻¹ • w₂ (ψ (θ m))) =
          fun m ↦ (‖w₁ (ψ (θ m))‖)⁻¹ • (w₁ (ψ (θ m)) + w₂ (ψ (θ m))) - s (θ m) := by
        ext m; dsimp [s]; rw [smul_add]; abel
      rw [heq]; simpa [zero_sub] using hscaled.sub hwBar_lim
    let τ : ℕ → ℝ := fun m ↦ (‖w₁ (ψ (θ m))‖)⁻¹ * t (ψ (θ m) + N)
    have hτ_pos : ∀ m, 0 < τ m := fun m ↦
      mul_pos (inv_pos.2 (lt_of_lt_of_le (by positivity) (hψ_norm (θ m)))) (ht_pos _)
    have hτ_lim : Tendsto τ atTop (𝓝 0) := by
      simpa using hinv_lim.mul
        (((ht_lim.comp (tendsto_add_atTop_nat N)).comp hψ.tendsto_atTop).comp hθ.tendsto_atTop)
    have hx_sub : dirTendstoAtInf (fun m ↦ x (ψ (θ m) + N)) u :=
      ⟨(hx_dir.1.comp ((tendsto_add_atTop_nat N).comp hψ.tendsto_atTop)).comp hθ.tendsto_atTop,
        (hx_dir.2.comp ((tendsto_add_atTop_nat N).comp hψ.tendsto_atTop)).comp hθ.tendsto_atTop⟩
    have hwBar₁ : wBar ∈ innerDirInfHorizonSubdiff f₁ u := by
      rw [innerDirInfHorizonSubdiff_eq_limsup_smul_limiting hf₁ hbot₁ u]
      exact ⟨fun m ↦ x (ψ (θ m) + N), fun m ↦ g₁ (ψ (θ m)), τ, hτ_pos, hτ_lim,
        fun m ↦ hg₁ (ψ (θ m)), hx_sub,
        hwBar_lim.congr fun m ↦ by dsimp [s, w₁, τ]; rw [smul_smul]⟩
    have hwBar₂ : -wBar ∈ innerDirInfHorizonSubdiff f₂ u := by
      rw [innerDirInfHorizonSubdiff_eq_limsup_smul_limiting hf₂ hbot₂ u]
      exact ⟨fun m ↦ x (ψ (θ m) + N), fun m ↦ g₂ (ψ (θ m)), τ, hτ_pos, hτ_lim,
        fun m ↦ hg₂ (ψ (θ m)), hx_sub,
        hw₂_lim.congr fun m ↦ by dsimp [w₂, τ]; rw [smul_smul]⟩
    have hw0 : wBar = 0 := mem_singleton_iff.1 (hqual ⟨hwBar₁, by simpa using hwBar₂⟩)
    have hnorm1 : ‖wBar‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hwBar_sph
    rw [hw0, norm_zero] at hnorm1; norm_num at hnorm1
  obtain ⟨C, hC⟩ := hw₁_bdd
  obtain ⟨ξ₁, _, ψ, hψ, hξ₁_lim⟩ := (isCompact_closedBall (0 : H) C).tendsto_subseq
    (fun k ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hC k)
  have hξ₂_lim : Tendsto (fun m ↦ w₂ (ψ m)) atTop (𝓝 (ξ - ξ₁)) := by
    have heq : (fun m ↦ w₂ (ψ m)) = fun m ↦ (w₁ (ψ m) + w₂ (ψ m)) - w₁ (ψ m) := by ext m; abel
    rw [heq]; exact (hw_sum.comp hψ.tendsto_atTop).sub hξ₁_lim
  have hx_sub : dirTendstoAtInf (fun m ↦ x (ψ m + N)) u :=
    ⟨hx_dir.1.comp ((tendsto_add_atTop_nat N).comp hψ.tendsto_atTop),
      hx_dir.2.comp ((tendsto_add_atTop_nat N).comp hψ.tendsto_atTop)⟩
  have ht_sub : Tendsto (fun m ↦ t (ψ m + N)) atTop (𝓝 c) :=
    (ht_lim.comp (tendsto_add_atTop_nat N)).comp hψ.tendsto_atTop
  exact ⟨ξ₁, ξ - ξ₁, ⟨fun m ↦ x (ψ m + N), fun m ↦ g₁ (ψ m), fun m ↦ t (ψ m + N),
      fun m ↦ ht_pos _, ht_sub, fun m ↦ hg₁ (ψ m), hx_sub, hξ₁_lim⟩,
    ⟨fun m ↦ x (ψ m + N), fun m ↦ g₂ (ψ m), fun m ↦ t (ψ m + N),
      fun m ↦ ht_pos _, ht_sub, fun m ↦ hg₂ (ψ m), hx_sub, hξ₂_lim⟩, add_sub_cancel ξ₁ ξ⟩

/-- **Directional limiting subdifferential sum rule at infinity**. -/
theorem innerDirInfLimitingSubdiff_add_subset {f₁ f₂ : H → EReal}
    (hf₁ : LowerSemicontinuous f₁) (hf₂ : LowerSemicontinuous f₂)
    (hbot₁ : ∀ x, f₁ x ≠ ⊥) (hbot₂ : ∀ x, f₂ x ≠ ⊥)
    {u : H} (hu : ‖u‖ = 1)
    (hqual : innerDirInfHorizonSubdiff f₁ u ∩ (-innerDirInfHorizonSubdiff f₂ u) ⊆ {0}) :
    innerDirInfLimitingSubdiff (f₁ + f₂) u ⊆
      innerDirInfLimitingSubdiff f₁ u + innerDirInfLimitingSubdiff f₂ u := by
  intro ξ hξ
  rw [innerDirInfLimitingSubdiff_eq_limsup_limiting (f₁ + f₂) u] at hξ
  obtain ⟨x, ξs, hξs, hx_dir, hlim⟩ := hξ
  obtain ⟨ξ₁, ξ₂, ⟨y₁, g₁, s₁, hs₁_pos, hs₁_lim, hg₁, hy₁_dir, hlim₁⟩,
    ⟨y₂, g₂, s₂, hs₂_pos, hs₂_lim, hg₂, hy₂_dir, hlim₂⟩, hsum⟩ :=
    dirInfSubdiff_add_decomp_step hf₁ hf₂ hbot₁ hbot₂ hu hqual
      (fun _ ↦ zero_lt_one) tendsto_const_nhds hξs hx_dir (by simpa [one_smul] using hlim)
  refine ⟨ξ₁, ?_, ξ₂, ?_, hsum⟩
  · rw [innerDirInfLimitingSubdiff_eq_limsup_limiting f₁ u]
    refine ⟨y₁, g₁, hg₁, hy₁_dir, ?_⟩
    simpa using ((hs₁_lim.inv₀ one_ne_zero).smul hlim₁).congr fun k ↦
      inv_smul_smul₀ (hs₁_pos k).ne' (g₁ k)
  · rw [innerDirInfLimitingSubdiff_eq_limsup_limiting f₂ u]
    refine ⟨y₂, g₂, hg₂, hy₂_dir, ?_⟩
    simpa using ((hs₂_lim.inv₀ one_ne_zero).smul hlim₂).congr fun k ↦
      inv_smul_smul₀ (hs₂_pos k).ne' (g₂ k)

/-- **Directional horizon subdifferential sum rule at infinity**. -/
theorem innerDirInfHorizonSubdiff_add_subset {f₁ f₂ : H → EReal}
    (hf₁ : LowerSemicontinuous f₁) (hf₂ : LowerSemicontinuous f₂)
    (hbot₁ : ∀ x, f₁ x ≠ ⊥) (hbot₂ : ∀ x, f₂ x ≠ ⊥)
    {u : H} (hu : ‖u‖ = 1)
    (hqual : innerDirInfHorizonSubdiff f₁ u ∩ (-innerDirInfHorizonSubdiff f₂ u) ⊆ {0}) :
    innerDirInfHorizonSubdiff (f₁ + f₂) u ⊆
      innerDirInfHorizonSubdiff f₁ u + innerDirInfHorizonSubdiff f₂ u := by
  have hf_sum : LowerSemicontinuous (f₁ + f₂) :=
    lowerSemicontinuous_add_of_ne_bot hf₁ hf₂ hbot₁ hbot₂
  have hbot_sum : ∀ x, (f₁ + f₂) x ≠ ⊥ := fun x ↦ EReal.add_ne_bot_iff.2 ⟨hbot₁ x, hbot₂ x⟩
  intro ξ hξ
  rw [innerDirInfHorizonSubdiff_eq_limsup_smul_limiting hf_sum hbot_sum u] at hξ
  obtain ⟨x, ξs, t, ht_pos, ht_lim, hξs, hx_dir, hlim⟩ := hξ
  obtain ⟨ξ₁, ξ₂, ⟨y₁, g₁, s₁, hs₁_pos, hs₁_lim, hg₁, hy₁_dir, hlim₁⟩,
    ⟨y₂, g₂, s₂, hs₂_pos, hs₂_lim, hg₂, hy₂_dir, hlim₂⟩, hsum⟩ :=
    dirInfSubdiff_add_decomp_step hf₁ hf₂ hbot₁ hbot₂ hu hqual ht_pos ht_lim hξs hx_dir hlim
  refine ⟨ξ₁, ?_, ξ₂, ?_, hsum⟩
  · rw [innerDirInfHorizonSubdiff_eq_limsup_smul_limiting hf₁ hbot₁ u]
    exact ⟨y₁, g₁, s₁, hs₁_pos, hs₁_lim, hg₁, hy₁_dir, hlim₁⟩
  · rw [innerDirInfHorizonSubdiff_eq_limsup_smul_limiting hf₂ hbot₂ u]
    exact ⟨y₂, g₂, s₂, hs₂_pos, hs₂_lim, hg₂, hy₂_dir, hlim₂⟩

end NonemptinessAndSumRule

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma dirTendstoAtInf_nat_add_one_one :
    dirTendstoAtInf (fun k : ℕ ↦ (k : ℝ) + 1) (1 : ℝ) := by
  refine ⟨?_, ?_⟩
  · refine tendsto_nat_add_one.congr fun k ↦ ?_
    rw [Real.norm_of_nonneg (by positivity)]
  · refine tendsto_const_nhds.congr fun k ↦ ?_
    have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [Real.norm_of_nonneg hpos.le, smul_eq_mul, inv_mul_cancel₀ hpos.ne']

private lemma innerSL_eq_smul_id_iff (ξ c : ℝ) :
    innerSL ℝ ξ = c • ContinuousLinearMap.id ℝ ℝ ↔ ξ = c := by
  constructor
  · intro h; simpa [innerSL_apply_apply] using congrArg (· (1 : ℝ)) h
  · rintro rfl; ext; simp [innerSL_apply_apply]

private lemma innerFrechetSubdiff_id_eq (x : ℝ) :
    innerFrechetSubdiff (fun z : ℝ ↦ (z : EReal)) x = {1} := by
  ext ξ
  have hfd : HasFDerivAt (fun z : ℝ ↦ z) (ContinuousLinearMap.id ℝ ℝ) x := hasFDerivAt_id x
  rw [mem_innerFrechetSubdiff_iff, hfd.frechetSubdiff_coe_eq_singleton, mem_singleton_iff,
    mem_singleton_iff, ← one_smul ℝ (ContinuousLinearMap.id ℝ ℝ), innerSL_eq_smul_id_iff]

private lemma innerLimitingSubdiff_id_eq (x : ℝ) :
    innerLimitingSubdiff (fun z : ℝ ↦ (z : EReal)) x = {1} := by
  ext ξ
  have hid : ContDiffAt ℝ 1 (fun z : ℝ ↦ z) x := contDiffAt_id
  rw [mem_innerLimitingSubdiff_iff, limitingSubdiff_coe_eq_singleton_of_contDiffAt (E := ℝ) hid,
    fderiv_fun_id, mem_singleton_iff, mem_singleton_iff,
    ← one_smul ℝ (ContinuousLinearMap.id ℝ ℝ), innerSL_eq_smul_id_iff]

/-- For `f(x) = x` on `ℝ`, `innerDirInfLimitingSubdiff f 1 = {1}`. -/
theorem innerDirInfLimitingSubdiff_id_one :
    innerDirInfLimitingSubdiff (fun x : ℝ ↦ (x : EReal)) 1 = {1} := by
  rw [innerDirInfLimitingSubdiff_eq_limsup_frechet]; ext ξ
  simp only [innerFrechetSubdiff_id_eq, mem_singleton_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨_, ξs, hξs, _, hlim⟩
    rw [(funext hξs : ξs = fun _ ↦ (1 : ℝ))] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  · rintro rfl
    exact ⟨fun k ↦ (k : ℝ) + 1, fun _ ↦ 1, fun _ ↦ rfl, dirTendstoAtInf_nat_add_one_one,
      tendsto_const_nhds⟩

/-- For `f(x) = x` on `ℝ`, `innerDirInfHorizonSubdiff f 1 = {0}`. -/
theorem innerDirInfHorizonSubdiff_id_one :
    innerDirInfHorizonSubdiff (fun x : ℝ ↦ (x : EReal)) 1 = {0} := by
  rw [innerDirInfHorizonSubdiff_eq_limsup_smul_limiting
    (continuous_coe_real_ereal.lowerSemicontinuous) (fun _ ↦ EReal.coe_ne_bot _)]; ext ξ
  simp only [innerLimitingSubdiff_id_eq, mem_singleton_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨_, ξs, t, _, ht_lim, hξs, _, hlim⟩
    rw [(funext fun k ↦ by simp [hξs k] : (fun k ↦ t k • ξs k) = t)] at hlim
    exact tendsto_nhds_unique hlim ht_lim
  · rintro rfl
    exact ⟨fun k ↦ (k : ℝ) + 1, fun _ ↦ 1, fun k ↦ (1 : ℝ) / ((k : ℝ) + 1),
      inv_nat_pos, tendsto_inv_nat, fun _ ↦ rfl, dirTendstoAtInf_nat_add_one_one,
      by simpa using tendsto_inv_nat⟩

private lemma innerFrechetSubdiff_sq_eq (x : ℝ) :
    innerFrechetSubdiff (fun z : ℝ ↦ ((z ^ 2 : ℝ) : EReal)) x = {2 * x} := by
  ext ξ
  have hfd : HasFDerivAt (fun z : ℝ ↦ z ^ 2) ((2 * x) • ContinuousLinearMap.id ℝ ℝ) x := by
    convert (hasDerivAt_pow 2 x).hasFDerivAt using 1
    ext; simp [smul_eq_mul]
  rw [mem_innerFrechetSubdiff_iff, hfd.frechetSubdiff_coe_eq_singleton, mem_singleton_iff,
    mem_singleton_iff, innerSL_eq_smul_id_iff]

/-- For `g(x) = x ^ 2` on `ℝ`, `innerDirInfLimitingSubdiff g 1 = ∅`. -/
theorem innerDirInfLimitingSubdiff_sq_one :
    innerDirInfLimitingSubdiff (fun x : ℝ ↦ ((x ^ 2 : ℝ) : EReal)) 1 = ∅ := by
  rw [innerDirInfLimitingSubdiff_eq_limsup_frechet, eq_empty_iff_forall_notMem]
  rintro ξ ⟨x, ξs, hξs, hdir, hlim⟩
  have hξ_eq : ξs = fun k ↦ 2 * x k := funext fun k ↦ by
    have hk := hξs k
    rwa [innerFrechetSubdiff_sq_eq, mem_singleton_iff] at hk
  have hpos : ∀ᶠ k in atTop, 0 < x k := by
    filter_upwards [hdir.2.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      hdir.1.eventually (eventually_gt_atTop (0 : ℝ))] with k hk1 hk2
    rw [smul_eq_mul] at hk1
    exact (mul_pos_iff_of_pos_left (inv_pos.2 hk2)).1 hk1
  have hx_atTop : Tendsto x atTop atTop :=
    hdir.1.congr' (hpos.mono fun _ hk ↦ Real.norm_of_nonneg hk.le)
  have h2x_atTop : Tendsto (fun k ↦ 2 * x k) atTop atTop :=
    hx_atTop.const_mul_atTop (by norm_num)
  rw [hξ_eq] at hlim
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (h2x_atTop.eventually (eventually_gt_atTop (ξ + 1)))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1
    (hlim.eventually (Iio_mem_nhds (show ξ < ξ + 1 by linarith)))
  let k := max N₁ N₂
  linarith [hN₁ k (le_max_left _ _), hN₂ k (le_max_right _ _)]

/-- For `g(x) = x ^ 2` on `ℝ`, `(1 : ℝ) ∈ innerDirInfHorizonSubdiff g 1`. -/
theorem one_mem_innerDirInfHorizonSubdiff_sq_one :
    (1 : ℝ) ∈ innerDirInfHorizonSubdiff (fun x : ℝ ↦ ((x ^ 2 : ℝ) : EReal)) 1 := by
  let x : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
  let c : ℕ → ℝ := fun k ↦ 2 * x k
  have hc_pos : ∀ k, 0 < c k := fun k ↦ by dsimp [c, x]; positivity
  refine ⟨x, fun k ↦ (x k) ^ 2, fun _ ↦ (1 : ℝ), fun k ↦ -(c k)⁻¹,
    fun _ ↦ ⟨EReal.coe_ne_bot _, le_rfl⟩, dirTendstoAtInf_nat_add_one_one, fun k ↦ ?_,
    tendsto_const_nhds, ?_⟩
  · have hfr : c k ∈ innerFrechetSubdiff (fun z : ℝ ↦ ((z ^ 2 : ℝ) : EReal)) (x k) := by
      rw [innerFrechetSubdiff_sq_eq]; rfl
    have hn := (mem_innerFrechetSubdiff_iff_prodLp_mem_innerFrechetNormalCone_epigraph
      (f := fun z : ℝ ↦ ((z ^ 2 : ℝ) : EReal)) (r := (x k) ^ 2) rfl).1 hfr
    have hsmul := smul_mem_innerFrechetNormalCone (inv_nonneg.2 (hc_pos k).le) hn
    convert hsmul using 1
    apply (WithLp.equiv 2 (ℝ × ℝ)).injective
    refine Prod.ext ?_ ?_
    · change (1 : ℝ) = (c k)⁻¹ * c k
      field_simp [(hc_pos k).ne']
    · change -(c k)⁻¹ = (c k)⁻¹ * (-1 : ℝ)
      ring
  · have hc_atTop : Tendsto c atTop atTop :=
      tendsto_nat_add_one.const_mul_atTop (by norm_num)
    simpa using (tendsto_inv_atTop_zero.comp hc_atTop).neg

end Witnesses

end VariationalAnalysis
