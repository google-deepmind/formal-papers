/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.FabianSeparableReduction
public import PaperLib.Optimization.VariationalAnalysis.AsplundRenorming
public import PaperLib.Optimization.VariationalAnalysis.MordukhovichSubdiff

import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic

/-!
# Asplund Space Extremal Principle and Mordukhovich Constrained Sum Rule

Infinite-dimensional Asplund-space Mordukhovich subdifferential sum rule and constrained optimality
under standard Lean axioms via Fabian's separable reduction, smooth horizontal normal
approximation, and the
Borwein–Preiss extremal principle.

## Main declarations

- `VariationalAnalysis.exists_mem_mordukhovichSubdiff_neg_mem_mordukhovichNormalCone`
- `VariationalAnalysis.zero_mem_mordukhovichSubdiff_add_mordukhovichNormalCone`
- `VariationalAnalysis.zero_mem_mordukhovichSubdiff_add_mordukhovichNormalCone_of_finiteDimensional`
- `VariationalAnalysis.exists_mem_mordukhovichSubdiffReal_neg_mem_mordukhovichNormalCone`
- `VariationalAnalysis.zero_mem_mordukhovichSubdiffReal_add_mordukhovichNormalCone`
- `zero_mem_mordukhovichSubdiffReal_add_mordukhovichNormalCone_of_lipschitzOnWith`
- `zero_mem_mordukhovichSubdiffReal_add_mordukhovichNormalCone_of_finiteDimensional`
- `VariationalAnalysis.exists_nontrivial_mordukhovich_asplund_optimality_ereal`
- `VariationalAnalysis.exists_nontrivial_mordukhovich_asplund_optimality`
- `VariationalAnalysis.exists_nontrivial_mordukhovich_sum_rule_sharpness`
-/

@[expose] public section

open Filter Set Topology
open scoped NNReal Pointwise

namespace VariationalAnalysis

section LocalHelpers

private noncomputable def pairDual {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (ξ : StrongDual ℝ E) (c : ℝ) : StrongDual ℝ (E × ℝ) :=
  ξ.comp (ContinuousLinearMap.fst ℝ E ℝ) + c • ContinuousLinearMap.snd ℝ E ℝ

private lemma pairDual_apply {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (ξ : StrongDual ℝ E) (c : ℝ) (p : E × ℝ) : pairDual ξ c p = ξ p.1 + c * p.2 := rfl

private lemma pairDual_eq_self {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (ζ : StrongDual ℝ (E × ℝ)) :
    pairDual (ζ.comp (ContinuousLinearMap.inl ℝ E ℝ)) (ζ (0, 1)) = ζ := by
  refine ContinuousLinearMap.ext fun ⟨x, t⟩ ↦ ?_
  conv_rhs => rw [show (x, t) = (x, (0 : ℝ)) + t • ((0 : E), (1 : ℝ)) by ext <;> simp]
  simp only [pairDual_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    map_add, map_smul, smul_eq_mul, mul_comm]

private lemma norm_pairDual_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (ξ : StrongDual ℝ E) (c : ℝ) : ‖pairDual ξ c‖ ≤ ‖ξ‖ + |c| :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p ↦ by
    rw [pairDual_apply]; refine (norm_add_le _ _).trans ?_; rw [norm_mul, Real.norm_eq_abs c]
    linarith [(ξ.le_opNorm p.1).trans (mul_le_mul_of_nonneg_left (norm_fst_le p) (norm_nonneg ξ)),
      mul_le_mul_of_nonneg_left (norm_snd_le p) (abs_nonneg c)]

private lemma norm_fst_le_pairDual {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (ξ : StrongDual ℝ E) (c : ℝ) : ‖ξ‖ ≤ ‖pairDual ξ c‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ by
    simpa [pairDual_apply, Prod.norm_def] using (pairDual ξ c).le_opNorm (x, (0 : ℝ))

private lemma abs_snd_le_pairDual {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (ξ : StrongDual ℝ E) (c : ℝ) : |c| ≤ ‖pairDual ξ c‖ := by
  simpa [pairDual_apply, Prod.norm_def, Real.norm_eq_abs] using
    (pairDual ξ c).le_opNorm ((0 : E), (1 : ℝ))

private lemma opNorm_le_of_le_mul_norm {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {ξ : StrongDual ℝ E} {C : ℝ} (hC : 0 ≤ C) (h : ∀ v : E, ξ v ≤ C * ‖v‖) : ‖ξ‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC fun v ↦ by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by have h' := h (-v); rw [ξ.map_neg, norm_neg] at h'; linarith, h v⟩

private lemma lsc_closedBall_ereal {α : Type*} [TopologicalSpace α] {s : Set α}
    (hs : IsClosed s) {h : α → ℝ} {g : ℝ → ℝ} {f : α → ℝ}
    (hh : Continuous h) (hg : Continuous g) (hg_mono : Monotone g)
    (hf : ∀ u ∈ s, LowerSemicontinuousAt f u)
    {Φ : α → EReal} (hΦ_in : ∀ u ∈ s, Φ u = ((h u + g (f u) : ℝ) : EReal))
    (hΦ_out : ∀ u ∉ s, Φ u = ⊤) : LowerSemicontinuous Φ := fun u a ha ↦ by
  change a < Φ u at ha
  by_cases hu : u ∈ s
  · rw [hΦ_in u hu] at ha
    obtain ⟨b, hab, hb⟩ : ∃ b : ℝ, a < (b : EReal) ∧ b < h u + g (f u) := by
      cases a using EReal.rec with
      | bot => exact ⟨h u + g (f u) - 1, EReal.bot_lt_coe _, by linarith⟩
      | top => exact False.elim (not_top_lt ha)
      | coe a₀ =>
        rw [EReal.coe_lt_coe_iff] at ha
        exact ⟨(a₀ + (h u + g (f u))) / 2, EReal.coe_lt_coe_iff.2 (by linarith), by linarith⟩
    let τ : ℝ := (h u + g (f u) - b) / 2
    have hτ : 0 < τ := by dsimp [τ]; linarith
    obtain ⟨δg, hδg, hgball⟩ := Metric.continuousAt_iff.1 hg.continuousAt τ hτ
    filter_upwards [hh.continuousAt.eventually (Ioi_mem_nhds (sub_lt_self (h u) hτ)),
      hf u hu (f u - δg) (by linarith)] with y hyh hyf
    change a < Φ y
    by_cases hy : y ∈ s
    · rw [hΦ_in y hy]
      have hgy : g (f u) - τ < g (f y) := by
        by_cases hle : f u ≤ f y
        · linarith [hg_mono hle]
        · have := hgball (show dist (f y) (f u) < δg by
            rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩)
          rw [Real.dist_eq, abs_lt] at this; linarith
      exact hab.trans (EReal.coe_lt_coe_iff.2 (by dsimp [τ] at *; linarith))
    · rw [hΦ_out y hy]; exact hab.trans (EReal.coe_lt_top b)
  · filter_upwards [hs.isOpen_compl.mem_nhds hu] with y hy
    change a < Φ y; rw [hΦ_out y hy]; rwa [hΦ_out u hu] at ha

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private lemma continuous_of_norm_equiv {N : Y → ℝ} {c₂ : ℝ} (hc₂ : 0 < c₂)
    (hN_ub : ∀ y : Y, N y ≤ c₂ * ‖y‖)
    (hN_smul : ∀ c : ℝ, ∀ y : Y, N (c • y) = |c| * N y)
    (hN_add : ∀ y₁ y₂ : Y, N (y₁ + y₂) ≤ N y₁ + N y₂) : Continuous N :=
  (LipschitzWith.of_dist_le_mul (K := ⟨c₂, hc₂.le⟩) fun x y ↦ by
    change dist (N x) (N y) ≤ c₂ * dist x y; rw [Real.dist_eq, dist_eq_norm, abs_le]
    have h1 : N x ≤ N y + N (x - y) := by simpa [add_sub_cancel] using hN_add y (x - y)
    have h2 : N y ≤ N x + N (y - x) := by simpa [add_sub_cancel] using hN_add x (y - x)
    have hneg : N (y - x) = N (x - y) := by
      rw [show y - x = (-1 : ℝ) • (x - y) by simp, hN_smul]; simp
    rw [hneg] at h2
    exact ⟨by linarith [hN_ub (x - y)], by linarith [hN_ub (x - y)]⟩).continuous

private lemma norm_fderiv_sq_le {N : Y → ℝ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hN_equiv : ∀ y : Y, c₁ * ‖y‖ ≤ N y ∧ N y ≤ c₂ * ‖y‖)
    (hN_smul : ∀ c : ℝ, ∀ y : Y, N (c • y) = |c| * N y)
    (hN_add : ∀ y₁ y₂ : Y, N (y₁ + y₂) ≤ N y₁ + N y₂)
    (hN_diff : ∀ y : Y, DifferentiableAt ℝ (fun z ↦ (N z) ^ 2) y) (y : Y) :
    ‖fderiv ℝ (fun z ↦ (N z) ^ 2) y‖ ≤ 2 * c₂ * N y := by
  have hN_nn : ∀ z, 0 ≤ N z := fun z ↦
    (mul_nonneg hc₁.le (norm_nonneg z)).trans (hN_equiv z).1
  refine opNorm_le_of_le_mul_norm (by nlinarith [hN_nn y]) fun v ↦ ?_
  let L := fderiv ℝ (fun z ↦ (N z) ^ 2) y
  have h1 : HasDerivAt (fun t : ℝ ↦ y + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
  have h2 : HasFDerivAt (fun z ↦ (N z) ^ 2) L (y + (0 : ℝ) • v) := by
    simpa [L] using (hN_diff y).hasFDerivAt
  have hderiv : HasDerivAt (fun t : ℝ ↦ (N (y + t • v)) ^ 2) (L v) 0 := by
    have h := h2.comp_hasDerivAt (0 : ℝ) h1
    exact h
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * ((N (y + t • v)) ^ 2 - (N y) ^ 2)) (𝓝[>] 0)
      (𝓝 (L v)) := by simpa [smul_eq_mul] using hderiv.tendsto_slope_zero_right
  have hbound : ∀ᶠ t : ℝ in 𝓝[>] 0,
      t⁻¹ * ((N (y + t • v)) ^ 2 - (N y) ^ 2) ≤ 2 * N y * N v + t * (N v) ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have htri := (hN_add y (t • v)).trans_eq (by rw [hN_smul, abs_of_pos ht])
    have hsq := pow_le_pow_left₀ (hN_nn _) htri 2
    have hsub : (N (y + t • v)) ^ 2 - (N y) ^ 2 ≤ t * (2 * N y * N v + t * (N v) ^ 2) := by
      nlinarith
    simpa [inv_mul_cancel_left₀ ht.ne'] using mul_le_mul_of_nonneg_left hsub (inv_nonneg.2 ht.le)
  have hlim : Tendsto (fun t : ℝ ↦ 2 * N y * N v + t * (N v) ^ 2) (𝓝[>] 0)
      (𝓝 (2 * N y * N v)) := by
    have h0 : Tendsto (fun t : ℝ ↦ t * (N v) ^ 2) (𝓝[>] 0) (𝓝 (0 * (N v) ^ 2)) :=
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul_const ((N v) ^ 2)
    simpa using (tendsto_const_nhds (x := 2 * N y * N v)).add h0
  nlinarith [le_of_tendsto_of_tendsto hslope hlim hbound, hN_nn y, (hN_equiv v).2]

private lemma fderiv_sq_apply_self {N : Y → ℝ}
    (hN_smul : ∀ c : ℝ, ∀ y : Y, N (c • y) = |c| * N y)
    (hN_diff : ∀ y : Y, DifferentiableAt ℝ (fun z ↦ (N z) ^ 2) y) (y : Y) :
    fderiv ℝ (fun z ↦ (N z) ^ 2) y y = 2 * (N y) ^ 2 := by
  let L := fderiv ℝ (fun z ↦ (N z) ^ 2) y
  have hs : HasDerivAt (fun t : ℝ ↦ t • y) y (1 : ℝ) := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const y
  have hd : HasFDerivAt (fun z ↦ (N z) ^ 2) L ((1 : ℝ) • y) := by
    simpa [L, one_smul] using (hN_diff y).hasFDerivAt
  have h1 : HasDerivAt (fun t : ℝ ↦ (N (t • y)) ^ 2) (L y) 1 := by
    have h := hd.comp_hasDerivAt (1 : ℝ) hs
    exact h
  rw [show (fun t : ℝ ↦ (N (t • y)) ^ 2) = fun t : ℝ ↦ t ^ 2 * (N y) ^ 2 from
    funext fun t ↦ by rw [hN_smul, mul_pow, sq_abs]] at h1
  exact h1.unique (by simpa using (hasDerivAt_pow 2 (1 : ℝ)).mul_const ((N y) ^ 2))

end LocalHelpers

section AsplundSumRule

section SmoothExtremal

private lemma max_sq_le_add_sq (a b : ℝ) : max a b ^ 2 ≤ a ^ 2 + b ^ 2 := by
  rcases max_choice a b with h | h <;> rw [h] <;> nlinarith [sq_nonneg a, sq_nonneg b]

private noncomputable def prodFourNorm {Y : Type*}
    (N : Y → ℝ) (z : (Y × ℝ) × (Y × ℝ)) : ℝ :=
  Real.sqrt ((N z.1.1) ^ 2 + z.1.2 ^ 2 + (N z.2.1) ^ 2 + z.2.2 ^ 2)

private lemma prodFourNorm_props {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {N : Y → ℝ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hN_equiv : ∀ y : Y, c₁ * ‖y‖ ≤ N y ∧ N y ≤ c₂ * ‖y‖) (hN_zero : N 0 = 0)
    (hN_smul : ∀ c : ℝ, ∀ y : Y, N (c • y) = |c| * N y)
    (hN_add : ∀ y₁ y₂ : Y, N (y₁ + y₂) ≤ N y₁ + N y₂)
    (hN_diff : ∀ y : Y, DifferentiableAt ℝ (fun z ↦ (N z) ^ 2) y) :
    (∀ z, min c₁ 1 * ‖z‖ ≤ prodFourNorm N z ∧
      prodFourNorm N z ≤ 2 * (c₂ + 1) * ‖z‖) ∧
    prodFourNorm N 0 = 0 ∧ (∀ z, prodFourNorm N (-z) = prodFourNorm N z) ∧
    (∀ z w, prodFourNorm N (z + w) ≤ prodFourNorm N z + prodFourNorm N w) ∧
    (∀ z, DifferentiableAt ℝ (fun w ↦ (prodFourNorm N w) ^ 2) z) := by
  have hN_nn : ∀ y, 0 ≤ N y := fun y ↦
    (mul_nonneg hc₁.le (norm_nonneg y)).trans (hN_equiv y).1
  have hN_neg : ∀ y, N (-y) = N y := fun y ↦ by simpa [neg_one_smul] using hN_smul (-1) y
  let NPsq : (Y × ℝ) × (Y × ℝ) → ℝ :=
    fun z ↦ (N z.1.1) ^ 2 + z.1.2 ^ 2 + (N z.2.1) ^ 2 + z.2.2 ^ 2
  have hNPsq_nn : ∀ z, 0 ≤ NPsq z := fun z ↦ by dsimp [NPsq]; positivity
  refine ⟨fun z ↦ ⟨?_, ?_⟩, by simp [prodFourNorm, hN_zero], fun z ↦ ?_, fun z w ↦ ?_,
    fun z ↦ ?_⟩
  · have hm0 : 0 < min c₁ 1 := lt_min hc₁ zero_lt_one
    have hm1 : min c₁ 1 ≤ c₁ := min_le_left _ _
    have hm2 : min c₁ 1 ≤ 1 := min_le_right _ _
    have hmax : ‖z‖ = max (max ‖z.1.1‖ |z.1.2|) (max ‖z.2.1‖ |z.2.2|) := by
      change max (max ‖z.1.1‖ ‖z.1.2‖) (max ‖z.2.1‖ ‖z.2.2‖) = _
      simp only [Real.norm_eq_abs]
    have hsq_z : ‖z‖ ^ 2 ≤ ‖z.1.1‖ ^ 2 + z.1.2 ^ 2 + ‖z.2.1‖ ^ 2 + z.2.2 ^ 2 := by
      rw [hmax]
      have h0 := max_sq_le_add_sq (max ‖z.1.1‖ |z.1.2|) (max ‖z.2.1‖ |z.2.2|)
      have hL := max_sq_le_add_sq ‖z.1.1‖ |z.1.2|
      have hR := max_sq_le_add_sq ‖z.2.1‖ |z.2.2|
      rw [sq_abs] at hL hR; linarith
    have hc_sq : ∀ x : Y, (min c₁ 1) ^ 2 * ‖x‖ ^ 2 ≤ (N x) ^ 2 := fun x ↦ by
      have hle := (mul_le_mul_of_nonneg_right hm1 (norm_nonneg x)).trans (hN_equiv x).1
      simpa [mul_pow] using pow_le_pow_left₀ (by positivity) hle 2
    have hr_sq : ∀ t : ℝ, (min c₁ 1) ^ 2 * t ^ 2 ≤ t ^ 2 := fun t ↦
      mul_le_of_le_one_left (sq_nonneg t) (by nlinarith)
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow]; nlinarith [mul_le_mul_of_nonneg_left hsq_z (sq_nonneg (min c₁ 1)),
      hc_sq z.1.1, hr_sq z.1.2, hc_sq z.2.1, hr_sq z.2.2]
  · refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have hn11 : ‖z.1.1‖ ≤ ‖z‖ := (norm_fst_le z.1).trans (norm_fst_le z)
    have hn12 : |z.1.2| ≤ ‖z‖ := by
      simpa [Real.norm_eq_abs] using (norm_snd_le z.1).trans (norm_fst_le z)
    have hn21 : ‖z.2.1‖ ≤ ‖z‖ := (norm_fst_le z.2).trans (norm_snd_le z)
    have hn22 : |z.2.2| ≤ ‖z‖ := by
      simpa [Real.norm_eq_abs] using (norm_snd_le z.2).trans (norm_snd_le z)
    have h1 : N z.1.1 ≤ (c₂ + 1) * ‖z‖ :=
      (hN_equiv z.1.1).2.trans (by nlinarith [norm_nonneg z])
    have h2 : |z.1.2| ≤ (c₂ + 1) * ‖z‖ := hn12.trans (by nlinarith [norm_nonneg z])
    have h3 : N z.2.1 ≤ (c₂ + 1) * ‖z‖ :=
      (hN_equiv z.2.1).2.trans (by nlinarith [norm_nonneg z])
    have h4 : |z.2.2| ≤ (c₂ + 1) * ‖z‖ := hn22.trans (by nlinarith [norm_nonneg z])
    nlinarith [pow_le_pow_left₀ (hN_nn z.1.1) h1 2, pow_le_pow_left₀ (abs_nonneg _) h2 2,
      pow_le_pow_left₀ (hN_nn z.2.1) h3 2, pow_le_pow_left₀ (abs_nonneg _) h4 2,
      sq_abs z.1.2, sq_abs z.2.2]
  · change Real.sqrt ((N (-z.1.1)) ^ 2 + (-z.1.2) ^ 2 + (N (-z.2.1)) ^ 2 + (-z.2.2) ^ 2) = _
    rw [hN_neg, hN_neg, neg_sq, neg_sq]; rfl
  · refine Real.sqrt_le_iff.2 ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
    set a₁ := N z.1.1; set a₂ := |z.1.2|; set a₃ := N z.2.1; set a₄ := |z.2.2|
    set b₁ := N w.1.1; set b₂ := |w.1.2|; set b₃ := N w.2.1; set b₄ := |w.2.2|
    have hz_eq : NPsq z = a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 + a₄ ^ 2 := by
      dsimp [NPsq, a₁, a₂, a₃, a₄]; rw [sq_abs, sq_abs]
    have hw_eq : NPsq w = b₁ ^ 2 + b₂ ^ 2 + b₃ ^ 2 + b₄ ^ 2 := by
      dsimp [NPsq, b₁, b₂, b₃, b₄]; rw [sq_abs, sq_abs]
    have hcs : (a₁ * b₁ + a₂ * b₂ + a₃ * b₃ + a₄ * b₄) ^ 2 ≤ NPsq z * NPsq w := by
      rw [hz_eq, hw_eq]
      nlinarith [sq_nonneg (a₁ * b₂ - a₂ * b₁), sq_nonneg (a₁ * b₃ - a₃ * b₁),
        sq_nonneg (a₁ * b₄ - a₄ * b₁), sq_nonneg (a₂ * b₃ - a₃ * b₂),
        sq_nonneg (a₂ * b₄ - a₄ * b₂), sq_nonneg (a₃ * b₄ - a₄ * b₃)]
    have hprod : a₁ * b₁ + a₂ * b₂ + a₃ * b₃ + a₄ * b₄ ≤
        prodFourNorm N z * prodFourNorm N w := by
      change _ ≤ Real.sqrt (NPsq z) * Real.sqrt (NPsq w)
      rw [← Real.sqrt_mul (hNPsq_nn z)]; exact Real.le_sqrt_of_sq_le hcs
    have h1 : (N (z.1.1 + w.1.1)) ^ 2 ≤ (a₁ + b₁) ^ 2 :=
      pow_le_pow_left₀ (hN_nn _) (hN_add z.1.1 w.1.1) 2
    have h2 : (z.1.2 + w.1.2) ^ 2 ≤ (a₂ + b₂) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_add_le z.1.2 w.1.2) 2
    have h3 : (N (z.2.1 + w.2.1)) ^ 2 ≤ (a₃ + b₃) ^ 2 :=
      pow_le_pow_left₀ (hN_nn _) (hN_add z.2.1 w.2.1) 2
    have h4 : (z.2.2 + w.2.2) ^ 2 ≤ (a₄ + b₄) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_add_le z.2.2 w.2.2) 2
    have hsq_sum : (prodFourNorm N z + prodFourNorm N w) ^ 2 =
        NPsq z + NPsq w + 2 * (prodFourNorm N z * prodFourNorm N w) := by
      rw [add_sq]
      have hsq1 : (prodFourNorm N z) ^ 2 = NPsq z := Real.sq_sqrt (hNPsq_nn z)
      have hsq2 : (prodFourNorm N w) ^ 2 = NPsq w := Real.sq_sqrt (hNPsq_nn w)
      rw [hsq1, hsq2]; ring
    change (N (z.1.1 + w.1.1)) ^ 2 + (z.1.2 + w.1.2) ^ 2 +
      (N (z.2.1 + w.2.1)) ^ 2 + (z.2.2 + w.2.2) ^ 2 ≤ _
    linarith
  · rw [show (fun w ↦ (prodFourNorm N w) ^ 2) = NPsq from
      funext fun w ↦ Real.sq_sqrt (hNPsq_nn w)]
    exact ((((hN_diff z.1.1).comp z (differentiableAt_fst.comp z differentiableAt_fst)).add
      ((differentiableAt_snd.comp z differentiableAt_fst).pow 2)).add
      ((hN_diff z.2.1).comp z (differentiableAt_fst.comp z differentiableAt_snd))).add
      ((differentiableAt_snd.comp z differentiableAt_snd).pow 2)

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

private lemma exists_smooth_extremal_step
    {N : Y → ℝ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hN_equiv : ∀ y : Y, c₁ * ‖y‖ ≤ N y ∧ N y ≤ c₂ * ‖y‖) (hN_zero : N 0 = 0)
    (hN_smul : ∀ c : ℝ, ∀ y : Y, N (c • y) = |c| * N y)
    (hN_add : ∀ y₁ y₂ : Y, N (y₁ + y₂) ≤ N y₁ + N y₂)
    (hN_diff : ∀ y : Y, DifferentiableAt ℝ (fun z ↦ (N z) ^ 2) y)
    {S₁Y S₂Y : Set (Y × ℝ)} (hS₁_cl : IsClosed S₁Y) (hS₂_cl : IsClosed S₂Y)
    {pBar : Y × ℝ} (hp₁ : pBar ∈ S₁Y) (hp₂ : pBar ∈ S₂Y)
    (hord : ∀ (y : Y) (α₁ α₂ : ℝ),
      (y, α₁) ∈ S₁Y → (y, α₂) ∈ S₂Y → α₂ ≤ α₁) (k : ℕ) :
    ∃ (p₁ p₂ : Y × ℝ) (wStar : StrongDual ℝ (Y × ℝ)),
      ‖p₁ - pBar‖ ≤ (1 / min c₁ 1) / (k + 1 : ℝ) ∧
      ‖p₂ - pBar‖ ≤ (1 / min c₁ 1) / (k + 1 : ℝ) ∧
      wStar ∈ frechetNormalCone S₁Y p₁ ∧
      -wStar ∈ epsNormalSet ((256 * (c₂ + 1) / 3) / (k + 1 : ℝ)) S₂Y p₂ ∧
      min c₁ 1 / 2 - (64 * (c₂ + 1) / 3) / (k + 1 : ℝ) ≤ ‖wStar‖ ∧
      ‖wStar‖ ≤ (c₂ + 1) + (64 * (c₂ + 1) / 3) / (k + 1 : ℝ) := by
  classical
  have hN_nn : ∀ y, 0 ≤ N y := fun y ↦
    (mul_nonneg hc₁.le (norm_nonneg y)).trans (hN_equiv y).1
  have hN_cont := continuous_of_norm_equiv hc₂ (fun y ↦ (hN_equiv y).2) hN_smul hN_add
  obtain ⟨hNP_equiv, hNP_zero, hNP_neg, hNP_add, hNP_diff⟩ :=
    prodFourNorm_props hc₁ hc₂ hN_equiv hN_zero hN_smul hN_add hN_diff
  have hc₁' : 0 < min c₁ 1 := lt_min hc₁ zero_lt_one
  let γ : ℝ := 1 / ((k : ℝ) + 1) ^ 2
  let lamBP : ℝ := 1 / ((k : ℝ) + 1)
  have hγ_pos : 0 < γ := by dsimp [γ]; positivity
  let dγ : (Y × ℝ) × (Y × ℝ) → ℝ := fun z ↦
    Real.sqrt ((N (z.1.1 - z.2.1)) ^ 2 + (z.1.2 + γ - z.2.2) ^ 2)
  let Φ : (Y × ℝ) × (Y × ℝ) → EReal :=
    fun z ↦ if z ∈ S₁Y ×ˢ S₂Y then (dγ z : EReal) else ⊤
  have hdγ_cont : Continuous dγ := Real.continuous_sqrt.comp <|
    ((hN_cont.comp ((continuous_fst.comp continuous_fst).sub
      (continuous_fst.comp continuous_snd))).pow 2).add
      ((((continuous_snd.comp continuous_fst).add continuous_const).sub
        (continuous_snd.comp continuous_snd)).pow 2)
  have hΦ_lsc : LowerSemicontinuous Φ := lsc_closedBall_ereal (hS₁_cl.prod hS₂_cl) hdγ_cont
    (g := fun _ ↦ 0) (f := fun _ ↦ 0) continuous_const (fun _ _ _ ↦ le_rfl)
    (fun _ _ ↦ continuous_const.continuousAt.lowerSemicontinuousAt)
    (fun z hz ↦ by simp only [Φ, hz, ↓reduceIte, add_zero])
    (fun z hz ↦ by simp only [Φ, hz, ↓reduceIte])
  have hΦ_lb : ∀ z, ((0 : ℝ) : EReal) ≤ Φ z := fun z ↦ by
    by_cases hz : z ∈ S₁Y ×ˢ S₂Y
    · simp only [Φ, hz, ↓reduceIte]; exact EReal.coe_le_coe_iff.2 (Real.sqrt_nonneg _)
    · simp only [Φ, hz, ↓reduceIte]; exact le_top
  let z₀ : (Y × ℝ) × (Y × ℝ) := (pBar, pBar)
  have hΦ_z₀ : Φ z₀ = (γ : EReal) := by
    have hz₀ : z₀ ∈ S₁Y ×ˢ S₂Y := ⟨hp₁, hp₂⟩
    simp only [Φ, hz₀, ↓reduceIte, EReal.coe_eq_coe_iff, dγ, z₀, sub_self, hN_zero]
    rw [show pBar.2 + γ - pBar.2 = γ by ring, zero_pow two_ne_zero, zero_add,
      Real.sqrt_sq hγ_pos.le]
  obtain ⟨zHat, ψ, gBP, hNP_zHat, _, hΦ_zHat, hmin_zHat, hψ_deriv, hgBP_norm⟩ :=
    exists_borwein_preiss_min hc₁' (by positivity) hNP_equiv hNP_zero hNP_neg hNP_add hNP_diff
      hΦ_lsc ⟨0, hΦ_lb⟩ hγ_pos (show 0 < lamBP by dsimp [lamBP]; positivity)
      (by rw [hΦ_z₀]; exact EReal.coe_ne_top _)
      (fun z ↦ by rw [hΦ_z₀]; simpa using add_le_add (hΦ_lb z) (le_refl (γ : EReal)))
  have hzHat_mem : zHat ∈ S₁Y ×ˢ S₂Y := by
    by_contra hnot
    have h1 := hΦ_zHat; simp only [Φ, hnot, ↓reduceIte, EReal.top_add_coe, hΦ_z₀] at h1
    exact absurd h1 (not_le_of_gt (EReal.coe_lt_top γ))
  let p₁ := zHat.1; let p₂ := zHat.2
  have hzHat_norm : ‖zHat - z₀‖ ≤ (1 / min c₁ 1) / (k + 1 : ℝ) :=
    ((le_div_iff₀' hc₁').2 ((hNP_equiv (zHat - z₀)).1.trans hNP_zHat)).trans_eq
      (by dsimp [lamBP]; ring)
  have hgBP_le : ‖gBP‖ ≤ (64 * (c₂ + 1) / 3) / (k + 1 : ℝ) :=
    hgBP_norm.trans_eq (by dsimp [γ, lamBP]; field_simp; ring)
  set v : Y := p₁.1 - p₂.1; set s : ℝ := p₁.2 + γ - p₂.2
  set Dsq : ℝ := (N v) ^ 2 + s ^ 2; set D : ℝ := Real.sqrt Dsq
  have hDsq_pos : 0 < Dsq := by
    by_contra hle; push Not at hle
    have hNv0 : N v = 0 := by nlinarith [sq_nonneg (N v), sq_nonneg s, hN_nn v]
    have hs0 : s = 0 := by nlinarith [sq_nonneg (N v), sq_nonneg s]
    have hv0 : v = 0 := norm_eq_zero.1 (le_antisymm
      (by have := (hN_equiv v).1; rw [hNv0] at this; nlinarith [norm_nonneg v]) (norm_nonneg v))
    have hle_ord := hord p₁.1 p₁.2 p₂.2 hzHat_mem.1
      (by rw [sub_eq_zero.1 hv0]; exact hzHat_mem.2)
    dsimp [s] at hs0; linarith
  have hD_pos : 0 < D := Real.sqrt_pos.2 hDsq_pos
  let LN : StrongDual ℝ Y := fderiv ℝ (fun y ↦ (N y) ^ 2) v
  let ν : StrongDual ℝ (Y × ℝ) := pairDual ((1 / (2 * D)) • LN) (s / D)
  have hdγ_p₁ : HasFDerivAt (fun q : Y × ℝ ↦ dγ (q, p₂)) ν p₁ := by
    have h1 : HasFDerivAt (fun q : Y × ℝ ↦ (N (q.1 - p₂.1)) ^ 2)
        (LN.comp (ContinuousLinearMap.fst ℝ Y ℝ)) p₁ := by
      have h := (hN_diff v).hasFDerivAt.comp p₁
        ((ContinuousLinearMap.fst ℝ Y ℝ).hasFDerivAt.sub_const p₂.1)
      exact h
    have hsnd : HasFDerivAt (fun q : Y × ℝ ↦ q.2 + γ - p₂.2)
        (ContinuousLinearMap.snd ℝ Y ℝ) p₁ :=
      ((ContinuousLinearMap.snd ℝ Y ℝ).hasFDerivAt (x := p₁)).add_const γ |>.sub_const p₂.2
    have h2 : HasFDerivAt (fun q : Y × ℝ ↦ (q.2 + γ - p₂.2) ^ 2)
        ((2 * s) • ContinuousLinearMap.snd ℝ Y ℝ) p₁ := by
      have hm := hsnd.fun_mul hsnd
      have heq : (p₁.2 + γ - p₂.2) • ContinuousLinearMap.snd ℝ Y ℝ +
          (p₁.2 + γ - p₂.2) • ContinuousLinearMap.snd ℝ Y ℝ =
          (2 * s) • ContinuousLinearMap.snd ℝ Y ℝ := by
        rw [← add_smul]; congr 1; dsimp [s]; ring
      simpa only [sq, heq] using hm
    have hsum : HasFDerivAt (fun q : Y × ℝ ↦ (N (q.1 - p₂.1)) ^ 2 + (q.2 + γ - p₂.2) ^ 2)
        (LN.comp (ContinuousLinearMap.fst ℝ Y ℝ) + (2 * s) • ContinuousLinearMap.snd ℝ Y ℝ) p₁ :=
      h1.add h2
    have hsq := hsum.sqrt (show (N (p₁.1 - p₂.1)) ^ 2 + (p₁.2 + γ - p₂.2) ^ 2 ≠ 0 from hDsq_pos.ne')
    have hder : (1 / (2 * Real.sqrt ((N (p₁.1 - p₂.1)) ^ 2 + (p₁.2 + γ - p₂.2) ^ 2))) •
        (LN.comp (ContinuousLinearMap.fst ℝ Y ℝ) + (2 * s) • ContinuousLinearMap.snd ℝ Y ℝ) = ν :=
      ContinuousLinearMap.ext fun ⟨y, t⟩ ↦ by
        change (1 / (2 * D)) * (LN y + 2 * s * t) = (1 / (2 * D)) * LN y + (s / D) * t
        field_simp [hD_pos.ne']
    exact hder ▸ hsq
  have hdγ_p₂ : HasFDerivAt (fun q : Y × ℝ ↦ dγ (p₁, q)) (-ν) p₂ := by
    have hsub : HasFDerivAt (fun q : Y × ℝ ↦ p₁.1 - q.1)
        (-(ContinuousLinearMap.fst ℝ Y ℝ)) p₂ := by
      have h0 := ((-(ContinuousLinearMap.fst ℝ Y ℝ)).hasFDerivAt (x := p₂)).const_add p₁.1
      simpa only [neg_apply, ContinuousLinearMap.coe_fst', ← sub_eq_add_neg] using h0
    have h1 : HasFDerivAt (fun q : Y × ℝ ↦ (N (p₁.1 - q.1)) ^ 2)
        (-(LN.comp (ContinuousLinearMap.fst ℝ Y ℝ))) p₂ := by
      have h := (hN_diff v).hasFDerivAt.comp p₂ hsub
      rw [ContinuousLinearMap.comp_neg] at h
      exact h
    have hsnd : HasFDerivAt (fun q : Y × ℝ ↦ p₁.2 + γ - q.2)
        (-(ContinuousLinearMap.snd ℝ Y ℝ)) p₂ := by
      have h0 := ((-(ContinuousLinearMap.snd ℝ Y ℝ)).hasFDerivAt (x := p₂)).const_add (p₁.2 + γ)
      simpa only [neg_apply, ContinuousLinearMap.coe_snd', ← sub_eq_add_neg] using h0
    have h2 : HasFDerivAt (fun q : Y × ℝ ↦ (p₁.2 + γ - q.2) ^ 2)
        (-(2 * s) • ContinuousLinearMap.snd ℝ Y ℝ) p₂ := by
      have hm := hsnd.fun_mul hsnd
      have heq : (p₁.2 + γ - p₂.2) • (-ContinuousLinearMap.snd ℝ Y ℝ) +
          (p₁.2 + γ - p₂.2) • (-ContinuousLinearMap.snd ℝ Y ℝ) =
          (-(2 * s)) • ContinuousLinearMap.snd ℝ Y ℝ := by
        rw [smul_neg, ← neg_add, ← add_smul, neg_smul]; congr 2; dsimp [s]; ring
      simpa only [sq, heq] using hm
    have hsum : HasFDerivAt (fun q : Y × ℝ ↦ (N (p₁.1 - q.1)) ^ 2 + (p₁.2 + γ - q.2) ^ 2)
        (-(LN.comp (ContinuousLinearMap.fst ℝ Y ℝ)) +
          (-(2 * s)) • ContinuousLinearMap.snd ℝ Y ℝ) p₂ :=
      h1.add h2
    have hsq := hsum.sqrt (show (N (p₁.1 - p₂.1)) ^ 2 + (p₁.2 + γ - p₂.2) ^ 2 ≠ 0 from hDsq_pos.ne')
    have hder : (1 / (2 * Real.sqrt ((N (p₁.1 - p₂.1)) ^ 2 + (p₁.2 + γ - p₂.2) ^ 2))) •
        (-(LN.comp (ContinuousLinearMap.fst ℝ Y ℝ)) +
          (-(2 * s)) • ContinuousLinearMap.snd ℝ Y ℝ) = -ν :=
      ContinuousLinearMap.ext fun ⟨y, t⟩ ↦ by
        change (1 / (2 * D)) * (-LN y + -(2 * s) * t) = -((1 / (2 * D)) * LN y + (s / D) * t)
        field_simp [hD_pos.ne']; ring
    exact hder ▸ hsq
  let gBP₁ := gBP.comp (ContinuousLinearMap.inl ℝ (Y × ℝ) (Y × ℝ))
  let gBP₂ := gBP.comp (ContinuousLinearMap.inr ℝ (Y × ℝ) (Y × ℝ))
  have hgBP₁_norm : ‖gBP₁‖ ≤ ‖gBP‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg gBP)
      fun q ↦ by simpa [gBP₁, Prod.norm_def] using gBP.le_opNorm (q, (0 : Y × ℝ))
  have hgBP₂_norm : ‖gBP₂‖ ≤ ‖gBP‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg gBP)
      fun q ↦ by simpa [gBP₂, Prod.norm_def] using gBP.le_opNorm ((0 : Y × ℝ), q)
  have hψ_p₁ : HasFDerivAt (fun q : Y × ℝ ↦ ψ (q, p₂)) gBP₁ p₁ := by
    have hinl : HasFDerivAt (fun q : Y × ℝ ↦ (q, p₂))
        (ContinuousLinearMap.inl ℝ (Y × ℝ) (Y × ℝ)) p₁ := by
      have h0 := ((ContinuousLinearMap.inl ℝ (Y × ℝ) (Y × ℝ)).hasFDerivAt (x := p₁)).add_const
        ((0 : Y × ℝ), p₂)
      simpa only [ContinuousLinearMap.inl_apply, Prod.mk_add_mk, add_zero, zero_add] using h0
    exact hψ_deriv.comp p₁ hinl
  have hψ_p₂ : HasFDerivAt (fun q : Y × ℝ ↦ ψ (p₁, q)) gBP₂ p₂ := by
    have hinr : HasFDerivAt (fun q : Y × ℝ ↦ (p₁, q))
        (ContinuousLinearMap.inr ℝ (Y × ℝ) (Y × ℝ)) p₂ := by
      have h0 := ((ContinuousLinearMap.inr ℝ (Y × ℝ) (Y × ℝ)).hasFDerivAt (x := p₂)).const_add
        (p₁, (0 : Y × ℝ))
      simpa only [ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add] using h0
    exact hψ_deriv.comp p₂ hinr
  have hmin₁ : IsLocalMinOn (fun q : Y × ℝ ↦ dγ (q, p₂) + ψ (q, p₂)) S₁Y p₁ :=
    eventually_nhdsWithin_iff.2 <| Eventually.of_forall fun q hq ↦ by
      have hm := hmin_zHat (q, p₂)
      have hmem2 : (q, p₂) ∈ S₁Y ×ˢ S₂Y := ⟨hq, hzHat_mem.2⟩
      simp only [Φ, hzHat_mem, hmem2, ↓reduceIte, ← EReal.coe_add, EReal.coe_le_coe_iff] at hm
      exact hm
  have hmin₂ : IsLocalMinOn (fun q : Y × ℝ ↦ dγ (p₁, q) + ψ (p₁, q)) S₂Y p₂ :=
    eventually_nhdsWithin_iff.2 <| Eventually.of_forall fun q hq ↦ by
      have hm := hmin_zHat (p₁, q)
      have hmem2 : (p₁, q) ∈ S₁Y ×ˢ S₂Y := ⟨hzHat_mem.1, hq⟩
      simp only [Φ, hzHat_mem, hmem2, ↓reduceIte, ← EReal.coe_add, EReal.coe_le_coe_iff] at hm
      exact hm
  let wStar : StrongDual ℝ (Y × ℝ) := -(ν + gBP₁)
  have hw₁ : wStar ∈ frechetNormalCone S₁Y p₁ :=
    neg_mem_frechetNormalCone_of_isLocalMinOn_hasFDerivAt
      hzHat_mem.1 hmin₁ (hdγ_p₁.add hψ_p₁)
  have hw₂_0 : -(-ν + gBP₂) ∈ epsNormalSet 0 S₂Y p₂ := by
    rw [epsNormalSet_zero_eq_frechetNormalCone]
    exact neg_mem_frechetNormalCone_of_isLocalMinOn_hasFDerivAt
      hzHat_mem.2 hmin₂ (hdγ_p₂.add hψ_p₂)
  have hw₂ : -wStar ∈ epsNormalSet ((256 * (c₂ + 1) / 3) / (k + 1 : ℝ)) S₂Y p₂ := by
    have hdiff_norm : ‖-wStar - (-(-ν + gBP₂))‖ ≤
        (256 * (c₂ + 1) / 3) / (k + 1 : ℝ) := by
      rw [show -wStar - (-(-ν + gBP₂)) = gBP₁ + gBP₂ by dsimp [wStar]; abel]
      have hpos : 0 < (c₂ + 1) / (k + 1 : ℝ) := by positivity
      exact (norm_add_le gBP₁ gBP₂).trans (by
        have h1 : ‖gBP₁‖ + ‖gBP₂‖ ≤ 2 * ((64 * (c₂ + 1) / 3) / (k + 1 : ℝ)) := by linarith
        linarith [show 2 * ((64 * (c₂ + 1) / 3) / (k + 1 : ℝ)) =
          128 / 3 * ((c₂ + 1) / (k + 1 : ℝ)) by ring,
          show (256 * (c₂ + 1) / 3) / (k + 1 : ℝ) = 256 / 3 * ((c₂ + 1) / (k + 1 : ℝ)) by ring])
    simpa only [zero_add] using mem_epsNormalSet_of_norm_sub_le hw₂_0 hdiff_norm
  have hν_upper : ‖ν‖ ≤ c₂ + 1 := by
    have hLN := norm_fderiv_sq_le hc₁ hc₂ hN_equiv hN_smul hN_add hN_diff v
    have hNv_le : N v ≤ D := Real.le_sqrt_of_sq_le (by dsimp [Dsq]; linarith [sq_nonneg s])
    have hs_le : |s| ≤ D :=
      Real.le_sqrt_of_sq_le (by dsimp [Dsq]; rw [sq_abs]; linarith [sq_nonneg (N v)])
    have h1 : ‖(1 / (2 * D)) • LN‖ ≤ c₂ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left
        (hLN.trans (mul_le_mul_of_nonneg_left hNv_le (by positivity)))
        (show 0 ≤ 1 / (2 * D) by positivity)).trans_eq (by field_simp [hD_pos.ne'])
    have h2 : |s / D| ≤ 1 := by rw [abs_div, abs_of_pos hD_pos]; exact (div_le_one hD_pos).2 hs_le
    exact (norm_pairDual_le _ _).trans (add_le_add h1 h2)
  have hν_lower : min c₁ 1 / 2 ≤ ‖ν‖ := by
    have hsq_sum : (N v / D) ^ 2 + (|s| / D) ^ 2 = 1 := by
      rw [div_pow, div_pow, sq_abs, ← add_div, show (N v) ^ 2 + s ^ 2 = D ^ 2 from
        (Real.sq_sqrt hDsq_pos.le).symm, div_self (pow_ne_zero 2 hD_pos.ne')]
    by_cases hs_half : 1 / 2 ≤ |s| / D
    · have h1 : |s| / D ≤ ‖ν‖ := by
        have h0 := abs_snd_le_pairDual ((1 / (2 * D)) • LN) (s / D)
        rwa [abs_div, abs_of_pos hD_pos] at h0
      linarith [min_le_right c₁ 1]
    · push Not at hs_half
      have hNv_half : 1 / 2 ≤ N v / D := by
        nlinarith [div_nonneg (hN_nn v) hD_pos.le, div_nonneg (abs_nonneg s) hD_pos.le]
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 fun hv0 ↦ by
        rw [hv0, hN_zero, zero_div] at hNv_half; linarith
      have heval : ((1 / (2 * D)) • LN) v = (N v) ^ 2 / D := by
        simp only [smul_apply, smul_eq_mul, LN,
          fderiv_sq_apply_self hN_smul hN_diff v]; field_simp [hD_pos.ne']
      have hop := ((1 / (2 * D)) • LN).le_opNorm v
      rw [heval, Real.norm_of_nonneg (by positivity)] at hop
      have hlb1 : c₁ * (N v / D) * ‖v‖ ≤ (N v) ^ 2 / D := by
        have h1 := mul_le_mul_of_nonneg_right (hN_equiv v).1 (div_nonneg (hN_nn v) hD_pos.le)
        ring_nf at h1 ⊢; exact h1
      have hlb2 : c₁ / 2 ≤ ‖(1 / (2 * D)) • LN‖ :=
        (mul_le_mul_iff_left₀ hv_pos).1
          (by nlinarith [mul_le_mul_of_nonneg_left hNv_half hc₁.le])
      exact (by linarith [min_le_left c₁ 1] : min c₁ 1 / 2 ≤ c₁ / 2).trans
        (hlb2.trans (norm_fst_le_pairDual _ _))
  have htri1 := norm_add_le wStar gBP₁
  rw [show wStar + gBP₁ = -ν by dsimp [wStar]; abel, norm_neg] at htri1
  have hw_upper : ‖wStar‖ ≤ (c₂ + 1) + (64 * (c₂ + 1) / 3) / (k + 1 : ℝ) := by
    rw [show ‖wStar‖ = ‖ν + gBP₁‖ by dsimp [wStar]; exact norm_neg _]
    exact (norm_add_le ν gBP₁).trans (by linarith)
  exact ⟨p₁, p₂, wStar, (norm_fst_le (zHat - z₀)).trans hzHat_norm,
    (norm_snd_le (zHat - z₀)).trans hzHat_norm, hw₁, hw₂, by linarith, hw_upper⟩

private lemma exists_pos_lambda_extremal_step
    {N : Y → ℝ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hN_equiv : ∀ y : Y, c₁ * ‖y‖ ≤ N y ∧ N y ≤ c₂ * ‖y‖) (hN_zero : N 0 = 0)
    (hN_smul : ∀ c : ℝ, ∀ y : Y, N (c • y) = |c| * N y)
    (hN_add : ∀ y₁ y₂ : Y, N (y₁ + y₂) ≤ N y₁ + N y₂)
    (hN_diff : ∀ y : Y, DifferentiableAt ℝ (fun z ↦ (N z) ^ 2) y)
    {fY : Y → EReal} {yBar : Y} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hfY_bot : ∀ y, fY y ≠ ⊥)
    (hfY_lsc : ∀ y ∈ Metric.closedBall yBar r₀, LowerSemicontinuousAt fY y)
    {S₂Y : Set (Y × ℝ)} {p₁ p₂ : Y × ℝ} {w : StrongDual ℝ (Y × ℝ)} {k : ℕ}
    (hp₁_S₁ : p₁.1 ∈ Metric.closedBall yBar r₀ ∧ fY p₁.1 ≤ (p₁.2 : EReal))
    (hp₁_dist : ‖p₁ - (yBar, (fY yBar).toReal)‖ ≤ (1 / min c₁ 1) / (k + 1 : ℝ))
    (hk_r0 : (1 / min c₁ 1) / (k + 1 : ℝ) < r₀ / 4)
    (hk_c0 : (64 * (c₂ + 1) / 3) / (k + 1 : ℝ) < (min c₁ 1 / 2) / 4)
    (hk_inv : 1 / ((k : ℝ) + 1) < (min c₁ 1 / 2) / 8)
    (hw₁ : w ∈ frechetNormalCone
      {q : Y × ℝ | q.1 ∈ Metric.closedBall yBar r₀ ∧ fY q.1 ≤ (q.2 : EReal)} p₁)
    (hw₂ : -w ∈ epsNormalSet ((256 * (c₂ + 1) / 3) / (k + 1 : ℝ)) S₂Y p₂)
    (hw_lo : min c₁ 1 / 2 - (64 * (c₂ + 1) / 3) / (k + 1 : ℝ) ≤ ‖w‖)
    (hw_hi : ‖w‖ ≤ (c₂ + 1) + (64 * (c₂ + 1) / 3) / (k + 1 : ℝ)) :
    ∃ (u₁ : Y) (uStar : StrongDual ℝ Y) (lam : ℝ),
      u₁ ∈ Metric.closedBall yBar r₀ ∧ fY u₁ ≠ ⊤ ∧
      ‖u₁ - yBar‖ < (1 / min c₁ 1 + 1) / ((k : ℝ) + 1) ∧
      (fY u₁).toReal ≤ (fY yBar).toReal + (1 / min c₁ 1 + 1) / ((k : ℝ) + 1) ∧ 0 < lam ∧
      pairDual uStar (-lam) ∈ epsNormalSet 0
        {q : Y × ℝ | q.1 ∈ Metric.closedBall yBar r₀ ∧ fY q.1 ≤ (q.2 : EReal)}
        (u₁, (fY u₁).toReal) ∧
      -pairDual uStar (-lam) ∈
        epsNormalSet ((256 * (c₂ + 1) / 3 + 2) / ((k : ℝ) + 1)) S₂Y p₂ ∧
      (min c₁ 1 / 2) / 2 ≤ ‖pairDual uStar (-lam)‖ ∧
      ‖pairDual uStar (-lam)‖ ≤ c₂ + 1 + min c₁ 1 / 2 + 2 := by
  let S₁Y : Set (Y × ℝ) := {q | q.1 ∈ Metric.closedBall yBar r₀ ∧ fY q.1 ≤ (q.2 : EReal)}
  have hp₁_top : fY p₁.1 ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top p₁.2) hp₁_S₁.2
  have hp₁_f_eq : fY p₁.1 = (((fY p₁.1).toReal : ℝ) : EReal) :=
    (EReal.coe_toReal hp₁_top (hfY_bot p₁.1)).symm
  have hp₁_le_real : (fY p₁.1).toReal ≤ p₁.2 := by
    have h := hp₁_S₁.2; rwa [hp₁_f_eq, EReal.coe_le_coe_iff] at h
  have hp₁_ball : ‖p₁.1 - yBar‖ < r₀ / 4 :=
    ((norm_fst_le (p₁ - (yBar, (fY yBar).toReal))).trans hp₁_dist).trans_lt hk_r0
  have hp₁2_le : p₁.2 ≤ (fY yBar).toReal + (1 / min c₁ 1) / (k + 1 : ℝ) := by
    have hsnd : |p₁.2 - (fY yBar).toReal| ≤ (1 / min c₁ 1) / (k + 1 : ℝ) := by
      simpa [Real.norm_eq_abs] using (norm_snd_le (p₁ - (yBar, (fY yBar).toReal))).trans hp₁_dist
    linarith [(abs_le.1 hsnd).2]
  let u₀Star : StrongDual ℝ Y := w.comp (ContinuousLinearMap.inl ℝ Y ℝ)
  let μ₀ : ℝ := w (0, 1)
  have hw_eq : pairDual u₀Star μ₀ = w := pairDual_eq_self w
  have hμ₀_nonpos : μ₀ ≤ 0 := by
    by_contra hpos; push Not at hpos
    obtain ⟨δ, hδ, hball⟩ :=
      (mem_frechetNormalCone_iff_exists_pos.1 hw₁).2 (μ₀ / 2) (half_pos hpos)
    let t := δ / 2; have ht_pos : 0 < t := half_pos hδ
    have hmem : (p₁.1, p₁.2 + t) ∈ S₁Y :=
      ⟨hp₁_S₁.1, hp₁_S₁.2.trans (EReal.coe_le_coe_iff.2 (by linarith))⟩
    have htest := hball (p₁.1, p₁.2 + t) hmem (by
      change max ‖p₁.1 - p₁.1‖ ‖p₁.2 + t - p₁.2‖ < δ
      rw [sub_self, norm_zero, add_sub_cancel_left, Real.norm_of_nonneg ht_pos.le,
        max_eq_right ht_pos.le]
      exact half_lt_self hδ)
    rw [← hw_eq] at htest
    have hval : pairDual u₀Star μ₀ ((p₁.1, p₁.2 + t) - p₁) = μ₀ * t := by
      simp [pairDual_apply]
    have hnrm : ‖(p₁.1, p₁.2 + t) - p₁‖ = t := by
      change max ‖p₁.1 - p₁.1‖ ‖p₁.2 + t - p₁.2‖ = t
      rw [sub_self, norm_zero, add_sub_cancel_left, Real.norm_of_nonneg ht_pos.le,
        max_eq_right ht_pos.le]
    rw [hval, hnrm] at htest; nlinarith
  set lam₀ : ℝ := -μ₀
  have hlam₀_nn : 0 ≤ lam₀ := by dsimp [lam₀]; linarith
  have hw_lam : pairDual u₀Star (-lam₀) = w := by simp [lam₀, hw_eq]
  have hc₀_pos : 0 < min c₁ 1 / 2 := by positivity
  by_cases hlam_pos : 0 < lam₀
  · have hp₁_exact : p₁.2 = (fY p₁.1).toReal := by
      refine le_antisymm ?_ hp₁_le_real
      by_contra hlt; push Not at hlt
      obtain ⟨δ, hδ, hball⟩ :=
        (mem_frechetNormalCone_iff_exists_pos.1 hw₁).2 (lam₀ / 2) (half_pos hlam_pos)
      let t := min (δ / 2) ((p₁.2 - (fY p₁.1).toReal) / 2)
      have ht_pos : 0 < t := lt_min (half_pos hδ) (by linarith)
      have hmem : (p₁.1, p₁.2 - t) ∈ S₁Y := ⟨hp₁_S₁.1, by
        rw [hp₁_f_eq, EReal.coe_le_coe_iff]
        linarith [min_le_right (δ / 2) ((p₁.2 - (fY p₁.1).toReal) / 2)]⟩
      have htest := hball (p₁.1, p₁.2 - t) hmem (by
        change max ‖p₁.1 - p₁.1‖ ‖p₁.2 - t - p₁.2‖ < δ
        rw [sub_self, norm_zero, sub_sub_cancel_left, norm_neg, Real.norm_of_nonneg ht_pos.le,
          max_eq_right ht_pos.le]
        exact (min_le_left _ _).trans_lt (half_lt_self hδ))
      rw [← hw_lam] at htest
      have hval : pairDual u₀Star (-lam₀) ((p₁.1, p₁.2 - t) - p₁) = lam₀ * t := by
        simp [pairDual_apply]
      have hnrm : ‖(p₁.1, p₁.2 - t) - p₁‖ = t := by
        change max ‖p₁.1 - p₁.1‖ ‖p₁.2 - t - p₁.2‖ = t
        rw [sub_self, norm_zero, sub_sub_cancel_left, norm_neg, Real.norm_of_nonneg ht_pos.le,
          max_eq_right ht_pos.le]
      rw [hval, hnrm] at htest; nlinarith
    have hp₁_eq : p₁ = (p₁.1, (fY p₁.1).toReal) := Prod.ext rfl hp₁_exact
    refine ⟨p₁.1, u₀Star, lam₀, hp₁_S₁.1, hp₁_top, ?_, ?_, hlam_pos, ?_, ?_, ?_, ?_⟩
    · exact ((norm_fst_le (p₁ - (yBar, (fY yBar).toReal))).trans hp₁_dist).trans_lt
        (by rw [add_div]; linarith [show 0 < 1 / ((k : ℝ) + 1) by positivity])
    · rw [← hp₁_exact]
      exact hp₁2_le.trans
        (by rw [add_div]; linarith [show 0 ≤ 1 / ((k : ℝ) + 1) by positivity])
    · rw [hw_lam, ← hp₁_eq, epsNormalSet_zero_eq_frechetNormalCone]; exact hw₁
    · rw [hw_lam]
      exact epsNormalSet_mono
        (by rw [add_div]; linarith [show 0 ≤ 2 / ((k : ℝ) + 1) by positivity]) _ _ hw₂
    · rw [hw_lam]; linarith
    · rw [hw_lam]; linarith
  · have hlam₀_zero : lam₀ = 0 := le_antisymm (not_lt.1 hlam_pos) hlam₀_nn
    have hw_hor : u₀Star.comp (ContinuousLinearMap.fst ℝ Y ℝ) = w := by
      simpa [pairDual, hlam₀_zero] using hw_lam
    have hhor_epi : u₀Star.comp (ContinuousLinearMap.fst ℝ Y ℝ) ∈
        frechetNormalCone (epigraphSet fY) (p₁.1, (fY p₁.1).toReal) := by
      rw [mem_frechetNormalCone_iff_exists_pos]
      refine ⟨mem_epigraphSet_iff.2 (EReal.le_coe_toReal hp₁_top), fun η hη ↦ ?_⟩
      obtain ⟨δ, hδ, hball⟩ := (mem_frechetNormalCone_iff_exists_pos.1 hw₁).2 η hη
      refine ⟨min δ (r₀ / 4), lt_min hδ (by positivity), fun q hq hqn ↦ ?_⟩
      let q' : Y × ℝ := (q.1, q.2 + (p₁.2 - (fY p₁.1).toReal))
      have hq1_B : q.1 ∈ Metric.closedBall yBar r₀ := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        have h1 : ‖q.1 - p₁.1‖ < r₀ / 4 :=
          (norm_fst_le (q - (p₁.1, (fY p₁.1).toReal))).trans_lt (hqn.trans_le (min_le_right _ _))
        have htri := norm_add_le (q.1 - p₁.1) (p₁.1 - yBar)
        rw [sub_add_sub_cancel] at htri; linarith
      have hq'_S₁ : q' ∈ S₁Y := ⟨hq1_B, by
        have hq_le : fY q.1 ≤ (q.2 : EReal) := mem_epigraphSet_iff.1 hq
        exact hq_le.trans (EReal.coe_le_coe_iff.2 (by dsimp [q']; linarith [hp₁_le_real]))⟩
      have hq'_sub : q' - p₁ = q - (p₁.1, (fY p₁.1).toReal) := by ext <;> simp [q']; ring
      have htest := hball q' hq'_S₁ (by rw [hq'_sub]; exact hqn.trans_le (min_le_left _ _))
      rwa [← hw_hor, hq'_sub] at htest
    have hfY_ball : ∀ y ∈ Metric.closedBall p₁.1 (r₀ / 2), LowerSemicontinuousAt fY y :=
      fun y hy ↦ hfY_lsc y (by
        rw [Metric.mem_closedBall, dist_eq_norm] at hy ⊢
        have htri := norm_add_le (y - p₁.1) (p₁.1 - yBar)
        rw [sub_add_sub_cancel] at htri; linarith)
    obtain ⟨uHat, uHatStar, lamHat, huHat_top, huHat_dist, hfuHat_dist, hlamHat_pos, hlamHat_le,
      huHat_cone, huHat_star⟩ :=
      exists_pos_lambda_approx_of_horizontal_epigraph_normal_ereal hc₁ hc₂ hN_equiv hN_zero hN_smul
        hN_add hN_diff (r₀ := r₀ / 2) (by positivity) hfY_bot hp₁_top hfY_ball hhor_epi
        (ε := 1 / ((k : ℝ) + 1)) (δ₀ := min (1 / ((k : ℝ) + 1)) (r₀ / 4))
        (by positivity) (by positivity)
    have huHat_r0 : ‖uHat - yBar‖ < r₀ / 2 := by
      have h1 : ‖uHat - p₁.1‖ < r₀ / 4 := huHat_dist.trans_le (min_le_right _ _)
      have htri := norm_add_le (uHat - p₁.1) (p₁.1 - yBar)
      rw [sub_add_sub_cancel] at htri; linarith
    have huHat_cl : uHat ∈ Metric.closedBall yBar r₀ :=
      Metric.mem_closedBall.2 (by rw [dist_eq_norm]; linarith)
    have huHat_S₁_cone : pairDual uHatStar (-lamHat) ∈
        epsNormalSet 0 S₁Y (uHat, (fY uHat).toReal) := by
      rw [epsNormalSet_zero_eq_frechetNormalCone, mem_frechetNormalCone_iff_exists_pos]
      refine ⟨⟨huHat_cl, EReal.le_coe_toReal huHat_top⟩, fun η hη ↦ ?_⟩
      obtain ⟨δ_e, hδ_e, hball_e⟩ :=
        (mem_frechetNormalCone_iff_exists_pos.1 huHat_cone).2 η hη
      refine ⟨δ_e, hδ_e, fun q hqS₁ hqn ↦ hball_e q (mem_epigraphSet_iff.2 hqS₁.2) hqn⟩
    have hw_diff : ‖pairDual uHatStar (-lamHat) - w‖ ≤ 2 / ((k : ℝ) + 1) := by
      rw [← hw_lam, hlam₀_zero]
      have heq : pairDual uHatStar (-lamHat) - pairDual u₀Star (-0) =
          pairDual (uHatStar - u₀Star) (-lamHat) :=
        ContinuousLinearMap.ext fun ⟨y, t⟩ ↦ by simp [pairDual_apply]; ring
      rw [heq]
      refine (norm_pairDual_le _ _).trans ?_
      rw [abs_neg, abs_of_pos hlamHat_pos]
      linarith [show 1 / ((k : ℝ) + 1) + 1 / ((k : ℝ) + 1) = 2 / ((k : ℝ) + 1) by ring]
    refine ⟨uHat, uHatStar, lamHat, huHat_cl, huHat_top, ?_, ?_, hlamHat_pos, huHat_S₁_cone,
      ?_, ?_, ?_⟩
    · have htri := norm_add_le (uHat - p₁.1) (p₁.1 - yBar)
      rw [sub_add_sub_cancel] at htri
      have h1 : ‖uHat - p₁.1‖ < 1 / ((k : ℝ) + 1) := huHat_dist.trans_le (min_le_left _ _)
      have h2 : ‖p₁.1 - yBar‖ ≤ (1 / min c₁ 1) / (k + 1 : ℝ) :=
        (norm_fst_le (p₁ - (yBar, (fY yBar).toReal))).trans hp₁_dist
      rw [add_div]; linarith
    · have h1 : (fY uHat).toReal - (fY p₁.1).toReal < 1 / ((k : ℝ) + 1) :=
        (le_abs_self _).trans_lt (hfuHat_dist.trans_le (min_le_left _ _))
      rw [add_div]; linarith [hp₁_le_real]
    · have hneg_diff : ‖-pairDual uHatStar (-lamHat) - (-w)‖ ≤ 2 / ((k : ℝ) + 1) := by
        rw [show -pairDual uHatStar (-lamHat) - (-w) = -(pairDual uHatStar (-lamHat) - w) by abel,
          norm_neg]
        exact hw_diff
      exact epsNormalSet_mono (by rw [add_div]) _ _
        (mem_epsNormalSet_of_norm_sub_le hw₂ hneg_diff)
    · have htri := norm_add_le (pairDual uHatStar (-lamHat)) (w - pairDual uHatStar (-lamHat))
      rw [add_sub_cancel, norm_sub_rev] at htri
      have h2k : 2 / ((k : ℝ) + 1) < (min c₁ 1 / 2) / 4 := by
        linarith [show 2 / ((k : ℝ) + 1) = 2 * (1 / ((k : ℝ) + 1)) by ring]
      linarith
    · have htri := norm_add_le w (pairDual uHatStar (-lamHat) - w)
      rw [add_sub_cancel] at htri
      have h2k : 2 / ((k : ℝ) + 1) ≤ 2 := by
        have h1 : 1 / ((k : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
        linarith [show 2 / ((k : ℝ) + 1) = 2 * (1 / ((k : ℝ) + 1)) by ring]
      linarith

end SmoothExtremal

private lemma epsNormalSet_iso_transfer {E F : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) {ε : ℝ} {S : Set F} {x : E} {ξ : StrongDual ℝ E}
    (hξ : ξ ∈ epsNormalSet ε (e ⁻¹' S) x) :
    ξ.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap ∈ epsNormalSet ε S (e x) := by
  rw [mem_epsNormalSet_iff_exists_pos] at hξ ⊢
  refine ⟨hξ.1, hξ.2.1, fun η hη ↦ ?_⟩
  obtain ⟨δ, hδ, hball⟩ := hξ.2.2 η hη
  refine ⟨δ, hδ, fun y hy hd ↦ ?_⟩
  have h1 := hball (e.symm y) (by simpa using hy) (by
    rw [show e.symm y - x = e.symm (y - e x) by simp, LinearIsometryEquiv.norm_map]; exact hd)
  rw [show e.symm y - x = e.symm (y - e x) by simp, LinearIsometryEquiv.norm_map] at h1
  simpa using h1

private lemma epsNormalSet_subset_of_nhds_eq {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {ε : ℝ} {S₁ S₂ : Set E} {x : E}
    {U : Set E} (hU : U ∈ 𝓝 x) (hx₂ : x ∈ S₂) (hsub : S₂ ∩ U ⊆ S₁) :
    epsNormalSet ε S₁ x ⊆ epsNormalSet ε S₂ x := by
  intro ξ hξ
  rw [mem_epsNormalSet_iff] at hξ ⊢
  refine ⟨hξ.1, hx₂, fun η hη ↦ ?_⟩
  rw [eventually_nhdsWithin_iff]
  filter_upwards [eventually_nhdsWithin_iff.1 (hξ.2.2 η hη), hU] with y hy hyU hy₂
  exact hy (hsub ⟨hy₂, hyU⟩)

private lemma lowerSemicontinuousAt_coe_ereal_sr {α : Type*} [TopologicalSpace α]
    {f : α → ℝ} {x : α} (hf : LowerSemicontinuousAt f x) :
    LowerSemicontinuousAt (fun y ↦ (f y : EReal)) x := fun a ha ↦ by
  cases a using EReal.rec with
  | bot => exact Eventually.of_forall fun _ ↦ EReal.bot_lt_coe _
  | top => exact False.elim (not_top_lt ha)
  | coe a₀ =>
    exact (hf a₀ (EReal.coe_lt_coe_iff.1 ha)).mono fun _ hy ↦ EReal.coe_lt_coe_iff.2 hy

/-- Mordukhovich Asplund constrained optimality theorem (paired multiplier form) for extended-real
objectives `f : X → EReal`: at a local minimizer `xBar ∈ Ω` of a locally lower semicontinuous
`f : X → EReal` avoiding `⊥` with `f xBar ≠ ⊤` on a locally closed set `Ω` in a real Banach
Asplund space `X`, under SNEC of `f` or SNC of `Ω` at `xBar` and singular qualification
`singularSubdiff f xBar ∩ (-mordukhovichNormalCone Ω xBar) ⊆ {0}`, there exists
`ξ ∈ mordukhovichSubdiff f xBar` with `-ξ ∈ mordukhovichNormalCone Ω xBar`. -/
theorem exists_mem_mordukhovichSubdiff_neg_mem_mordukhovichNormalCone
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (hX : IsAsplundSpace X) {f : X → EReal} {Ω : Set X} {xBar : X}
    (hf_bot : ∀ x, f x ≠ ⊥) (hf_top : f xBar ≠ ⊤)
    (hxBar : xBar ∈ Ω) (hmin : IsLocalMinOn f Ω xBar)
    (hf_lsc : ∀ᶠ x in 𝓝 xBar, LowerSemicontinuousAt f x)
    (hΩ_closed : ∃ r > (0 : ℝ), IsClosed (Ω ∩ Metric.closedBall xBar r))
    (hcomp : IsSNECAt f xBar ∨ IsSNCAt Ω xBar)
    (hqual : ∀ ξ : StrongDual ℝ X,
      ξ ∈ singularSubdiff f xBar → -ξ ∈ mordukhovichNormalCone Ω xBar → ξ = 0) :
    ∃ ξ ∈ mordukhovichSubdiff f xBar, -ξ ∈ mordukhovichNormalCone Ω xBar := by
  classical
  let fxBar : ℝ := (f xBar).toReal
  have hfxBar_eq : f xBar = (fxBar : EReal) := (EReal.coe_toReal hf_top (hf_bot xBar)).symm
  obtain ⟨r_cl, hr_cl, hcl_Ω⟩ := hΩ_closed
  obtain ⟨r_min, hr_min, hball_min⟩ :=
    Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hmin)
  obtain ⟨r_lsc, hr_lsc, hball_lsc⟩ := Metric.eventually_nhds_iff.1 hf_lsc
  have hlsc_bar : LowerSemicontinuousAt f xBar := hball_lsc (dist_self xBar ▸ hr_lsc)
  let r₀ : ℝ := min r_cl (min (r_min / 2) (r_lsc / 2))
  have hr₀ : 0 < r₀ := by positivity
  have hr₀_min : r₀ < r_min :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hr_min)
  have hr₀_lsc : r₀ < r_lsc :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hr_lsc)
  let B : Set X := Metric.closedBall xBar r₀
  have hΩB_cl : IsClosed (Ω ∩ B) := by
    rw [show Ω ∩ B = (Ω ∩ Metric.closedBall xBar r_cl) ∩ B from Set.ext fun x ↦
      ⟨fun ⟨h1, h2⟩ ↦
        ⟨⟨h1, Metric.closedBall_subset_closedBall (min_le_left _ _) h2⟩, h2⟩,
       fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩]
    exact hcl_Ω.inter Metric.isClosed_closedBall
  have hf_B_lsc : ∀ x ∈ B, LowerSemicontinuousAt f x := fun x hx ↦
    hball_lsc (lt_of_le_of_lt hx hr₀_lsc)
  have hf_ΩB_min : ∀ x ∈ Ω ∩ B, f xBar ≤ f x := fun x ⟨hxΩ, hxB⟩ ↦
    hball_min (lt_of_le_of_lt hxB hr₀_min) hxΩ
  let S₁ : Set (X × ℝ) := {p | p.1 ∈ B ∧ f p.1 ≤ (p.2 : EReal)}
  let S₂ : Set (X × ℝ) := {p | p.1 ∈ Ω ∩ B ∧ p.2 ≤ fxBar}
  have hpBar_S₁ : (xBar, fxBar) ∈ S₁ := ⟨Metric.mem_closedBall_self hr₀.le, by rw [hfxBar_eq]⟩
  have hpBar_S₂ : (xBar, fxBar) ∈ S₂ :=
    ⟨⟨hxBar, Metric.mem_closedBall_self hr₀.le⟩, le_rfl⟩
  let W₀ : Submodule ℝ (X × ℝ) :=
    Submodule.span ℝ ({(xBar, (0 : ℝ)), ((0 : X), (1 : ℝ))} : Set (X × ℝ))
  have : FiniteDimensional ℝ W₀ :=
    FiniteDimensional.span_of_finite ℝ ((Set.finite_singleton _).insert _)
  obtain ⟨W, hW₀_le, hW_closed, hW_sep, hP_inv, hext⟩ :=
    exists_separable_two_set_extension_invariant (isAsplundSpace_prod_real hX)
      ⟨_, hpBar_S₁⟩ ⟨_, hpBar_S₂⟩ W₀
      ((ContinuousLinearMap.inl ℝ X ℝ).comp (ContinuousLinearMap.fst ℝ X ℝ))
  have he2_W : ((0 : X), (1 : ℝ)) ∈ W :=
    hW₀_le (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have hxBar_Y : xBar ∈ W.comap (LinearMap.inl ℝ X ℝ) :=
    hW₀_le (Submodule.subset_span (Set.mem_insert _ _))
  let Y : Submodule ℝ X := W.comap (LinearMap.inl ℝ X ℝ)
  have hmem_W_iff : ∀ (x : X) (t : ℝ), (x, t) ∈ W ↔ x ∈ Y := fun x t ↦
    ⟨fun h ↦ hP_inv (x, t) h, fun hx ↦ by
      rw [show (x, t) = (x, (0 : ℝ)) + t • ((0 : X), (1 : ℝ)) by ext <;> simp]
      exact W.add_mem hx (W.smul_mem t he2_W)⟩
  have : CompleteSpace Y :=
    (hW_closed.preimage (ContinuousLinearMap.inl ℝ X ℝ).continuous).completeSpace_coe
  have hY_sep : TopologicalSpace.SeparableSpace Y :=
    (show Function.Surjective
        (fun w : W ↦ (⟨w.val.1, (hmem_W_iff w.val.1 w.val.2).1 w.property⟩ : Y)) from
      fun y ↦ ⟨⟨(y.val, 0), (hmem_W_iff y.val 0).2 y.property⟩, rfl⟩).denseRange.separableSpace
      ((continuous_fst.comp continuous_subtypeVal).subtype_mk _)
  have : TopologicalSpace.SeparableSpace (StrongDual ℝ Y) := hX Y hY_sep
  let eWY : (Y × ℝ) ≃ₗᵢ[ℝ] W :=
    { toLinearEquiv :=
        { toFun := fun p ↦ ⟨(p.1.val, p.2), (hmem_W_iff p.1.val p.2).2 p.1.property⟩
          invFun := fun w ↦ (⟨w.val.1, (hmem_W_iff w.val.1 w.val.2).1 w.property⟩, w.val.2)
          map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      norm_map' := fun _ ↦ rfl }
  let yBar : Y := ⟨xBar, hxBar_Y⟩
  let fY : Y → EReal := fun y ↦ f y.val
  let S₁Y : Set (Y × ℝ) := {q | q.1 ∈ Metric.closedBall yBar r₀ ∧ fY q.1 ≤ (q.2 : EReal)}
  let S₂Y : Set (Y × ℝ) := eWY ⁻¹' (Subtype.val ⁻¹' S₂)
  have hS₁Y_eq : S₁Y = eWY ⁻¹' (Subtype.val ⁻¹' S₁) := rfl
  have hfY_lsc : ∀ y ∈ Metric.closedBall yBar r₀, LowerSemicontinuousAt fY y :=
    fun y hy a ha ↦ continuous_subtypeVal.continuousAt.preimage_mem_nhds (hf_B_lsc y.val hy a ha)
  have hS₁Y_cl : IsClosed S₁Y := by
    rw [← isSeqClosed_iff_isClosed]; intro q q₀ hq hlim
    have hq1 : Tendsto (fun n ↦ (q n).1) atTop (𝓝 q₀.1) :=
      continuous_fst.continuousAt.tendsto.comp hlim
    have hq2 : Tendsto (fun n ↦ (q n).2) atTop (𝓝 q₀.2) :=
      continuous_snd.continuousAt.tendsto.comp hlim
    have hB0 : q₀.1 ∈ Metric.closedBall yBar r₀ :=
      Metric.isClosed_closedBall.mem_of_tendsto hq1 (Eventually.of_forall fun n ↦ (hq n).1)
    refine ⟨hB0, ?_⟩
    by_contra hnot; push Not at hnot
    obtain ⟨b, hq2_lt, hb_lt⟩ : ∃ b : ℝ, q₀.2 < b ∧ (b : EReal) < fY q₀.1 := by
      rcases eq_or_ne (fY q₀.1) ⊤ with ht | ht
      · exact ⟨q₀.2 + 1, lt_add_one _, ht ▸ EReal.coe_lt_top _⟩
      · have hlt : q₀.2 < (fY q₀.1).toReal := by
          rwa [← EReal.coe_toReal ht (hf_bot q₀.1.val), EReal.coe_lt_coe_iff] at hnot
        refine ⟨(q₀.2 + (fY q₀.1).toReal) / 2, by linarith, ?_⟩
        conv_rhs => rw [← EReal.coe_toReal ht (hf_bot q₀.1.val)]
        rw [EReal.coe_lt_coe_iff]; linarith
    obtain ⟨n, hn1, hn2⟩ :=
      ((hq1.eventually (hfY_lsc q₀.1 hB0 (b : EReal) hb_lt)).and
        (hq2.eventually (Iio_mem_nhds hq2_lt))).exists
    exact not_le_of_gt (hn1.trans_le' (EReal.coe_le_coe_iff.2 (le_of_lt hn2))) (hq n).2
  have hS₂Y_cl : IsClosed S₂Y :=
    (hΩB_cl.preimage (continuous_subtypeVal.comp continuous_fst)).inter
      (isClosed_le continuous_snd continuous_const)
  obtain ⟨N, c₁, c₂, hc₁, hc₂, hN_equiv, hN_zero, hN_smul, hN_add, _, hN_diff⟩ :=
    exists_frechetSmooth_equiv_norm_of_separableSpace_strongDual (Y := Y)
  choose p₁Seq p₂Seq wSeq hp₁_dist hp₂_dist hw₁_mem hw₂_mem hw_lo hw_hi using
    exists_smooth_extremal_step hc₁ hc₂ hN_equiv hN_zero hN_smul hN_add hN_diff
      hS₁Y_cl hS₂Y_cl (pBar := (yBar, fxBar))
      ⟨Metric.mem_closedBall_self hr₀.le, by change f xBar ≤ (fxBar : EReal); rw [hfxBar_eq]⟩
      hpBar_S₂ (fun y α₁ α₂ h1 h2 ↦ EReal.coe_le_coe_iff.1 <|
        (EReal.coe_le_coe_iff.2 h2.2).trans (hfxBar_eq ▸ (hf_ΩB_min y.val h2.1).trans h1.2))
  let c₀ : ℝ := min c₁ 1 / 2
  have hc₀ : 0 < c₀ := by dsimp [c₀]; positivity
  have hinv_k : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨K₁a, hK₁a⟩ := Metric.tendsto_atTop.1
    (by simpa using hinv_k.const_mul (1 / min c₁ 1)) (r₀ / 4) (by positivity)
  obtain ⟨K₁b, hK₁b⟩ := Metric.tendsto_atTop.1
    (by simpa using hinv_k.const_mul (64 * (c₂ + 1) / 3)) (c₀ / 4) (by positivity)
  obtain ⟨K₁c, hK₁c⟩ := Metric.tendsto_atTop.1 hinv_k (c₀ / 8) (by positivity)
  let K₁ : ℕ := max K₁a (max K₁b K₁c)
  have hclean : ∀ n : ℕ, ∃ (u₁ : Y) (uStar : StrongDual ℝ Y) (lam : ℝ),
      u₁ ∈ Metric.closedBall yBar r₀ ∧ fY u₁ ≠ ⊤ ∧
      ‖u₁ - yBar‖ < (1 / min c₁ 1 + 1) / (((n + K₁ : ℕ) : ℝ) + 1) ∧
      (fY u₁).toReal ≤ fxBar + (1 / min c₁ 1 + 1) / (((n + K₁ : ℕ) : ℝ) + 1) ∧ 0 < lam ∧
      pairDual uStar (-lam) ∈ epsNormalSet 0 S₁Y (u₁, (fY u₁).toReal) ∧
      -pairDual uStar (-lam) ∈ epsNormalSet
        ((256 * (c₂ + 1) / 3 + 2) / (((n + K₁ : ℕ) : ℝ) + 1)) S₂Y (p₂Seq (n + K₁)) ∧
      c₀ / 2 ≤ ‖pairDual uStar (-lam)‖ ∧
      ‖pairDual uStar (-lam)‖ ≤ c₂ + 1 + c₀ + 2 := fun n ↦ by
    let k := n + K₁
    have hd_r0 := hK₁a k ((le_max_left _ _).trans (Nat.le_add_left K₁ n))
    have hd_c0 :=
      hK₁b k (((le_max_left _ _).trans (le_max_right _ _)).trans (Nat.le_add_left K₁ n))
    have hd_inv :=
      hK₁c k (((le_max_right _ _).trans (le_max_right _ _)).trans (Nat.le_add_left K₁ n))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd_r0 hd_c0 hd_inv
    obtain ⟨u₁, uStar, lam, h1, htop, h2, h3, h4, h5, h6, h7, h8⟩ :=
      exists_pos_lambda_extremal_step hc₁ hc₂ hN_equiv hN_zero hN_smul hN_add hN_diff hr₀
        (fun y ↦ hf_bot y.val) hfY_lsc (hw₁_mem k).1 (hp₁_dist k)
        (by simpa [k, div_eq_mul_inv, mul_assoc] using hd_r0)
        (by simpa [k, c₀, div_eq_mul_inv, mul_assoc] using hd_c0)
        (by simpa [k, c₀] using hd_inv) (hw₁_mem k) (hw₂_mem k) (hw_lo k) (hw_hi k)
    refine ⟨u₁, uStar, lam, h1, htop, h2, h3, h4, h5, h6, ?_, h8⟩
    have hc0 : c₀ / 2 = min c₁ 1 / 4 := by dsimp [c₀]; ring
    linarith
  choose u₁Seq uStarSeq lamSeq hu₁_cl hu₁_top hu₁_dist hfu₁_up hlam_pos hw₁_clean hw₂_clean
    hw_clean_lo hw_clean_hi using hclean
  let p₂Clean : ℕ → Y × ℝ := fun n ↦ p₂Seq (n + K₁)
  have hp₂_S₂ : ∀ n, p₂Clean n ∈ S₂Y :=
    fun n ↦ (mem_epsNormalSet_iff.1 (hw₂_mem (n + K₁))).2.1
  have hinv_shift : Tendsto (fun n : ℕ ↦ 1 / (((n + K₁ : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
    hinv_k.comp (tendsto_add_atTop_nat K₁)
  have hu₁_tend : Tendsto (fun n ↦ (u₁Seq n).val) atTop (𝓝 xBar) :=
    tendsto_iff_norm_sub_tendsto_zero.2 <| squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ (hu₁_dist n).le)
      (by simpa [div_eq_mul_inv] using hinv_shift.const_mul (1 / min c₁ 1 + 1))
  have hfu₁_real_tend : Tendsto (fun n ↦ (f (u₁Seq n).val).toReal) atTop (𝓝 fxBar) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    have hlt_bar : ((fxBar - ε : ℝ) : EReal) < f xBar := by
      rw [hfxBar_eq, EReal.coe_lt_coe_iff]; linarith
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.1
      (hu₁_tend.eventually (hlsc_bar ((fxBar - ε : ℝ) : EReal) hlt_bar))
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1
      (by simpa [div_eq_mul_inv] using hinv_shift.const_mul (1 / min c₁ 1 + 1) :
        Tendsto (fun n : ℕ ↦
          (1 / min c₁ 1 + 1) / (((n + K₁ : ℕ) : ℝ) + 1)) atTop (𝓝 0)) ε hε
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    have hl : fxBar - ε < (f (u₁Seq n).val).toReal := by
      have h1 : ((fxBar - ε : ℝ) : EReal) < fY (u₁Seq n) := hN₁ n ((le_max_left _ _).trans hn)
      rwa [← EReal.coe_toReal (hu₁_top n) (hf_bot _), EReal.coe_lt_coe_iff] at h1
    have hu_aux := hN₂ n ((le_max_right _ _).trans hn)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hu_aux
    have hup_le : (f (u₁Seq n).val).toReal ≤
        fxBar + (1 / min c₁ 1 + 1) / (((n + K₁ : ℕ) : ℝ) + 1) :=
      hfu₁_up n
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
  have hfu₁_ereal_tend : Tendsto (fun n ↦ f (u₁Seq n).val) atTop (𝓝 (f xBar)) := by
    have hcoe := (continuous_coe_real_ereal.tendsto fxBar).comp hfu₁_real_tend
    rw [← hfxBar_eq] at hcoe
    exact hcoe.congr fun n ↦ EReal.coe_toReal (hu₁_top n) (hf_bot _)
  have hp₂_tend : Tendsto p₂Clean atTop (𝓝 (yBar, fxBar)) :=
    tendsto_iff_norm_sub_tendsto_zero.2 <| squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ hp₂_dist (n + K₁))
      (by simpa [div_eq_mul_inv] using hinv_shift.const_mul (1 / min c₁ 1))
  have hp₂_fst_tend : Tendsto (fun n ↦ (p₂Clean n).1.val) atTop (𝓝 xBar) :=
    continuous_subtypeVal.continuousAt.tendsto.comp
      (continuous_fst.continuousAt.tendsto.comp hp₂_tend)
  let C_W : ℝ := c₂ + 1 + c₀ + 2
  let eCLM := eWY.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let wWSeq : ℕ → StrongDual ℝ W := fun n ↦ (pairDual (uStarSeq n) (-lamSeq n)).comp eCLM
  have hwW_norm_eq : ∀ n, ‖wWSeq n‖ = ‖pairDual (uStarSeq n) (-lamSeq n)‖ := fun n ↦
    le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ by
      simpa [wWSeq, eCLM] using (pairDual (uStarSeq n) (-lamSeq n)).le_opNorm (eWY.symm w))
      (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun p ↦ by
        have h := (wWSeq n).le_opNorm (eWY p)
        have hev : wWSeq n (eWY p) = pairDual (uStarSeq n) (-lamSeq n) p := by
          change pairDual (uStarSeq n) (-lamSeq n) (eWY.symm (eWY p)) = _; simp
        rwa [hev, LinearIsometryEquiv.norm_map] at h)
  let ε₁Seq : ℕ → ℝ := fun n ↦
    min (1 / (n + 1 : ℝ)) (min (lamSeq n / 4) ((lamSeq n) ^ 2 / (n + 1 : ℝ)))
  let ε₂Seq : ℕ → ℝ := fun n ↦
    4 * ((256 * (c₂ + 1) / 3 + 2) / (((n + K₁ : ℕ) : ℝ) + 1)) + 1 / (n + 1 : ℝ)
  have hε₁_pos : ∀ n, 0 < ε₁Seq n := fun n ↦
    lt_min (by positivity) (lt_min (by linarith [hlam_pos n])
      (div_pos (sq_pos_of_pos (hlam_pos n)) (by positivity)))
  have hε₂_pos : ∀ n, 0 < ε₂Seq n := fun n ↦ by dsimp [ε₂Seq]; positivity
  have hext_step : ∀ n : ℕ, ∃ zStar : StrongDual ℝ (X × ℝ),
      (∀ w : W, zStar w = wWSeq n w) ∧ ‖zStar‖ ≤ ‖wWSeq n‖ + 2 ∧
      zStar ∈ epsNormalSet (ε₁Seq n) S₁ ((u₁Seq n).val, (f (u₁Seq n).val).toReal) ∧
      -zStar ∈ epsNormalSet (ε₂Seq n) S₂ ((p₂Clean n).1.val, (p₂Clean n).2) := fun n ↦ by
    have hw1 : wWSeq n ∈ epsNormalSet (ε₁Seq n / 4) (Subtype.val ⁻¹' S₁)
        (eWY (u₁Seq n, (f (u₁Seq n).val).toReal)) := by
      have hc := hw₁_clean n; rw [hS₁Y_eq] at hc
      exact epsNormalSet_mono (div_nonneg (hε₁_pos n).le (by norm_num)) _ _
        (epsNormalSet_iso_transfer eWY hc)
    have hw2 : -wWSeq n ∈
        epsNormalSet (ε₂Seq n / 4) (Subtype.val ⁻¹' S₂) (eWY (p₂Clean n)) := by
      rw [show -wWSeq n = (-pairDual (uStarSeq n) (-lamSeq n)).comp eCLM from by ext; rfl]
      refine epsNormalSet_mono ?_ _ _ (epsNormalSet_iso_transfer eWY (hw₂_clean n))
      dsimp [ε₂Seq]; linarith [show 0 ≤ 1 / (n + 1 : ℝ) by positivity]
    exact hext (eWY (u₁Seq n, (f (u₁Seq n).val).toReal)) (eWY (p₂Clean n)) (wWSeq n)
      (ε₁Seq n) (ε₂Seq n) (hε₁_pos n) (hε₂_pos n) hw1 hw2
  choose zSeq hz_ext hz_norm hz₁_S₁ hz₂_S₂ using hext_step
  have hz_lo : ∀ n, c₀ / 2 ≤ ‖zSeq n‖ := fun n ↦ by
    have hle : ‖wWSeq n‖ ≤ ‖zSeq n‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
        fun w ↦ by rw [← hz_ext n w]; exact (zSeq n).le_opNorm w.val
    linarith [hw_clean_lo n, hwW_norm_eq n]
  have hz_hi : ∀ n, ‖zSeq n‖ ≤ C_W + 2 := fun n ↦
    (hz_norm n).trans (by rw [hwW_norm_eq n]; linarith [hw_clean_hi n])
  let xStarSeq : ℕ → StrongDual ℝ X :=
    fun n ↦ (zSeq n).comp (ContinuousLinearMap.inl ℝ X ℝ)
  have hz_snd : ∀ n, zSeq n (0, 1) = -lamSeq n := fun n ↦ by
    have h := hz_ext n ⟨(0, 1), he2_W⟩
    have he0 : eWY.symm ⟨(0, 1), he2_W⟩ = (0, 1) := by ext <;> rfl
    change zSeq n (0, 1) = pairDual (uStarSeq n) (-lamSeq n) (eWY.symm ⟨(0, 1), he2_W⟩) at h
    rw [he0, pairDual_apply] at h; simpa only [map_zero, zero_add, mul_one] using h
  have hz_pair : ∀ n, zSeq n = pairDual (xStarSeq n) (-lamSeq n) := fun n ↦ by
    have h := (pairDual_eq_self (zSeq n)).symm; rwa [hz_snd n] at h
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 <|
    (hu₁_tend.eventually (Metric.ball_mem_nhds xBar hr₀)).and
      (hp₂_fst_tend.eventually (Metric.ball_mem_nhds xBar hr₀))
  have hz₁_epi : ∀ n ≥ N₀, zSeq n ∈ epsNormalSet (ε₁Seq n)
      (epigraphSet f) ((u₁Seq n).val, (f (u₁Seq n).val).toReal) := fun n hn ↦ by
    have hb : (u₁Seq n).val ∈ Metric.ball xBar r₀ := (hN₀ n hn).1
    exact epsNormalSet_subset_of_nhds_eq (U := Metric.ball xBar r₀ ×ˢ univ)
      ((Metric.isOpen_ball.prod isOpen_univ).mem_nhds ⟨hb, trivial⟩)
      (mem_epigraphSet_iff.2 (EReal.le_coe_toReal (hu₁_top n)))
      (fun q ⟨hq_epi, hq_ball, _⟩ ↦ ⟨Metric.ball_subset_closedBall hq_ball,
        mem_epigraphSet_iff.1 hq_epi⟩) (hz₁_S₁ n)
  have hx₂_Ω : ∀ n ≥ N₀,
      -xStarSeq n ∈ epsNormalSet (ε₂Seq n) Ω (p₂Clean n).1.val := fun n hn ↦ by
    rw [mem_epsNormalSet_iff_exists_pos]
    refine ⟨(hε₂_pos n).le, (hp₂_S₂ n).1.1, fun η hη ↦ ?_⟩
    obtain ⟨δ_s, hδ_s, hball_s⟩ :=
      (mem_epsNormalSet_iff_exists_pos.1 (hz₂_S₂ n)).2.2 η hη
    let r_rem : ℝ := r₀ - dist (p₂Clean n).1.val xBar
    refine ⟨min δ_s r_rem, lt_min hδ_s (sub_pos.2 (hN₀ n hn).2), fun u huΩ hu_norm ↦ ?_⟩
    have hu_B : u ∈ B := by
      rw [Metric.mem_closedBall]
      have htri := dist_triangle u (p₂Clean n).1.val xBar
      have hlt : dist u (p₂Clean n).1.val < r_rem := by
        rw [dist_eq_norm]; exact hu_norm.trans_le (min_le_right _ _)
      dsimp [r_rem] at hlt; linarith
    have htest := hball_s (u, (p₂Clean n).2) ⟨⟨huΩ, hu_B⟩, (hp₂_S₂ n).2⟩ (by
      change max ‖u - (p₂Clean n).1.val‖ ‖(p₂Clean n).2 - (p₂Clean n).2‖ < δ_s
      simpa using hu_norm.trans_le (min_le_left _ _))
    have hev : (-zSeq n) ((u, (p₂Clean n).2) - ((p₂Clean n).1.val, (p₂Clean n).2)) =
        (-xStarSeq n) (u - (p₂Clean n).1.val) := by simp [hz_pair n, pairDual_apply]
    have hnrm : ‖(u, (p₂Clean n).2) - ((p₂Clean n).1.val, (p₂Clean n).2)‖ =
        ‖u - (p₂Clean n).1.val‖ := by
      change max ‖u - (p₂Clean n).1.val‖ ‖(p₂Clean n).2 - (p₂Clean n).2‖ = _; simp
    rwa [hev, hnrm] at htest
  obtain ⟨φ, zLim, hφ, hweak⟩ := exists_subseq_tendsto_weakDual_of_isAsplundSpace
    (isAsplundSpace_prod_real hX) (ξ := fun m ↦ zSeq (m + N₀))
    ⟨C_W + 2, fun m ↦ hz_hi (m + N₀)⟩
  let idx : ℕ → ℕ := fun m ↦ φ m + N₀
  have hidx_ge : ∀ m, N₀ ≤ idx m := fun _ ↦ Nat.le_add_left N₀ _
  have hidx_atTop : Tendsto idx atTop atTop := (tendsto_add_atTop_nat N₀).comp hφ.tendsto_atTop
  have heval_z : ∀ p : X × ℝ, Tendsto (fun m ↦ zSeq (idx m) p) atTop (𝓝 (zLim p)) :=
    WeakDual.tendsto_iff_forall_eval_tendsto.1 hweak
  let xLim : StrongDual ℝ X := zLim.comp (ContinuousLinearMap.inl ℝ X ℝ)
  let lamLim : ℝ := -zLim (0, 1)
  have hzLim_pair : zLim = pairDual xLim (-lamLim) := by
    have h := pairDual_eq_self zLim; simpa [xLim, lamLim] using h.symm
  have hlam_tend : Tendsto (fun m ↦ lamSeq (idx m)) atTop (𝓝 lamLim) := by
    simpa [hz_snd, lamLim] using (heval_z (0, 1)).neg
  have hx_weak : Tendsto (fun m ↦ WeakDual.toStrongDual.symm (xStarSeq (idx m))) atTop
      (𝓝 (WeakDual.toStrongDual.symm xLim)) :=
    WeakDual.tendsto_iff_forall_eval_tendsto.2 fun x ↦ heval_z (x, 0)
  have hnegx_weak : Tendsto (fun m ↦ WeakDual.toStrongDual.symm (-xStarSeq (idx m))) atTop
      (𝓝 (WeakDual.toStrongDual.symm (-xLim))) := by simpa only [map_neg] using hx_weak.neg
  have hε₁_tend : Tendsto (fun m ↦ ε₁Seq (idx m)) atTop (𝓝 0) :=
    squeeze_zero (fun m ↦ (hε₁_pos (idx m)).le) (fun m ↦ min_le_left _ _)
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hidx_atTop)
  have hε₂_tend : Tendsto (fun m ↦ ε₂Seq (idx m)) atTop (𝓝 0) := by
    have h1 : Tendsto
        (fun n : ℕ ↦ 4 * ((256 * (c₂ + 1) / 3 + 2) / (((n + K₁ : ℕ) : ℝ) + 1))) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv, mul_assoc] using
        (hinv_shift.const_mul (256 * (c₂ + 1) / 3 + 2)).const_mul 4
    exact (by simpa [ε₂Seq] using h1.add tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto ε₂Seq atTop (𝓝 0)).comp hidx_atTop
  have hneg_xLim_Ω : -xLim ∈ mordukhovichNormalCone Ω xBar :=
    mem_mordukhovichNormalCone_iff.2 ⟨hxBar, fun m ↦ (p₂Clean (idx m)).1.val,
      fun m ↦ ε₂Seq (idx m), fun m ↦ -xStarSeq (idx m),
      fun m ↦ (hε₂_pos (idx m)).le, hε₂_tend,
      fun m ↦ (hp₂_S₂ (idx m)).1.1, hp₂_fst_tend.comp hidx_atTop,
      fun m ↦ hx₂_Ω (idx m) (hidx_ge m), hnegx_weak⟩
  let ηSeq : ℕ → StrongDual ℝ X := fun m ↦ (lamSeq (idx m))⁻¹ • xStarSeq (idx m)
  let βSeq : ℕ → ℝ := fun m ↦
    (2 * ε₁Seq (idx m) / (lamSeq (idx m)) ^ 2) * (‖xStarSeq (idx m)‖ + lamSeq (idx m))
  have hη_mem : ∀ m, ηSeq m ∈ analyticEpsSubdiff (βSeq m) f (u₁Seq (idx m)).val := fun m ↦ by
    have hmem_z := hz₁_epi (idx m) (hidx_ge m); rw [hz_pair (idx m)] at hmem_z
    exact smul_mem_analyticEpsSubdiff_of_mem_epsNormalSet_epigraph_ereal hf_bot (hu₁_top (idx m))
      (hf_B_lsc _ (hu₁_cl (idx m))) (hlam_pos (idx m)) (hε₁_pos (idx m)).le
      (lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _))
        (by linarith [hlam_pos (idx m)])) hmem_z
  have hβ_nn : ∀ m, 0 ≤ βSeq m := fun m ↦ (mem_analyticEpsSubdiff_iff.1 (hη_mem m)).1
  have hβ_tend : Tendsto βSeq atTop (𝓝 0) := by
    have hC_W_pos : 0 < C_W := by dsimp [C_W]; positivity
    have hbd : ∀ m, βSeq m ≤ (4 * (C_W + 2)) * (1 / (idx m + 1 : ℝ)) := fun m ↦ by
      have h1 : ε₁Seq (idx m) ≤ (lamSeq (idx m)) ^ 2 / (idx m + 1 : ℝ) :=
        (min_le_right _ _).trans (min_le_right _ _)
      have hlam_p := hlam_pos (idx m)
      have hratio : 2 * ε₁Seq (idx m) / (lamSeq (idx m)) ^ 2 ≤ 2 / (idx m + 1 : ℝ) := by
        rw [div_le_iff₀ (sq_pos_of_pos hlam_p)]
        exact (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)
      have hx_le := (norm_fst_le_pairDual (xStarSeq (idx m)) (-lamSeq (idx m))).trans
        (hz_pair (idx m) ▸ hz_hi (idx m))
      have hl_le : lamSeq (idx m) ≤ C_W + 2 := by
        have hab := abs_snd_le_pairDual (xStarSeq (idx m)) (-lamSeq (idx m))
        rw [abs_neg, abs_of_pos hlam_p, ← hz_pair (idx m)] at hab
        exact hab.trans (hz_hi (idx m))
      exact (mul_le_mul hratio (show ‖xStarSeq (idx m)‖ + lamSeq (idx m) ≤ 2 * (C_W + 2) by
        linarith) (by positivity) (by positivity)).trans_eq (by ring)
    exact squeeze_zero hβ_nn hbd (by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.comp hidx_atTop).const_mul
        (4 * (C_W + 2)))
  rcases eq_or_lt_of_le (ge_of_tendsto' hlam_tend fun m ↦ (hlam_pos (idx m)).le) with
    hlam0 | hlam_pos_lim
  · exfalso
    have hlam_zero : Tendsto (fun m ↦ lamSeq (idx m)) atTop (𝓝 0) := hlam0 ▸ hlam_tend
    have hprod_eq : ∀ m, lamSeq (idx m) • ηSeq m = xStarSeq (idx m) := fun m ↦
      smul_inv_smul₀ (hlam_pos (idx m)).ne' _
    have hxLim0 : xLim = 0 := hqual xLim
      (mem_singularSubdiff_iff.2 ⟨hf_bot xBar, hf_top, fun m ↦ (u₁Seq (idx m)).val, βSeq,
        fun m ↦ lamSeq (idx m), ηSeq, hβ_nn, fun m ↦ (hlam_pos (idx m)).le,
        hβ_tend, hlam_zero, hu₁_tend.comp hidx_atTop, hfu₁_ereal_tend.comp hidx_atTop,
        hη_mem, by simpa only [hprod_eq] using hx_weak⟩) hneg_xLim_Ω
    have hzLim0 : zLim = 0 := by
      rw [hzLim_pair, hxLim0, ← hlam0]
      exact ContinuousLinearMap.ext fun p ↦ by simp [pairDual_apply]
    have hweak0 : Tendsto (fun m ↦ WeakDual.toStrongDual.symm (zSeq (idx m))) atTop (𝓝 0) := by
      simpa [hzLim0] using hweak
    have hnorm0 : Tendsto (fun m ↦ ‖zSeq (idx m)‖) atTop (𝓝 0) := by
      rcases hcomp with hSNEC | hSNC
      · exact (isSNECAt_iff.1 hSNEC).2.2.2
          (fun m ↦ ((u₁Seq (idx m)).val, (f (u₁Seq (idx m)).val).toReal))
          (fun m ↦ ε₁Seq (idx m)) (fun m ↦ zSeq (idx m))
          (fun m ↦ (hε₁_pos (idx m)).le) hε₁_tend
          (fun m ↦ mem_epigraphSet_iff.2 (EReal.le_coe_toReal (hu₁_top (idx m))))
          ((hu₁_tend.comp hidx_atTop).prodMk_nhds (hfu₁_real_tend.comp hidx_atTop))
          (fun m ↦ hz₁_epi (idx m) (hidx_ge m)) hweak0
      · have hx_norm0 : Tendsto (fun m ↦ ‖-xStarSeq (idx m)‖) atTop (𝓝 0) :=
          hSNC.2 (fun m ↦ (p₂Clean (idx m)).1.val) (fun m ↦ ε₂Seq (idx m))
            (fun m ↦ -xStarSeq (idx m)) (fun m ↦ (hε₂_pos (idx m)).le) hε₂_tend
            (fun m ↦ (hp₂_S₂ (idx m)).1.1) (hp₂_fst_tend.comp hidx_atTop)
            (fun m ↦ hx₂_Ω (idx m) (hidx_ge m)) (by simpa [hxLim0] using hnegx_weak)
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
          (by simpa using hx_norm0.add hlam_zero)
        rw [hz_pair (idx m)]
        refine (norm_pairDual_le _ _).trans ?_
        rw [abs_neg, abs_of_pos (hlam_pos (idx m))]
    linarith [ge_of_tendsto' hnorm0 fun m ↦ hz_lo (idx m)]
  · let ξ : StrongDual ℝ X := lamLim⁻¹ • xLim
    have hη_weak : Tendsto (fun m ↦ WeakDual.toStrongDual.symm (ηSeq m)) atTop
        (𝓝 (WeakDual.toStrongDual.symm ξ)) :=
      WeakDual.tendsto_iff_forall_eval_tendsto.2 fun x ↦
        (hlam_tend.inv₀ hlam_pos_lim.ne').mul (heval_z (x, 0))
    refine ⟨ξ, mem_mordukhovichSubdiff_iff.2 ⟨hf_bot xBar, hf_top, fun m ↦ (u₁Seq (idx m)).val,
      βSeq, ηSeq, hβ_nn, hβ_tend, hu₁_tend.comp hidx_atTop, hfu₁_ereal_tend.comp hidx_atTop,
      hη_mem, hη_weak⟩, ?_⟩
    rw [show -ξ = lamLim⁻¹ • (-xLim) by dsimp [ξ]; rw [smul_neg]]
    exact smul_mem_mordukhovichNormalCone (inv_nonneg.2 hlam_pos_lim.le) hneg_xLim_Ω

/-- Mordukhovich Asplund constrained sum rule for extended-real objectives `f : X → EReal`: at a
local minimizer `xBar ∈ Ω` of a locally lower semicontinuous `f : X → EReal` avoiding `⊥` with
`f xBar ≠ ⊤` on a locally closed set `Ω` in a real Banach Asplund space `X`, under SNEC of `f` or
SNC of `Ω` at `xBar` and singular qualification
`singularSubdiff f xBar ∩ (-mordukhovichNormalCone Ω xBar) ⊆ {0}`, one has
`0 ∈ mordukhovichSubdiff f xBar + mordukhovichNormalCone Ω xBar`. -/
theorem zero_mem_mordukhovichSubdiff_add_mordukhovichNormalCone
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (hX : IsAsplundSpace X) {f : X → EReal} {Ω : Set X} {xBar : X}
    (hf_bot : ∀ x, f x ≠ ⊥) (hf_top : f xBar ≠ ⊤)
    (hxBar : xBar ∈ Ω) (hmin : IsLocalMinOn f Ω xBar)
    (hf_lsc : ∀ᶠ x in 𝓝 xBar, LowerSemicontinuousAt f x)
    (hΩ_closed : ∃ r > (0 : ℝ), IsClosed (Ω ∩ Metric.closedBall xBar r))
    (hcomp : IsSNECAt f xBar ∨ IsSNCAt Ω xBar)
    (hqual : ∀ ξ : StrongDual ℝ X,
      ξ ∈ singularSubdiff f xBar → -ξ ∈ mordukhovichNormalCone Ω xBar → ξ = 0) :
    (0 : StrongDual ℝ X) ∈ mordukhovichSubdiff f xBar + mordukhovichNormalCone Ω xBar := by
  obtain ⟨ξ, hξ, hneg⟩ := exists_mem_mordukhovichSubdiff_neg_mem_mordukhovichNormalCone
    hX hf_bot hf_top hxBar hmin hf_lsc hΩ_closed hcomp hqual
  exact Set.mem_add.2 ⟨ξ, hξ, -ξ, hneg, add_neg_cancel ξ⟩

/-- Finite-dimensional Mordukhovich constrained optimality for extended-real objectives
`f : X → EReal`: on any finite-dimensional real normed space `X`, at a local minimizer `xBar ∈ Ω`
of a locally lower semicontinuous `f : X → EReal` avoiding `⊥` with `f xBar ≠ ⊤` on a locally
closed set `Ω` satisfying singular qualification,
`0 ∈ mordukhovichSubdiff f xBar + mordukhovichNormalCone Ω xBar`. -/
theorem zero_mem_mordukhovichSubdiff_add_mordukhovichNormalCone_of_finiteDimensional
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {f : X → EReal} {Ω : Set X} {xBar : X}
    (hf_bot : ∀ x, f x ≠ ⊥) (hf_top : f xBar ≠ ⊤)
    (hxBar : xBar ∈ Ω) (hmin : IsLocalMinOn f Ω xBar)
    (hf_lsc : ∀ᶠ x in 𝓝 xBar, LowerSemicontinuousAt f x)
    (hΩ_closed : ∃ r > (0 : ℝ), IsClosed (Ω ∩ Metric.closedBall xBar r))
    (hqual : ∀ ξ : StrongDual ℝ X,
      ξ ∈ singularSubdiff f xBar → -ξ ∈ mordukhovichNormalCone Ω xBar → ξ = 0) :
    (0 : StrongDual ℝ X) ∈ mordukhovichSubdiff f xBar + mordukhovichNormalCone Ω xBar :=
  zero_mem_mordukhovichSubdiff_add_mordukhovichNormalCone isAsplundSpace_of_finiteDimensional
    hf_bot hf_top hxBar hmin hf_lsc hΩ_closed
    (Or.inl (isSNECAt_of_finiteDimensional (hf_bot xBar) hf_top)) hqual

/-- Mordukhovich Asplund constrained optimality theorem (paired multiplier form): at a local
minimizer `xBar ∈ Ω` of a locally lower semicontinuous `f : X → ℝ` on a locally closed set `Ω`
in a real Banach Asplund space `X`, under SNEC of `f` or SNC of `Ω` at `xBar` and singular
qualification `singularSubdiffReal f xBar ∩ (-mordukhovichNormalCone Ω xBar) ⊆ {0}`, there
exists `ξ ∈ mordukhovichSubdiffReal f xBar` with `-ξ ∈ mordukhovichNormalCone Ω xBar`. -/
theorem exists_mem_mordukhovichSubdiffReal_neg_mem_mordukhovichNormalCone
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (hX : IsAsplundSpace X) {f : X → ℝ} {Ω : Set X} {xBar : X}
    (hxBar : xBar ∈ Ω) (hmin : IsLocalMinOn f Ω xBar)
    (hf_lsc : ∀ᶠ x in 𝓝 xBar, LowerSemicontinuousAt f x)
    (hΩ_closed : ∃ r > (0 : ℝ), IsClosed (Ω ∩ Metric.closedBall xBar r))
    (hcomp : IsSNECAtReal f xBar ∨ IsSNCAt Ω xBar)
    (hqual : ∀ ξ : StrongDual ℝ X,
      ξ ∈ singularSubdiffReal f xBar → -ξ ∈ mordukhovichNormalCone Ω xBar → ξ = 0) :
    ∃ ξ ∈ mordukhovichSubdiffReal f xBar, -ξ ∈ mordukhovichNormalCone Ω xBar :=
  exists_mem_mordukhovichSubdiff_neg_mem_mordukhovichNormalCone hX
    (fun _ ↦ EReal.coe_ne_bot _) (EReal.coe_ne_top _) hxBar
    (Filter.Eventually.mono hmin fun _ hy ↦ EReal.coe_le_coe_iff.2 hy)
    (hf_lsc.mono fun _ hx ↦ lowerSemicontinuousAt_coe_ereal_sr hx) hΩ_closed hcomp hqual

/-- Mordukhovich Asplund constrained sum rule: at a local minimizer `xBar ∈ Ω` of a locally
lower semicontinuous `f : X → ℝ` on a locally closed set `Ω` in a real Banach Asplund space `X`,
under SNEC of `f` or SNC of `Ω` at `xBar` and the singular qualification condition
`singularSubdiffReal f xBar ∩ (-mordukhovichNormalCone Ω xBar) ⊆ {0}`, one has
`0 ∈ mordukhovichSubdiffReal f xBar + mordukhovichNormalCone Ω xBar`. -/
theorem zero_mem_mordukhovichSubdiffReal_add_mordukhovichNormalCone
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (hX : IsAsplundSpace X) {f : X → ℝ} {Ω : Set X} {xBar : X}
    (hxBar : xBar ∈ Ω) (hmin : IsLocalMinOn f Ω xBar)
    (hf_lsc : ∀ᶠ x in 𝓝 xBar, LowerSemicontinuousAt f x)
    (hΩ_closed : ∃ r > (0 : ℝ), IsClosed (Ω ∩ Metric.closedBall xBar r))
    (hcomp : IsSNECAtReal f xBar ∨ IsSNCAt Ω xBar)
    (hqual : ∀ ξ : StrongDual ℝ X,
      ξ ∈ singularSubdiffReal f xBar → -ξ ∈ mordukhovichNormalCone Ω xBar → ξ = 0) :
    (0 : StrongDual ℝ X) ∈ mordukhovichSubdiffReal f xBar + mordukhovichNormalCone Ω xBar := by
  obtain ⟨ξ, hξ, hneg⟩ := exists_mem_mordukhovichSubdiffReal_neg_mem_mordukhovichNormalCone
    hX hxBar hmin hf_lsc hΩ_closed hcomp hqual
  exact Set.mem_add.2 ⟨ξ, hξ, -ξ, hneg, add_neg_cancel ξ⟩

/-- Locally Lipschitz Mordukhovich constrained optimality in Asplund spaces: if `f : X → ℝ` is
locally Lipschitz around `xBar ∈ Ω` and `Ω` is locally closed around `xBar`, then any local
minimizer `xBar` of `f` on `Ω` satisfies
`0 ∈ mordukhovichSubdiffReal f xBar + mordukhovichNormalCone Ω xBar` with SNEC and singular
qualification discharged automatically. -/
theorem zero_mem_mordukhovichSubdiffReal_add_mordukhovichNormalCone_of_lipschitzOnWith
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (hX : IsAsplundSpace X) {f : X → ℝ} {K : ℝ≥0} {s Ω : Set X} {xBar : X}
    (hxBar : xBar ∈ Ω) (hmin : IsLocalMinOn f Ω xBar)
    (hs : s ∈ 𝓝 xBar) (hLip : LipschitzOnWith K f s)
    (hΩ_closed : ∃ r > (0 : ℝ), IsClosed (Ω ∩ Metric.closedBall xBar r)) :
    (0 : StrongDual ℝ X) ∈ mordukhovichSubdiffReal f xBar + mordukhovichNormalCone Ω xBar := by
  have hf_lsc : ∀ᶠ x in 𝓝 xBar, LowerSemicontinuousAt f x :=
    Filter.Eventually.mono (interior_mem_nhds.2 hs) fun x hx ↦
      (hLip.continuousOn.continuousAt
        (Filter.mem_of_superset (isOpen_interior.mem_nhds hx)
          interior_subset)).lowerSemicontinuousAt
  exact zero_mem_mordukhovichSubdiffReal_add_mordukhovichNormalCone hX hxBar hmin hf_lsc hΩ_closed
    (Or.inl (isSNECAtReal_of_lipschitzOnWith hs hLip))
    fun ξ hξ _ ↦ Set.mem_singleton_iff.1
      (singularSubdiffReal_subset_singleton_zero_of_lipschitzOnWith hs hLip hξ)

/-- Finite-dimensional Mordukhovich constrained optimality: on any finite-dimensional real normed
space `X`, at a local minimizer `xBar ∈ Ω` of a locally lower semicontinuous `f : X → ℝ` on a
locally closed set `Ω` satisfying singular qualification,
`0 ∈ mordukhovichSubdiffReal f xBar + mordukhovichNormalCone Ω xBar`. -/
theorem zero_mem_mordukhovichSubdiffReal_add_mordukhovichNormalCone_of_finiteDimensional
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {f : X → ℝ} {Ω : Set X} {xBar : X}
    (hxBar : xBar ∈ Ω) (hmin : IsLocalMinOn f Ω xBar)
    (hf_lsc : ∀ᶠ x in 𝓝 xBar, LowerSemicontinuousAt f x)
    (hΩ_closed : ∃ r > (0 : ℝ), IsClosed (Ω ∩ Metric.closedBall xBar r))
    (hqual : ∀ ξ : StrongDual ℝ X,
      ξ ∈ singularSubdiffReal f xBar → -ξ ∈ mordukhovichNormalCone Ω xBar → ξ = 0) :
    (0 : StrongDual ℝ X) ∈ mordukhovichSubdiffReal f xBar + mordukhovichNormalCone Ω xBar :=
  zero_mem_mordukhovichSubdiffReal_add_mordukhovichNormalCone isAsplundSpace_of_finiteDimensional
    hxBar hmin hf_lsc hΩ_closed (Or.inl (isSNECAtReal_of_finiteDimensional f xBar)) hqual

/-- `[Nontrivial]` extended-real positive witness for Asplund constrained optimality: for
`f t = if 0 ≤ t then (t : EReal) else ⊤` (with proper effective domain `[0, ∞) ⊊ ℝ`) on
`Ω = Set.univ` at `xBar = 0`, `f (-1) = ⊤` and
`0 ∈ mordukhovichSubdiff f 0 + mordukhovichNormalCone Ω 0`. -/
theorem exists_nontrivial_mordukhovich_asplund_optimality_ereal :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X)
      (_ : Nontrivial X) (f : X → EReal) (Ω : Set X) (xBar : X),
      IsAsplundSpace X ∧ (∀ x, f x ≠ ⊥) ∧ f xBar ≠ ⊤ ∧ (∃ y, f y = ⊤) ∧
      xBar ∈ Ω ∧ IsLocalMinOn f Ω xBar ∧
      (0 : StrongDual ℝ X) ∈ mordukhovichSubdiff f xBar + mordukhovichNormalCone Ω xBar := by
  let f : ℝ → EReal := fun t ↦ if 0 ≤ t then (t : EReal) else ⊤
  have hf_bot : ∀ t : ℝ, f t ≠ ⊥ := fun t ↦ by
    dsimp [f]; split_ifs <;> simp
  have hf_top : f 0 ≠ ⊤ := by simp [f]
  have hmin : IsLocalMinOn f Set.univ (0 : ℝ) :=
    eventually_nhdsWithin_iff.2 <| Eventually.of_forall fun t _ ↦ by
      dsimp [f]; simp only [le_refl, ↓reduceIte]; split_ifs with ht
      · exact EReal.coe_le_coe_iff.2 ht
      · exact le_top
  have hf_lsc : ∀ t : ℝ, LowerSemicontinuousAt f t := fun t a ha ↦ by
    by_cases ht : 0 ≤ t
    · simp only [f, ht, ↓reduceIte] at ha
      cases a using EReal.rec with
      | bot => exact Eventually.of_forall fun _ ↦ lt_of_le_of_ne bot_le (hf_bot _).symm
      | top => exact False.elim (not_top_lt ha)
      | coe a₀ =>
        have ha₀ : a₀ < t := EReal.coe_lt_coe_iff.1 ha
        filter_upwards [Ioi_mem_nhds ha₀] with y hy
        dsimp [f]; split_ifs with h0
        · exact EReal.coe_lt_coe_iff.2 hy
        · exact EReal.coe_lt_top _
    · simp only [f, ht, ↓reduceIte] at ha
      filter_upwards [Iio_mem_nhds (lt_of_not_ge ht)] with y hy
      simp only [f, not_le.2 hy, ↓reduceIte]; exact ha
  have hqual : ∀ ξ : StrongDual ℝ ℝ,
      ξ ∈ singularSubdiff f 0 → -ξ ∈ mordukhovichNormalCone Set.univ 0 → ξ = 0 := fun ξ _ hneg ↦ by
    rw [mordukhovichNormalCone_eq_frechetNormalCone_of_convex convex_univ trivial,
      frechetNormalCone_eq_singleton_zero_of_mem_nhds Filter.univ_mem, mem_singleton_iff,
      neg_eq_zero] at hneg
    exact hneg
  refine ⟨ℝ, inferInstance, inferInstance, inferInstance, inferInstance, f, Set.univ, 0,
    isAsplundSpace_real, hf_bot, hf_top, ⟨-1, by simp [f]⟩, trivial, hmin,
    zero_mem_mordukhovichSubdiff_add_mordukhovichNormalCone_of_finiteDimensional hf_bot hf_top
      trivial hmin (Eventually.of_forall hf_lsc)
      ⟨1, zero_lt_one, isClosed_univ.inter Metric.isClosed_closedBall⟩ hqual⟩

/-- `[Nontrivial]` positive witness for Asplund constrained optimality: minimizing `t ↦ |t|` on
`[0, ∞)` in `ℝ` at `0` satisfies all hypotheses of
`zero_mem_mordukhovichSubdiffReal_add_mordukhovichNormalCone`. -/
theorem exists_nontrivial_mordukhovich_asplund_optimality :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X)
      (_ : Nontrivial X) (f : X → ℝ) (Ω : Set X) (xBar : X),
      IsAsplundSpace X ∧ xBar ∈ Ω ∧ IsLocalMinOn f Ω xBar ∧
      (0 : StrongDual ℝ X) ∈
        mordukhovichSubdiffReal f xBar + mordukhovichNormalCone Ω xBar := by
  refine ⟨ℝ, inferInstance, inferInstance, inferInstance, inferInstance,
    abs, Set.Ici 0, 0, isAsplundSpace_real, Set.mem_Ici.2 le_rfl,
    eventually_nhdsWithin_iff.2 (Eventually.of_forall fun x _ ↦ by simp [abs_nonneg]), ?_⟩
  have hLip : LipschitzOnWith 1 (abs : ℝ → ℝ) univ :=
    (LipschitzWith.of_dist_le_mul (f := (abs : ℝ → ℝ)) (K := 1) fun x y ↦ by
      simpa [Real.dist_eq] using abs_abs_sub_abs_le_abs_sub x y).lipschitzOnWith
  exact zero_mem_mordukhovichSubdiffReal_add_mordukhovichNormalCone_of_lipschitzOnWith
    isAsplundSpace_real (Set.mem_Ici.2 le_rfl)
    (eventually_nhdsWithin_iff.2 (Eventually.of_forall fun x _ ↦ by simp [abs_nonneg]))
    Filter.univ_mem hLip ⟨1, zero_lt_one, isClosed_Ici.inter Metric.isClosed_closedBall⟩

private lemma abs_deriv_le_of_mem_analyticEpsSubdiff_real {f : ℝ → ℝ} {u d ε : ℝ}
    {η : StrongDual ℝ ℝ} (hd : HasDerivAt f d u)
    (hmem : η ∈ analyticEpsSubdiff ε (fun t ↦ (f t : EReal)) u) : |d| ≤ |η 1| + ε := by
  have hside : ∀ s : ℝ, s = 1 ∨ s = -1 → -(s * d) ≤ |η 1| + ε := fun s hs ↦
    le_of_forall_pos_le_add fun τ hτ ↦ by
      obtain ⟨r₁, hr₁, hb₁⟩ :=
        Metric.eventually_nhds_iff.1 (hd.isLittleO.bound (half_pos hτ))
      obtain ⟨r₂, hr₂, hb₂⟩ := Metric.eventually_nhds_iff.1
        ((mem_analyticEpsSubdiff_coe_iff.1 hmem).2 (τ / 2) (half_pos hτ))
      let t := min r₁ r₂ / 2
      have ht : 0 < t := half_pos (lt_min hr₁ hr₂)
      have hsn : |s| = 1 := by rcases hs with rfl | rfl <;> simp
      have hdist : ‖s * t‖ = t := by rw [Real.norm_eq_abs, abs_mul, hsn, one_mul, abs_of_pos ht]
      have ht1 : dist (u + s * t) u < r₁ := by
        rw [Real.dist_eq, add_sub_cancel_left, ← Real.norm_eq_abs, hdist]
        exact (half_lt_self (lt_min hr₁ hr₂)).trans_le (min_le_left _ _)
      have ht2 : dist (u + s * t) u < r₂ := by
        rw [Real.dist_eq, add_sub_cancel_left, ← Real.norm_eq_abs, hdist]
        exact (half_lt_self (lt_min hr₁ hr₂)).trans_le (min_le_right _ _)
      have h1 := hb₁ ht1; have h2 := hb₂ ht2
      have hlin : η (u + s * t - u) = (s * t) * η 1 := by
        rw [add_sub_cancel_left]; simpa using η.map_smul (s * t) (1 : ℝ)
      rw [add_sub_cancel_left, hdist, Real.norm_eq_abs, smul_eq_mul] at h1
      rw [hlin, add_sub_cancel_left, hdist] at h2
      have hupper : f (u + s * t) - f u - s * t * d ≤ τ / 2 * t := (abs_le.1 h1).2
      have habs_η : -(s * η 1) ≤ |η 1| := by
        rcases hs with rfl | rfl
        · simpa using neg_le_abs (η 1)
        · simpa using le_abs_self (η 1)
      have hmul : t * (-(s * d)) ≤ t * (|η 1| + ε + τ) := by nlinarith
      exact (mul_le_mul_iff_right₀ ht).1 hmul
  rw [abs_le]
  exact ⟨by linarith [hside 1 (Or.inl rfl)], by simpa using hside (-1) (Or.inr rfl)⟩

/-- `[Nontrivial]` hypothesis-sharpness witness: for `f(t) = -√|t|` on `Ω = {0} ⊆ ℝ` at `0`,
all hypotheses of `zero_mem_mordukhovichSubdiffReal_add_mordukhovichNormalCone` hold except
singular qualification `hqual`, and `mordukhovichSubdiffReal f 0 = ∅`, so
`0 ∉ mordukhovichSubdiffReal f 0 + mordukhovichNormalCone Ω 0`. -/
theorem exists_nontrivial_mordukhovich_sum_rule_sharpness :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X)
      (_ : Nontrivial X) (f : X → ℝ) (Ω : Set X) (xBar : X),
      IsAsplundSpace X ∧ xBar ∈ Ω ∧ IsLocalMinOn f Ω xBar ∧
      (∀ᶠ x in 𝓝 xBar, LowerSemicontinuousAt f x) ∧ IsClosed Ω ∧ IsSNECAtReal f xBar ∧
      IsSNCAt Ω xBar ∧ (0 : StrongDual ℝ X) ∉
        mordukhovichSubdiffReal f xBar + mordukhovichNormalCone Ω xBar := by
  let f : ℝ → ℝ := fun t ↦ -Real.sqrt |t|
  have hf_cont : Continuous f := (Real.continuous_sqrt.comp continuous_abs).neg
  refine ⟨ℝ, inferInstance, inferInstance, inferInstance, inferInstance, f, {0}, 0,
    isAsplundSpace_real, Set.mem_singleton 0,
    eventually_nhdsWithin_iff.2
      (Eventually.of_forall fun x hx ↦ by rw [Set.mem_singleton_iff.1 hx]),
    Eventually.of_forall fun x ↦ hf_cont.continuousAt.lowerSemicontinuousAt, isClosed_singleton,
    isSNECAtReal_of_finiteDimensional f 0,
    isSNCAt_of_finiteDimensional (Set.mem_singleton (0 : ℝ)), ?_⟩
  suffices hempty : mordukhovichSubdiffReal f 0 = ∅ by simp [hempty]
  refine Set.eq_empty_of_forall_notMem fun ξ hξ ↦ ?_
  rcases mem_mordukhovichSubdiffReal_iff.1 hξ with ⟨u, ε, η, hε0, hε, hu, _, hmem, hweak⟩
  have heval1 : Tendsto (fun n ↦ η n 1) atTop (𝓝 (ξ 1)) :=
    (WeakDual.tendsto_iff_forall_eval_tendsto.1 hweak) (1 : ℝ)
  have hno_zero : ∀ n, u n ≠ 0 := fun n hu0 ↦ by
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
      ((mem_analyticEpsSubdiff_coe_iff.1 (hu0 ▸ hmem n)).2 1 zero_lt_one)
    have hεn_nn : 0 ≤ ε n := hε0 n
    let C : ℝ := |η n 1| + ε n + 2
    have hC_pos : 0 < C := by dsimp [C]; positivity
    let y : ℝ := min (δ / 2) (1 / (4 * C ^ 2))
    have hy_pos : 0 < y := lt_min (half_pos hδ) (by positivity)
    have htest := hball (y := y) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hy_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ))
    have hlin : η n (y - 0) = y * η n 1 := by simpa using (η n).map_smul y (1 : ℝ)
    rw [show f 0 = 0 by simp [f], show f y = -Real.sqrt y by dsimp [f]; rw [abs_of_pos hy_pos],
      hlin, sub_zero, Real.norm_of_nonneg hy_pos.le] at htest
    have hle1 : Real.sqrt y ≤ C * y := by dsimp [C]; nlinarith [neg_abs_le (η n 1)]
    have hsq : y ≤ C ^ 2 * y ^ 2 := by
      simpa [Real.sq_sqrt hy_pos.le, mul_pow] using pow_le_pow_left₀ (Real.sqrt_nonneg y) hle1 2
    have hmul : C ^ 2 * y ≤ 1 / 4 :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (sq_nonneg C)).trans_eq (by field_simp)
    nlinarith
  have hslope_bd : ∀ n, 1 / (2 * Real.sqrt |u n|) ≤ |η n 1| + ε n := fun n ↦ by
    by_cases hpos : 0 < u n
    · have hd : HasDerivAt f (-(1 / (2 * Real.sqrt (u n)))) (u n) :=
        ((Real.hasDerivAt_sqrt hpos.ne').fun_neg).congr_of_eventuallyEq
          (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hpos) fun t ht ↦ by
            dsimp [f]; rw [abs_of_pos ht])
      have hb := abs_deriv_le_of_mem_analyticEpsSubdiff_real hd (hmem n)
      rw [abs_neg, abs_of_pos (by positivity)] at hb
      rw [abs_of_pos hpos]; exact hb
    · have hneg : u n < 0 := lt_of_le_of_ne (not_lt.1 hpos) (hno_zero n)
      have hneg_pos : 0 < -u n := neg_pos.2 hneg
      have hc : HasDerivAt (fun t ↦ -Real.sqrt (-t))
          (-((-1 : ℝ) / (2 * Real.sqrt (-u n)))) (u n) :=
        ((hasDerivAt_id (u n)).fun_neg.sqrt hneg_pos.ne').fun_neg
      rw [neg_div, neg_neg] at hc
      have hloc : f =ᶠ[𝓝 (u n)] fun t ↦ -Real.sqrt (-t) :=
        Filter.eventually_of_mem (isOpen_Iio.mem_nhds hneg) fun t ht ↦ by
          dsimp [f]; rw [abs_of_neg ht]
      have hd : HasDerivAt f (1 / (2 * Real.sqrt (-u n))) (u n) :=
        hc.congr_of_eventuallyEq hloc
      have hb := abs_deriv_le_of_mem_analyticEpsSubdiff_real hd (hmem n)
      rw [abs_of_pos (by positivity)] at hb
      rw [abs_of_neg hneg]; exact hb
  have hu_abs : Tendsto (fun n ↦ |u n|) atTop (𝓝 0) := by simpa using hu.abs
  have hsqrt0 : Tendsto (fun n ↦ Real.sqrt |u n|) atTop (𝓝 0) := by
    have h1 := (Real.continuous_sqrt.tendsto 0).comp hu_abs
    rwa [Real.sqrt_zero] at h1
  have hprod_tend :
      Tendsto (fun n ↦ (2 * Real.sqrt |u n|) * (|η n 1| + ε n)) atTop (𝓝 0) := by
    simpa using (hsqrt0.const_mul 2).mul (heval1.abs.add hε)
  have hge1 : ∀ n, (1 : ℝ) ≤ (2 * Real.sqrt |u n|) * (|η n 1| + ε n) := fun n ↦ by
    have hpos : 0 < 2 * Real.sqrt |u n| :=
      mul_pos zero_lt_two (Real.sqrt_pos.2 (abs_pos.2 (hno_zero n)))
    have hm := mul_le_mul_of_nonneg_left (hslope_bd n) hpos.le
    rwa [mul_one_div_cancel hpos.ne'] at hm
  linarith [ge_of_tendsto' hprod_tend hge1]

end AsplundSumRule

end VariationalAnalysis
