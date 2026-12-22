/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Convex.FenchelRockafellar
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Analysis.Convex.CompositionSubdiff
import PaperLib.Analysis.Convex.DirectionalDerivative
import PaperLib.Analysis.Convex.FenchelRockafellar
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.LocallyConvex.Separation
import TauCeti.Analysis.Convex.EffectiveDomain.Basic

/-!
# Convex Subdifferential Calculus, Partial Lifting, and Nonsmooth Slater KKT Conditions

This module establishes core convex subdifferential calculus rules and nonsmooth Karush–Kuhn–Tucker
optimality conditions in real inner product spaces using `TauCeti.subdifferential (innerₗ _)`,
`Optimization.normalCone`, `Optimization.bouligandTangentCone`, and `TauCeti.HasSlaterCondition`:

1. **Partial subgradient extension**: lifting a partial subgradient `α ∈ ∂(φ(·, y₀))(x₀)` of a
   continuous convex function on a Hilbert product `WithLp 2 (E × F)` (or unbundled `E × F`) to a
   joint subgradient `(α, β) ∈ ∂φ(x₀, y₀)` via open-epigraph Hahn–Banach separation.
2. **Moreau–Rockafellar sum rules**: the finite-dimensional interior-domain sum rule
   `∂(f + g)(x) = ∂f(x) + ∂g(x)` at `x₀ ∈ dom(f) ∩ int(dom(g))`, and finite-sum additivity for
   families of globally finite continuous convex functions.
3. **Positive-part subdifferential calculus**: complete characterization of `∂(max(φ, 0))(x)` for a
   continuous convex function `φ`, yielding `{0}` when `φ x < 0`, `[0, 1] • ∂φ(x)` when
   `φ x = 0`, and `∂φ(x)` when `0 < φ x`.
4. **Nonsmooth convex Slater KKT conditions**: existence of nonnegative complementary Lagrange
   multipliers, subgradients, and a normal-cone multiplier inclusion at any minimizer of an
   inequality-constrained convex program under `TauCeti.HasSlaterCondition`, together with
   contingent-normal cone polarity.

## Main declarations

- `VariationalAnalysis.exists_mem_subdifferential_withLp_of_mem_subdifferential_fst`,
  `VariationalAnalysis.exists_mem_subdifferential_prod_of_mem_subdifferential_fst`: partial
  subgradient extension on `WithLp 2 (E × F)` and `E × F`.
- `VariationalAnalysis.subdifferential_innerₗ_add_eq_of_mem_inter_interior_dom`,
  `VariationalAnalysis.subdifferential_innerₗ_finset_sum_coe`: finite-dimensional Moreau–Rockafellar
  sum rule on `dom ∩ int dom` and finite sum rule for continuous convex functions.
- `VariationalAnalysis.subdifferential_innerₗ_posPart_of_lt_zero`,
  `VariationalAnalysis.subdifferential_innerₗ_posPart_of_eq_zero`,
  `VariationalAnalysis.subdifferential_innerₗ_posPart_of_pos`: positive-part subdifferential laws.
- `VariationalAnalysis.mem_normalCone_iff_forall_mem_bouligandTangentCone`,
  `VariationalAnalysis.exists_nonsmooth_slater_kkt`: normal-contingent polarity and nonsmooth
  convex Slater KKT optimality conditions.

## References

* Zhou Wei, He-Yi Liu, Bo Zeng, *New Outer Approximation Algorithms for Nonsmooth Convex MINLP
  Problems*, arXiv:2602.04122 (2026) (source licensed under CC0 1.0).
-/

public section

open Filter Set TauCeti Optimization
open scoped Topology InnerProductSpace Pointwise

namespace VariationalAnalysis

/-! ### Private Helpers -/

private lemma continuous_finsetSum_of_mem {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun z ↦ ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have hsum : (fun z ↦ ∑ i ∈ insert a s, f i z) = fun z ↦ f a z + ∑ i ∈ s, f i z := by
      ext z
      exact Finset.sum_insert ha
    rw [hsum]
    exact Continuous.add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma inner_withLp_prod_eq {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (u v : WithLp 2 (E × F)) :
    ⟪u, v⟫_ℝ = ⟪u.fst, v.fst⟫_ℝ + ⟪u.snd, v.snd⟫_ℝ :=
  WithLp.prod_inner_apply u v

private lemma mem_subdifferential_innerₗ_coe_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → ℝ} {x v : H} :
    v ∈ subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) x ↔
      ∀ y : H, f x + ⟪v, y - x⟫_ℝ ≤ f y := by
  rw [mem_subdifferential_coe_iff]
  refine forall_congr' fun y ↦ ?_
  rw [innerₗ_apply_apply, real_inner_comm]

private lemma nonempty_subdifferential_innerₗ_coe_of_continuous {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_cont : Continuous f) (x : H) :
    (subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) x).Nonempty := by
  have hne := nonempty_subdifferential_ite (E := H) (S := Set.univ) hf_conv
    (by simp : x ∈ interior (Set.univ : Set H)) hf_cont.continuousAt
  obtain ⟨ℓ, hℓ⟩ := hne
  have hℓ' : ℓ ∈ subdifferential (topDualPairing ℝ H).flip (fun z ↦ (f z : EReal)) x := by
    simpa [mem_subdifferential_iff] using hℓ
  refine ⟨(InnerProductSpace.toDual ℝ H).symm ℓ, ?_⟩
  rw [← mem_subdifferential_topDualPairing_toDual_iff]
  simpa using hℓ'

private lemma subdifferential_innerₗ_smul_nonneg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_cont : Continuous f) {c : ℝ} (hc : 0 ≤ c) (x : H) :
    subdifferential (innerₗ H) (fun z ↦ ((c * f z : ℝ) : EReal)) x =
      {w | ∃ ξ ∈ subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) x, w = c • ξ} := by
  ext w; constructor
  · intro hw
    rcases hc.eq_or_lt with rfl | hc_pos
    · have hw0 : w = 0 := by
        rw [mem_subdifferential_innerₗ_coe_iff] at hw
        have h1 : ∀ y : H, ⟪w, y - x⟫_ℝ ≤ 0 := fun y ↦ by simpa using hw y
        have h_eq : ⟪w, w⟫_ℝ ≤ 0 := by
          have := h1 (x + w); simpa using this
        have hsq : ‖w‖ ^ 2 ≤ 0 := by rwa [real_inner_self_eq_norm_sq] at h_eq
        exact norm_eq_zero.1 (le_antisymm (by nlinarith [sq_nonneg ‖w‖]) (norm_nonneg w))
      obtain ⟨ξ, hξ⟩ := nonempty_subdifferential_innerₗ_coe_of_continuous hf_conv hf_cont x
      exact ⟨ξ, hξ, by simp [hw0]⟩
    · refine ⟨c⁻¹ • w, ?_, by rw [smul_inv_smul₀ hc_pos.ne']⟩
      rw [mem_subdifferential_innerₗ_coe_iff] at hw ⊢
      intro y
      have hy := hw y
      have hc_inv : 0 ≤ c⁻¹ := inv_nonneg.2 hc_pos.le
      have hmul := mul_le_mul_of_nonneg_left hy hc_inv
      rw [real_inner_smul_left]
      have h1 : c⁻¹ * (c * f x + ⟪w, y - x⟫_ℝ) = f x + c⁻¹ * ⟪w, y - x⟫_ℝ := by
        rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul]
      have h2 : c⁻¹ * (c * f y) = f y := by
        rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul]
      linarith
  · rintro ⟨ξ, hξ, rfl⟩
    rw [mem_subdifferential_innerₗ_coe_iff] at hξ ⊢
    intro y
    rw [real_inner_smul_left]
    nlinarith [hξ y]

private lemma subdifferential_innerₗ_congr_nhds_of_convex {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f g : H → ℝ} {x : H}
    (hf_conv : ConvexOn ℝ Set.univ f) (hg_conv : ConvexOn ℝ Set.univ g)
    (hfg : f =ᶠ[𝓝 x] g) :
    subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) x =
      subdifferential (innerₗ H) (fun z ↦ (g z : EReal)) x := by
  have heq_x : f x = g x := hfg.eq_of_nhds
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.1 hfg
  have hsub {a b : H → ℝ} (hb_conv : ConvexOn ℝ Set.univ b) (hab_x : a x = b x)
      (hab_ball : ∀ y ∈ Metric.ball x r, a y = b y) :
      subdifferential (innerₗ H) (fun z ↦ (a z : EReal)) x ⊆
        subdifferential (innerₗ H) (fun z ↦ (b z : EReal)) x := by
    intro v hv
    rw [mem_subdifferential_innerₗ_coe_iff] at hv ⊢
    intro y
    by_cases hyx : y = x
    · subst hyx; simp
    · have hnorm_pos : 0 < ‖y - x‖ := norm_sub_pos_iff.2 hyx
      set t : ℝ := min (1 : ℝ) (r / (2 * ‖y - x‖))
      have ht_pos : 0 < t := lt_min one_pos (by positivity)
      have ht_le1 : t ≤ 1 := min_le_left _ _
      set z : H := (1 - t) • x + t • y
      have hzx : z - x = t • (y - x) := by
        dsimp only [z]; rw [sub_smul, one_smul, smul_sub]; abel
      have hz_dist : dist z x < r := by
        rw [dist_eq_norm, hzx, norm_smul, Real.norm_of_nonneg ht_pos.le]
        calc t * ‖y - x‖ ≤ (r / (2 * ‖y - x‖)) * ‖y - x‖ :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) hnorm_pos.le
          _ = r / 2 := by field_simp
          _ < r := half_lt_self hr_pos
      have haz : a z = b z := hab_ball z hz_dist
      have hvz := hv z
      rw [hzx, real_inner_smul_right, haz, hab_x] at hvz
      have hconv_z : b z ≤ (1 - t) * b x + t * b y :=
        hb_conv.2 (Set.mem_univ x) (Set.mem_univ y) (sub_nonneg.2 ht_le1) ht_pos.le
          (by ring)
      have ht_le : t * (b x + ⟪v, y - x⟫_ℝ) ≤ t * b y := by linarith
      exact (mul_le_mul_iff_right₀ ht_pos).1 ht_le
  exact Subset.antisymm (hsub hg_conv heq_x fun y hy ↦ hr_sub hy)
    (hsub hf_conv heq_x.symm fun y hy ↦ (hr_sub hy).symm)

/-! ### 1. Partial Subgradient Extension -/

/-- **Partial subgradient lifting on `WithLp 2 (E × F)` (Wei–Ali 2015, Proposition 2.3).**
If `φ : WithLp 2 (E × F) → ℝ` is continuous and convex on `Set.univ` and `α` is a partial
subgradient of `x ↦ φ (WithLp.toLp 2 (x, y₀))` at `x₀`, then there exists `β : F` such that
`WithLp.toLp 2 (α, β)` belongs to the joint subdifferential `∂φ(x₀, y₀)`. -/
theorem exists_mem_subdifferential_withLp_of_mem_subdifferential_fst
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {φ : WithLp 2 (E × F) → ℝ} (hφ_conv : ConvexOn ℝ Set.univ φ) (hφ_cont : Continuous φ)
    {x₀ : E} {y₀ : F} {α : E}
    (hα : α ∈ subdifferential (innerₗ E)
      (fun x ↦ (φ (WithLp.toLp 2 (x, y₀)) : EReal)) x₀) :
    ∃ β : F, WithLp.toLp 2 (α, β) ∈
      subdifferential (innerₗ (WithLp 2 (E × F))) (fun z ↦ (φ z : EReal))
        (WithLp.toLp 2 (x₀, y₀)) := by
  rw [mem_subdifferential_innerₗ_coe_iff] at hα
  let z₀ : WithLp 2 (E × F) := WithLp.toLp 2 (x₀, y₀)
  let ψ : WithLp 2 (E × F) → ℝ := fun z ↦ φ z - φ z₀ - ⟪α, z.fst - x₀⟫_ℝ
  have hψ_cont : Continuous ψ := by
    have hfst : Continuous (fun z : WithLp 2 (E × F) ↦ z.fst) :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ E F).continuous.fst
    exact (hφ_cont.sub continuous_const).sub
      (continuous_const.inner (hfst.sub continuous_const))
  have hψ_conv : ConvexOn ℝ Set.univ ψ := by
    refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
    have hφ_ineq := hφ_conv.2 (Set.mem_univ z₁) (Set.mem_univ z₂) ha hb hab
    simp only [smul_eq_mul] at hφ_ineq ⊢
    have hfst_smul : (a • z₁ + b • z₂).fst = a • z₁.fst + b • z₂.fst := rfl
    have hinner_eq : ⟪α, a • z₁.fst + b • z₂.fst - x₀⟫_ℝ =
        a * ⟪α, z₁.fst - x₀⟫_ℝ + b * ⟪α, z₂.fst - x₀⟫_ℝ := by
      have hx₀ : x₀ = a • x₀ + b • x₀ := by rw [← add_smul, hab, one_smul]
      conv_lhs => rw [hx₀]
      rw [show a • z₁.fst + b • z₂.fst - (a • x₀ + b • x₀) =
        a • (z₁.fst - x₀) + b • (z₂.fst - x₀) by rw [smul_sub, smul_sub]; abel]
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    dsimp only [ψ]
    rw [hfst_smul, hinner_eq]
    have hconst : φ z₀ = a * φ z₀ + b * φ z₀ := by rw [← add_mul, hab, one_mul]
    linarith
  let U : Set (WithLp 2 (E × F) × ℝ) := {p | ψ p.1 < p.2}
  let L : Set (WithLp 2 (E × F) × ℝ) := {p | p.1.snd = y₀ ∧ p.2 = 0}
  have hU_open : IsOpen U := isOpen_lt (hψ_cont.comp continuous_fst) continuous_snd
  have hU_conv : Convex ℝ U := by
    rintro ⟨z₁, r₁⟩ hz₁ ⟨z₂, r₂⟩ hz₂ a b ha hb hab
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa [U] using hz₂
    · rcases eq_or_lt_of_le hb with rfl | hb_pos
      · have ha1 : a = 1 := by linarith
        subst ha1; simpa [U] using hz₁
      · have hψ_ineq := hψ_conv.2 (Set.mem_univ z₁) (Set.mem_univ z₂) ha hb hab
        simp only [smul_eq_mul] at hψ_ineq
        change ψ (a • z₁ + b • z₂) < a * r₁ + b * r₂
        have h1 : a * ψ z₁ < a * r₁ := mul_lt_mul_of_pos_left hz₁ ha_pos
        have h2 : b * ψ z₂ < b * r₂ := mul_lt_mul_of_pos_left hz₂ hb_pos
        linarith
  have hL_conv : Convex ℝ L := by
    rintro ⟨z₁, r₁⟩ ⟨hz₁, hr₁⟩ ⟨z₂, r₂⟩ ⟨hz₂, hr₂⟩ a b ha hb hab
    change (a • z₁ + b • z₂).snd = y₀ ∧ a * r₁ + b * r₂ = 0
    refine ⟨?_, ?_⟩
    · change a • z₁.snd + b • z₂.snd = y₀
      rw [hz₁, hz₂, ← add_smul, hab, one_smul]
    · have hr₁' : r₁ = 0 := hr₁
      have hr₂' : r₂ = 0 := hr₂
      simp [hr₁', hr₂']
  have hdisj : Disjoint U L := by
    rw [Set.disjoint_left]
    rintro ⟨z, r⟩ hzU ⟨hz_snd, rfl⟩
    have hz_eq : z = WithLp.toLp 2 (z.fst, y₀) := by
      rw [← show z.snd = y₀ from hz_snd]
      rfl
    have hge : 0 ≤ ψ z := by
      have hαz := hα z.fst
      have hfst : (WithLp.toLp 2 (z.fst, y₀)).fst = z.fst := rfl
      dsimp only [ψ, z₀]
      rw [hz_eq, hfst]
      linarith
    exact (not_lt_of_ge hge) hzU
  obtain ⟨Φ, c, hΦ_U, hΦ_L⟩ := geometric_hahn_banach_open hU_conv hU_open hL_conv hdisj
  let Φ₁ : StrongDual ℝ E :=
    Φ.comp ((ContinuousLinearMap.inl ℝ (WithLp 2 (E × F)) ℝ).comp
      ((WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.inl ℝ E F)))
  let Φ₂ : StrongDual ℝ F :=
    Φ.comp ((ContinuousLinearMap.inl ℝ (WithLp 2 (E × F)) ℝ).comp
      ((WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.inr ℝ E F)))
  let γ : ℝ := Φ (0, 1)
  have hΦ_decomp (x : E) (y : F) (r : ℝ) :
      Φ (WithLp.toLp 2 (x, y), r) = Φ₁ x + Φ₂ y + γ * r := by
    have hsplit : (WithLp.toLp 2 (x, y), r) =
        (WithLp.toLp 2 (x, (0 : F)), (0 : ℝ)) +
        (WithLp.toLp 2 ((0 : E), y), (0 : ℝ)) +
        r • ((0 : WithLp 2 (E × F)), (1 : ℝ)) := by
      apply Prod.ext
      · apply (WithLp.prodContinuousLinearEquiv 2 ℝ E F).injective
        ext <;> simp
      · simp
    rw [hsplit, map_add, map_add, map_smul, smul_eq_mul]
    have h1 : Φ₁ x = Φ (WithLp.toLp 2 (x, (0 : F)), (0 : ℝ)) := rfl
    have h2 : Φ₂ y = Φ (WithLp.toLp 2 ((0 : E), y), (0 : ℝ)) := rfl
    rw [← h1, ← h2]
    change Φ₁ x + Φ₂ y + r * γ = Φ₁ x + Φ₂ y + γ * r
    ring
  have hΦ₁_zero : Φ₁ = 0 := by
    ext x
    by_contra hx
    have h_all (t : ℝ) : c ≤ t * Φ₁ x + Φ₂ y₀ := by
      have hmem : (WithLp.toLp 2 (t • x, y₀), (0 : ℝ)) ∈ L := ⟨rfl, rfl⟩
      have hL := hΦ_L _ hmem
      rw [hΦ_decomp, map_smul, smul_eq_mul, mul_zero, add_zero] at hL
      exact hL
    have := h_all ((c - Φ₂ y₀ - 1) / Φ₁ x)
    rw [div_mul_cancel₀ _ hx] at this
    linarith
  have hγ_neg : γ < 0 := by
    have hz₀_L : (z₀, (0 : ℝ)) ∈ L := ⟨rfl, rfl⟩
    have hz₀_U : (z₀, (1 : ℝ)) ∈ U := by
      change ψ z₀ < 1
      have : ψ z₀ = 0 := by simp [ψ, z₀]
      linarith
    have hL := hΦ_L _ hz₀_L
    have hU := hΦ_U _ hz₀_U
    rw [show z₀ = WithLp.toLp 2 (x₀, y₀) from rfl, hΦ_decomp, hΦ₁_zero] at hL hU
    simp only [zero_apply, zero_add, mul_zero, add_zero, mul_one] at hL hU
    linarith
  have hnegγ_pos : 0 < -γ := neg_pos.2 hγ_neg
  let ψ₂ : StrongDual ℝ F := (-γ)⁻¹ • Φ₂
  let β : F := (InnerProductSpace.toDual ℝ F).symm ψ₂
  refine ⟨β, ?_⟩
  rw [mem_subdifferential_innerₗ_coe_iff]
  intro z
  have hβ_apply (w : F) : ⟪β, w⟫_ℝ = (-γ)⁻¹ * Φ₂ w := by
    have : ⟪β, w⟫_ℝ = ψ₂ w := by
      rw [← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ) (x := β) (y := w)]
      simp [β]
    rw [this]
    rfl
  have h_eps (ε : ℝ) (hε : 0 < ε) : (-γ)⁻¹ * Φ₂ (z.snd - y₀) < ψ z + ε := by
    have hzU : (z, ψ z + ε) ∈ U := by change ψ z < ψ z + ε; linarith
    have hz₀L : (z₀, (0 : ℝ)) ∈ L := ⟨rfl, rfl⟩
    have hU := hΦ_U _ hzU
    have hL := hΦ_L _ hz₀L
    have hz_eq : z = WithLp.toLp 2 (z.fst, z.snd) := rfl
    rw [hz_eq, hΦ_decomp, hΦ₁_zero] at hU
    rw [show z₀ = WithLp.toLp 2 (x₀, y₀) from rfl, hΦ_decomp, hΦ₁_zero] at hL
    simp only [zero_apply, zero_add, mul_zero, add_zero] at hU hL
    rw [← hz_eq] at hU
    have hdiff : Φ₂ (z.snd - y₀) < (-γ) * (ψ z + ε) := by
      rw [map_sub]; linarith
    have hmul := mul_lt_mul_of_pos_left hdiff (inv_pos.2 hnegγ_pos)
    rwa [← mul_assoc, inv_mul_cancel₀ hnegγ_pos.ne', one_mul] at hmul
  have hle : ⟪β, z.snd - y₀⟫_ℝ ≤ ψ z := by
    rw [hβ_apply]
    exact le_of_forall_pos_lt_add fun ε hε ↦ h_eps ε hε
  rw [inner_withLp_prod_eq]
  change φ z₀ + (⟪α, z.fst - x₀⟫_ℝ + ⟪β, z.snd - y₀⟫_ℝ) ≤ φ z
  dsimp only [ψ] at hle
  linarith

/-- Unbundled product form of partial subgradient lifting (`E × F → ℝ`), converting into
`WithLp 2 (E × F)` coordinates. -/
theorem exists_mem_subdifferential_prod_of_mem_subdifferential_fst
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {φ : E → F → ℝ}
    (hφ_conv : ConvexOn ℝ Set.univ (fun z : WithLp 2 (E × F) ↦ φ z.fst z.snd))
    (hφ_cont : Continuous (fun z : WithLp 2 (E × F) ↦ φ z.fst z.snd))
    {x₀ : E} {y₀ : F} {α : E}
    (hα : α ∈ subdifferential (innerₗ E) (fun x ↦ (φ x y₀ : EReal)) x₀) :
    ∃ β : F, WithLp.toLp 2 (α, β) ∈
      subdifferential (innerₗ (WithLp 2 (E × F)))
        (fun z ↦ (φ z.fst z.snd : EReal)) (WithLp.toLp 2 (x₀, y₀)) :=
  exists_mem_subdifferential_withLp_of_mem_subdifferential_fst hφ_conv hφ_cont hα

/-! ### 2. Moreau–Rockafellar Sum Rules -/

/-- **Moreau–Rockafellar sum rule on `dom(f) ∩ int(dom(g))` (Phelps 1989, Theorem 3.23).**
In a finite-dimensional real Hilbert space `E`, if `f, g : E → EReal` have convex real epigraphs,
avoid `⊥`, and `x₀ ∈ {z | f z ≠ ⊤} ∩ interior {z | g z ≠ ⊤}`, then `∂(f + g)(x) = ∂f(x) + ∂g(x)`
for every `x : E`. -/
theorem subdifferential_innerₗ_add_eq_of_mem_inter_interior_dom
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f g : E → EReal}
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hg : Convex ℝ {q : E × ℝ | g q.1 ≤ q.2})
    (hf_bot : ∀ z, f z ≠ ⊥) (hg_bot : ∀ w, g w ≠ ⊥)
    {x₀ : E} (hx₀_f : f x₀ ≠ ⊤) (hx₀_g : x₀ ∈ interior {z | g z ≠ ⊤}) (x : E) :
    subdifferential (innerₗ E) (f + g) x =
      subdifferential (innerₗ E) f x + subdifferential (innerₗ E) g x := by
  have hg_conv : ConvexOn ℝ {z | g z ≠ ⊤} (fun z ↦ (g z).toReal) := convexOn_toReal hg hg_bot
  have hg_cont : ContinuousOn (fun z ↦ (g z).toReal) (interior {z | g z ≠ ⊤}) :=
    hg_conv.continuousOn_interior
  have hg_cat : ContinuousAt (fun z ↦ (g z).toReal) x₀ :=
    isOpen_interior.continuousOn_iff.1 hg_cont hx₀_g
  have hM_toReal : ∀ᶠ w in 𝓝 x₀, (g w).toReal ≤ (g x₀).toReal + 1 :=
    (hg_cat.eventually (isOpen_Iio.mem_nhds (lt_add_one _))).mono fun _ hw ↦ hw.le
  have hdom_nhds : ∀ᶠ w in 𝓝 x₀, w ∈ interior {z | g z ≠ ⊤} :=
    isOpen_interior.mem_nhds hx₀_g
  have hM : ∃ M : ℝ, ∀ᶠ w in 𝓝 x₀, g w ≤ (M : EReal) := by
    refine ⟨(g x₀).toReal + 1, (hdom_nhds.and hM_toReal).mono fun w ⟨hw_int, hw_le⟩ ↦ ?_⟩
    have hw_top : g w ≠ ⊤ := interior_subset hw_int
    rw [← EReal.coe_toReal hw_top (hg_bot w), EReal.coe_le_coe_iff]
    exact hw_le
  exact subdifferential_innerₗ_add_eq hf hg hf_bot hg_bot
    ⟨x₀, hx₀_f, interior_subset hx₀_g, hM⟩ x

/-- **Finite Moreau–Rockafellar sum rule for globally finite continuous convex functions.** For any
`Finset ι` and family `f : ι → E → ℝ` of continuous convex functions on a real Hilbert space `E`,
`∂(∑ i ∈ s, f i)(x) = ∑ i ∈ s, ∂(f i)(x)` (as elementwise sums of subgradients). -/
theorem subdifferential_innerₗ_finset_sum_coe
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (s : Finset ι) {f : ι → E → ℝ} (hf_conv : ∀ i ∈ s, ConvexOn ℝ Set.univ (f i))
    (hf_cont : ∀ i ∈ s, Continuous (f i)) {x v : E} :
    v ∈ subdifferential (innerₗ E) (fun z ↦ ((∑ i ∈ s, f i z : ℝ) : EReal)) x ↔
      ∃ ξ : ι → E, (∀ i ∈ s, ξ i ∈ subdifferential (innerₗ E) (fun z ↦ (f i z : EReal)) x) ∧
        v = ∑ i ∈ s, ξ i := by
  classical
  induction s using Finset.induction_on generalizing v with
  | empty =>
    simp only [Finset.sum_empty]
    rw [mem_subdifferential_innerₗ_coe_iff]
    constructor
    · intro hv
      have h1 : ∀ y : E, ⟪v, y - x⟫_ℝ ≤ 0 := fun y ↦ by simpa using hv y
      have h_eq : ⟪v, v⟫_ℝ ≤ 0 := by have := h1 (x + v); simpa using this
      have hsq : ‖v‖ ^ 2 ≤ 0 := by rwa [real_inner_self_eq_norm_sq] at h_eq
      have hv0 : v = 0 :=
        norm_eq_zero.1 (le_antisymm (by nlinarith [sq_nonneg ‖v‖]) (norm_nonneg v))
      exact ⟨fun _ ↦ 0, by simp, hv0⟩
    · rintro ⟨_, _, rfl⟩ y
      simp
  | insert a s ha ih =>
    have hsum_eq : (fun z ↦ ((∑ i ∈ insert a s, f i z : ℝ) : EReal)) =
        (fun z ↦ (f a z : EReal)) + (fun z ↦ ((∑ i ∈ s, f i z : ℝ) : EReal)) := by
      ext z; simp [Finset.sum_insert ha]
    have hfa_conv := hf_conv a (Finset.mem_insert_self a s)
    have hfa_cont := hf_cont a (Finset.mem_insert_self a s)
    have hfs_conv : ConvexOn ℝ Set.univ (fun z ↦ ∑ i ∈ s, f i z) := by
      refine ⟨convex_univ, fun z₁ _ z₂ _ c d hc hd hcd ↦ ?_⟩
      simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i hi ↦ by
        simpa [smul_eq_mul] using
          (hf_conv i (Finset.mem_insert_of_mem hi)).2 (Set.mem_univ z₁) (Set.mem_univ z₂) hc hd hcd
    have hfs_cont : Continuous (fun z ↦ ∑ i ∈ s, f i z) :=
      continuous_finsetSum_of_mem s fun i hi ↦ hf_cont i (Finset.mem_insert_of_mem hi)
    have hsum_add : subdifferential (innerₗ E)
        ((fun z ↦ (f a z : EReal)) + (fun z ↦ ((∑ i ∈ s, f i z : ℝ) : EReal))) x =
        subdifferential (innerₗ E) (fun z ↦ (f a z : EReal)) x +
          subdifferential (innerₗ E) (fun z ↦ ((∑ i ∈ s, f i z : ℝ) : EReal)) x := by
      refine subdifferential_innerₗ_add_eq
        (by simpa using convexOn_iff_convex_epigraph_ite.1 hfa_conv)
        (by simpa using convexOn_iff_convex_epigraph_ite.1 hfs_conv)
        (fun _ ↦ EReal.coe_ne_bot _) (fun _ ↦ EReal.coe_ne_bot _) ?_ x
      refine ⟨x, EReal.coe_ne_top _, EReal.coe_ne_top _, (∑ i ∈ s, f i x) + 1, ?_⟩
      exact (hfs_cont.continuousAt.eventually (isOpen_Iio.mem_nhds (lt_add_one _))).mono
        fun _ hw ↦ EReal.coe_le_coe_iff.2 hw.le
    rw [hsum_eq, hsum_add, Set.mem_add]
    constructor
    · rintro ⟨ξa, hξa, ξs, hξs, rfl⟩
      obtain ⟨ξ, hξ, rfl⟩ := (ih (fun i hi ↦ hf_conv i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hf_cont i (Finset.mem_insert_of_mem hi))).1 hξs
      refine ⟨Function.update ξ a ξa, fun i hi ↦ ?_, ?_⟩
      · rcases Finset.mem_insert.1 hi with rfl | his
        · rw [Function.update_self]; exact hξa
        · have hne : i ≠ a := fun h ↦ by subst h; exact ha his
          rw [Function.update_of_ne hne]; exact hξ i his
      · rw [Finset.sum_insert ha, Function.update_self]
        congr 1
        refine Finset.sum_congr rfl fun i his ↦ ?_
        have hne : i ≠ a := fun h ↦ by subst h; exact ha his
        exact (Function.update_of_ne hne ξa ξ).symm
    · rintro ⟨ξ, hξ, rfl⟩
      refine ⟨ξ a, hξ a (Finset.mem_insert_self a s), ∑ i ∈ s, ξ i, ?_,
        (Finset.sum_insert ha).symm⟩
      exact (ih (fun i hi ↦ hf_conv i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hf_cont i (Finset.mem_insert_of_mem hi))).2
        ⟨ξ, fun i hi ↦ hξ i (Finset.mem_insert_of_mem hi), rfl⟩

/-! ### 3. Positive-Part Subdifferential Calculus -/

private lemma convexOn_posPart {E : Type*} [AddCommMonoid E] [Module ℝ E] {φ : E → ℝ}
    (hφ : ConvexOn ℝ Set.univ φ) : ConvexOn ℝ Set.univ (fun x ↦ max (φ x) 0) :=
  hφ.sup (convexOn_const (0 : ℝ) convex_univ)

/-- On the strictly negative locus `φ x < 0`, the subdifferential of `x ↦ max (φ x) 0` is `{0}`. -/
theorem subdifferential_innerₗ_posPart_of_lt_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {φ : E → ℝ}
    (hφ_conv : ConvexOn ℝ Set.univ φ) (hφ_cont : Continuous φ) {x : E} (hx : φ x < 0) :
    subdifferential (innerₗ E) (fun z ↦ ((max (φ z) 0 : ℝ) : EReal)) x = {0} := by
  have hev : (fun z ↦ max (φ z) 0) =ᶠ[𝓝 x] (0 : E → ℝ) := by
    have hlt : ∀ᶠ z in 𝓝 x, φ z < 0 := hφ_cont.continuousAt.eventually (isOpen_Iio.mem_nhds hx)
    exact hlt.mono fun z hz ↦ max_eq_right hz.le
  rw [subdifferential_innerₗ_congr_nhds_of_convex (convexOn_posPart hφ_conv)
    (convexOn_const 0 convex_univ) hev]
  ext v
  rw [mem_subdifferential_innerₗ_coe_iff, Set.mem_singleton_iff]
  constructor
  · intro hv
    have h1 : ∀ y : E, ⟪v, y - x⟫_ℝ ≤ 0 := fun y ↦ by simpa using hv y
    have h_eq : ⟪v, v⟫_ℝ ≤ 0 := by have := h1 (x + v); simpa using this
    have hsq : ‖v‖ ^ 2 ≤ 0 := by rwa [real_inner_self_eq_norm_sq] at h_eq
    exact norm_eq_zero.1 (le_antisymm (by nlinarith [sq_nonneg ‖v‖]) (norm_nonneg v))
  · rintro rfl; intro y; simp

/-- **Positive-part subdifferential at a root (Zălinescu 2002, Theorem 2.4.18).** If `φ : E → ℝ`
is continuous and convex on `Set.univ` and `φ x = 0`, then
`∂(max(φ, 0))(x) = {t • γ | t ∈ Set.Icc (0 : ℝ) 1 ∧ γ ∈ ∂φ(x)}`. -/
theorem subdifferential_innerₗ_posPart_of_eq_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {φ : E → ℝ}
    (hφ_conv : ConvexOn ℝ Set.univ φ) (hφ_cont : Continuous φ) {x : E} (hx : φ x = 0) :
    subdifferential (innerₗ E) (fun z ↦ ((max (φ z) 0 : ℝ) : EReal)) x =
      {w : E | ∃ t ∈ Set.Icc (0 : ℝ) 1,
        ∃ γ ∈ subdifferential (innerₗ E) (fun z ↦ (φ z : EReal)) x, w = t • γ} := by
  let Φ : (Fin 1 → ℝ) → ℝ := fun u ↦ max (u 0) 0
  have hΦ_conv : ConvexOn ℝ Set.univ Φ := by
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
    simp only [Φ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, max_le_iff]
    refine ⟨?_, ?_⟩
    · exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left (u 0) 0) ha)
        (mul_le_mul_of_nonneg_left (le_max_left (v 0) 0) hb)
    · have hu0 : (0 : ℝ) ≤ max (u 0) 0 := le_max_right _ _
      have hv0 : (0 : ℝ) ≤ max (v 0) 0 := le_max_right _ _
      positivity
  have hΦ_sub : ∀ α : Fin 1 → ℝ,
      α ∈ subdifferential (piDotPairing (Fin 1)) (fun v ↦ (Φ v : EReal)) 0 ↔
        α 0 ∈ Set.Icc (0 : ℝ) 1 := by
    intro α
    rw [mem_subdifferential_coe_iff]
    simp only [Φ, piDotPairing_apply, Fin.sum_univ_one, Fin.isValue, Pi.zero_apply, sub_zero,
      max_self, zero_add]
    constructor
    · intro hα
      have h1 := hα (fun _ ↦ 1)
      have hneg1 := hα (fun _ ↦ -1)
      simp only [max_eq_left (zero_le_one' ℝ), one_mul] at h1
      simp only [max_eq_right (show (-1 : ℝ) ≤ 0 by norm_num)] at hneg1
      exact ⟨by linarith, h1⟩
    · rintro ⟨h0, h1⟩ v
      by_cases hv : 0 ≤ v 0
      · rw [max_eq_left hv]
        nlinarith
      · rw [max_eq_right (not_le.1 hv).le]
        nlinarith [not_le.1 hv]
  have hfx0 : (fun _ : Fin 1 ↦ φ x) = (0 : Fin 1 → ℝ) := funext fun _ ↦ hx
  have hcomp := subdifferential_comp_eq (x₀ := x) (f := fun _ : Fin 1 ↦ φ) (Φ := Φ)
    (fun _ ↦ hφ_conv) (fun _ ↦ hφ_cont.continuousAt) hΦ_conv
    (fun α hα i ↦ by
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      rw [hfx0] at hα
      exact ((hΦ_sub α).1 hα).1)
  ext w
  rw [← mem_subdifferential_topDualPairing_toDual_iff,
    show (fun z : E ↦ ((max (φ z) 0 : ℝ) : EReal)) =
      fun z ↦ (Φ (fun _ : Fin 1 ↦ φ z) : EReal) from rfl,
    hcomp]
  simp only [Set.mem_ofPred_eq, Fin.sum_univ_one]
  constructor
  · rintro ⟨α, xStar, hα, hxStar, heq⟩
    rw [hfx0] at hα
    have ht := (hΦ_sub α).1 hα
    let γ : E := (InnerProductSpace.toDual ℝ E).symm (xStar 0)
    have hγ : γ ∈ subdifferential (innerₗ E) (fun z ↦ (φ z : EReal)) x := by
      rw [← mem_subdifferential_topDualPairing_toDual_iff]
      simpa [γ] using hxStar 0
    refine ⟨α 0, ht, γ, hγ, ?_⟩
    apply (InnerProductSpace.toDual ℝ E).injective
    rw [map_smul, heq]
    simp [γ]
  · rintro ⟨t, ht, γ, hγ, rfl⟩
    refine ⟨fun _ ↦ t, fun _ ↦ InnerProductSpace.toDual ℝ E γ, ?_, fun _ ↦ ?_, ?_⟩
    · rw [hfx0]
      exact (hΦ_sub (fun _ ↦ t)).2 ht
    · exact mem_subdifferential_topDualPairing_toDual_iff.2 hγ
    · simp

/-- On the strictly positive locus `0 < φ x`, `∂(max(φ, 0))(x) = ∂φ(x)`. -/
theorem subdifferential_innerₗ_posPart_of_pos
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {φ : E → ℝ}
    (hφ_conv : ConvexOn ℝ Set.univ φ) (hφ_cont : Continuous φ) {x : E} (hx : 0 < φ x) :
    subdifferential (innerₗ E) (fun z ↦ ((max (φ z) 0 : ℝ) : EReal)) x =
      subdifferential (innerₗ E) (fun z ↦ (φ z : EReal)) x := by
  have hev : (fun z ↦ max (φ z) 0) =ᶠ[𝓝 x] φ := by
    have hgt : ∀ᶠ z in 𝓝 x, 0 < φ z := hφ_cont.continuousAt.eventually (isOpen_Ioi.mem_nhds hx)
    exact hgt.mono fun z hz ↦ max_eq_left hz.le
  exact subdifferential_innerₗ_congr_nhds_of_convex (convexOn_posPart hφ_conv) hφ_conv hev

/-! ### 4. Contingent-Normal Polarity and Nonsmooth Slater KKT -/

/-- For a convex subset `X` of a real Hilbert space `H` and `x ∈ X`, `v` belongs to the normal cone
`Optimization.normalCone X x` if and only if `⟪v, d⟫_ℝ ≤ 0` for every direction `d` in the
Bouligand contingent cone `Optimization.bouligandTangentCone X x`. -/
theorem mem_normalCone_iff_forall_mem_bouligandTangentCone
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {X : Set H} (hX : Convex ℝ X) {x : H} (hx : x ∈ X) {v : H} :
    v ∈ normalCone X x ↔ ∀ d ∈ bouligandTangentCone X x, ⟪v, d⟫_ℝ ≤ 0 := by
  rw [← polarCone_bouligandTangentCone_eq_normalCone hX hx, mem_polarCone_iff]

/-- **Nonsmooth convex Slater Karush–Kuhn–Tucker optimality theorem.** Let `X ⊆ E` be convex,
`f, g i : E → ℝ` (`i : ι`, `[Fintype ι]`) be continuous convex functions satisfying Slater's
strict feasibility condition `TauCeti.HasSlaterCondition X g`. If
`xBar ∈ TauCeti.ineqFeasibleSet X g` minimizes `f` over `TauCeti.ineqFeasibleSet X g`, then there
exist nonnegative multipliers `lam : ι → ℝ` and subgradients `α ∈ ∂f(xBar)`,
`ξ i ∈ ∂(g i)(xBar)` satisfying complementary slackness `lam i * g i xBar = 0` and
`-(α + ∑ i, lam i • ξ i) ∈ Optimization.normalCone X xBar`. -/
theorem exists_nonsmooth_slater_kkt
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype ι]
    {X : Set E} (hX_conv : Convex ℝ X) {f : E → ℝ} (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_cont : Continuous f) {g : ι → E → ℝ}
    (hg_conv : ∀ i, ConvexOn ℝ Set.univ (g i)) (hg_cont : ∀ i, Continuous (g i))
    (hsl : HasSlaterCondition X g) {xBar : E}
    (hfeas : xBar ∈ ineqFeasibleSet X g)
    (hmin : IsMinOn f (ineqFeasibleSet X g) xBar) :
    ∃ (lam : ι → ℝ) (α : E) (ξ : ι → E),
      (∀ i, 0 ≤ lam i) ∧
      (∀ i, lam i * g i xBar = 0) ∧
      α ∈ subdifferential (innerₗ E) (fun z ↦ (f z : EReal)) xBar ∧
      (∀ i, ξ i ∈ subdifferential (innerₗ E) (fun z ↦ (g i z : EReal)) xBar) ∧
      -(α + ∑ i, lam i • ξ i) ∈ normalCone X xBar := by
  classical
  obtain ⟨lam, hsad⟩ := exists_isLagrangianSaddleOn_of_hasSlaterCondition hX_conv
    (hf_conv.subset (Set.subset_univ X) hX_conv)
    (fun i ↦ (hg_conv i).subset (Set.subset_univ X) hX_conv) hsl hfeas hmin
  obtain ⟨hfeas', hlam_nn, hcompl, hlag_min⟩ := isLagrangianSaddleOn_iff_feasible_compl.1 hsad
  have hxBar_mem : xBar ∈ X := (mem_ineqFeasibleSet_iff.1 hfeas').1
  let L : E → ℝ := fun z ↦ f z + ∑ i, lam i * g i z
  have hL_conv : ConvexOn ℝ Set.univ L := by
    refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
    have hf_ineq := hf_conv.2 (Set.mem_univ z₁) (Set.mem_univ z₂) ha hb hab
    simp only [L, smul_eq_mul] at hf_ineq ⊢
    have hsum : ∑ i, lam i * g i (a • z₁ + b • z₂) ≤
        a * (∑ i, lam i * g i z₁) + b * (∑ i, lam i * g i z₂) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hi := (hg_conv i).2 (Set.mem_univ z₁) (Set.mem_univ z₂) ha hb hab
      simp only [smul_eq_mul] at hi
      exact (mul_le_mul_of_nonneg_left hi (hlam_nn i)).trans_eq (by ring)
    linarith
  have hL_cont : Continuous L :=
    hf_cont.add (continuous_finsetSum_of_mem Finset.univ fun i _ ↦ continuous_const.mul (hg_cont i))
  have h0_sub : (0 : E) ∈ subdifferential (innerₗ E)
      (fun z ↦ Optimization.erealIndicator X z + (L z : EReal)) xBar := by
    rw [mem_subdifferential_iff]
    refine ⟨by simp [Optimization.erealIndicator_of_mem hxBar_mem],
      by simp [Optimization.erealIndicator_of_mem hxBar_mem], fun z ↦ ?_⟩
    simp only [innerₗ_apply_apply, inner_zero_right, EReal.coe_zero, add_zero]
    by_cases hz : z ∈ X
    · rw [Optimization.erealIndicator_of_mem hxBar_mem, Optimization.erealIndicator_of_mem hz,
        zero_add, zero_add, EReal.coe_le_coe_iff]
      simpa [L, ineqLagrangian_def] using hlag_min z hz
    · rw [Optimization.erealIndicator_of_notMem hz, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top
  have hInd_conv : Convex ℝ {p : E × ℝ | Optimization.erealIndicator X p.1 ≤ (p.2 : EReal)} := by
    intro p₁ hp₁ p₂ hp₂ a b ha hb hab
    have hp₁' : p₁.1 ∈ X ∧ 0 ≤ p₁.2 := by
      by_cases h1 : p₁.1 ∈ X
      · exact ⟨h1, by simpa [Optimization.erealIndicator_of_mem h1] using hp₁⟩
      · simp [Optimization.erealIndicator_of_notMem h1] at hp₁
    have hp₂' : p₂.1 ∈ X ∧ 0 ≤ p₂.2 := by
      by_cases h2 : p₂.1 ∈ X
      · exact ⟨h2, by simpa [Optimization.erealIndicator_of_mem h2] using hp₂⟩
      · simp [Optimization.erealIndicator_of_notMem h2] at hp₂
    have hm : (a • p₁ + b • p₂).1 ∈ X := hX_conv hp₁'.1 hp₂'.1 ha hb hab
    change Optimization.erealIndicator X (a • p₁ + b • p₂).1 ≤
      (((a • p₁ + b • p₂).2 : ℝ) : EReal)
    rw [Optimization.erealIndicator_of_mem hm]
    exact EReal.coe_nonneg.2 (add_nonneg (mul_nonneg ha hp₁'.2) (mul_nonneg hb hp₂'.2))
  have hL_epi : Convex ℝ {q : E × ℝ | (L q.1 : EReal) ≤ (q.2 : EReal)} := by
    simpa using convexOn_iff_convex_epigraph_ite.1 hL_conv
  have hadd_eq :
      subdifferential (innerₗ E)
        (fun z ↦ Optimization.erealIndicator X z + (L z : EReal)) xBar =
      subdifferential (innerₗ E) (Optimization.erealIndicator X) xBar +
        subdifferential (innerₗ E) (fun z ↦ (L z : EReal)) xBar := by
    refine subdifferential_innerₗ_add_eq hInd_conv hL_epi
      (Optimization.erealIndicator_ne_bot X) (fun _ ↦ EReal.coe_ne_bot _) ?_ xBar
    refine ⟨xBar, by simp [Optimization.erealIndicator_of_mem hxBar_mem],
      EReal.coe_ne_top _, L xBar + 1, ?_⟩
    exact (hL_cont.continuousAt.eventually (isOpen_Iio.mem_nhds (lt_add_one _))).mono
      fun _ hw ↦ EReal.coe_le_coe_iff.2 hw.le
  rw [hadd_eq, ← erealSubdifferential_def, erealSubdifferential_erealIndicator_eq_normalCone,
    Set.mem_add] at h0_sub
  rcases h0_sub with ⟨ν, hν, w, hw_L, hvw0⟩
  have hL_split : subdifferential (innerₗ E) (fun z ↦ (L z : EReal)) xBar =
      subdifferential (innerₗ E) (fun z ↦ (f z : EReal)) xBar +
        subdifferential (innerₗ E) (fun z ↦ ((∑ i, lam i * g i z : ℝ) : EReal)) xBar := by
    have hgsum_conv : ConvexOn ℝ Set.univ (fun z ↦ ∑ i, lam i * g i z) := by
      refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
      simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ ↦ by
        have hi := (hg_conv i).2 (Set.mem_univ z₁) (Set.mem_univ z₂) ha hb hab
        simp only [smul_eq_mul] at hi
        exact (mul_le_mul_of_nonneg_left hi (hlam_nn i)).trans_eq (by ring)
    have hgsum_cont : Continuous (fun z ↦ ∑ i, lam i * g i z) :=
      continuous_finsetSum_of_mem Finset.univ fun i _ ↦ continuous_const.mul (hg_cont i)
    have hL_eq_sum : (fun z ↦ (L z : EReal)) =
        (fun z ↦ (f z : EReal)) + (fun z ↦ ((∑ i, lam i * g i z : ℝ) : EReal)) := by
      ext z; simp [L]
    rw [hL_eq_sum]
    refine subdifferential_innerₗ_add_eq
      (by simpa using convexOn_iff_convex_epigraph_ite.1 hf_conv)
      (by simpa using convexOn_iff_convex_epigraph_ite.1 hgsum_conv)
      (fun _ ↦ EReal.coe_ne_bot _) (fun _ ↦ EReal.coe_ne_bot _) ?_ xBar
    refine ⟨xBar, EReal.coe_ne_top _, EReal.coe_ne_top _, (∑ i, lam i * g i xBar) + 1, ?_⟩
    exact (hgsum_cont.continuousAt.eventually (isOpen_Iio.mem_nhds (lt_add_one _))).mono
      fun _ hw ↦ EReal.coe_le_coe_iff.2 hw.le
  rw [hL_split, Set.mem_add] at hw_L
  rcases hw_L with ⟨α, hα, u, hu, rfl⟩
  have hsum_mem := (subdifferential_innerₗ_finset_sum_coe (E := E) Finset.univ
    (f := fun i z ↦ lam i * g i z)
    (fun i _ ↦ by
      refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
      have hi := (hg_conv i).2 (Set.mem_univ z₁) (Set.mem_univ z₂) ha hb hab
      simp only [smul_eq_mul] at hi ⊢
      exact (mul_le_mul_of_nonneg_left hi (hlam_nn i)).trans_eq (by ring))
    (fun i _ ↦ continuous_const.mul (hg_cont i))).1 hu
  rcases hsum_mem with ⟨w_vec, hw_vec, rfl⟩
  have hex_i : ∀ i : ι, ∃ ξi : E,
      ξi ∈ subdifferential (innerₗ E) (fun z ↦ (g i z : EReal)) xBar ∧ lam i • ξi = w_vec i := by
    intro i
    have hsmul := subdifferential_innerₗ_smul_nonneg (hg_conv i) (hg_cont i) (hlam_nn i) xBar
    have hi_mem := hw_vec i (Finset.mem_univ i)
    rw [hsmul] at hi_mem
    rcases hi_mem with ⟨ξi, hξi, hEq⟩
    exact ⟨ξi, hξi, hEq.symm⟩
  choose ξ hξ hlamξ using hex_i
  have hν_eq : -(α + ∑ i, lam i • ξ i) = ν := by
    have hsum_eq : ∑ i, lam i • ξ i = ∑ i, w_vec i :=
      Finset.sum_congr rfl fun i _ ↦ hlamξ i
    rw [hsum_eq]
    exact (eq_neg_of_add_eq_zero_left hvw0).symm
  exact ⟨lam, α, ξ, hlam_nn, hcompl, hα, hξ, hν_eq ▸ hν⟩

end VariationalAnalysis
